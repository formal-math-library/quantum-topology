/-
Properness of the summands of the 3D index of a triangulation.
-/
import Canon.KnotResurgence.ThreeDIndex
import Canon.Lemmas.KnotResurgence.IndexConvergence
import Canon.Lemmas.ThreeDIndex.CuspKernel
import Canon.Lemmas.ThreeDIndex.Growth
import Canon.Lemmas.ThreeDIndex.NormalComponents

/-!
# When the summands of the 3D index tend to infinity

The order of `indexSummand ω k` is `summandOrder` at the incidence numbers of the triangulation,
and its coefficient there does not vanish.  When every vertex link has Euler characteristic zero,
the summands of bounded order are finitely many modulo the redundant weights, at every row `ω`,
exactly when no admissible matched vector of disc numbers has a quadrilateral and nonnegative
Euler characteristic.
-/

noncomputable section

open Finset

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The incidence numbers of the edges with the pairs of opposite edges. -/
abbrev incidence (e : T.Edge) (t : T.Tet) (j : Fin 3) : ℤ :=
  (T.edgeCount e t j : ℤ)

/-- Every vertex link has Euler characteristic zero, in terms of vectors of disc numbers. -/
def HasFlatLinks : Prop :=
  ∀ (c : Quot T.VertexStep) (v : T.Tet → Fin 4 → ℤ) (z : T.Edge → ℤ),
    (∀ t a, (Quot.mk _ (t, a) = c → v t a = 1) ∧ (Quot.mk _ (t, a) ≠ c → v t a = 0)) →
    (∀ t s, z (T.edge t s) = discsAtEdge v 0 t s) → eulerTwice v 0 z = 0

/-- Every edge of the triangulation is glued from an edge of a tetrahedron, so the weights of
a vector are unique. -/
theorem weight_unique {y z : T.Edge → ℤ} (h : ∀ t s, y (T.edge t s) = z (T.edge t s)) : y = z :=
  funext fun e => edge_induction (P := fun e => y e = z e) h e

/-- The Euler characteristic of a sum of vertex links is zero. -/
theorem HasFlatLinks.eulerTwice_eq_zero {T : GluedTetrahedra M} (h : T.HasFlatLinks)
    (v : T.Tet → Fin 4 → ℤ) (hv : ∀ x y, T.VertexStep x y → v x.1 x.2 = v y.1 y.2)
    (z : T.Edge → ℤ) (hz : ∀ t s, z (T.edge t s) = discsAtEdge v 0 t s) :
    eulerTwice v 0 z = 0 := by
  classical
  let u : Quot T.VertexStep → ℤ := Quot.lift (fun x => v x.1 x.2) hv
  let ind (c : Quot T.VertexStep) (t : T.Tet) (a : Fin 4) : ℤ :=
    if Quot.mk _ (t, a) = c then 1 else 0
  have hm (c : Quot T.VertexStep) : IsMatched (ind c) 0 := by
    intro f b hb
    have : Quot.mk T.VertexStep ((T.side (f, false)).1, b) =
        Quot.mk T.VertexStep ((T.side (f, true)).1, T.perm f b) := Quot.sound ⟨f, rfl, hb, rfl⟩
    simp [arcsAtCorner, ind, this]
  choose w hw using fun c => (hm c).exists_weight
  have hdecomp (t : T.Tet) (a : Fin 4) : v t a = ∑ c, u c * ind c t a := by
    simp [ind, u]
  have hz' : z = fun e => ∑ c, u c * w c e := T.weight_unique fun t s => by
    simp only [hz, hw, discsAtEdge, hdecomp, Pi.zero_apply, sum_const_zero, sub_zero, add_zero,
      mul_sum]
    exact sum_comm
  have h0 (c : Quot T.VertexStep) : eulerTwice (ind c) 0 (w c) = 0 :=
    h c (ind c) (w c) (fun t a => ⟨fun ha => by simp [ind, ha], fun ha => by simp [ind, ha]⟩) (hw c)
  have : eulerTwice v 0 z = ∑ c, u c * eulerTwice (ind c) 0 (w c) := by
    simp only [eulerTwice, hz', hdecomp, Pi.zero_apply, sum_const_zero, mul_zero, add_zero,
      mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm]
    congr 1
    · exact sum_congr rfl fun c _ => sum_congr rfl fun e _ => by ring
    · rw [sum_congr rfl fun t _ => sum_comm, sum_comm]
  rw [this]
  simp [h0]

/-- With flat links, weights that change no difference of arguments satisfy the relation needed
for an index structure. -/
theorem HasFlatLinks.two_mul_sum_eq {T : GluedTetrahedra M} (h : T.HasFlatLinks)
    (k : T.Edge → ℤ) (hk : ∀ t j, ThreeDIndex.edgeSum T.incidence k t j =
      ThreeDIndex.edgeSum T.incidence k t 0) :
    2 * ∑ e, k e = ∑ t, ThreeDIndex.edgeSum T.incidence k t 0 := by
  let ω (t : T.Tet) : ℤ := ThreeDIndex.edgeSum T.incidence k t 0
  have hq : weightQuad k ω = 0 := by
    funext t j
    exact sub_eq_zero.2 (hk t j)
  have h0 := h.eulerTwice_eq_zero (weightTri k ω 0)
    (fun x y hxy => weightTri_eq_of_vertexStep hk hxy) (fun e => 2 * 0 - 2 * k e)
    (fun t s => by rw [← discsAtEdge_weightVector k ω 0, hq])
  rw [← hq] at h0
  simp only [eulerTwice, sum_weightVector, ← mul_sum, mul_zero, zero_sub,
    sum_neg_distrib] at h0
  show 2 * ∑ e, k e = ∑ t, ω t
  linarith

/-- The coefficient of a summand vanishes below its order and not at it. -/
theorem indexSummand_order (ω : T.Tet → Fin 3 → ℤ) (k : T.Edge → ℤ) :
    (∀ d < ThreeDIndex.summandOrder T.incidence ω k, (T.indexSummand ω k).coeff d = 0) ∧
      (T.indexSummand ω k).coeff (ThreeDIndex.summandOrder T.incidence ω k) ≠ 0 := by
  have hs : T.indexSummand ω k =
      ThreeDIndex.Convergence.summand T.incidence (fun _ => 2) 0 ω k := by
    simp only [indexSummand, ThreeDIndex.Convergence.summand, zero_add, ← mul_sum]
    rfl
  have ho : ThreeDIndex.summandOrder T.incidence ω k =
      ThreeDIndex.Convergence.leadExponent T.incidence (fun _ => 2) 0 ω k := by
    simp only [ThreeDIndex.summandOrder, ThreeDIndex.Convergence.leadExponent, zero_add, ← mul_sum]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    simp only [ThreeDIndex.argsOrder, ThreeDIndex.Convergence.excessProducts,
      ThreeDIndex.Convergence.least, ThreeDIndex.Convergence.argument,
      ThreeDIndex.Convergence.linearRow, ThreeDIndex.edgeSum, Int.cast_id, add_comm (ω t _)]
    ring
  rw [hs, ho]
  exact ThreeDIndex.Convergence.summand_lead _ _ _ _ _

/-- The summands reaching below `n` are those of order at most `n`. -/
theorem setOf_indexSummand_coeff_ne_zero (ω : T.Tet → Fin 3 → ℤ) (n : ℤ) :
    {k | ∃ d ≤ n, (T.indexSummand ω k).coeff d ≠ 0} =
      {k | ThreeDIndex.summandOrder T.incidence ω k ≤ n} := by
  ext k
  refine ⟨fun ⟨d, hd, hne⟩ => ?_, fun h => ⟨_, h, (T.indexSummand_order ω k).2⟩⟩
  by_contra h
  simp only [Set.mem_ofPred_eq, not_le] at h
  exact hne ((T.indexSummand_order ω k).1 d (by omega))

/-- Weights give the same differences of arguments exactly when they differ by a redundant one. -/
theorem differences_eq_iff (k l : T.Edge → ℤ) :
    ((fun (t : T.Tet) j => ThreeDIndex.edgeSum T.incidence k t j -
        ThreeDIndex.edgeSum T.incidence k t 0) = fun (t : T.Tet) j =>
      ThreeDIndex.edgeSum T.incidence l t j - ThreeDIndex.edgeSum T.incidence l t 0) ↔
      -k + l ∈ T.redundantWeights := by
  have hp (m : T.Edge → ℤ) (t : T.Tet) (j : Fin 3) :
      ThreeDIndex.edgeSum T.incidence m t j = T.pairWeight m t j := by
    simpa [ThreeDIndex.edgeSum] using (GluedTetrahedra.sum_mul_edgeCount T m t j)
  simp only [funext_iff, hp]
  constructor
  · intro h t j
    have := h t j
    have := h t 1
    simp only [pairWeight, Pi.add_apply, Pi.neg_apply] at *
    linarith
  · intro h t j
    have := h t j
    have := h t 0
    simp only [pairWeight, Pi.add_apply, Pi.neg_apply] at *
    linarith

/-- Bounded order leaves finitely many classes of weights at every row exactly when there is no
obstruction to an index structure. -/
theorem forall_finite_classes_iff (h : T.HasFlatLinks) :
    (∀ (ω : T.Tet → Fin 3 → ℤ) (n : ℤ),
      ((QuotientAddGroup.mk : (T.Edge → ℤ) → (T.Edge → ℤ) ⧸ T.redundantWeights) ''
        {k | ∃ d ≤ n, (T.indexSummand ω k).coeff d ≠ 0}).Finite) ↔
      ¬ThreeDIndex.HasObstruction T.incidence := by
  rw [← ThreeDIndex.forall_finite_differences_iff h.two_mul_sum_eq]
  refine forall_congr' fun ω => forall_congr' fun n => ?_
  rw [setOf_indexSummand_coeff_ne_zero]
  let Φ : (T.Edge → ℤ) ⧸ T.redundantWeights → T.Tet → Fin 3 → ℤ := Quotient.lift
    (fun k t j => ThreeDIndex.edgeSum T.incidence k t j - ThreeDIndex.edgeSum T.incidence k t 0)
    fun k l hkl => (T.differences_eq_iff k l).2 (QuotientAddGroup.leftRel_apply.1 hkl)
  have hΦ : Function.Injective Φ := by
    intro p q hpq
    obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective p
    obtain ⟨l, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact QuotientAddGroup.eq.2 ((T.differences_eq_iff k l).1 hpq)
  rw [← Set.finite_image_iff hΦ.injOn, Set.image_image]
  rfl

/-- Without an admissible matched vector with a quadrilateral and nonnegative Euler
characteristic there is no obstruction, and conversely. -/
theorem hasObstruction_iff_exists_vector (hN : Fintype.card T.Edge = Fintype.card T.Tet) :
    ThreeDIndex.HasObstruction T.incidence ↔
      ∃ (tri : T.Tet → Fin 4 → ℕ) (quad : T.Tet → Fin 3 → ℕ) (y : T.Edge → ℤ),
        IsMatched (fun t a => (tri t a : ℤ)) (fun t j => (quad t j : ℤ)) ∧
        (∀ t s, y (T.edge t s) =
          discsAtEdge (fun t a => (tri t a : ℤ)) (fun t j => (quad t j : ℤ)) t s) ∧
        (∀ t, ∃ Q, ∀ j ≠ Q, quad t j = 0) ∧ (∃ t j, 0 < quad t j) ∧
        0 ≤ eulerTwice (fun t a => (tri t a : ℤ)) (fun t j => (quad t j : ℤ)) y := by
  constructor
  · intro hobs
    obtain ⟨tri, quad, y, hm, hy, ht, hq, hadm, ⟨t₀, j₀, hpos⟩, hχ⟩ :=
      exists_vector_of_hasObstruction hN hobs
    have htri : (fun t a => (((tri t a).toNat : ℕ) : ℤ)) = tri := by
      funext t a; exact Int.toNat_of_nonneg (ht t a)
    have hquad : (fun t j => (((quad t j).toNat : ℕ) : ℤ)) = quad := by
      funext t j; exact Int.toNat_of_nonneg (hq t j)
    refine ⟨fun t a => (tri t a).toNat, fun t j => (quad t j).toNat, y, ?_⟩
    simp only [htri, hquad]
    refine ⟨hm, hy, fun t => ?_, ⟨t₀, j₀, by omega⟩, by simp only [eulerTwice]; linarith⟩
    obtain ⟨Q, hQ⟩ := hadm t
    exact ⟨Q, fun j hj => by simp [hQ j hj]⟩
  · rintro ⟨tri, quad, y, -, hy, hadm, ⟨t₀, j₀, hpos⟩, hχ⟩
    refine hasObstruction_of_vector hy (fun t j => Int.natCast_nonneg _) (fun t => ?_)
      ⟨t₀, j₀, by exact_mod_cast hpos⟩ (by simp only [eulerTwice] at hχ; linarith)
    obtain ⟨Q, hQ⟩ := hadm t
    exact ⟨Q, fun j hj => by simp [hQ j hj]⟩

end TuraevViro.GluedTetrahedra

end
