import Canon.Lemmas.RefinedNotions.StateContinuation.Reachable
import Canon.Lemmas.RefinedNotions.VertexOrders.Reordering

/-!
# The order of the vertices at reachable angles

Whether angles are reachable does not depend on the orders of the vertices, and neither does the
value to which the partition values continue there.

## Main results

* `RefinedNotions.VertexOrders.IsReordering.isReachable`
* `RefinedNotions.VertexOrders.IsReordering.value_eq`
-/

noncomputable section

open Equiv QuantumTeichmuller OrderedTriangulation TuraevViro
open TuraevViro.GluedTetrahedra (relabelType parameterIndex_image relabelType_bijective)
open scoped Real Topology

namespace RefinedNotions.VertexOrders.IsReordering

variable {X Y : OrderedTriangulation} {e : X.Tet ≃ Y.Tet} {σ : X.Tet → Perm (Fin 4)}
  (h : IsReordering X Y e σ)

/-- The edges do not depend on the orders. -/
def edgeEquiv : X.Edge ≃ Y.Edge :=
  Quot.congr (e.prodShear fun t => TetEdge.map (σ t)) fun x y => by
    have h1 : ∀ (p : Perm (Fin 4)) (s : TetEdge) (i : Fin 4) (j k : Fin 3),
        s.1 = {i.succAbove j, i.succAbove k} ↔ (TetEdge.map p s).1 =
          {(p i).succAbove (sidePerm p i j), (p i).succAbove (sidePerm p i k)} :=
        fun p s i j k => by
          rw [succAbove_sidePerm, succAbove_sidePerm, show ({p (i.succAbove j), p (i.succAbove k)} :
            Finset (Fin 4)) = Finset.image p {i.succAbove j, i.succAbove k} by simp]
          exact (Finset.image_injective p.injective).eq_iff.symm
    have h2 : ∀ i, Y.partner (e x.1, σ x.1 i) =
      (e (X.partner (x.1, i)).1, σ (X.partner (x.1, i)).1 (X.partner (x.1, i)).2) :=
        fun i => h.partner_eq (x.1, i)
    have h3 : ∀ i, Y.partner (e x.1, σ x.1 i) ≠ (e x.1, σ x.1 i) ↔ X.partner (x.1, i) ≠ (x.1, i) :=
      fun i => by
        rw [h2]
        exact (e.prodShear σ).injective.ne_iff (x := X.partner (x.1, i)) (y := (x.1, i))
    have h4 : ∀ i, sidePerm (σ (X.partner (x.1, i)).1) (X.partner (x.1, i)).2 =
      sidePerm (σ x.1) i := fun i => h.sidePerm_eq (x.1, i)
    have h5 : ∀ i, e y.1 = (Y.partner (e x.1, σ x.1 i)).1 ↔ y.1 = (X.partner (x.1, i)).1 :=
      fun i => by
        rw [h2]
        exact e.injective.eq_iff
    have h6 : ∀ i j k, y.1 = (X.partner (x.1, i)).1 → (y.2.1 = {(X.partner (x.1, i)).2.succAbove j,
        (X.partner (x.1, i)).2.succAbove k} ↔ (TetEdge.map (σ y.1) y.2).1 =
          {(Y.partner (e x.1, σ x.1 i)).2.succAbove (sidePerm (σ x.1) i j),
            (Y.partner (e x.1, σ x.1 i)).2.succAbove (sidePerm (σ x.1) i k)}) := fun i j k hy => by
      rw [h2, ← h4, hy]
      exact h1 _ _ _ _ _
    constructor
    · rintro ⟨i, j, k, hp, hy, hx, hy'⟩
      exact ⟨σ x.1 i, sidePerm (σ x.1) i j, sidePerm (σ x.1) i k, (h3 i).2 hp, (h5 i).2 hy,
        (h1 _ _ _ _ _).1 hx, (h6 _ _ _ hy).1 hy'⟩
    · rintro ⟨i, j, k, hp, hy, hx, hy'⟩
      obtain ⟨i, rfl⟩ := (σ x.1).surjective i
      obtain ⟨j, rfl⟩ := (sidePerm (σ x.1) i).surjective j
      obtain ⟨k, rfl⟩ := (sidePerm (σ x.1) i).surjective k
      have hy0 := (h5 i).1 hy
      exact ⟨i, j, k, (h3 i).1 hp, hy0, (h1 _ _ _ _ _).2 hx, (h6 _ _ _ hy0).2 hy'⟩

/-- A renumbering of the vertices keeps or reverses the cyclic order of the pairs of opposite
edges. -/
theorem cyclicDiff_relabelType (p : Perm (Fin 4)) (v : Fin 3 → ℝ) (j : Fin 3) :
    ((Perm.sign p : ℤ) : ℝ) * (v (relabelType p j + 1) - v (relabelType p j - 1)) =
      v (relabelType p (j + 1)) - v (relabelType p (j - 1)) := by
  have key : ∀ (p : Perm (Fin 4)) (j : Fin 3), Perm.sign p = 1 ∧
      relabelType p j + 1 = relabelType p (j + 1) ∧ relabelType p j - 1 = relabelType p (j - 1) ∨
        Perm.sign p = -1 ∧ relabelType p j + 1 = relabelType p (j - 1) ∧
          relabelType p j - 1 = relabelType p (j + 1) := by
    decide +kernel
  rcases key p j with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3] <;> simp

theorem pairSum_edgeEquiv (g : X.Edge → ℝ) (t : X.Tet) (j : Fin 3) :
    Y.pairSum (g ∘ h.edgeEquiv.symm) (e t) (relabelType (σ t) j) = X.pairSum g t j := by
  rw [pairSum, ← (TetEdge.map (σ t)).sum_comp, pairSum]
  refine Finset.sum_congr rfl fun s _ => if_congr ?_
    (congrArg g (h.edgeEquiv.symm_apply_apply (X.edge t s))) rfl
  rw [parameterIndex_image (σ t) s _ rfl, (relabelType_bijective (σ t)).1.eq_iff]

include h

/-- Whether angles are reachable does not depend on the orders. -/
theorem isReachable (hc : X.IsClosed) {a : X.Tet → Fin 3 → ℝ} {a' : Y.Tet → Fin 3 → ℝ}
    (haa : ∀ t j, a' (e t) (relabelType (σ t) j) = a t j) (ha : X.IsReachable a) :
    Y.IsReachable a' := by
  refine ⟨fun t => ?_, fun q => ?_⟩
  · obtain ⟨t, rfl⟩ := e.surjective t
    rw [← (relabelType_bijective (σ t)).sum_comp, ← ha.1 t]
    exact Finset.sum_congr rfl fun j _ => haa t j
  · choose r hr using fun t => (relabelType_bijective (σ t)).2 (q (e t))
    obtain ⟨g, -, hg⟩ := ha.2 r
    refine ⟨g ∘ h.edgeEquiv.symm, fun d hd => (hd fun t i s hs => ?_).elim, fun t => ?_⟩
    · exact (h.isClosed_iff.2 hc _ hs).elim
    · obtain ⟨t, rfl⟩ := e.surjective t
      rw [← hr t, haa, cyclicDiff, h.sign_eq]
      convert hg t using 2
      rw [cyclicDiff, Units.val_mul, Int.cast_mul, mul_right_comm, cyclicDiff_relabelType,
        h.pairSum_edgeEquiv, h.pairSum_edgeEquiv]
      ring

/-- **The continued partition values do not depend on the orders.** -/
theorem value_eq (hX : X.IsRigid) (hc : X.IsClosed) {b : ℂ} {F : (X.Tet → Fin 3 → ℝ) → ℂ}
    {G : (Y.Tet → Fin 3 → ℝ) → ℂ} (hF : ∀ γ : X.Shape, γ.HasPartitionValue b (F γ.angle))
    (hF' : ∀ a a', X.IsReachable a → X.IsReachable a' →
      AnalyticOnNhd ℝ (fun s : ℝ => F (a + s • (a' - a))) (Set.Icc 0 1))
    (hG : ∀ γ : Y.Shape, γ.HasPartitionValue b (G γ.angle))
    (hG' : ∀ a a', Y.IsReachable a → Y.IsReachable a' →
      AnalyticOnNhd ℝ (fun s : ℝ => G (a + s • (a' - a))) (Set.Icc 0 1))
    {a : X.Tet → Fin 3 → ℝ} {a' : Y.Tet → Fin 3 → ℝ}
    (haa : ∀ t j, a' (e t) (relabelType (σ t) j) = a t j) (ha : X.IsReachable a) : G a' = F a := by
  have hs : ∑ _j : Fin 3, π / 3 = π := by
    rw [Fin.sum_univ_three]
    ring
  let c : X.Tet → Fin 3 → ℝ := fun _ _ => π / 3
  let c' : Y.Tet → Fin 3 → ℝ := fun _ _ => π / 3
  have hc' : X.IsReachable c := ⟨fun _ => hs, fun q => ⟨0, fun _ _ => rfl, fun t => by
    simp [pairSum, cyclicDiff, c, Real.pi_pos]⟩⟩
  have key := (hG' c' a' (h.isReachable hc (fun _ _ => rfl) hc')
    (h.isReachable hc haa ha)).eqOn_of_preconnected_of_eventuallyEq (hF' c a hc' ha)
      isPreconnected_Icc (Set.left_mem_Icc.2 zero_le_one) ?_
  · simpa using key (Set.right_mem_Icc.2 zero_le_one)
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t j, 0 < (c + s • (a - c)) t j := by
    refine Filter.eventually_all.2 fun t => Filter.eventually_all.2 fun j => ?_
    have h1 : Continuous fun s : ℝ => (c + s • (a - c)) t j := by
      simp only [Pi.add_apply, Pi.smul_apply]
      fun_prop
    exact h1.continuousAt.eventually (lt_mem_nhds (by simp [c, Real.pi_pos]))
  filter_upwards [hpos] with s hs0
  have hcc : ∀ t j, (c' + s • (a' - c')) (e t) (relabelType (σ t) j) = (c + s • (a - c)) t j :=
    fun t j => by simp [c, c', haa]
  have hsum : ∀ {T : Type} {a : T → Fin 3 → ℝ} (t : T), ∑ j, a t j = π →
      ∑ j, ((fun _ _ => π / 3) + s • (a - fun _ _ => π / 3) : T → Fin 3 → ℝ) t j = π :=
    fun t ht => by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, ht]
      ring
  let γ : X.Shape := ⟨c + s • (a - c), hs0, fun t => hsum t (ha.1 t)⟩
  let γ' : Y.Shape := ⟨c' + s • (a' - c'), fun t j => by
    obtain ⟨t, rfl⟩ := e.surjective t
    obtain ⟨j, rfl⟩ := (relabelType_bijective (σ t)).2 j
    exact (hs0 t j).trans_eq (hcc t j).symm, fun t => hsum t ((h.isReachable hc haa ha).1 t)⟩
  exact tendsto_nhds_unique (hG γ').2.2.2.1
    ((h.hasPartitionValue_iff hX (α := γ) (β := γ') hcc).1 (hF γ)).2.2.2.1

end RefinedNotions.VertexOrders.IsReordering

end
