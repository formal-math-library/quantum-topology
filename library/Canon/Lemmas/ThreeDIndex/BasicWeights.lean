/-
Properness of the summands over the weights that vanish on omitted edges.
-/
import Canon.Lemmas.ThreeDIndex.Summand
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Properness over basic weights

Omit a set `X` of as many edges as vertex classes, such that no nonzero redundant weight vanishes
on `X`.  Every weight then has a positive multiple congruent to one vanishing on `X`.  So without
an obstruction finitely many of these weights have bounded order at every row, and with one
infinitely many have order at most `0` at the row zero.
-/

noncomputable section

open Finset

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The sum of the labels at the two ends of each edge. -/
def endSum {R : Type*} [AddCommMonoid R] (w : T.VertexClass → R) (e : T.Edge) : R :=
  Sym2.lift ⟨fun a b => w a + w b, fun _ _ => add_comm _ _⟩ (T.ends e)

/-- The sum of labels at the edge between two vertices of a tetrahedron. -/
theorem endSum_joinEdge {R : Type*} [AddCommMonoid R] (w : T.VertexClass → R) (t : T.Tet)
    {a b : Fin 4} (h : a ≠ b) :
    T.endSum w (T.joinEdge t a b) = w (Quot.mk _ (t, a)) + w (Quot.mk _ (t, b)) := by
  rw [endSum, T.ends_joinEdge t h, Sym2.lift_mk]

/-- Sums of integer labels are redundant weights. -/
theorem endSum_mem_redundantWeights (w : T.VertexClass → ℤ) :
    T.endSum w ∈ T.redundantWeights :=
  (T.mem_redundantWeights_iff _).2
    ⟨fun c => 2 * w c, fun t a b h => by rw [T.endSum_joinEdge w t h]; ring⟩

/-- Labels with zero sums at all edges vanish. -/
theorem eq_zero_of_endSum_eq_zero {w : T.VertexClass → ℚ} (h : T.endSum w = 0) : w = 0 := by
  funext c
  obtain ⟨⟨t, a⟩, rfl⟩ := Quot.mk_surjective c
  have hne : ∀ a : Fin 4, a ≠ a + 1 ∧ a + 1 ≠ a + 2 ∧ a + 2 ≠ a := by decide
  obtain ⟨h1, h2, h3⟩ := hne a
  have e (x y : Fin 4) (hxy : x ≠ y) :
      w (Quot.mk _ (t, x)) + w (Quot.mk _ (t, y)) = 0 := by
    rw [← T.endSum_joinEdge w t hxy, h, Pi.zero_apply]
  have := e _ _ h1; have := e _ _ h2; have := e _ _ h3
  show w (Quot.mk _ (t, a)) = 0
  linarith

variable {X : Finset T.Edge}

/-- If no nonzero redundant weight vanishes on `X` and `X` has one edge for each vertex class,
every weight has a positive multiple congruent to a weight vanishing on `X`. -/
theorem exists_pos_mul_eq_on (hcard : X.card = Fintype.card T.VertexClass)
    (hinj : ∀ k ∈ T.redundantWeights, (∀ e ∈ X, k e = 0) → k = 0) (k : T.Edge → ℤ) :
    ∃ m : ℕ, 0 < m ∧ ∃ l ∈ T.redundantWeights, ∀ e ∈ X, (m : ℤ) * k e = l e := by
  classical
  let Φ : (T.VertexClass → ℚ) →ₗ[ℚ] (X → ℚ) :=
    { toFun := fun w e => T.endSum w e.1
      map_add' := fun v w => funext fun e => by
        obtain ⟨t, a, b, h, he⟩ := T.exists_joinEdge e.1
        simp only [Pi.add_apply, he, T.endSum_joinEdge _ t h]
        ring
      map_smul' := fun c w => funext fun e => by
        obtain ⟨t, a, b, h, he⟩ := T.exists_joinEdge e.1
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, he, T.endSum_joinEdge _ t h]
        ring }
  have hscale (w : T.VertexClass → ℚ) : ∃ n : ℕ, 0 < n ∧ ∃ u : T.VertexClass → ℤ,
      ∀ e, ((T.endSum u e : ℤ) : ℚ) = n * T.endSum w e := by
    obtain ⟨n, hn, u, hu⟩ := ThreeDIndex.exists_pos_mul_intCast w
    refine ⟨n, hn, u, fun e => ?_⟩
    obtain ⟨t, a, b, h, rfl⟩ := T.exists_joinEdge e
    rw [T.endSum_joinEdge _ t h, T.endSum_joinEdge _ t h, mul_add, Int.cast_add, hu, hu]
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    obtain ⟨n, hn, u, hu⟩ := hscale w
    have h0 := hinj _ (T.endSum_mem_redundantWeights u) fun e he => by
      have h1 : T.endSum w e = 0 := congrFun hw ⟨e, he⟩
      exact Int.cast_eq_zero.1 ((hu e).trans (by rw [h1, mul_zero]))
    refine T.eq_zero_of_endSum_eq_zero (funext fun e => ?_)
    have h1 := hu e
    rw [h0, Pi.zero_apply, Int.cast_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (by positivity)
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, hcard])).1 hΦ
  obtain ⟨w, hw⟩ := hsurj fun e => (k e.1 : ℚ)
  obtain ⟨n, hn, u, hu⟩ := hscale w
  refine ⟨n, hn, T.endSum u, T.endSum_mem_redundantWeights u, fun e he => ?_⟩
  have h1 : T.endSum w e = k e := congrFun hw ⟨e, he⟩
  exact (Int.cast_inj (α := ℚ)).1 (by rw [hu e, h1]; push_cast; rfl)

/-- Without an obstruction only finitely many weights vanishing on `X` have a summand reaching
below any bound, at every row. -/
theorem finite_basic_of_not_hasObstruction (h : T.HasFlatLinks)
    (hobs : ¬ThreeDIndex.HasObstruction T.incidence)
    (hinj : ∀ k ∈ T.redundantWeights, (∀ e ∈ X, k e = 0) → k = 0)
    (ω : T.Tet → Fin 3 → ℤ) (n : ℤ) :
    {k : T.Edge → ℤ | (∀ e ∈ X, k e = 0) ∧ ∃ d ≤ n, (T.indexSummand ω k).coeff d ≠ 0}.Finite := by
  refine Set.Finite.of_finite_image ?_ (f := fun k =>
    (QuotientAddGroup.mk k : (T.Edge → ℤ) ⧸ T.redundantWeights)) ?_
  · exact ((T.forall_finite_classes_iff h).2 hobs ω n).subset (Set.image_mono fun k hk => hk.2)
  · intro k hk l hl hkl
    have := hinj _ (QuotientAddGroup.eq.1 hkl) fun e he => by simp [hk.1 e he, hl.1 e he]
    exact neg_add_eq_zero.1 this

/-- With an obstruction infinitely many weights vanishing on `X` have a summand reaching degree
`0` at the row zero. -/
theorem infinite_basic_of_hasObstruction (h : T.HasFlatLinks)
    (hobs : ThreeDIndex.HasObstruction T.incidence)
    (hcard : X.card = Fintype.card T.VertexClass)
    (hinj : ∀ k ∈ T.redundantWeights, (∀ e ∈ X, k e = 0) → k = 0) :
    {k : T.Edge → ℤ | (∀ e ∈ X, k e = 0) ∧
      ∃ d ≤ 0, (T.indexSummand 0 k).coeff d ≠ 0}.Infinite := by
  obtain ⟨k, Q, ω, hω, hQ, ⟨j₀, hj₀⟩, hsum⟩ := hobs
  obtain ⟨m, hm, l, hl, hkl⟩ := T.exists_pos_mul_eq_on hcard hinj k
  let k' : T.Edge → ℤ := (m : ℤ) • k + -l
  have hconst (t : T.Tet) (j : Fin 3) : ThreeDIndex.edgeSum T.incidence l t j =
      ThreeDIndex.edgeSum T.incidence l t 0 := by
    have hp (j : Fin 3) : ThreeDIndex.edgeSum T.incidence l t j = T.pairWeight l t j := by
      simpa [ThreeDIndex.edgeSum] using (GluedTetrahedra.sum_mul_edgeCount T l t j)
    rw [hp, hp, hl t j, hl t 0]
  have hs := h.two_mul_sum_eq l hconst
  let c (t : T.Tet) : ℤ := ThreeDIndex.edgeSum T.incidence l t 0
  have hv (t : T.Tet) (j : Fin 3) : ThreeDIndex.edgeSum T.incidence k' t j =
      m * ThreeDIndex.edgeSum T.incidence k t j - c t := by
    have hneg : -l = (-1 : ℤ) • l := by simp
    simp only [k', c, ThreeDIndex.edgeSum_add, hneg, ThreeDIndex.edgeSum_smul, hconst t j]
    ring
  have hbasic : ∀ e ∈ X, k' e = 0 := fun e he => by simp [k', hkl e he]
  have hobs' : ∀ (N : ℕ), ThreeDIndex.summandOrder T.incidence 0 ((N : ℤ) • k') ≤ 0 := by
    intro N
    have hj (t : T.Tet) : ThreeDIndex.argsOrder (fun j =>
        ThreeDIndex.edgeSum T.incidence ((N : ℤ) • k') t j + (0 : T.Tet → Fin 3 → ℤ) t j) =
        -((N : ℤ) * (m * ω t - c t)) := by
      refine ThreeDIndex.argsOrder_eq_neg_of_two_eq _ (Q t) _ (fun j hj => ?_) ?_
      · simp only [ThreeDIndex.edgeSum_smul, Pi.zero_apply, add_zero, hv, hω t j hj]
      · simp only [ThreeDIndex.edgeSum_smul, Pi.zero_apply, add_zero, hv]
        gcongr
        exact hQ t
    have hk' : ∑ e, k' e = m * (∑ e, k e) - ∑ e, l e := by
      simp [k', sum_add_distrib, mul_sum, sub_eq_add_neg]
    simp only [ThreeDIndex.summandOrder, hj, sum_neg_distrib, Pi.smul_apply, smul_eq_mul,
      ← mul_sum, hk', sum_sub_distrib, show ∑ t, c t = 2 * ∑ e, l e from hs.symm]
    nlinarith [mul_le_mul_of_nonneg_left hsum (show (0 : ℤ) ≤ (N : ℤ) * m by positivity)]
  refine Set.infinite_of_injective_forall_mem (f := fun N : ℕ => (N : ℤ) • k') ?_ fun N =>
    ⟨fun e he => by simp [hbasic e he], _, hobs' N, (T.indexSummand_order _ _).2⟩
  intro a b hab
  obtain ⟨j, hj⟩ : ∃ j, j ≠ Q j₀ := exists_ne _
  have hd : ∀ N : ℕ, ThreeDIndex.edgeSum T.incidence ((N : ℤ) • k') j₀ (Q j₀) -
      ThreeDIndex.edgeSum T.incidence ((N : ℤ) • k') j₀ j =
        (N : ℤ) * (m * (ThreeDIndex.edgeSum T.incidence k j₀ (Q j₀) - ω j₀)) := fun N => by
    simp only [ThreeDIndex.edgeSum_smul, hv, hω j₀ j hj]
    ring
  have h1 := hd a
  rw [show (a : ℤ) • k' = (b : ℤ) • k' from hab, hd b] at h1
  exact_mod_cast (mul_right_cancel₀
    (mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') (sub_ne_zero.2 hj₀.ne')) h1).symm

end TuraevViro.GluedTetrahedra

end
