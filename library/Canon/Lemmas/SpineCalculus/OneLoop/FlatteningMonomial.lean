/-
The monomial of a flattening in the one-loop invariant.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.CuspPotential
import Canon.Lemmas.ThreeDIndex.EdgeLift

/-!
# The monomial of a flattening

At a complete shape the edges of the triangulation carry factors, the fourth powers of the square
roots in Ptolemy coordinates, of which the squared edge parameters are ratios.  So the square of
the monomial of integers at the edges of the tetrahedra depends only on their sums in each
tetrahedron and around each edge, and so the monomial does not depend on the flattening up to
sign.

## Main results

* `SpineCalculus.OneLoop.exists_edgeFactor`: the factors of the edges.
* `SpineCalculus.OneLoop.exists_flatteningMonomial_sq`: the square of the monomial.
* `SpineCalculus.OneLoop.flatteningMonomial_eq_or_eq_neg`: independence of the flattening.
-/

noncomputable section

open Finset
open TuraevViro TuraevViro.GluedTetrahedra UpperHalfSpace

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) {z : T.Tet → ℂ}

/-- **The factors of the edges**: at a complete shape, non-zero numbers on the edges such that in
every tetrahedron the products over the three pairs of opposite edges are proportional to the
squared sides of a truncation triangle. -/
theorem exists_edgeFactor (hz : T.IsCompleteShape z) :
    ∃ (c : T.Edge → ℂ) (K : T.Tet → ℂ), (∀ e, c e ≠ 0) ∧ (∀ t, K t ≠ 0) ∧
      ∀ t j, K t * ∏ s ∈ ({s | s.parameterIndex = j} : Finset TetEdge), c (T.edge t s) =
        sideVector (z t) j ^ 2 := by
  classical
  obtain ⟨μ, hμ, hglue⟩ := exists_cuspPotential hz
  have hv (t : T.Tet) (j : Fin 3) : sideVector (z t) j ≠ 0 := sideVector_ne_zero
      (shape_ne_of_isCompleteShape hz t) j
  let P : T.Tet → ℂ := fun t => ∏ j, sideVector (z t) j
  have hP (t : T.Tet) : P t ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hv t j
  let F : T.Tet → Fin 4 → Fin 4 → ℂ := fun t a b =>
    sideVector (z t) (pairIndex a b) / (μ t a * μ t b * P t)
  have hcomm : ∀ a b : Fin 4, pairIndex a b = pairIndex b a := by decide
  -- read in a face, a factor is the inverse of the product of the vectors at its two ends
  have hface (t : T.Tet) {a b d : Fin 4} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
      F t a b = 1 / ((μ t a * sideVector (z t) (pairIndex a d)) *
        (μ t b * sideVector (z t) (pairIndex b d))) := by
    obtain ⟨h1, h2, h3⟩ := pairIndex_star d a b hab had hbd
    have : P t = sideVector (z t) (pairIndex a d) * sideVector (z t) (pairIndex b d) *
        sideVector (z t) (pairIndex a b) := by
      show ∏ j, _ = _
      rw [show (univ : Finset (Fin 3)) = {pairIndex a d, pairIndex b d, pairIndex a b} from
        (Finset.eq_univ_of_card _ (Finset.card_eq_three.2
          ⟨_, _, _, h1, h2, h3, rfl⟩)).symm,
        Finset.prod_insert (by simp [h1, h2]), Finset.prod_insert (by simp [h3]),
        Finset.prod_singleton, mul_assoc]
    have := hv t (pairIndex a b)
    have := hv t (pairIndex a d)
    have := hv t (pairIndex b d)
    have := hμ t a
    have := hμ t b
    simp only [F, *]
    field_simp
  obtain ⟨c, hc⟩ := T.exists_edgeLift F
    (fun t a b _ => by simp only [F, hcomm a b, mul_comm (μ t a)]) fun f a b hab ha hb => by
      have ga := hglue (T.side (f, false)).1 a (T.side (f, false)).2 (Ne.symm ha)
      have gb := hglue (T.side (f, false)).1 b (T.side (f, false)).2 (Ne.symm hb)
      rw [T.neighbourSide_side_false, T.gluingPerm_side_false] at ga gb
      rw [hface _ hab ha hb, hface _ (d := (T.side (f, true)).2) ((T.perm f).injective.ne hab)
        (by rw [← T.perm_apex]; exact (T.perm f).injective.ne ha)
        (by rw [← T.perm_apex]; exact (T.perm f).injective.ne hb), ga, gb, neg_mul_neg]
  refine ⟨c, fun t => (∏ a, μ t a) * P t ^ 2, fun e => ?_,
    fun t => mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => hμ t a) (pow_ne_zero _ (hP t)),
    fun t j => ?_⟩
  · obtain ⟨t, a, b, hab, rfl⟩ := T.exists_joinEdge e
    rw [hc t a b hab]
    exact div_ne_zero (hv t _) (mul_ne_zero (mul_ne_zero (hμ t a) (hμ t b)) (hP t))
  · have hne : ∀ j : Fin 3, (0 : Fin 4) ≠ ![1, 2, 3] j ∧ (![2, 1, 1] j : Fin 4) ≠ ![3, 3, 2] j ∧
        TetEdge.join 0 (![1, 2, 3] j) ≠ TetEdge.join (![2, 1, 1] j) (![3, 3, 2] j) ∧
        pairIndex 0 (![1, 2, 3] j) = j ∧ pairIndex (![2, 1, 1] j) (![3, 3, 2] j) = j := by decide
    obtain ⟨h1, h2, h3, h4, h5⟩ := hne j
    have h1' := hc t _ _ h1
    have h2' := hc t _ _ h2
    rw [joinEdge] at h1' h2'
    rw [TetEdge.filter_parameterIndex, Finset.prod_pair h3, h1', h2']
    simp only [F, h4, h5, Fin.prod_univ_four]
    have hm : μ t 0 * μ t 1 * μ t 2 * μ t 3 ≠ 0 := by simp [hμ t]
    have := hP t
    have := hμ t
    fin_cases j <;> simp <;> field_simp <;> exact mul_div_cancel_left₀ _ hm

/-- The monomial `∏ z ^ f'' z'' ^ (-f)` of integers at the edges of the tetrahedra. -/
def flatteningMonomial (z : T.Tet → ℂ) (f : T.Tet → Fin 3 → ℤ) : ℂ :=
  ∏ t, z t ^ f t 2 * (1 - 1 / z t) ^ (-f t 0)

/-- The monomial at non-degenerate shapes does not vanish. -/
theorem flatteningMonomial_ne_zero (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) (f : T.Tet → Fin 3 → ℤ) :
    flatteningMonomial T z f ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero (zpow_ne_zero _ (hz t).1) <|
    zpow_ne_zero _ fun h => (hz t).2 (by
      have := (hz t).1
      field_simp at h
      linear_combination h)

/-- The squared monomial of one tetrahedron in terms of the sides of its triangle. -/
theorem monomial_sq_eq_prod {w : ℂ} (h : w ≠ 0 ∧ w ≠ 1) (f : Fin 3 → ℤ) :
    (w ^ f 2 * (1 - 1 / w) ^ (-f 0)) ^ 2 =
      (w ^ 2) ^ (∑ j, f j) * ∏ j, (sideVector w j ^ 2) ^ (-f j) := by
  have h1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 h.2.symm
  have hw := h.1
  have e : 1 - 1 / w = -((1 - w) / w) := by field_simp; ring
  have swap (x : ℂ) (n : ℤ) : (x ^ n) ^ 2 = (x ^ 2) ^ n := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  simp only [sideVector, Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_pow, swap, swap, e, neg_sq, div_pow, div_zpow, neg_sq, one_pow, one_zpow, mul_one,
    zpow_add₀ (pow_ne_zero 2 hw), zpow_add₀ (pow_ne_zero 2 hw)]
  simp only [zpow_neg]
  field_simp

/-- An integer family on the edges of the tetrahedra has as product over the edges the product
over the tetrahedra. -/
theorem prod_zpow_edgeSum (c : T.Edge → ℂ) (hc : ∀ e, c e ≠ 0) (g : T.Tet → Fin 3 → ℤ) :
    ∏ e, c e ^ (∑ t, ∑ j, (T.edgeCount e t j : ℤ) * g t j) =
      ∏ t, ∏ j, (∏ s ∈ ({s | s.parameterIndex = j} : Finset TetEdge), c (T.edge t s)) ^ g t j := by
  classical
  simp only [zpow_sum_eq_prod (hc _)]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [zpow_mul, zpow_natCast, ← Finset.prod_zpow]
  rw [← Finset.prod_fiberwise' _ (T.edge t) fun e => c e ^ g t j]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Finset.prod_const, edgeCount, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
    mul_comm (g t j)]
  simp only [Finset.filter_filter, and_comm]

/-- **The square of the monomial** depends only on the sums in the tetrahedra and around the
edges. -/
theorem exists_flatteningMonomial_sq (hz : T.IsCompleteShape z) :
    ∃ (c : T.Edge → ℂ) (K : T.Tet → ℂ), (∀ e, c e ≠ 0) ∧ ∀ f : T.Tet → Fin 3 → ℤ,
      flatteningMonomial T z f ^ 2 = (∏ t, K t ^ ∑ j, f t j) /
        ∏ e, c e ^ ∑ t, ∑ j, (T.edgeCount e t j : ℤ) * f t j := by
  obtain ⟨c, K, hc, hK, h⟩ := exists_edgeFactor T hz
  refine ⟨c, fun t => z t ^ 2 / K t, hc, fun f => ?_⟩
  rw [prod_zpow_edgeSum T c hc, ← Finset.prod_div_distrib, flatteningMonomial, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [monomial_sq_eq_prod (shape_ne_of_isCompleteShape hz t)]
  simp only [← h, div_zpow, mul_zpow, Finset.prod_mul_distrib, zpow_neg, Finset.prod_inv_distrib]
  rw [← zpow_sum_eq_prod (hK t), div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]

/-- Integers at the edges with the same sums in the tetrahedra and around the edges have the same
monomial up to sign. -/
theorem flatteningMonomial_eq_or_eq_neg (hz : T.IsCompleteShape z) {f f' : T.Tet → Fin 3 → ℤ}
    (htet : ∀ t, ∑ j, f' t j = ∑ j, f t j)
    (hedge : ∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℤ) * f' t j =
      ∑ t, ∑ j, (T.edgeCount e t j : ℤ) * f t j) :
    flatteningMonomial T z f' = flatteningMonomial T z f ∨
      flatteningMonomial T z f' = -flatteningMonomial T z f := by
  obtain ⟨c, K, -, h⟩ := exists_flatteningMonomial_sq T hz
  exact sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [h, h]; simp only [htet, hedge])

end SpineCalculus.OneLoop

end
