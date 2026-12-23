/-
The numerators of an idealization in affine and in homogeneous coordinates.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.Roots
import Mathlib.Algebra.BigOperators.Fin

/-!
# Affine and homogeneous numerators

The numerators of four points of `ℂ`, the first at `0`, in their affine coordinates are the
products of the brackets of opposite edges of any lifts, divided by one common factor: the
product of the second coordinates of the lifts.  So the roots used by the state sum are those
built from the brackets, divided by one number.

## Main results

* `SpineCalculus.Dilogarithm.affineNumerators_eq`: the common factor.
* `SpineCalculus.Dilogarithm.numeratorRoot_eq_quadRoot_div`: the roots used by the state sum.
-/

noncomputable section

open QuantumHyperbolic Matrix

namespace SpineCalculus.Dilogarithm

/-- For lifts `x k` of four points of `ℂ` with coordinates `u k`, the first being `0`, the numbers
`u₁ (u₃ - u₂)`, `(u₂ - u₁) u₃`, `-u₂ (u₃ - u₁)` are the products of brackets of opposite edges
over the product of the second coordinates. -/
theorem affineNumerators_eq (x : Fin 4 → Fin 2 → ℂ) (h1 : ∀ k, x k 1 ≠ 0) (h0 : x 0 0 = 0) :
    ![x 1 0 / x 1 1 * (x 3 0 / x 3 1 - x 2 0 / x 2 1),
        (x 2 0 / x 2 1 - x 1 0 / x 1 1) * (x 3 0 / x 3 1),
        -(x 2 0 / x 2 1 * (x 3 0 / x 3 1 - x 1 0 / x 1 1))] =
      fun i => (![det2 (x 0) (x 1) * det2 (x 2) (x 3), det2 (x 1) (x 2) * det2 (x 0) (x 3),
        -(det2 (x 0) (x 2) * det2 (x 1) (x 3))] i) / ∏ k, x k 1 := by
  have := h1 0; have := h1 1; have := h1 2; have := h1 3
  funext i
  fin_cases i <;> simp [det2, Fin.prod_univ_four, h0] <;> field_simp <;> ring

/-- The roots of the numerators in the state sum are those of the four vectors of the
idealization, divided by the root of the product of their second coordinates. -/
theorem numeratorRoot_eq_quadRoot_div {N : ℕ} {W : Type*} [TopologicalSpace W] {L : Set W}
    {x₀ : W} {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ) (hN : Odd N)
    (t : T.tri.Tet) :
    numeratorRoot T N t = fun i =>
      quadRoot N (fun k => moveVec (T.z t (T.vertex t 0) (T.vertex t k)) ![0, 1]) i /
        T.denominator t ^ (N : ℂ)⁻¹ := by
  have h0 := (div_eq_zero_iff.1 (T.idealPoint_zero t)).resolve_right (T.ne_infty t 0)
  have hD : T.denominator t ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => T.ne_infty t k
  have hnum : ∀ i, numerator T t i * T.denominator t =
      ![T.bracket t 0 1 * T.bracket t 2 3, T.bracket t 1 2 * T.bracket t 0 3,
        -(T.bracket t 0 2 * T.bracket t 1 3)] i := fun i =>
    (eq_div_iff hD).1 (congrFun (affineNumerators_eq _ (fun k => T.ne_infty t k) h0) i)
  have h : ∀ b c, rootOfFactors N (b * c) b c = edgeRoot N b * edgeRoot N c := fun b c => by
    simpa using rootOfFactors_eq hN (Or.inl rfl) b c
  have h' : ∀ b c, rootOfFactors N (-(b * c)) b c = -(edgeRoot N b * edgeRoot N c) := fun b c => by
    simpa using rootOfFactors_eq hN (Or.inr rfl) b c
  funext i
  rw [numeratorRoot, hnum]
  congr 1
  fin_cases i <;> simp [quadRoot, h, h', DTriangulation.bracket]

end SpineCalculus.Dilogarithm

end
