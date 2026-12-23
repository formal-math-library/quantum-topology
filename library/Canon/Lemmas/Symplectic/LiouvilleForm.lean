import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Liouville form of the Kähler potential

On a Hermitian vector space the Kähler form is `-ddᶜψ` for the potential `ψ(y) = ‖y‖² / 4`, where
`dᶜψ = dψ ∘ i`.
-/

open scoped InnerProductSpace

namespace EmbeddedKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **The Liouville form is `-dᶜψ` for the Kähler potential** `ψ(y) = ‖y‖² / 4`.  At the point `y`
it takes the value `-dψ(i v)` on `v`, it is `ω(Z, v)` for the gradient `Z` of `ψ`, and its exterior
derivative `-ddᶜψ` is the Kähler form `ω`. -/
theorem liouvilleForm_eq_neg_dc {ψ : E → ℝ} (hψ : ∀ y, ψ y = ‖y‖ ^ 2 / 4) (y v w : E) :
    liouvilleForm y v = -fderiv ℝ ψ y (Complex.I • v) ∧
      (∃ Z : E, (∀ u, fderiv ℝ ψ y u = (⟪Z, u⟫_ℂ).re) ∧ liouvilleForm y v = symplecticForm Z v) ∧
      fderiv ℝ (fun z => liouvilleForm z w) y v - fderiv ℝ (fun z => liouvilleForm z v) y w =
        symplecticForm v w := by
  have h1 (u : E) : fderiv ℝ ψ y u = (⟪y, u⟫_ℂ).re / 2 := by
    let := InnerProductSpace.rclikeToReal ℂ E
    have h : HasFDerivAt ψ ((1 / 4 : ℝ) • (2 • innerSL ℝ y)) y :=
      ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (1 / 4 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun z => by rw [hψ]; ring)
    rw [h.fderiv]
    simp [real_inner_eq_re_inner ℂ]
    ring
  have h2 (u z : E) : fderiv ℝ (fun z => liouvilleForm z u) y z = liouvilleForm z u := by
    have h : HasFDerivAt (fun z => liouvilleForm z u)
        ((-1 / 2 : ℝ) • Complex.imCLM.comp ((innerSL ℂ u).restrictScalars ℝ)) y :=
      ((-1 / 2 : ℝ) • Complex.imCLM.comp ((innerSL ℂ u).restrictScalars
        ℝ)).hasFDerivAt.congr_of_eventuallyEq (.of_forall fun z => by
          simp only [liouvilleForm, symplecticForm, ← inner_conj_symm z u, Complex.conj_im]
          simp
          ring)
    rw [h.fderiv]
    simp only [liouvilleForm, symplecticForm, ← inner_conj_symm z u, Complex.conj_im]
    simp
    ring
  have h3 (u : E) : ⟪((1 / 2 : ℝ) : ℂ) • y, u⟫_ℂ = ((1 / 2 : ℝ) : ℂ) * ⟪y, u⟫_ℂ := by
    rw [inner_smul_left, Complex.conj_ofReal]
  refine ⟨?_, ⟨((1 / 2 : ℝ) : ℂ) • y, fun u => ?_, ?_⟩, ?_⟩
  · rw [h1, inner_smul_right]
    simp [liouvilleForm, symplecticForm]
    ring
  · rw [h1, h3, Complex.re_ofReal_mul]
    ring
  · rw [liouvilleForm, symplecticForm, symplecticForm, h3, Complex.im_ofReal_mul]
    ring
  · rw [h2, h2]
    simp only [liouvilleForm, symplecticForm, ← inner_conj_symm w v, Complex.conj_im]
    ring

end EmbeddedKahler
