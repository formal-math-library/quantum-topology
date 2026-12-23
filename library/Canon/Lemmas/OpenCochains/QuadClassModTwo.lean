/-
The classes of degree four of `ℂ × ℂ` relative to the complement of the origin, modulo two.
-/
import Canon.Lemmas.OpenCochains.QuadClass
import Canon.Lemmas.RelativeCohomology.EuclideanFree
import Mathlib.Analysis.Complex.Basic

/-!
# The class of the origin of `ℂ × ℂ` modulo two

With coefficients in `ℤ/2` the class of the origin of `ℂ × ℂ` is the only non-zero class of degree
four relative to the complement of the origin.

## Main result

* `OpenCochains.eq_zero_or_eq_quadClass`.
-/

open AlgebraicTopology Set

namespace OpenCochains

/-- The real coordinates of a point of `ℂ × ℂ`. -/
noncomputable def quadCoordinates : (ℂ × ℂ) ≃ₜ (Fin 4 → ℝ) :=
  (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℂ × ℂ) (F := Fin 4 → ℝ) (by
    rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_fin_fun])).toHomeomorph

/-- The origin has the coordinates zero. -/
theorem quadCoordinates_zero : quadCoordinates 0 = 0 :=
  map_zero (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℂ × ℂ) (F := Fin 4 → ℝ) _)

/-- **The class of the origin is the only non-zero class modulo two.** -/
theorem eq_zero_or_eq_quadClass (c : relativeCohomology (ZMod 2) (ℂ × ℂ) (ZMod 2) offQuad 4) :
    c = 0 ∨ c = quadClass (ZMod 2) := by
  have h₁ : MapsTo (quadCoordinates : C(ℂ × ℂ, Fin 4 → ℝ)) offQuad {0}ᶜ := fun p hp h =>
    mem_offQuad_iff.1 hp (quadCoordinates.injective (h.trans quadCoordinates_zero.symm))
  have h₂ : MapsTo (quadCoordinates.symm : C(Fin 4 → ℝ, ℂ × ℂ)) {0}ᶜ offQuad := fun p hp =>
    mem_offQuad_iff.2 fun h => hp ((quadCoordinates.symm_apply_eq.1 h).trans quadCoordinates_zero)
  have key := relativeCohomology.existsUnique_eq_smul_map_of_bijective (ZMod 2) _
    (relativeCohomology.bijective_map_of_inverse (ZMod 2) (ZMod 2) 4 _ _ h₁ h₂
      (ContinuousMap.ext quadCoordinates.symm_apply_apply)
      (ContinuousMap.ext quadCoordinates.apply_symm_apply))
    (relativeCohomology.existsUnique_eq_smul_euclideanGenerator (ZMod 2) 4)
  have hF : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  obtain ⟨r, hr, -⟩ := key c
  obtain ⟨s, hs, -⟩ := key (quadClass (ZMod 2))
  rcases hF r with rfl | rfl
  · exact Or.inl (hr.trans (zero_smul _ _))
  rcases hF s with rfl | rfl
  · exact absurd (eq_zero_of_smul_quadClass (r := (1 : ZMod 2))
      ((one_smul _ _).trans (hs.trans (zero_smul _ _)))) one_ne_zero
  · exact Or.inr (hr.trans hs.symm)

end OpenCochains
