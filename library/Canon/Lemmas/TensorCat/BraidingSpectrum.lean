import Canon.TensorCat.BraidingEigenvalues
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.RingTheory.Artinian.Module

/-!
# The spectrum of a self-braiding

If `Y ⊗ Y` has finite-dimensional endomorphisms, the eigenvalues of the braiding `c_{Y,Y}` are its
spectrum in the algebra of endomorphisms.

## Main results

* `TensorCat.spectrum_braiding`
-/

universe w v u

namespace TensorCat

open CategoryTheory Limits MonoidalCategory

/-- **The eigenvalues of the braiding** `c_{Y,Y}` are its spectrum in the algebra of endomorphisms
of `Y ⊗ Y`, if that has finite dimension. -/
theorem spectrum_braiding (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] (Y : C)
    [Module.Finite k (End (Y ⊗ Y))] :
    spectrum k (End.of (β_ Y Y).hom) = braidingEigenvalues k Y := by
  ext μ
  set a : End (Y ⊗ Y) := algebraMap k _ μ - End.of (β_ Y Y).hom with ha
  have key {W : C} (f : W ⟶ Y ⊗ Y) : f ≫ a = 0 ↔ f ≫ (β_ Y Y).hom = μ • f := by
    have h : f ≫ a = μ • f - f ≫ (β_ Y Y).hom := by
      rw [ha, Algebra.algebraMap_eq_smul_one]
      exact (Preadditive.comp_sub _ _ _).trans (congrArg (· - _)
        ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg _ (Category.comp_id f))))
    rw [h, sub_eq_zero, eq_comm]
  have : IsArtinianRing (End (Y ⊗ Y))ᵐᵒᵖ := IsArtinianRing.of_finite k _
  rw [spectrum.mem_iff, ← ha]
  refine ⟨fun h => ?_, fun ⟨W, f, hf, h⟩ ⟨u, hu⟩ => hf ?_⟩
  · rw [IsArtinianRing.isUnit_iff_isLeftRegular, isLeftRegular_iff_right_eq_zero_of_mul] at h
    push Not at h
    obtain ⟨f, h0, hf⟩ := h
    exact ⟨_, f, hf, (key f).1 h0⟩
  · have h1 : a ≫ (↑u⁻¹ : End (Y ⊗ Y)) = 𝟙 _ := hu ▸ u.inv_mul
    rw [← Category.comp_id f, ← h1, ← Category.assoc, (key f).2 h, zero_comp]

end TensorCat
