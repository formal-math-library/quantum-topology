/-
Graded vector spaces in the matrix model: composition multiplicities in tensor products of
one-dimensional objects.
-/
import Canon.Lemmas.TensorCat.CompositionMultiplicityFamily
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Composition multiplicities in `Vec_G^ω`

For a finite group `G` the category `TensorCat.VecG k ω` is abelian, and the tensor product of
the one-dimensional objects `δ_g` and `δ_h` is the simple object `δ_{gh}`. Hence `δ_f` has
multiplicity `1` in `δ_g ⊗ δ_h` when `g h = f` and multiplicity `0` otherwise.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

variable (k : Type u) [Field k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- In `Vec_G^ω` the multiplicity of `δ_f` in `δ_g ⊗ δ_h` is `1` when `g h = f` and `0`
otherwise. -/
theorem compositionMultiplicity_single_tensor_single [DecidableEq G] (f g h : G) :
    letI := IsLocallyFinite.toAbelian k (VecG k ω)
    Abelian.compositionMultiplicity (single k ω g ⊗ single k ω h) (single k ω f) =
      if g * h = f then 1 else 0 := by
  let := IsLocallyFinite.toAbelian k (VecG k ω)
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) g h
  rw [Abelian.compositionMultiplicity_of_iso_simple e, Abelian.isoIndicator]
  classical
  exact if_congr single_iso_iff rfl rfl

/-- In `Vec_G^ω` the multiplicity of `δ_f` in `δ_g` is `1` when `g = f` and `0` otherwise. -/
theorem compositionMultiplicity_single [DecidableEq G] (f g : G) :
    letI := IsLocallyFinite.toAbelian k (VecG k ω)
    Abelian.compositionMultiplicity (single k ω g) (single k ω f) = if g = f then 1 else 0 := by
  let := IsLocallyFinite.toAbelian k (VecG k ω)
  rw [Abelian.compositionMultiplicity_of_iso_simple (Iso.refl _), Abelian.isoIndicator]
  classical
  exact if_congr single_iso_iff rfl rfl

end VecG

end TensorCat
