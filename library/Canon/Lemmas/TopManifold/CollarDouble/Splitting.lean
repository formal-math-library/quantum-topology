/-
The symmetric splitting of the complement of a lifted subset in the double with a collar.
-/
import Canon.Lemmas.TopManifold.CollarDouble.Pieces
import Canon.Lemmas.Covering.SymmetricSplitting

/-!
# The symmetric splitting of the complement of a lifted subset in a double

Let `Y` and `D` be subsets of a space `X`.  The complement of the lift of `D` in the double of `X`
along `Y` with a collar is split symmetrically along the complement of `D` in `Y`: the reflection
exchanges the upper and the lower piece, the squeezed folding map is invariant under the
reflection, and the collar, in which the two pieces meet, deforms onto the equator
(`TopManifold.CollarDouble.symmetricSplitting`).
-/

namespace TopManifold

namespace CollarDouble

variable {X : Type} [TopologicalSpace X] (Y D : Set X)

/-- **The symmetric splitting of the complement of a lifted subset.**  When the complement of the
lift of `D` in the double of `X` along `Y` is path connected and `Y` is not contained in `D`, the
complement is split symmetrically along the complement of `D` in `Y`, by the reflection, the
squeezed folding map, the two pieces `-1/2 < s` and `s < 1/2`, and the deformation of the collar
onto the equator. -/
def symmetricSplitting [PathConnectedSpace ↥(lift Y D)ᶜ] (y₀ : ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ) :
    SymmetricSplitting ↥(lift Y D)ᶜ ↥(Subtype.val ⁻¹' D : Set ↥Y)ᶜ where
  incl := ⟨equatorCompl Y D, continuous_equatorCompl Y D⟩
  reflect := reflectCompl Y D
  fold := ⟨foldSqueeze Y D, continuous_foldSqueeze Y D⟩
  upper := upperPiece Y D
  lower := lowerPiece Y D
  isOpen_upper := isOpen_upperPiece Y D
  isOpen_lower := isOpen_lowerPiece Y D
  upper_union_lower := upperPiece_union_lowerPiece Y D
  reflect_image_upper := reflectCompl_image_upperPiece Y D
  reflect_image_lower := reflectCompl_image_lowerPiece Y D
  incl_mem := equatorCompl_mem Y D
  fold_reflect := foldSqueeze_reflectCompl Y D
  fold_incl := foldSqueeze_equatorCompl Y D
  proj := ⟨collarProj Y D, continuous_collarProj Y D⟩
  incl_proj := equatorCompl_collarProj Y D
  proj_incl y := collarProj_equatorCompl Y D y _
  slide := ⟨collarSlide Y D, continuous_collarSlide Y D⟩
  slide_zero := collarSlide_zero Y D
  slide_one := collarSlide_one Y D
  proj_slide t w := collarProj_collarSlide Y D (t, w)
  joinedIn_upper _ hu := exists_joinedIn_upperPiece Y D y₀ hu

end CollarDouble

end TopManifold
