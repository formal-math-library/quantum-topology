import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.System

/-!
# Base change of Čech resolutions

For a cartesian square of schemes and a cover `U` of the source of `f` that is affine over the
base, the base change map `g^* f_* ⟶ f'_* g'^*` is invertible on Čech resolutions, and the inverse
image of a Čech resolution is adapted to the direct image along `f'` for the cover `g'^{-1} U`.
No flatness is needed on this level.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakePackage.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- A morphism from an open is affine if the open meets preimages of affine opens in affine
opens. -/
lemma isAffineHom_ι_comp (f : X ⟶ Y) (D : X.Opens)
    (hD : ∀ W : Y.Opens, IsAffineOpen W → IsAffineOpen (D ⊓ f ⁻¹ᵁ W)) :
    IsAffineHom (D.ι ≫ f) := by
  refine ⟨fun W hW ↦ ?_⟩
  rw [Scheme.Hom.comp_preimage, ← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion D.ι,
    image_preimage_ι]
  exact hD W hW

/-- Over a base change, the preimage of an open affine over the base is affine over the base. -/
lemma isAffineOpen_preimage_inf_of_isPullback (H : IsPullback f' g' g f) (D : X.Opens)
    (hD : ∀ W : Y.Opens, IsAffineOpen W → IsAffineOpen (D ⊓ f ⁻¹ᵁ W)) (W' : Y'.Opens)
    (hW' : IsAffineOpen W') : IsAffineOpen (g' ⁻¹ᵁ D ⊓ f' ⁻¹ᵁ W') := by
  have := isAffineHom_ι_comp f D hD
  have : IsAffineHom ((g' ⁻¹ᵁ D).ι ≫ f') := MorphismProperty.of_isPullback
    ((isPullback_morphismRestrict g' D).paste_vert H.flip) inferInstance
  have h := hW'.preimage ((g' ⁻¹ᵁ D).ι ≫ f')
  rwa [Scheme.Hom.comp_preimage, ← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (g' ⁻¹ᵁ D).ι,
    image_preimage_ι] at h

end SatakePackage.AlgebraicGeometry.Scheme.Modules
