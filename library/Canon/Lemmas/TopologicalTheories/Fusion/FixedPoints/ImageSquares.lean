/-
Images of braiding squares under a central homomorphism.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.CrossNatural
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.SquareCancel

/-!
# Images of braiding squares

A central homomorphism carries the braiding squares to squares that are natural in the
2-morphisms between the images of the 1-morphisms: in compatible ones in the first factor and in
all in the second, the 2-morphisms being transported along the tensor comparison.

## Main results

* `FarTopology.Fusion.Transported`: transport of a pair of 2-morphisms along the comparison.
* `FarTopology.Fusion.Transported.bNat_left`, `FarTopology.Fusion.Transported.bNat_right`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  (K : CentralHomomorphism Br C)

/-- A pair of 2-morphisms between the images of 1-morphisms transported along the comparison. -/
def Transported {b d b' d' : Z} {f f' : b ⟶ d} {g g' : b' ⟶ d'} (η : K.map f ⟶ K.map f')
    (θ : K.map g ⟶ K.map g')
    (ζ : K.map (MZ.tensorHom f g) ⟶ K.map (MZ.tensorHom f' g')) : Prop :=
  LegsComm (tensorComparisonNat K.χ.hom f g) (tensorComparisonNat K.χ.hom f' g')
    (C.tensor.map₂ (η ×ₘ θ)) ζ

variable {K} {b d b' d' : Z} {f f' : b ⟶ d} {g g' : b' ⟶ d'} {η : K.map f ⟶ K.map f'}
  {θ : K.map g ⟶ K.map g'}

/-- The comparison at two objects is an equivalence. -/
theorem isEquivalence_χ (K : CentralHomomorphism Br C) (b b' : Z) :
    Bicategory.IsEquivalence (K.χ.hom.app (b, b')) :=
  let e := Bicategory.Equivalence.appEquivalence K.χ (b, b')
  ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

/-- Every pair has a transport. -/
theorem exists_transported (η : K.map f ⟶ K.map f') (θ : K.map g ⟶ K.map g') :
    ∃ ζ, Transported K η θ ζ :=
  LegsComm.exists_right (Bicategory.Equivalence.appEquivalence K.χ (b, b')) rfl _ _ _

/-- The transport is unique. -/
theorem Transported.unique {ζ ζ' : K.map (MZ.tensorHom f g) ⟶ K.map (MZ.tensorHom f' g')}
    (h : Transported K η θ ζ) (h' : Transported K η θ ζ') : ζ = ζ' :=
  LegsComm.unique_right (isEquivalence_χ K b b') h h'

/-- Transports compose. -/
theorem Transported.comp {f'' : b ⟶ d} {g'' : b' ⟶ d'} {η' : K.map f' ⟶ K.map f''}
    {θ' : K.map g' ⟶ K.map g''} {ζ : K.map (MZ.tensorHom f g) ⟶ K.map (MZ.tensorHom f' g')}
    {ζ' : K.map (MZ.tensorHom f' g') ⟶ K.map (MZ.tensorHom f'' g'')} (h : Transported K η θ ζ)
        (h' : Transported K η' θ' ζ') :
    Transported K (η ≫ η') (θ ≫ θ') (ζ ≫ ζ') := by
  unfold Transported at h h' ⊢
  convert LegsComm.comp h h' using 1
  rw [← PrelaxFunctor.map₂_comp]
  rfl

/-- Images of 2-morphisms are their own transports. -/
theorem Transported.image (φ : f ⟶ f') (ψ : g ⟶ g') :
    Transported K (K.map₂ φ) (K.map₂ ψ) (K.map₂ (MZ.tensor.map₂ (φ ×ₘ ψ))) :=
  K.χ.hom.naturality_naturality (show (f ×ₘ g : (b, b') ⟶ (d, d')) ⟶ (f' ×ₘ g') from φ ×ₘ ψ)

/-- The image of the braiding square is natural in a 2-morphism of the first factor which is
compatible with the cells at the target of the second one. -/
theorem Transported.bNat_left (hη : LegsComm (K.cell f (K.obj d')) (K.cell f' (K.obj d'))
      (rightMap₂ η (K.obj d')) (leftMap₂ (K.obj d') η))
    {ζR : K.map (MZ.tensorHom f g) ⟶ K.map (MZ.tensorHom f' g)}
    {ζL : K.map (MZ.tensorHom g f) ⟶ K.map (MZ.tensorHom g f')}
    (hR : Transported K η (𝟙 (K.map g)) ζR) (hL : Transported K (𝟙 (K.map g)) η ζL) :
    LegsComm (K.mapSquare (Br.braiding.bNat f g)) (K.mapSquare (Br.braiding.bNat f' g)) ζR ζL :=
  LegsComm.of_pasteNat (isEquivalence_χ K b b')
    (LegsComm.congr_ends (K.u b b') (K.u d d') (K.u_naturality f g) (K.u_naturality f' g)
      ((legsComm_crossSquare_left (K.halfBraiding b).squares (K.map g) hη).pasteNat hL)) hR

/-- The image of the braiding square is natural in all 2-morphisms of the second factor. -/
theorem Transported.bNat_right
    {ζR : K.map (MZ.tensorHom f g) ⟶ K.map (MZ.tensorHom f' g)}
    {ζL : K.map (MZ.tensorHom g f) ⟶ K.map (MZ.tensorHom g f')}
    (hR : Transported K η (𝟙 (K.map g)) ζR) (hL : Transported K (𝟙 (K.map g)) η ζL) :
    LegsComm (K.mapSquare (Br.braiding.bNat g f)) (K.mapSquare (Br.braiding.bNat g f')) ζL ζR :=
  LegsComm.of_pasteNat (isEquivalence_χ K b' b)
    (LegsComm.congr_ends (K.u b' b) (K.u d' d) (K.u_naturality g f) (K.u_naturality g f')
      ((legsComm_crossSquare_right (K.halfBraiding b').squares (K.cell g) η
        ((K.halfBraiding b').braid.naturality_naturality η)).pasteNat hR)) hL

end FarTopology.Fusion

end
