/-
Transports along the tensor comparison and the constraints of a central homomorphism.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Bicategory.OmegaStarNaturality
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.ImageSquares

/-!
# Transports and constraints

The images of the naturality squares of the associator and of the right unitor and of tensors of
squares carry transports to transports, by the naturality of the constraint cells and of the tensor
comparison of the homomorphism.

## Main results

* `FarTopology.Fusion.Transported.assocNat`, `FarTopology.Fusion.Transported.rNat`.
* `FarTopology.Fusion.Transported.tensorNat`: tensors of squares.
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
  {K : CentralHomomorphism Br C}
  {b d b' d' b'' d'' : Z} {f f' : b ⟶ d} {g g' : b' ⟶ d'} {h h' : b'' ⟶ d''}
  {η : K.map f ⟶ K.map f'} {θ : K.map g ⟶ K.map g'} {ν : K.map h ⟶ K.map h'}

/-- The image of the naturality square of the associator carries transports to transports. -/
theorem Transported.assocNat
    {ζ₁ : K.map (MZ.tensorHom f g) ⟶ K.map (MZ.tensorHom f' g')}
    {ζ₂ : K.map (MZ.tensorHom (MZ.tensorHom f g) h) ⟶ K.map (MZ.tensorHom (MZ.tensorHom f' g') h')}
    {ζ₁' : K.map (MZ.tensorHom g h) ⟶ K.map (MZ.tensorHom g' h')}
    {ζ₃ : K.map (MZ.tensorHom f (MZ.tensorHom g h)) ⟶ K.map (MZ.tensorHom f' (MZ.tensorHom g' h'))}
    (h₁ : Transported K η θ ζ₁) (h₂ : Transported K ζ₁ ν ζ₂) (h₁' : Transported K θ ν ζ₁')
    (h₃ : Transported K η ζ₁' ζ₃) :
    LegsComm (K.mapSquare (MZ.assocNat f g h)) (K.mapSquare (MZ.assocNat f' g' h')) ζ₂ ζ₃ := by
  have hR : LegsComm
      (pasteNat (C.assocNat (K.map f) (K.map g) (K.map h))
        (pasteNat (C.tensorNat (Bicategory.idNat (K.map f)) (tensorComparisonNat K.χ.hom g h))
          (tensorComparisonNat K.χ.hom f (MZ.tensorHom g h))))
      (pasteNat (C.assocNat (K.map f') (K.map g') (K.map h'))
        (pasteNat (C.tensorNat (Bicategory.idNat (K.map f')) (tensorComparisonNat K.χ.hom g' h'))
          (tensorComparisonNat K.χ.hom f' (MZ.tensorHom g' h'))))
      (C.tensor.map₂ (C.tensor.map₂ (η ×ₘ θ) ×ₘ ν)) ζ₃ :=
    (C.assocNat_legsComm η θ ν).pasteNat
      (LegsComm.pasteNat (C.tensorNat_legs (LegsComm.idNat η) h₁') h₃)
  have hL := LegsComm.congr_ends (K.ω b b' b'').symm (K.ω d d' d'').symm
    (SquareComm.inv (K.ω b b' b'') (K.ω d d' d'') (K.ω_naturality f g h))
    (SquareComm.inv (K.ω b b' b'') (K.ω d d' d'') (K.ω_naturality f' g' h')) hR
  exact LegsComm.of_pasteNat (isEquivalence_χ K (MZ.tensorObj b b') b'')
    (LegsComm.of_pasteNat
      (SymBicatGeneral.isEquivalence_tensorHom C.toTensorAssociator (isEquivalence_χ K b b')
        ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩) hL
      (C.tensorNat_legs h₁ (LegsComm.idNat ν))) h₂

/-- The image of the naturality square of the right unitor removes a transport. -/
theorem Transported.rNat
    {ζ : K.map (MZ.tensorHom f (𝟙 MZ.tensorUnit.unit)) ⟶
      K.map (MZ.tensorHom f' (𝟙 MZ.tensorUnit.unit))}
    (hζ : Transported K η (𝟙 (K.map (𝟙 MZ.tensorUnit.unit))) ζ) :
    LegsComm (K.mapSquare (MZ.tensorUnit.rNat f)) (K.mapSquare (MZ.tensorUnit.rNat f')) ζ η := by
  have hL := LegsComm.congr_ends (K.δ b).symm (K.δ d).symm
    (SquareComm.inv (K.δ b) (K.δ d) (K.δ_naturality f))
    (SquareComm.inv (K.δ b) (K.δ d) (K.δ_naturality f'))
    (C.tensorUnit.rightUnitor.hom.naturality_naturality η)
  exact LegsComm.of_pasteNat (isEquivalence_χ K b MZ.tensorUnit.unit)
    (LegsComm.of_pasteNat
      (SymBicatGeneral.isEquivalence_tensorHom C.toTensorAssociator
        ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩ ⟨K.ι.inv, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩) hL
      (C.tensorNat_legs (LegsComm.idNat η) (LegsComm.refl _))) hζ

/-- The image of a tensor of squares carries transports to transports. -/
theorem Transported.tensorNat {a c a' c' : Z} {u u' : b ⟶ d} {v v' : a ⟶ c} {p p' : b' ⟶ d'}
    {q q' : a' ⟶ c'} {x : b ⟶ a} {x' : d ⟶ c} {z : b' ⟶ a'} {z' : d' ⟶ c'}
    {σ : u ≫ x' ≅ x ≫ v} {σ' : u' ≫ x' ≅ x ≫ v'} {τ : p ≫ z' ≅ z ≫ q} {τ' : p' ≫ z' ≅ z ≫ q'}
    {ηu : K.map u ⟶ K.map u'} {ηv : K.map v ⟶ K.map v'} {θp : K.map p ⟶ K.map p'}
    {θq : K.map q ⟶ K.map q'} {ζu : K.map (MZ.tensorHom u p) ⟶ K.map (MZ.tensorHom u' p')}
    {ζv : K.map (MZ.tensorHom v q) ⟶ K.map (MZ.tensorHom v' q')}
    (hσ : LegsComm (K.mapSquare σ) (K.mapSquare σ') ηu ηv)
    (hτ : LegsComm (K.mapSquare τ) (K.mapSquare τ') θp θq) (hu : Transported K ηu θp ζu)
    (hv : Transported K ηv θq ζv) :
    LegsComm (K.mapSquare (MZ.tensorNat σ τ)) (K.mapSquare (MZ.tensorNat σ' τ')) ζu ζv := by
  have key : ∀ {u₁ : b ⟶ d} {v₁ : a ⟶ c} {p₁ : b' ⟶ d'} {q₁ : a' ⟶ c'}
      (σ₁ : u₁ ≫ x' ≅ x ≫ v₁) (τ₁ : p₁ ≫ z' ≅ z ≫ q₁),
      SquareComm
        (pasteNat (C.tensorNat (K.mapSquare σ₁) (K.mapSquare τ₁))
          (tensorComparisonNat K.χ.hom v₁ q₁))
        (pasteNat (tensorComparisonNat K.χ.hom u₁ p₁) (K.mapSquare (MZ.tensorNat σ₁ τ₁)))
        (K.χ.hom.naturality (show ((b, b') : Z × Z) ⟶ (a, a') from x ×ₘ z)).hom
        (K.χ.hom.naturality (show ((d, d') : Z × Z) ⟶ (c, c') from x' ×ₘ z')).hom := by
    intro u₁ v₁ p₁ q₁ σ₁ τ₁
    let Q : ((u₁ ×ₘ p₁) : (b, b') ⟶ (d, d')) ≫ (x' ×ₘ z') ≅
        ((x ×ₘ z) : (b, b') ⟶ (a, a')) ≫ (v₁ ×ₘ q₁) := Iso.prod σ₁ τ₁
    have h := K.χ.hom.naturality_squareComm Q
    rw [Pseudofunctor.mapSquare_comp, Pseudofunctor.mapSquare_comp] at h
    exact h
  exact LegsComm.of_pasteNat (isEquivalence_χ K b b')
    (LegsComm.congr_ends (K.χ.hom.naturality (show ((b, b') : Z × Z) ⟶ (a, a') from x ×ₘ z))
      (K.χ.hom.naturality (show ((d, d') : Z × Z) ⟶ (c, c') from x' ×ₘ z')) (key σ τ) (key σ' τ')
      (LegsComm.pasteNat (C.tensorNat_legs hσ hτ) hv)) hu

/-- The image of an identity square commutes with every 2-morphism between the images of legs. -/
theorem legsComm_mapSquare_idNat (η : K.map f ⟶ K.map f') :
    LegsComm (K.mapSquare (Bicategory.idNat f)) (K.mapSquare (Bicategory.idNat f')) η η :=
  LegsComm.congr_ends (K.mapId b).symm (K.mapId d).symm
    (SquareComm.inv (K.mapId b) (K.mapId d) (SquareComm.mapId_hom (T := K.toPseudofunctor) f))
    (SquareComm.inv (K.mapId b) (K.mapId d) (SquareComm.mapId_hom (T := K.toPseudofunctor) f'))
    (LegsComm.idNat η)

end FarTopology.Fusion

end
