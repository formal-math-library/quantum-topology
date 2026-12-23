import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Cancel
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.IdentityHomomorphism

/-!
# The involution of the exchange

The cancellation of two opposite exchanges satisfies the triangle identity and is natural in the
three factors. The two follow from the same properties of the associator and of the syllepsis.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The comparison of identities of `- ⊗ c`. -/
theorem rightTensoring_mapId (a c : M) :
    (SymmetricMonoidalHomomorphism.rightTensoring c).mapId a = tensorId a c := by
  ext
  exact (congrArg (· ≫ (tensorId a c).hom) (tensor.map₂_id _)).trans (Category.id_comp _)

/-- A cancellation tensored on the right. -/
abbrev cancelTensorRight {a b : M} {f : a ⟶ b} {g : b ⟶ a} (p : f ≫ g ≅ 𝟙 a) (c : M) :
    tensorHom f (𝟙 c) ≫ tensorHom g (𝟙 c) ≅ 𝟙 (tensorObj a c) :=
  compTensorRight f g c ≪≫ tensorIso p (Iso.refl _) ≪≫ tensorId a c

/-- Tensoring on the right preserves the triangle identity. -/
theorem isZigzag_cancelTensorRight {a b : M} {f : a ⟶ b} {g : b ⟶ a} {p : f ≫ g ≅ 𝟙 a}
    {q : g ≫ f ≅ 𝟙 b} (h : IsZigzag p q) (c : M) :
    IsZigzag (cancelTensorRight p c) (cancelTensorRight q c) := by
  let F := SymmetricMonoidalHomomorphism.rightTensoring c
  have h' := h.map F
  rw [rightTensoring_mapId, rightTensoring_mapId] at h'
  simp only [cancelTensorRight, SymmetricMonoidalHomomorphism.compTensorRight_eq]
  exact h'

/-- The syllepsis satisfies the triangle identity. -/
theorem isZigzag_syllepsis (a b : M) :
    IsZigzag (syllepsis a b).symm (syllepsis b a).symm := by
  have h := SymmetricMonoidalBicategory.sm7 a b
  simp only [SM7] at h
  simp only [IsZigzag, Iso.symm_hom]
  rw [← cancel_epi ((λ_ (braiding a b)).inv ≫ (syllepsis a b).hom ▷ braiding a b)]
  simp [bicategoricalComp] at h
  simp [reassoc_of% h]

/-- Two opposite exchanges cancel as three pairs of inverses do. -/
theorem swapHeadInvolution_eq (a b c : M) :
    swapHeadInvolution a b c = cancelIso₃ (associator a b c).counit
      (cancelTensorRight (syllepsis a b).symm c) (associator b a c).unit.symm :=
  rfl

/-- The cancellation of two opposite exchanges satisfies the triangle identity. -/
theorem isZigzag_swapHeadInvolution (a b c : M) :
    IsZigzag (swapHeadInvolution a b c) (swapHeadInvolution b a c) := by
  rw [swapHeadInvolution_eq, swapHeadInvolution_eq]
  exact (isZigzag_equivalence_inv _).cancel₃
    (isZigzag_cancelTensorRight (isZigzag_syllepsis a b) c) (isZigzag_equivalence _)

/-- The cancellation of two opposite exchanges is natural in the three factors. -/
theorem swapHeadInvolution_natural {a a' b b' c c' : M} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    BicatSquare.IsCompatible (BicatSquare.paste (swapHeadNat f g h) (swapHeadNat g f h))
      (BicatSquare.id (tensorHom f (tensorHom g h))) (swapHeadInvolution a b c)
      (swapHeadInvolution a' b' c') := by
  rw [swapHeadInvolution_eq, swapHeadInvolution_eq]
  refine BicatSquare.IsCompatible.cancel₃ (BicatSquare.isCompatible_mate_paste _) ?_
    (BicatSquare.isCompatible_paste_mate _)
  have k := ((isModification.syllepsis_natural f g).symm.tensor
    (BicatSquare.isCompatible_id_paste (BicatSquare.id h)))
  convert (BicatSquare.isCompatible_tensor_paste _ _ _ _).symm.trans
    (k.trans (BicatSquare.isCompatible_tensor_id (tensorHom f g) h)) using 1
  all_goals ext
  all_goals simp
  all_goals rw [← Category.assoc]
  all_goals erw [← tensor.map₂_comp]
  all_goals simp

end Canon.SymmetricMonoidalBicategoryData
