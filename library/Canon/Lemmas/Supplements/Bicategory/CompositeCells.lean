import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite.Cells

/-!
# The cells of a composite homomorphism in the direction of the source's figures

`SymBicatComp.compOmega` and `SymBicatComp.compBraidCell` are the associativity cell and the
braiding cell of a composite `KH` of homomorphisms, in the direction in which the library stores
such cells. Schommer-Pries's thesis draws their inverses, in Figures 2.18 and 2.21. This file proves
that the inverses are the pastings of these figures, formed from the inverse cells of `H` and `K`.

## Main results

* `Supplements.CompositeCells.compOmega_inv`
* `Supplements.CompositeCells.compBraidCell_inv`
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory SymBicatComp TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Supplements.CompositeCells

section Pasting

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ y₂ y₃ y₄ : B}
  {P : x₁ ⟶ x₃} {p₁ : x₁ ⟶ x₂} {p₂ : x₂ ⟶ x₃} {q : x₃ ⟶ x₄} {r : x₄ ⟶ x₅} {t : x₅ ⟶ x₆}
  {q' : x₂ ⟶ x₇} {m : x₇ ⟶ x₄} {m₁ : x₇ ⟶ x₈} {m₂ : x₈ ⟶ x₉} {m₃ : x₉ ⟶ x₆}
  {a : x₁ ⟶ y₂} {u₁ : y₂ ⟶ y₃} {u₂ u₂' : y₃ ⟶ y₄} {U : y₂ ⟶ y₄} {v' : y₃ ⟶ x₈} {v : y₄ ⟶ x₉}
  {n n' : x₇ ⟶ x₆}

/-- The inverse of a pasting of the shape of `SymBicatComp.compOmega`. -/
theorem paste_inv (σ₁ : P ≅ p₁ ≫ p₂) (ν₁ : p₂ ≫ q ≅ q' ≫ m) (κ : n ≅ m ≫ r ≫ t) (Ω : n ≅ n')
    (κ' : n' ≅ m₁ ≫ m₂ ≫ m₃) (ω : p₁ ≫ q' ≫ m₁ ≅ a ≫ u₁ ≫ v') (ν₂ : u₂' ≫ v ≅ v' ≫ m₂)
    (μ : u₂' ≅ u₂) (σ₂ : u₁ ≫ u₂ ≅ U) :
    (whiskerRightIso σ₁ _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
      whiskerLeftIso _ (whiskerRightIso ν₁ _) ≪≫
      whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerLeftIso _ (κ.symm ≪≫ Ω ≪≫ κ') ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso ω _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (α_ _ _ _) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso ν₂.symm _)) ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm) ≪≫
      whiskerLeftIso _ (whiskerRightIso (whiskerLeftIso _ μ ≪≫ σ₂) _) :
        P ≫ (q ≫ r) ≫ t ≅ a ≫ U ≫ v ≫ m₃).inv =
    a ◁ σ₂.inv ▷ (v ≫ m₃) ⊗≫ (a ≫ u₁) ◁ (μ.inv ▷ v ≫ ν₂.hom) ▷ m₃ ⊗≫
      ω.inv ▷ (m₂ ≫ m₃) ⊗≫ (p₁ ≫ q') ◁ (κ'.inv ≫ Ω.inv ≫ κ.hom) ⊗≫ p₁ ◁ ν₁.inv ▷ (r ≫ t) ⊗≫
      σ₁.inv ▷ ((q ≫ r) ≫ t) := by
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv]
  bicategory

/-- The inverse of a pasting of the shape of `SymBicatComp.compBraidCell`. -/
theorem paste_square_inv {a b c d e f : B} {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d} {p' : a ⟶ e}
    {q' : e ⟶ c} {s : e ⟶ f} {t : f ⟶ d} {n n' : e ⟶ d} (u : p ≫ q ≅ p' ≫ q') (κ : n ≅ q' ≫ r)
    (Ω : n ≅ n') (κ' : n' ≅ s ≫ t) :
    ((α_ _ _ _).symm ≪≫ whiskerRightIso u _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (κ.symm ≪≫ Ω ≪≫ κ') ≪≫ (α_ _ _ _).symm : p ≫ q ≫ r ≅ (p' ≫ s) ≫ t).inv =
    𝟙 _ ⊗≫ p' ◁ (κ'.inv ≫ Ω.inv ≫ κ.hom) ⊗≫ u.inv ▷ r ⊗≫ 𝟙 _ := by
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv]
  bicategory

end Pasting

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M'']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}

/-- The canonical cell that splits the tensor product of a composite with an identity. -/
def compTensorId (S : TensorAssociator M) {a b c : M} (f : a ⟶ b) (g : b ⟶ c) (d : M) :
    S.tensorHom (f ≫ g) (𝟙 d) ≅ S.tensorHom f (𝟙 d) ≫ S.tensorHom g (𝟙 d) :=
  S.tensorHomIso (Iso.refl _) (λ_ _).symm ≪≫ (tensorator S.tensor _ _ _ _).symm

/-- The canonical cell that splits the tensor product of an identity with a composite. -/
def idTensorComp (S : TensorAssociator M) (d : M) {a b c : M} (f : a ⟶ b) (g : b ⟶ c) :
    S.tensorHom (𝟙 d) (f ≫ g) ≅ S.tensorHom (𝟙 d) f ≫ S.tensorHom (𝟙 d) g :=
  S.tensorHomIso (λ_ _).symm (Iso.refl _) ≪≫ (tensorator S.tensor _ _ _ _).symm

variable {H : M ⥤ᵖ M'} {K : M' ⥤ᵖ M''}

/-- The naturality cell of the comparison `χ` of `K` at `f ⊗ 1`. -/
def natTensorId (χ : (K.prod K).comp S''.tensor ⟶ S'.tensor.comp K) {a b : M'} (f : a ⟶ b)
    (d : M') : S''.tensorHom (K.map f) (𝟙 (K.obj d)) ≫ χApp χ b d ≅
      χApp χ a d ≫ K.map (S'.tensorHom f (𝟙 d)) :=
  whiskerRightIso (S''.tensorHomIso (Iso.refl _) (K.mapId _).symm) _ ≪≫ χNat χ f (𝟙 d)

/-- The naturality cell of the comparison `χ` of `K` at `1 ⊗ f`. -/
def natIdTensor (χ : (K.prod K).comp S''.tensor ⟶ S'.tensor.comp K) (d : M') {a b : M'}
    (f : a ⟶ b) : S''.tensorHom (𝟙 (K.obj d)) (K.map f) ≫ χApp χ d b ≅
      χApp χ d a ≫ K.map (S'.tensorHom (𝟙 d) f) :=
  whiskerRightIso (S''.tensorHomIso (K.mapId _).symm (Iso.refl _)) _ ≪≫ χNat χ (𝟙 d) f

variable (χH : Bicategory.Equivalence ((H.prod H).comp S'.tensor) (S.tensor.comp H))
  (χK : Bicategory.Equivalence ((K.prod K).comp S''.tensor) (S'.tensor.comp K))

/-- The inverse of the associativity cell of a composite `KH` is the pasting of Figure 2.18: split
`1 ⊗ χ_{KH}`, move `χ_K` past `1 ⊗ K(χ_H)`, apply the cell `ω` of `K` at `H A`, `H B`, `H C` and the
image under `K` of the cell `ω` of `H` at `A`, `B`, `C`, both in the direction of the figure, move
`χ_K` back past `K(χ_H) ⊗ 1`, and merge `χ_{KH} ⊗ 1`. -/
theorem compOmega_inv (ωH : ∀ A B C : M, AssocCell χH.hom A B C)
    (ωK : ∀ A B C : M', AssocCell χK.hom A B C) (A B C : M) :
    (compOmega χH χK ωH ωK A B C).inv =
      S''.assocApp (K.obj (H.obj A)) (K.obj (H.obj B)) (K.obj (H.obj C)) ◁
          (idTensorComp S'' (K.obj (H.obj A)) (χApp χK.hom (H.obj B) (H.obj C))
            (K.map (χApp χH.hom B C))).hom ▷
          (χApp χK.hom (H.obj A) (H.obj (S.tensorObj B C)) ≫
            K.map (χApp χH.hom A (S.tensorObj B C))) ⊗≫
        (S''.assocApp (K.obj (H.obj A)) (K.obj (H.obj B)) (K.obj (H.obj C)) ≫
            S''.tensorHom (𝟙 (K.obj (H.obj A))) (χApp χK.hom (H.obj B) (H.obj C))) ◁
          (natIdTensor χK.hom (H.obj A) (χApp χH.hom B C)).hom ▷
          K.map (χApp χH.hom A (S.tensorObj B C)) ⊗≫
        (ωFig χK.hom ωK (H.obj A) (H.obj B) (H.obj C)).hom ▷
          (K.map (S'.tensorHom (𝟙 (H.obj A)) (χApp χH.hom B C)) ≫
            K.map (χApp χH.hom A (S.tensorObj B C))) ⊗≫
        (S''.tensorHom (χApp χK.hom (H.obj A) (H.obj B)) (𝟙 (K.obj (H.obj C))) ≫
            χApp χK.hom (S'.tensorObj (H.obj A) (H.obj B)) (H.obj C)) ◁
          ((K.mapComp₃ _ _ _).inv ≫ K.map₂ (ωFig χH.hom ωH A B C).hom ≫
            (K.mapComp₃ _ _ _).hom) ⊗≫
        S''.tensorHom (χApp χK.hom (H.obj A) (H.obj B)) (𝟙 (K.obj (H.obj C))) ◁
          (natTensorId χK.hom (χApp χH.hom A B) (H.obj C)).inv ▷
          (K.map (χApp χH.hom (S.tensorObj A B) C) ≫ K.map (H.map (S.assocApp A B C))) ⊗≫
        (compTensorId S'' (χApp χK.hom (H.obj A) (H.obj B)) (K.map (χApp χH.hom A B))
            (K.obj (H.obj C))).inv ▷
          ((χApp χK.hom (H.obj (S.tensorObj A B)) (H.obj C) ≫
            K.map (χApp χH.hom (S.tensorObj A B) C)) ≫ K.map (H.map (S.assocApp A B C))) :=
  paste_inv
    (compTensorId S'' (χApp χK.hom (H.obj A) (H.obj B)) (K.map (χApp χH.hom A B))
      (K.obj (H.obj C)))
    (natTensorId χK.hom (χApp χH.hom A B) (H.obj C)) (K.mapComp₃ _ _ _) (K.map₂Iso (ωH A B C))
    (K.mapComp₃ _ _ _) (ωK (H.obj A) (H.obj B) (H.obj C))
    (χNat χK.hom (𝟙 (H.obj A)) (χApp χH.hom B C))
    (S''.tensorHomIso (K.mapId (H.obj A)) (Iso.refl _))
    (idTensorComp S'' (K.obj (H.obj A)) (χApp χK.hom (H.obj B) (H.obj C))
      (K.map (χApp χH.hom B C))).symm

/-- The inverse of the braiding cell of a composite `KH` is the pasting of Figure 2.21: the image
under `K` of the inverse of the cell `u` of `H`, followed by the inverse of the cell `u` of `K`. -/
theorem compBraidCell_inv {β : Braiding S} {β' : Braiding S'} {β'' : Braiding S''}
    (uH : ∀ A B : M, β'.bApp (H.obj A) (H.obj B) ≫ χApp χH.hom B A ≅
      χApp χH.hom A B ≫ H.map (β.bApp A B))
    (uK : ∀ A B : M', β''.bApp (K.obj A) (K.obj B) ≫ χApp χK.hom B A ≅
      χApp χK.hom A B ≫ K.map (β'.bApp A B))
    (A B : M) :
    (compBraidCell χH χK uH uK A B).inv =
      𝟙 ((χApp χK.hom (H.obj A) (H.obj B) ≫ K.map (χApp χH.hom A B)) ≫
          K.map (H.map (β.bApp A B))) ⊗≫
        χApp χK.hom (H.obj A) (H.obj B) ◁ ((K.mapComp _ _).inv ≫ K.map₂ (uH A B).inv ≫
          (K.mapComp _ _).hom) ⊗≫
        (uK (H.obj A) (H.obj B)).inv ▷ K.map (χApp χH.hom B A) ⊗≫
        𝟙 (β''.bApp (K.obj (H.obj A)) (K.obj (H.obj B)) ≫ χApp χK.hom (H.obj B) (H.obj A) ≫
          K.map (χApp χH.hom B A)) :=
  paste_square_inv (uK (H.obj A) (H.obj B)) (K.mapComp _ _) (K.map₂Iso (uH A B)) (K.mapComp _ _)

end Supplements.CompositeCells
