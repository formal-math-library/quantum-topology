/-
Readings of the mate of an associativity cell into the opposite tensor product.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.BraidedHomomorphism
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.OppEnd

/-!
# Readings of mates of associativity cells

The counits of the associators of the opposite tensor product read as unitors, so the mate of an
associativity cell into it reads as the inverse cell followed by the cancelled associator.

* `FarTopology.Fusion.OppEnd.reads_assocCounitIso`: the counit.
* `FarTopology.Fusion.OppEnd.reads_ωStar`: the mate.
-/

universe w w₀ v₀ u₀ w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A counit reads as a unitor along the readings of a unit. -/
theorem core_readCancel_counit {o : Q} {p q : o ⟶ o} (e : p ≅ 𝟙 o) (u : 𝟙 o ≅ p ≫ q)
    (ε : q ≫ p ≅ 𝟙 o) (h : leftZigzag u.hom ε.hom = (λ_ p).hom ≫ (ρ_ p).inv) :
    Reads ε.hom (readComp ((λ_ q).symm ≪≫ whiskerRightIso e.symm q ≪≫ u.symm) e)
      (Iso.refl (𝟙 o)) (λ_ (𝟙 o)).hom := by
  rw [leftZigzag] at h
  simp only [Reads, readComp, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Category.comp_id,
    whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 (q ≫ p) ⊗≫ ((e.inv ≫ e.hom) ▷ (q ≫ p) ≫ 𝟙 o ◁ ε.hom) ⊗≫ 𝟙 (𝟙 o) := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 (q ≫ p) ⊗≫ e.inv ▷ (q ≫ p) ⊗≫ (e.hom ▷ (q ≫ p) ≫ 𝟙 o ◁ ε.hom) ⊗≫ 𝟙 (𝟙 o) := by
      bicategory
    _ = 𝟙 (q ≫ p) ⊗≫ e.inv ▷ (q ≫ p) ⊗≫ (u.inv ≫ u.hom) ▷ p ⊗≫ p ◁ ε.hom ⊗≫
          e.hom ⊗≫ 𝟙 (𝟙 o) := by
      rw [← whisker_exchange, Iso.inv_hom_id]; bicategory
    _ = 𝟙 (q ≫ p) ⊗≫ e.inv ▷ (q ≫ p) ⊗≫ u.inv ▷ p ⊗≫ (u.hom ▷ p ⊗≫ p ◁ ε.hom) ⊗≫
          e.hom ⊗≫ 𝟙 (𝟙 o) := by bicategory
    _ = _ := by rw [h]; bicategory
/-- An inverse cell followed by a cancelled pair. -/
abbrev cancelInv {o o₁ o₂ o₃ r₃ : Q} {F₁ : o ⟶ o₁} {F₂ : o₁ ⟶ o₂} {Ga : o₂ ⟶ o₃} {P : o ⟶ r₃}
    {R : r₃ ⟶ o₃} {L : o₃ ⟶ o₂} (ω : P ≫ R ≫ L ≅ F₁ ≫ F₂) (c : L ≫ Ga ≅ 𝟙 o₃) :
    F₁ ≫ F₂ ≫ Ga ⟶ P ≫ R :=
  𝟙 (F₁ ≫ F₂ ≫ Ga) ⊗≫ ω.inv ▷ Ga ⊗≫ (P ≫ R) ◁ c.hom ⊗≫ 𝟙 (P ≫ R)

/-- The mate of a cell reads as the inverse cell followed by the cancelled pair. -/
theorem core_omegaStar {o o₁ o₂ o₃ r₃ : Q} {F₁ F₁' : o ⟶ o₁} {F₂ F₂' : o₁ ⟶ o₂}
    {Ga Ga' : o₂ ⟶ o₃} {T A : o ⟶ o} {P P' : o ⟶ r₃} {R R' : r₃ ⟶ o₃} {L L' : o₃ ⟶ o₂}
    (e₁ : F₁ ≅ F₁') (e₂ : F₂ ≅ F₂') (ea : Ga ≅ Ga') (eT : T ≅ 𝟙 o) (eA : A ≅ 𝟙 o)
    (eP : P ≅ P') (eR : R ≅ R') (eL : L ≅ L')
    (ε : T ≫ A ≅ 𝟙 o) (ω : P ≫ R ≫ L ≅ A ≫ F₁ ≫ F₂) (c : L ≫ Ga ≅ 𝟙 o₃)
    (ω' : P' ≫ R' ≫ L' ≅ F₁' ≫ F₂') (c' : L' ≫ Ga' ≅ 𝟙 o₃)
    (hε : Reads ε.inv (Iso.refl _) (readComp eT eA) (λ_ (𝟙 o)).inv)
    (hω : Reads ω.hom (readComp eP (readComp eR eL)) (readComp eA (readComp e₁ e₂))
      (ω'.hom ≫ (λ_ (F₁' ≫ F₂')).inv))
    (hc : Reads c.hom (readComp eL ea) (Iso.refl _) c'.hom) :
    Reads ((λ_ (F₁ ≫ F₂ ≫ Ga)).inv ≫ ε.inv ▷ (F₁ ≫ F₂ ≫ Ga) ≫
        (α_ T A (F₁ ≫ F₂ ≫ Ga)).hom ≫ T ◁ A ◁ (α_ F₁ F₂ Ga).inv ≫
        T ◁ (α_ A (F₁ ≫ F₂) Ga).inv ≫ T ◁ (ω.inv ▷ Ga) ≫ T ◁ (α_ P (R ≫ L) Ga).hom ≫
        T ◁ P ◁ (α_ R L Ga).hom ≫ T ◁ P ◁ R ◁ c.hom ≫ T ◁ P ◁ (ρ_ R).hom)
      (readComp e₁ (readComp e₂ ea)) (readComp eT (readComp eP eR))
      (cancelInv ω' c' ≫ (λ_ (P' ≫ R')).inv) := by
  have hl : Reads (λ_ (F₁ ≫ F₂ ≫ Ga)).inv (readComp e₁ (readComp e₂ ea))
      (readComp (Iso.refl (𝟙 o)) (readComp e₁ (readComp e₂ ea)))
      (λ_ (F₁' ≫ F₂' ≫ Ga')).inv := by
    simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Iso.refl_hom]
    bicategory
  have hρ : Reads (ρ_ R).hom (readComp eR (Iso.refl (𝟙 o₃))) eR (ρ_ R').hom := by
    simp [Reads, readComp]
  have hω' : Reads ω.inv (readComp eA (readComp e₁ e₂)) (readComp eP (readComp eR eL))
      ((λ_ (F₁' ≫ F₂')).hom ≫ ω'.inv) :=
    Reads.inv (η' := ω' ≪≫ (λ_ (F₁' ≫ F₂')).symm) hω
  refine (hl.comp <| hε.whiskerRight.comp <| Reads.associator.comp <|
    Reads.associator_inv.whiskerLeft.whiskerLeft.comp <| Reads.associator_inv.whiskerLeft.comp <|
    hω'.whiskerRight.whiskerLeft.comp <| Reads.associator.whiskerLeft.comp <|
    Reads.associator.whiskerLeft.whiskerLeft.comp <|
    hc.whiskerLeft.whiskerLeft.whiskerLeft.comp <| hρ.whiskerLeft.whiskerLeft).of_eq rfl ?_
  bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The counit of the associators reads as a unitor. -/
theorem reads_assocCounitIso (X Y Z : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).assocCounitIso X Y Z).hom m)
      (readComp (readAssocInv k A X Y Z m) (readAssoc k A X Y Z m)) (Iso.refl (𝟙 _))
      (λ_ (𝟙 (X.1.obj (Y.1.obj (Z.1.obj m))))).hom :=
  core_readCancel_counit (readAssoc k A X Y Z m)
    (cellIso k A ((tensorAssociator k A).assocUnitIso X Y Z) m)
    (cellIso k A ((tensorAssociator k A).assocCounitIso X Y Z) m)
    (congrArg (fun t => cellApp k A t m)
      ((tensorAssociator k A).assocAdjunction X Y Z).left_triangle)

/-- The inverse counit reads as an inverse unitor. -/
theorem reads_assocCounitIso_inv (X Y Z : LinearModuleEnd k A) (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).assocCounitIso X Y Z).inv m) (Iso.refl (𝟙 _))
      (readComp (readAssocInv k A X Y Z m) (readAssoc k A X Y Z m))
      (λ_ (𝟙 (X.1.obj (Y.1.obj (Z.1.obj m))))).inv :=
  Reads.inv (η := cellIso k A ((tensorAssociator k A).assocCounitIso X Y Z) m)
    (reads_assocCounitIso k A X Y Z m)

/-- The component of a mate is the mate of the components. -/
theorem cellApp_mate {o₀ o o₁ o₂ o₃ r₃ : LinearModuleEnd k A} {T : o₀ ⟶ o} {Ap : o ⟶ o₀}
    {F₁ : o₀ ⟶ o₁} {F₂ : o₁ ⟶ o₂} {Ga : o₂ ⟶ o₃} {P : o ⟶ r₃} {R : r₃ ⟶ o₃} {L : o₃ ⟶ o₂}
    (ε : T ≫ Ap ≅ 𝟙 o₀) (ω : P ≫ R ≫ L ≅ Ap ≫ F₁ ≫ F₂) (c : L ≫ Ga ≅ 𝟙 o₃) (m : M) :
    cellApp k A ((λ_ (F₁ ≫ F₂ ≫ Ga)).symm ≪≫ whiskerRightIso ε.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
        whiskerLeftIso _ (whiskerRightIso ω.symm _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ c)) ≪≫
        whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _))).hom m =
      let t := T.hom.trans.app m
      let p := Ap.hom.trans.app m
      let f₁ := F₁.hom.trans.app m
      let f₂ := F₂.hom.trans.app m
      let ga := Ga.hom.trans.app m
      let p' := P.hom.trans.app m
      let r := R.hom.trans.app m
      let l := L.hom.trans.app m
      (λ_ (f₁ ≫ f₂ ≫ ga)).inv ≫ (cellIso k A ε m).inv ▷ (f₁ ≫ f₂ ≫ ga) ≫
        (α_ t p (f₁ ≫ f₂ ≫ ga)).hom ≫ t ◁ p ◁ (α_ f₁ f₂ ga).inv ≫
        t ◁ (α_ p (f₁ ≫ f₂) ga).inv ≫ t ◁ ((cellIso k A ω m).inv ▷ ga) ≫
        t ◁ (α_ p' (r ≫ l) ga).hom ≫ t ◁ p' ◁ (α_ r l ga).hom ≫
        t ◁ p' ◁ r ◁ (cellIso k A c m).hom ≫ t ◁ p' ◁ (ρ_ r).hom :=
  rfl

variable {Z : Type u₀} [Bicategory.{w₀, v₀} Z] {S : TensorAssociator Z}
  {F : Z ⥤ᵖ LinearModuleEnd k A}
  (χ : (F.prod F).comp (tensorAssociator k A).tensor ⟶ S.tensor.comp F)
  (ω : ∀ x y z, TensorComparison.AssocCell χ x y z)

/-- The image of the unit of the associators, cancelled. -/
abbrev mapCancel (F : Z ⥤ᵖ LinearModuleEnd k A) (x y z : Z) :=
  (F.mapComp (S.assocApp x y z) (S.assocInvApp x y z)).symm ≪≫
    F.map₂Iso (S.assocUnitIso x y z).symm ≪≫ F.mapId (S.tensorObj (S.tensorObj x y) z)

/-- **The mate of an associativity cell reads** as the inverse of its reading followed by the
cancelled associator. -/
theorem reads_ωStar (x y z : Z) (m : M)
    {F₁' : (F.obj x).1.obj ((F.obj y).1.obj ((F.obj z).1.obj m)) ⟶
      (F.obj x).1.obj ((F.obj (S.tensorObj y z)).1.obj m)}
    {F₂' : (F.obj x).1.obj ((F.obj (S.tensorObj y z)).1.obj m) ⟶
      (F.obj (S.tensorObj x (S.tensorObj y z))).1.obj m}
    {Ga' : (F.obj (S.tensorObj x (S.tensorObj y z))).1.obj m ⟶
      (F.obj (S.tensorObj (S.tensorObj x y) z)).1.obj m}
    {P' : (F.obj x).1.obj ((F.obj y).1.obj ((F.obj z).1.obj m)) ⟶
      (F.obj (S.tensorObj x y)).1.obj ((F.obj z).1.obj m)}
    {R' : (F.obj (S.tensorObj x y)).1.obj ((F.obj z).1.obj m) ⟶
      (F.obj (S.tensorObj (S.tensorObj x y) z)).1.obj m}
    {L' : (F.obj (S.tensorObj (S.tensorObj x y) z)).1.obj m ⟶
      (F.obj (S.tensorObj x (S.tensorObj y z))).1.obj m}
    (e₁ : ((tensorAssociator k A).tensorHom (𝟙 (F.obj x)) (χ.app (y, z))).hom.trans.app m ≅ F₁')
    (e₂ : (χ.app (x, S.tensorObj y z)).hom.trans.app m ≅ F₂')
    (ea : (F.map (S.assocInvApp x y z)).hom.trans.app m ≅ Ga')
    (eP : ((tensorAssociator k A).tensorHom (χ.app (x, y)) (𝟙 (F.obj z))).hom.trans.app m ≅ P')
    (eR : (χ.app (S.tensorObj x y, z)).hom.trans.app m ≅ R')
    (eL : (F.map (S.assocApp x y z)).hom.trans.app m ≅ L')
    (ω' : P' ≫ R' ≫ L' ≅ F₁' ≫ F₂') (c' : L' ≫ Ga' ≅ 𝟙 _)
    (hω : Reads (cellApp k A (ω x y z).hom m) (readComp eP (readComp eR eL))
      (readComp (readAssoc k A (F.obj x) (F.obj y) (F.obj z) m) (readComp e₁ e₂))
      (ω'.hom ≫ (λ_ (F₁' ≫ F₂')).inv))
    (hc : Reads (cellApp k A (mapCancel k A F x y z).hom m) (readComp eL ea) (Iso.refl _)
      c'.hom) :
    Reads (cellApp k A (TensorComparison.ωStar χ ω x y z).hom m)
      (readComp e₁ (readComp e₂ ea))
      (readComp (readAssocInv k A (F.obj x) (F.obj y) (F.obj z) m) (readComp eP eR))
      (cancelInv ω' c' ≫ (λ_ (P' ≫ R')).inv) := by
  rw [TensorComparison.ωStar]
  exact (core_omegaStar e₁ e₂ ea (readAssocInv k A (F.obj x) (F.obj y) (F.obj z) m)
    (readAssoc k A (F.obj x) (F.obj y) (F.obj z) m) eP eR eL
    (cellIso k A ((tensorAssociator k A).assocCounitIso (F.obj x) (F.obj y) (F.obj z)) m)
    (cellIso k A (ω x y z) m) (cellIso k A (mapCancel k A F x y z) m) ω' c'
    (reads_assocCounitIso_inv k A _ _ _ m) hω hc).of_eq
    (cellApp_mate k A ((tensorAssociator k A).assocCounitIso (F.obj x) (F.obj y) (F.obj z))
      (ω x y z) (mapCancel k A F x y z) m) rfl

end FarTopology.Fusion.OppEnd

end
