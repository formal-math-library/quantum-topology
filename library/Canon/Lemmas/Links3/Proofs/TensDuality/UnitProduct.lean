import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Fixed
import Canon.Lemmas.BraidedDualizability.VectHComposite
import Canon.Lemmas.BraidedDualizability.MopDual.ZigzagGenerators
import Canon.Lemmas.Links3.Proofs.TensDuality.Reassociation
import Canon.Lemmas.PrTensor.VectProduct

/-!
# External products with vector spaces

The external product of a bimodule category with the regular bimodule category of vector spaces,
over products through the unit constraints, is the bimodule category itself.

* `Published3.Links.TensDuals.nonempty_equivalence_right_unit`,
  `Published3.Links.TensDuals.nonempty_equivalence_left_unit`: the two statements.
-/

open CategoryTheory MonoidalCategory PrTensor TensorCat BraidedDualizability
  BraidedDualizability.TensDual

open scoped MonoidalLeftAction MonoidalRightAction

namespace Published3.Links.TensDuals

universe u

variable {k : Type u} [Field k]

section Sections

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory sectLUnitMonoidal
  sectRUnitMonoidal

variable {A B V : TensCat k} (M : BimodCatB A B)

variable (V) in
/-- The functor `m ↦ (m, 𝟙)` into the product with a regular bimodule category. -/
def sectionLeft : M.carrier ⥤ M.carrier × (BimodCatB.regular V).carrier :=
  Prod.sectL M.carrier (show (BimodCatB.regular V).carrier from 𝟙_ V.carrier)

variable (V) in
/-- The functor `m ↦ (𝟙, m)` into the product with a regular bimodule category. -/
def sectionRight : M.carrier ⥤ (BimodCatB.regular V).carrier × M.carrier :=
  Prod.sectR (show (BimodCatB.regular V).carrier from 𝟙_ V.carrier) M.carrier

/-- The functor `m ↦ (m, 𝟙)` commutes with the left actions through `a ↦ (a, 𝟙)`. -/
def sectionLeftLeftLinear :
    LeftLinearOver (Prod.sectL A.carrier (𝟙_ V.carrier)) (sectionLeft V M) where
  iso a m := (Iso.refl (a ⊙ₗ m)).prod (λ_ (𝟙_ V.carrier)).symm
  naturality_left {a a'} f m := by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    change 𝟙 _ ≫ (λ_ (𝟙_ V.carrier)).inv = (λ_ (𝟙_ V.carrier)).inv ≫ 𝟙 (𝟙_ V.carrier) ▷ _
    simp
  naturality_right a {m m'} g := by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    change 𝟙 _ ≫ (λ_ (𝟙_ V.carrier)).inv = (λ_ (𝟙_ V.carrier)).inv ≫ _ ◁ 𝟙 (𝟙_ V.carrier)
    simp
  associativity a a' m := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ 𝟙 _ ⊵ₗ m ≫ (αₗ a a' m).hom = (αₗ a a' m).hom ≫ 𝟙 _ ≫ a ⊴ₗ 𝟙 _
      simp
    · change (λ_ (𝟙_ V.carrier)).inv ≫ (λ_ (𝟙_ V.carrier)).inv ▷ _ ≫ (α_ _ _ _).hom =
        𝟙 _ ≫ (λ_ (𝟙_ V.carrier)).inv ≫ _ ◁ (λ_ _).inv
      monoidal
  unitality m := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ 𝟙 _ ⊵ₗ m ≫ (λₗ m).hom = (λₗ m).hom
      simp
    · change (λ_ (𝟙_ V.carrier)).inv ≫ 𝟙 _ ▷ _ ≫ (λ_ _).hom = 𝟙 _
      simp

/-- The functor `m ↦ (m, 𝟙)` commutes with the right actions through `b ↦ (b, 𝟙)`. -/
def sectionLeftRightLinear :
    RightLinearOver (Prod.sectL B.carrier (𝟙_ V.carrier)) (sectionLeft V M) where
  iso m b := (Iso.refl (m ⊙ᵣ b)).prod (λ_ (𝟙_ V.carrier)).symm
  naturality_left {m m'} g b := by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    change 𝟙 _ ≫ (λ_ (𝟙_ V.carrier)).inv = (λ_ (𝟙_ V.carrier)).inv ≫ 𝟙 (𝟙_ V.carrier) ▷ _
    simp
  naturality_right m {b b'} f := by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    change 𝟙 _ ≫ (λ_ (𝟙_ V.carrier)).inv = (λ_ (𝟙_ V.carrier)).inv ≫ _ ◁ 𝟙 (𝟙_ V.carrier)
    simp
  associativity m b b' := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ m ⊴ᵣ 𝟙 _ ≫ (αᵣ m b b').hom = (αᵣ m b b').hom ≫ 𝟙 _ ≫ 𝟙 _ ⊵ᵣ b'
      simp
    · change (λ_ (𝟙_ V.carrier)).inv ≫ _ ◁ (λ_ (𝟙_ V.carrier)).inv ≫ (α_ _ _ _).inv =
        𝟙 _ ≫ (λ_ (𝟙_ V.carrier)).inv ≫ (λ_ _).inv ▷ _
      monoidal
  unitality m := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ m ⊴ᵣ 𝟙 _ ≫ (ρᵣ m).hom = (ρᵣ m).hom
      simp
    · change (λ_ (𝟙_ V.carrier)).inv ≫ _ ◁ 𝟙 _ ≫ (ρ_ _).hom = 𝟙 _
      monoidal

/-- The two linear structures of `m ↦ (m, 𝟙)` are compatible. -/
theorem isBilinearOver_sectionLeft :
    IsBilinearOver (sectionLeftLeftLinear (V := V) M) (sectionLeftRightLinear M) := by
  intro a m b
  refine Prod.ext ?_ ?_
  · change (BimoduleCategory.middleAssocIso a m b).hom ≫ 𝟙 _ ≫ a ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ⊵ᵣ b ≫ (BimoduleCategory.middleAssocIso a m b).hom
    simp
  · change 𝟙 _ ≫ (λ_ (𝟙_ V.carrier)).inv ≫ _ ◁ (λ_ _).inv =
      (λ_ (𝟙_ V.carrier)).inv ≫ (λ_ _).inv ▷ _ ≫ (α_ _ _ _).hom
    monoidal

/-- The functor `m ↦ (𝟙, m)` commutes with the left actions through `a ↦ (𝟙, a)`. -/
def sectionRightLeftLinear :
    LeftLinearOver (Prod.sectR (𝟙_ V.carrier) A.carrier) (sectionRight V M) where
  iso a m := (λ_ (𝟙_ V.carrier)).symm.prod (Iso.refl (a ⊙ₗ m))
  naturality_left {a a'} f m := by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change 𝟙 _ ≫ (λ_ (𝟙_ V.carrier)).inv = (λ_ (𝟙_ V.carrier)).inv ≫ 𝟙 (𝟙_ V.carrier) ▷ _
    simp
  naturality_right a {m m'} g := by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change 𝟙 _ ≫ (λ_ (𝟙_ V.carrier)).inv = (λ_ (𝟙_ V.carrier)).inv ≫ _ ◁ 𝟙 (𝟙_ V.carrier)
    simp
  associativity a a' m := by
    refine Prod.ext ?_ ?_
    · change (λ_ (𝟙_ V.carrier)).inv ≫ (λ_ (𝟙_ V.carrier)).inv ▷ _ ≫ (α_ _ _ _).hom =
        𝟙 _ ≫ (λ_ (𝟙_ V.carrier)).inv ≫ _ ◁ (λ_ _).inv
      monoidal
    · change 𝟙 _ ≫ 𝟙 _ ⊵ₗ m ≫ (αₗ a a' m).hom = (αₗ a a' m).hom ≫ 𝟙 _ ≫ a ⊴ₗ 𝟙 _
      simp
  unitality m := by
    refine Prod.ext ?_ ?_
    · change (λ_ (𝟙_ V.carrier)).inv ≫ 𝟙 _ ▷ _ ≫ (λ_ _).hom = 𝟙 _
      simp
    · change 𝟙 _ ≫ 𝟙 _ ⊵ₗ m ≫ (λₗ m).hom = (λₗ m).hom
      simp

/-- The functor `m ↦ (𝟙, m)` commutes with the right actions through `b ↦ (𝟙, b)`. -/
def sectionRightRightLinear :
    RightLinearOver (Prod.sectR (𝟙_ V.carrier) B.carrier) (sectionRight V M) where
  iso m b := (λ_ (𝟙_ V.carrier)).symm.prod (Iso.refl (m ⊙ᵣ b))
  naturality_left {m m'} g b := by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change 𝟙 _ ≫ (λ_ (𝟙_ V.carrier)).inv = (λ_ (𝟙_ V.carrier)).inv ≫ 𝟙 (𝟙_ V.carrier) ▷ _
    simp
  naturality_right m {b b'} f := by
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change 𝟙 _ ≫ (λ_ (𝟙_ V.carrier)).inv = (λ_ (𝟙_ V.carrier)).inv ≫ _ ◁ 𝟙 (𝟙_ V.carrier)
    simp
  associativity m b b' := by
    refine Prod.ext ?_ ?_
    · change (λ_ (𝟙_ V.carrier)).inv ≫ _ ◁ (λ_ (𝟙_ V.carrier)).inv ≫ (α_ _ _ _).inv =
        𝟙 _ ≫ (λ_ (𝟙_ V.carrier)).inv ≫ (λ_ _).inv ▷ _
      monoidal
    · change 𝟙 _ ≫ m ⊴ᵣ 𝟙 _ ≫ (αᵣ m b b').hom = (αᵣ m b b').hom ≫ 𝟙 _ ≫ 𝟙 _ ⊵ᵣ b'
      simp
  unitality m := by
    refine Prod.ext ?_ ?_
    · change (λ_ (𝟙_ V.carrier)).inv ≫ _ ◁ 𝟙 _ ≫ (ρ_ _).hom = 𝟙 _
      monoidal
    · change 𝟙 _ ≫ m ⊴ᵣ 𝟙 _ ≫ (ρᵣ m).hom = (ρᵣ m).hom
      simp

/-- The two linear structures of `m ↦ (𝟙, m)` are compatible. -/
theorem isBilinearOver_sectionRight :
    IsBilinearOver (sectionRightLeftLinear (V := V) M) (sectionRightRightLinear M) := by
  intro a m b
  refine Prod.ext ?_ ?_
  · change 𝟙 _ ≫ (λ_ (𝟙_ V.carrier)).inv ≫ _ ◁ (λ_ _).inv =
      (λ_ (𝟙_ V.carrier)).inv ≫ (λ_ _).inv ▷ _ ≫ (α_ _ _ _).hom
    monoidal
  · change (BimoduleCategory.middleAssocIso a m b).hom ≫ 𝟙 _ ≫ a ⊴ₗ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ⊵ᵣ b ≫ (BimoduleCategory.middleAssocIso a m b).hom
    simp

end Sections

/-- A bimodule category that is a Deligne–Kelly product of vector spaces and another one is that
other category, through the functor at the line. -/
theorem isEquivalence_obj_line {A B : TensCat k} (M : BimodCatB A B) {Q : Type (u + 1)}
    [Category.{u} Q] [Preadditive Q] [Linear k Q] {T : ModuleCat.{u} k ⥤ M.carrier ⥤ Q}
    (hT : PrTensor.IsDeligneKellyProduct k T) : (T.obj (𝟙_ (ModuleCat.{u} k))).IsEquivalence := by
  obtain ⟨F, _, hF⟩ := TensBridge.exists_monoidal_vectFunctor A
  let S : ModuleCat.{u} k ⥤ M.carrier ⥤ M.carrier :=
    (show ModuleCat.{u} k ⥤ A.carrier from F) ⋙ MonoidalLeftAction.curriedAction A.carrier M.carrier
  have hS : IsCocontinuousBilinear k S :=
    ⟨fun V => M.leftAction_bilinear.1 _, fun m => hF.comp k (M.leftAction_bilinear.2 m)⟩
  let e : S.obj (ModuleCat.of k k) ≅ 𝟭 M.carrier :=
    (MonoidalLeftAction.curriedAction A.carrier M.carrier).mapIso (Functor.Monoidal.εIso F).symm ≪≫
      NatIso.ofComponents (fun m => λₗ m) fun f =>
        (MonoidalLeftAction.actionUnitIso_hom_naturality f).symm
  have := M.isLocallyPresentable
  have := (hT.isCocontinuousBilinear.1 (ModuleCat.of k k)).1
  have := (hT.isCocontinuousBilinear.1 (ModuleCat.of k k)).2.1
  have := (hT.isCocontinuousBilinear.1 (ModuleCat.of k k)).2.2
  have := fun m => (hT.isCocontinuousBilinear.2 m).1
  have := fun m => (hT.isCocontinuousBilinear.2 m).2.1
  have := fun m => (hT.isCocontinuousBilinear.2 m).2.2
  have := fun m => (hS.2 m).1
  have := fun m => (hS.2 m).2.1
  have := fun m => (hS.2 m).2.2
  obtain ⟨i⟩ := PrTensorLemmas.nonempty_comp_iso_of_unit S e T
  exact isEquivalence_of_deligneKellyProduct (PrTensorLemmas.isDeligneKellyProduct_of_unit k S hS e)
    hT (a := 𝟭 _) (isCocontinuousLinear_id k) (b := 𝟭 _) (isCocontinuousLinear_id k)
    (hT.isCocontinuousBilinear.1 _) i

section Unit

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory sectLUnitMonoidal
  sectRUnitMonoidal

variable {A B : TensCat k} {M Q : BimodCatB A B}

/-- The external product of a bimodule category with vector spaces on the right, over products
through the unit constraints, is the bimodule category. -/
theorem nonempty_equivalence_right_unit {U : TensCat.Product A (BrTensCat.vect k).toTensCat A}
    {U' : TensCat.Product B (BrTensCat.vect k).toTensCat B} (hU : IsRightUnitProduct U.functor)
    (hU' : IsRightUnitProduct U'.functor)
    (e : BimodCatB.ExternalProduct M (BimodCatB.regular (BrTensCat.vect k).toTensCat) U U' Q) :
    Nonempty (Bicategory.Equivalence M Q) := by
  obtain ⟨a, _⟩ := exists_sectLUnitIso hU
  obtain ⟨b, _⟩ := exists_sectLUnitIso hU'
  let i : e.functor.flip.obj (𝟙_ (ModuleCat.{u} k)) ≅
      sectionLeft (BrTensCat.vect k).toTensCat M ⋙ Functor.uncurry.obj e.functor :=
    NatIso.ofComponents (fun m => Iso.refl _) fun {m m'} f => (Category.comp_id _).trans
      ((Category.id_comp _).trans ((congrArg ((e.functor.map f).app _ ≫ ·)
        ((e.functor.obj m').map_id _)).trans (Category.comp_id _))).symm
  have : (e.functor.flip.obj (𝟙_ (ModuleCat.{u} k))).IsEquivalence :=
    isEquivalence_obj_line M (isDeligneKellyProduct_flip e.isDeligneKellyProduct)
  have := Functor.isEquivalence_of_iso i
  exact nonempty_equivalence_of_linear
    (PrTensor.IsCocontinuousLinear.of_iso i (e.isDeligneKellyProduct.isCocontinuousBilinear.2 _))
    (((isBilinearOver_sectionLeft M).comp (isBilinearOver_external e)).ofIso a b)

/-- The external product of a bimodule category with vector spaces on the left, over products
through the unit constraints, is the bimodule category. -/
theorem nonempty_equivalence_left_unit {U : TensCat.Product (BrTensCat.vect k).toTensCat A A}
    {U' : TensCat.Product (BrTensCat.vect k).toTensCat B B} (hU : IsLeftUnitProduct U.functor)
    (hU' : IsLeftUnitProduct U'.functor)
    (e : BimodCatB.ExternalProduct (BimodCatB.regular (BrTensCat.vect k).toTensCat) M U U' Q) :
    Nonempty (Bicategory.Equivalence M Q) := by
  obtain ⟨a, _⟩ := exists_sectRUnitIso hU
  obtain ⟨b, _⟩ := exists_sectRUnitIso hU'
  let i : e.functor.obj (𝟙_ (ModuleCat.{u} k)) ≅
      sectionRight (BrTensCat.vect k).toTensCat M ⋙ Functor.uncurry.obj e.functor :=
    NatIso.ofComponents (fun m => Iso.refl _) fun {m m'} f => (Category.comp_id _).trans
      ((Category.id_comp _).trans ((congrArg (fun t => NatTrans.app t m ≫ _)
        (e.functor.map_id _)).trans (Category.id_comp _))).symm
  have : (e.functor.obj (𝟙_ (ModuleCat.{u} k))).IsEquivalence :=
    isEquivalence_obj_line M e.isDeligneKellyProduct
  have := Functor.isEquivalence_of_iso i
  exact nonempty_equivalence_of_linear
    (PrTensor.IsCocontinuousLinear.of_iso i (e.isDeligneKellyProduct.isCocontinuousBilinear.1 _))
    (((isBilinearOver_sectionRight M).comp (isBilinearOver_external e)).ofIso a b)

end Unit

end Published3.Links.TensDuals
