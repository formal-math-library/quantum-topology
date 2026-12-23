import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedMapComparison
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Right derived functors and exact functors

Exact functors `U` and `V` with an isomorphism between `F' ⋙ V` and `U ⋙ F` commute in the same way
with the right derived functors of `F'` and `F`, if `U` preserves injective objects.

## Main results

* `StatementNotions.WebsterWilliamson.derivedSquareIso`: the isomorphism.
* `StatementNotions.WebsterWilliamson.derivedSquareIso_naturality`: it is natural in the functors.
* `StatementNotions.WebsterWilliamson.derivedSquareIso_id`: it is the identity for identities.
-/

open CategoryTheory Limits DerivedCategory WebsterWilliamson

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] [Abelian A]
  [Abelian B] [Abelian A'] [Abelian B']

section Complexes

variable {U : A' ⥤ A} {V : B' ⥤ B} [U.Additive] [V.Additive] {F' : A' ⥤ B'} {F : A ⥤ B}
  [F'.Additive] [F.Additive]

/-- Additive functors that commute do so on bounded below complexes up to homotopy. -/
def homotopySquare (i : F' ⋙ V ⟶ U ⋙ F) :
    F'.mapHomotopyCategoryPlus ⋙ V.mapHomotopyCategoryPlus ⟶
      U.mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus where
  app K := (homotopyMap i).app K
  naturality K L f := by
    obtain ⟨f, rfl⟩ := ObjectProperty.homMk_surjective f
    obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map_surjective f
    exact (homotopyMap i).naturality (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map g))

/-- For isomorphic functors the square is an isomorphism. -/
theorem isIso_homotopySquare (i : F' ⋙ V ≅ U ⋙ F) : IsIso (homotopySquare i.hom) :=
  have (K : HomotopyCategory.Plus A') : IsIso ((homotopySquare i.hom).app K) :=
    ⟨(homotopyMap i.inv).app K,
      ObjectProperty.hom_ext _ (((congr_app (NatTrans.mapHomotopyCategory_comp _ i.hom i.inv)
        K.obj).symm.trans (by rw [i.hom_inv_id, NatTrans.mapHomotopyCategory_id]; rfl))),
      ObjectProperty.hom_ext _ (((congr_app (NatTrans.mapHomotopyCategory_comp _ i.inv i.hom)
        K.obj).symm.trans (by rw [i.inv_hom_id, NatTrans.mapHomotopyCategory_id]; rfl)))⟩
  NatIso.isIso_of_isIso_app _

/-- The square of complexes is natural in the functors. -/
theorem homotopySquare_naturality {G' : A' ⥤ B'} {G : A ⥤ B} [G'.Additive] [G.Additive]
    {i : F' ⋙ V ⟶ U ⋙ F} {j : G' ⋙ V ⟶ U ⋙ G} {τ' : F' ⟶ G'} {τ : F ⟶ G}
    (h : Functor.whiskerRight τ' V ≫ j = i ≫ Functor.whiskerLeft U τ)
    (K : HomotopyCategory.Plus A') :
    V.mapHomotopyCategoryPlus.map ((homotopyMap τ').app K) ≫ (homotopySquare j).app K =
      (homotopySquare i).app K ≫ (homotopyMap τ).app (U.mapHomotopyCategoryPlus.obj K) :=
  ObjectProperty.hom_ext _ (congrArg (HomotopyCategory.quotient B (ComplexShape.up ℤ)).map
    (HomologicalComplex.hom_ext _ _ fun n ↦ congr_app h (K.obj.as.X n)))

end Complexes

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory A']
  [HasDerivedCategory B'] [EnoughInjectives A] [EnoughInjectives A'] (U : A' ⥤ A) (V : B' ⥤ B)
  [U.Additive] [V.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits V] [PreservesFiniteColimits V]

section Unit

variable {F' : A' ⥤ B'} {F : A ⥤ B} [F'.Additive] [F.Additive]

/-- The map from `V F'` on complexes to the derived functor of `F` after `U`. -/
def squareUnit (i : F' ⋙ V ⟶ U ⋙ F) :
    F'.mapHomotopyCategoryPlus ⋙ Plus.Qh ⋙ V.mapDerivedPlus ⟶
      Plus.Qh ⋙ U.mapDerivedPlus ⋙ F.rightDerivedFunctorPlus :=
  Functor.whiskerLeft F'.mapHomotopyCategoryPlus V.mapDerivedPlusFactors.hom ≫
    Functor.whiskerRight (homotopySquare i) Plus.Qh ≫
    Functor.whiskerLeft U.mapHomotopyCategoryPlus F.rightDerivedFunctorPlusUnit ≫
    Functor.whiskerRight U.mapDerivedPlusFactors.inv F.rightDerivedFunctorPlus

omit [EnoughInjectives A'] in
/-- The map from `V F'` on complexes is natural in the functors. -/
theorem squareUnit_naturality {G' : A' ⥤ B'} {G : A ⥤ B} [G'.Additive] [G.Additive]
    {i : F' ⋙ V ⟶ U ⋙ F} {j : G' ⋙ V ⟶ U ⋙ G} {τ' : F' ⟶ G'} {τ : F ⟶ G}
    (h : Functor.whiskerRight τ' V ≫ j = i ≫ Functor.whiskerLeft U τ)
    (K : HomotopyCategory.Plus A') :
    V.mapDerivedPlus.map (Plus.Qh.map ((homotopyMap τ').app K)) ≫ (squareUnit U V j).app K =
      (squareUnit U V i).app K ≫ (derivedMap τ).app (U.mapDerivedPlus.obj (Plus.Qh.obj K)) := by
  have h₁ := V.mapDerivedPlusFactors.hom.naturality ((homotopyMap τ').app K)
  have h₂ := congrArg Plus.Qh.map (homotopySquare_naturality h K)
  have h₃ := derivedMap_app_Qh τ (U.mapHomotopyCategoryPlus.obj K)
  have h₄ := (derivedMap τ).naturality (U.mapDerivedPlusFactors.inv.app K)
  dsimp [squareUnit] at h₁ h₂ h₃ h₄ ⊢
  simp only [Functor.map_comp] at h₂
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, ← reassoc_of% h₃, h₄]

omit [EnoughInjectives A] in
/-- On complexes of injectives `V F'` is the derived functor of `F'` followed by `V`. -/
theorem isIso_whisker_unit (F' : A' ⥤ B') [F'.Additive] :
    IsIso (Functor.whiskerLeft (InjectiveObject.ι A').mapHomotopyCategoryPlus
      (Functor.whiskerRight F'.rightDerivedFunctorPlusUnit V.mapDerivedPlus)) :=
  have (L : HomotopyCategory.Plus (InjectiveObject A')) :=
    F'.isIso_rightDerivedUnit_of_injective
      (K := (InjectiveObject.ι A').mapHomotopyCategoryPlus.obj L) fun n ↦ (L.obj.as.X n).property
  have (L : HomotopyCategory.Plus (InjectiveObject A')) :
      IsIso ((Functor.whiskerLeft (InjectiveObject.ι A').mapHomotopyCategoryPlus
        (Functor.whiskerRight F'.rightDerivedFunctorPlusUnit V.mapDerivedPlus)).app L) :=
    inferInstanceAs (IsIso (V.mapDerivedPlus.map _))
  NatIso.isIso_of_isIso_app _

variable [U.PreservesInjectiveObjects]

omit [EnoughInjectives A'] in
/-- On complexes of injectives `V F'` is `U` followed by the derived functor of `F`. -/
theorem isIso_whisker_squareUnit (i : F' ⋙ V ≅ U ⋙ F) :
    IsIso (Functor.whiskerLeft (InjectiveObject.ι A').mapHomotopyCategoryPlus
      (squareUnit U V i.hom)) := by
  have (L : HomotopyCategory.Plus (InjectiveObject A')) :
      IsIso ((Functor.whiskerLeft (InjectiveObject.ι A').mapHomotopyCategoryPlus
        (squareUnit U V i.hom)).app L) := by
    have h₁ := F.isIso_rightDerivedUnit_of_injective (K := U.mapHomotopyCategoryPlus.obj
      ((InjectiveObject.ι A').mapHomotopyCategoryPlus.obj L)) fun n ↦
        U.injective_obj_of_injective (L.obj.as.X n).property
    have h₂ := isIso_homotopySquare i
    dsimp only [squareUnit, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- Right derived functors commute with exact functors if the functors do. -/
def derivedSquareIso (i : F' ⋙ V ≅ U ⋙ F) :
    F'.rightDerivedFunctorPlus ⋙ V.mapDerivedPlus ≅ U.mapDerivedPlus ⋙ F.rightDerivedFunctorPlus :=
  Plus.natIsoOfModel ((@asIso _ _ _ _ _ (isIso_whisker_unit V F')).symm ≪≫
    @asIso _ _ _ _ _ (isIso_whisker_squareUnit U V i))

/-- The isomorphism of derived functors, on a complex of injectives. -/
theorem map_unit_derivedSquareIso (i : F' ⋙ V ≅ U ⋙ F)
    (L : HomotopyCategory.Plus (InjectiveObject A')) :
    V.mapDerivedPlus.map (F'.rightDerivedFunctorPlusUnit.app
        ((InjectiveObject.ι A').mapHomotopyCategoryPlus.obj L)) ≫
      (derivedSquareIso U V i).hom.app ((Plus.modelFunctor A').obj L) =
        (squareUnit U V i.hom).app ((InjectiveObject.ι A').mapHomotopyCategoryPlus.obj L) := by
  refine (congrArg (V.mapDerivedPlus.map (F'.rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι A').mapHomotopyCategoryPlus.obj L)) ≫ ·)
    (Plus.natIsoOfModel_hom_app _ L)).trans ?_
  exact (@asIso _ _ _ _ _ (isIso_whisker_unit V F')).hom_inv_id_app_assoc L _

/-- The isomorphism of derived functors is natural. -/
theorem derivedSquareIso_naturality {G' : A' ⥤ B'} {G : A ⥤ B} [G'.Additive] [G.Additive]
    (i : F' ⋙ V ≅ U ⋙ F) (j : G' ⋙ V ≅ U ⋙ G) (τ' : F' ⟶ G') (τ : F ⟶ G)
    (h : Functor.whiskerRight τ' V ≫ j.hom = i.hom ≫ Functor.whiskerLeft U τ) :
    Functor.whiskerRight (derivedMap τ') V.mapDerivedPlus ≫ (derivedSquareIso U V j).hom =
      (derivedSquareIso U V i).hom ≫ Functor.whiskerLeft U.mapDerivedPlus (derivedMap τ) := by
  refine ((Functor.whiskeringLeft _ _ _).obj (Plus.modelFunctor A')).map_injective ?_
  refine NatTrans.ext (funext fun L ↦ ?_)
  let K := (InjectiveObject.ι A').mapHomotopyCategoryPlus.obj L
  have h₁ := congrArg V.mapDerivedPlus.map (derivedMap_app_Qh τ' K)
  have h₂ := map_unit_derivedSquareIso U V i L
  have h₃ := map_unit_derivedSquareIso U V j L
  have h₄ := squareUnit_naturality U V h K
  have key {X Y Y' Z T W : DerivedCategory.Plus B} {u : X ⟶ Y} {d : Y ⟶ Y'} {c : Y' ⟶ T}
      {q : X ⟶ Z} {u' : Z ⟶ Y'} {s : Z ⟶ T} {c' : Y ⟶ W} {e : W ⟶ T} {s' : X ⟶ W} (hu : IsIso u)
      (h₁ : u ≫ d = q ≫ u') (h₂ : u ≫ c' = s') (h₃ : u' ≫ c = s) (h₄ : q ≫ s = s' ≫ e) :
      d ≫ c = c' ≫ e := by
    rw [← cancel_epi u, reassoc_of% h₁, h₃, h₄, reassoc_of% h₂]
  rw [Functor.map_comp, Functor.map_comp] at h₁
  exact key ((@asIso _ _ _ _ _ (isIso_whisker_unit V F')).app L).isIso_hom h₁ h₂ h₃ h₄

end Unit

variable [U.PreservesInjectiveObjects]

/-- For the identity the isomorphism of derived functors is the identity. -/
theorem derivedSquareIso_id (X : DerivedCategory.Plus A') :
    (derivedSquareIso U U (F' := 𝟭 A') (F := 𝟭 A) (U.leftUnitor ≪≫ U.rightUnitor.symm)).hom.app X ≫
        (rightDerivedIdIso A).hom.app (U.mapDerivedPlus.obj X) =
      U.mapDerivedPlus.map ((rightDerivedIdIso A').hom.app X) := by
  let i : 𝟭 A' ⋙ U ≅ U ⋙ 𝟭 A := U.leftUnitor ≪≫ U.rightUnitor.symm
  let α : (𝟭 A').rightDerivedFunctorPlus ⋙ U.mapDerivedPlus ⟶ U.mapDerivedPlus :=
    (derivedSquareIso U U i).hom ≫ Functor.whiskerLeft U.mapDerivedPlus (rightDerivedIdIso A).hom
  let β : (𝟭 A').rightDerivedFunctorPlus ⋙ U.mapDerivedPlus ⟶ U.mapDerivedPlus :=
    Functor.whiskerRight (rightDerivedIdIso A').hom U.mapDerivedPlus
  suffices h : α = β from congr_app h X
  refine ((Functor.whiskeringLeft _ _ _).obj (Plus.modelFunctor A')).map_injective ?_
  refine NatTrans.ext (funext fun L ↦ ?_)
  let K := (InjectiveObject.ι A').mapHomotopyCategoryPlus.obj L
  have h₁ := map_unit_derivedSquareIso U U i L
  have h₂ := congrArg U.mapDerivedPlus.map (rightDerivedIdIso_app_Qh A' L)
  have h₃ := (rightDerivedIdIso A).hom.naturality (U.mapDerivedPlusFactors.inv.app K)
  have h₄ : (𝟭 A).rightDerivedFunctorPlusUnit.app (U.mapHomotopyCategoryPlus.obj K) ≫
      (rightDerivedIdIso A).hom.app (Plus.Qh.obj (U.mapHomotopyCategoryPlus.obj K)) = 𝟙 _ := by
    obtain ⟨L', hL'⟩ := HomotopyCategory.Plus.exists_injectiveObject_model
      (K := U.mapHomotopyCategoryPlus.obj K) fun n ↦
        U.injective_obj_of_injective (L.obj.as.X n).property
    rw [← hL']
    exact rightDerivedIdIso_app_Qh A L'
  have h₅ : Plus.Qh.map ((homotopySquare i.hom).app K) = 𝟙 _ := by
    refine (congrArg Plus.Qh.map (ObjectProperty.hom_ext _ ?_)).trans (Plus.Qh.map_id _)
    refine Eq.trans (congrArg (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
      (HomologicalComplex.hom_ext _ (𝟙 ((U.mapHomologicalComplex _).obj K.obj.as)) fun n ↦ ?_))
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_id _)
    exact Category.comp_id (𝟙 (U.obj (K.obj.as.X n)))
  have key {X Y T P Q : DerivedCategory.Plus A} {a : X ⟶ Y} {c : Y ⟶ T} {r : T ⟶ X} {e : Y ⟶ X}
      {v : X ⟶ P} {q : P ⟶ P} {u : P ⟶ Q} {m : Q ⟶ T} {r' : Q ⟶ P} {w : P ⟶ X} (ha : IsIso a)
      (h₁ : a ≫ c = v ≫ q ≫ u ≫ m) (h₂ : a ≫ e = 𝟙 _) (h₃ : m ≫ r = r' ≫ w) (h₄ : u ≫ r' = 𝟙 _)
      (h₅ : q = 𝟙 _) (h₆ : v ≫ w = 𝟙 _) : c ≫ r = e := by
    rw [← cancel_epi a, reassoc_of% h₁, h₃, reassoc_of% h₄, h₅, h₂, Category.id_comp, h₆]
  exact key ((@asIso _ _ _ _ _ (isIso_whisker_unit U (𝟭 A'))).app L).isIso_hom h₁
    ((U.mapDerivedPlus.map_comp _ _).symm.trans (h₂.trans (U.mapDerivedPlus.map_id _))) h₃ h₄ h₅
    (U.mapDerivedPlusFactors.hom_inv_id_app K)

end StatementNotions.WebsterWilliamson
