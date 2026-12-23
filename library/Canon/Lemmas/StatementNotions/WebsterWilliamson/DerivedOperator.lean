import Canon.Lemmas.LanglandsSatake.DerivedCategory.ExactBifunctor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSquare
import Mathlib.CategoryTheory.SingleObj

/-!
# Operators on the values of right derived functors

Let `U` and `V` be exact functors with an isomorphism between `F' ⋙ V` and `U ⋙ F`. An endomorphism
`σ` of `V` gives operators on the values of `F' ⋙ V`. If these are the composites of `η : F ⟶ P ⋙ F`
and `s : U ⋙ P ⟶ U` for an exact functor `P`, the same holds for the right derived functors.

## Main results

* `StatementNotions.WebsterWilliamson.mapDerivedPlusComp_app_Qh`: composites of exact functors on the
  class of a complex.
* `StatementNotions.WebsterWilliamson.mapDerivedPlus_comp_derivedSquareIso`: the operators on the
  values of right derived functors.
-/

open CategoryTheory Limits DerivedCategory WebsterWilliamson

noncomputable section

namespace StatementNotions.WebsterWilliamson

section Exact

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] (F : A ⥤ B)
  (G : B ⥤ C) [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- An exact functor on bounded below derived categories, on the class of a complex. -/
theorem ι_map_mapDerivedPlusFactors_quotient (K : CochainComplex A ℤ)
    (hK : HomotopyCategory.plus A ((HomotopyCategory.quotient _ _).obj K)) :
    DerivedCategory.Plus.ι.map (F.mapDerivedPlusFactors.hom.app ⟨_, hK⟩) =
      F.mapDerivedCategoryFactors.hom.app K := by
  have aux {X Z : DerivedCategory B} {e : X ⟶ X} (he : e = 𝟙 X) (a : X ⟶ Z) {f : Z ⟶ Z}
      (hf : f = 𝟙 Z) : e ≫ a ≫ 𝟙 Z ≫ f = a := by simp [he, hf]
  exact (ι_map_mapDerivedPlusFactors F ⟨_, hK⟩).trans
    ((F.mapDerivedCategoryFactorsh_hom_app K).trans
      (aux (F.mapDerivedCategory.map_id _) _ (Qh.map_id _)))

/-- An endomorphism of an exact functor commutes with cohomology. -/
theorem map_mapDerivedPlus_comp_homologyIso (σ : F ⟶ F) (r : ℤ) (M : DerivedCategory.Plus A) :
    (DerivedCategory.Plus.homologyFunctor B r).map ((NatTrans.mapDerivedPlus σ).app M) ≫
        (F.mapDerivedPlusHomologyIso r).hom.app M =
      (F.mapDerivedPlusHomologyIso r).hom.app M ≫
        σ.app ((DerivedCategory.Plus.homologyFunctor A r).obj M) := by
  let E : SingleObj (End F) ⥤ A ⥤ B := SingleObj.functor (MonoidHom.id _)
  have (c : SingleObj (End F)) : (E.obj c).Additive := inferInstanceAs F.Additive
  have (c : SingleObj (End F)) : PreservesFiniteLimits (E.obj c) :=
    inferInstanceAs (PreservesFiniteLimits F)
  have (c : SingleObj (End F)) : PreservesFiniteColimits (E.obj c) :=
    inferInstanceAs (PreservesFiniteColimits F)
  exact (congrArg (· ≫ _) (congrArg (homologyFunctor B r).map
    (NatTrans.ι_map_mapDerivedPlus_app σ M))).trans
      (LanglandsSatake.mapDerivedHomologyIso_hom_naturality E (c := SingleObj.star _)
        (d := SingleObj.star _) σ r M.obj)

variable [PreservesFiniteLimits (F ⋙ G)] [PreservesFiniteColimits (F ⋙ G)]

/-- The composite of exact functors on derived categories, on the class of a complex. -/
theorem mapDerivedComp_app_Q (K : CochainComplex A ℤ) :
    (F.mapDerivedComp G).inv.app (Q.obj K) ≫ (F ⋙ G).mapDerivedCategoryFactors.hom.app K =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex _).obj K) := by
  simp only [Functor.mapDerivedComp, Localization.liftNatIso_inv, Iso.refl_inv,
    Localization.liftNatTrans_app, Localization.Lifting.iso, Iso.trans_hom]
  have aux {X Y Z W : DerivedCategory C} (a : X ⟶ Y) (b : Y ⟶ Z) {e : Z ⟶ Z} (he : e = 𝟙 Z)
      (d : W ≅ Z) : ((𝟙 X ≫ a ≫ 𝟙 Y ≫ b ≫ 𝟙 Z ≫ e) ≫ 𝟙 Z ≫ d.inv) ≫ d.hom = a ≫ b := by simp [he]
  exact aux _ _ (DerivedCategory.Q.map_id _) ((F ⋙ G).mapDerivedCategoryFactors.app K)

/-- The composite of exact functors on bounded below derived categories, on the class of a
complex. -/
theorem mapDerivedPlusComp_app_Qh (K : HomotopyCategory.Plus A) :
    (F.mapDerivedPlusComp G).inv.app (Plus.Qh.obj K) ≫ (F ⋙ G).mapDerivedPlusFactors.hom.app K =
      G.mapDerivedPlus.map (F.mapDerivedPlusFactors.hom.app K) ≫
        G.mapDerivedPlusFactors.hom.app (F.mapHomotopyCategoryPlus.obj K) := by
  obtain ⟨K, hK⟩ := K
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  refine DerivedCategory.Plus.ι.map_injective ?_
  have h₁ := ι_map_mapDerivedPlusFactors_quotient F K hK
  have h₂ := ι_map_mapDerivedPlusFactors_quotient G ((F.mapHomologicalComplex _).obj K)
    (F.mapHomotopyCategoryPlus.obj ⟨_, hK⟩).property
  have h₃ := ι_map_mapDerivedPlusFactors_quotient (F ⋙ G) K hK
  have h₄ : DerivedCategory.Plus.ι.map ((F.mapDerivedPlusComp G).inv.app (Plus.Qh.obj ⟨_, hK⟩)) =
      (F.mapDerivedComp G).inv.app (Q.obj K) :=
    ((TStructure.t (C := C)).plus.fullyFaithfulι.map_preimage _).trans (Category.id_comp _)
  exact (congrArg₂ (· ≫ ·) h₄ h₃).trans ((mapDerivedComp_app_Q F G K).trans
    (congrArg₂ (· ≫ ·) (congrArg G.mapDerivedCategory.map h₁.symm) h₂.symm))

end Exact

section Operator

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] [Abelian A]
  [Abelian B] [Abelian A'] [Abelian B'] {F : A ⥤ B} [F.Additive] {P : A ⥤ A} [P.Additive]

/-- A map from a functor to its composite with `P`, on bounded below complexes up to homotopy. -/
def homotopyPrecomp (η : F ⟶ P ⋙ F) :
    F.mapHomotopyCategoryPlus ⟶ P.mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus where
  app K := (homotopyMap η).app K
  naturality K L f := by
    obtain ⟨f, rfl⟩ := ObjectProperty.homMk_surjective f
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map_surjective f
    exact (homotopyMap η).naturality (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map f))

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory A']
  [HasDerivedCategory B'] [EnoughInjectives A] [EnoughInjectives A'] [PreservesFiniteLimits P]
  [PreservesFiniteColimits P]

/-- A map from a functor to its composite with an exact functor, on right derived functors. -/
def derivedPrecomp (η : F ⟶ P ⋙ F) :
    F.rightDerivedFunctorPlus ⟶ P.mapDerivedPlus ⋙ F.rightDerivedFunctorPlus :=
  Functor.rightDerivedDesc _ F.rightDerivedFunctorPlusUnit (HomotopyCategory.Plus.quasiIso A) _
    (Functor.whiskerRight (homotopyPrecomp η) Plus.Qh ≫
      Functor.whiskerLeft P.mapHomotopyCategoryPlus F.rightDerivedFunctorPlusUnit ≫
      Functor.whiskerRight P.mapDerivedPlusFactors.inv F.rightDerivedFunctorPlus)

/-- The map to the composite with an exact functor, on the class of a complex. -/
theorem derivedPrecomp_app_Qh (η : F ⟶ P ⋙ F) (K : HomotopyCategory.Plus A) :
    F.rightDerivedFunctorPlusUnit.app K ≫ (derivedPrecomp η).app (Plus.Qh.obj K) =
      Plus.Qh.map ((homotopyPrecomp η).app K) ≫
        F.rightDerivedFunctorPlusUnit.app (P.mapHomotopyCategoryPlus.obj K) ≫
          F.rightDerivedFunctorPlus.map (P.mapDerivedPlusFactors.inv.app K) :=
  Functor.rightDerived_fac_app ..

/-- If operators on the values of a functor are composites of `η` and `s`, so are those on the
values of its right derived functor. -/
theorem mapDerivedPlus_comp_derivedSquareIso (U : A' ⥤ A) (V : B' ⥤ B) [U.Additive] [V.Additive]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U] [PreservesFiniteLimits V]
    [PreservesFiniteColimits V] [U.PreservesInjectiveObjects] [PreservesFiniteLimits (U ⋙ P)]
    [PreservesFiniteColimits (U ⋙ P)] {F' : A' ⥤ B'} [F'.Additive] (i : F' ⋙ V ≅ U ⋙ F)
    (η : F ⟶ P ⋙ F) (s : U ⋙ P ⟶ U) (σ : V ⟶ V)
    (h : ∀ K, σ.app (F'.obj K) ≫ i.hom.app K =
      i.hom.app K ≫ η.app (U.obj K) ≫ F.map (s.app K)) (E : DerivedCategory.Plus A') :
    (NatTrans.mapDerivedPlus σ).app (F'.rightDerivedFunctorPlus.obj E) ≫
        (derivedSquareIso U V i).hom.app E =
      (derivedSquareIso U V i).hom.app E ≫ (derivedPrecomp η).app (U.mapDerivedPlus.obj E) ≫
        F.rightDerivedFunctorPlus.map
          (((U.mapDerivedPlusComp P).inv ≫ NatTrans.mapDerivedPlus s).app E) := by
  let α := Functor.whiskerLeft F'.rightDerivedFunctorPlus (NatTrans.mapDerivedPlus σ) ≫
    (derivedSquareIso U V i).hom
  let β := (derivedSquareIso U V i).hom ≫
    Functor.whiskerLeft U.mapDerivedPlus (derivedPrecomp η) ≫
      Functor.whiskerRight ((U.mapDerivedPlusComp P).inv ≫ NatTrans.mapDerivedPlus s)
        F.rightDerivedFunctorPlus
  suffices α = β from congr_app this E
  refine ((Functor.whiskeringLeft _ _ _).obj (Plus.modelFunctor A')).map_injective ?_
  refine NatTrans.ext (funext fun L ↦ ?_)
  let K := (InjectiveObject.ι A').mapHomotopyCategoryPlus.obj L
  let t : P.mapHomotopyCategoryPlus.obj (U.mapHomotopyCategoryPlus.obj K) ⟶
    U.mapHomotopyCategoryPlus.obj K := (homotopyMap s).app K
  have h₁ := map_unit_derivedSquareIso U V i L
  have h₂ := (NatTrans.mapDerivedPlus σ).naturality (F'.rightDerivedFunctorPlusUnit.app K)
  have h₃ := mapDerivedPlus_app_Qh σ (F'.mapHomotopyCategoryPlus.obj K)
  have h₄ := (derivedPrecomp η).naturality (U.mapDerivedPlusFactors.inv.app K)
  have h₅ := derivedPrecomp_app_Qh η (U.mapHomotopyCategoryPlus.obj K)
  have h₆ : P.mapDerivedPlusFactors.inv.app (U.mapHomotopyCategoryPlus.obj K) ≫
      P.mapDerivedPlus.map (U.mapDerivedPlusFactors.inv.app K) ≫
        ((U.mapDerivedPlusComp P).inv ≫ NatTrans.mapDerivedPlus s).app (Plus.Qh.obj K) =
      Plus.Qh.map t ≫ U.mapDerivedPlusFactors.inv.app K := by
    have key {X Y Z W T Q : DerivedCategory.Plus A} (p : X ≅ Y) (a : Z ≅ X) {c : Z ⟶ W}
        {d : W ⟶ T} (u : T ≅ Q) {e : W ⟶ Y} {f : Y ⟶ Q} (h₁ : c ≫ e = a.hom ≫ p.hom)
        (h₂ : d ≫ u.hom = e ≫ f) : p.inv ≫ a.inv ≫ c ≫ d = f ≫ u.inv := by
      rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, Category.assoc, h₂, reassoc_of% h₁,
        Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
    exact key (P.mapDerivedPlusFactors.app _)
      (P.mapDerivedPlus.mapIso (U.mapDerivedPlusFactors.app K)) (U.mapDerivedPlusFactors.app K)
      (mapDerivedPlusComp_app_Qh U P K) (mapDerivedPlus_app_Qh s K)
  have h₇ := F.rightDerivedFunctorPlusUnit.naturality t
  have h₈ : (homotopyMap σ).app (F'.mapHomotopyCategoryPlus.obj K) ≫ (homotopySquare i.hom).app K =
      (homotopySquare i.hom).app K ≫ (homotopyPrecomp η).app (U.mapHomotopyCategoryPlus.obj K) ≫
        F.mapHomotopyCategoryPlus.map t :=
    ObjectProperty.hom_ext _ (congrArg (HomotopyCategory.quotient B (ComplexShape.up ℤ)).map
      (HomologicalComplex.hom_ext _ _ fun n ↦ h (K.obj.as.X n)))
  have key {X Y Z T Q R W S N M : DerivedCategory.Plus B} {u : X ⟶ Y} {σ' : Y ⟶ Y} {q : Y ⟶ Z}
      {σ'' : X ⟶ X} {v : X ⟶ T} {b : T ⟶ T} {a : T ⟶ Q} {n : Q ⟶ R} {m : R ⟶ Z} {θ : Z ⟶ W}
      {c : W ⟶ Z} {θ' : R ⟶ S} {m' : S ⟶ W} {e : Q ⟶ N} {n' : N ⟶ M} {p : M ⟶ S} {g : M ⟶ R}
      {f : N ⟶ Q} (hu : IsIso u) (h₁ : u ≫ q = v ≫ a ≫ n ≫ m) (h₂ : u ≫ σ' = σ'' ≫ u)
      (h₃ : σ'' ≫ v = v ≫ b) (h₄ : m ≫ θ = θ' ≫ m') (h₅ : n ≫ θ' = e ≫ n' ≫ p)
      (h₆ : p ≫ m' ≫ c = g ≫ m) (h₇ : f ≫ n = n' ≫ g) (h₈ : b ≫ a = a ≫ e ≫ f) :
      σ' ≫ q = q ≫ θ ≫ c := by
    rw [← cancel_epi u, reassoc_of% h₂, h₁, reassoc_of% h₃, reassoc_of% h₈, reassoc_of% h₁,
      reassoc_of% h₄, reassoc_of% h₅, h₆, reassoc_of% h₇]
  have h₆ := congrArg F.rightDerivedFunctorPlus.map h₆
  have h₈ := congrArg Plus.Qh.map h₈
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h₆ h₈
  exact key ((@asIso _ _ _ _ _ (isIso_whisker_unit V F')).app L).isIso_hom h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈

end Operator

end StatementNotions.WebsterWilliamson
