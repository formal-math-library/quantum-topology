import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedOperator

/-!
# Exact functors on objects in degree zero

An exact functor on derived categories takes an object in degree zero to its value in degree zero.
This is compatible with natural transformations and with composites.

## Main results

* `StatementNotions.WebsterWilliamson.singlePlusIso`: the value on an object in degree zero.
* `StatementNotions.WebsterWilliamson.mapDerivedPlus_app_comp_singlePlusIso`: for transformations.
* `StatementNotions.WebsterWilliamson.mapDerivedPlusComp_inv_comp_singlePlusIso`: for composites.
* `StatementNotions.WebsterWilliamson.exists_mapDerivedPlus_single_iso`: an isomorphism between values
  of exact functors that is compatible with transformations is so on derived categories.
-/

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C]

section Complexes

variable (F : A ⥤ B) [F.Additive] (V : A)

/-- An additive functor on the complex with one object in degree zero. -/
def singleComplexIso : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj V) ≅
    (HomologicalComplex.single B (ComplexShape.up ℤ) 0).obj (F.obj V) :=
  (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app V

/-- The value on the complex with one object in degree zero, in degree zero. -/
theorem singleComplexIso_hom_f : (singleComplexIso F V).hom.f 0 =
    F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 V).hom ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj V)).inv :=
  HomologicalComplex.singleMapHomologicalComplex_hom_app_self ..

variable {F} in
/-- The value on an object in degree zero is natural in the functor. -/
theorem map_comp_singleComplexIso {G : A ⥤ B} [G.Additive] (α : F ⟶ G) :
    (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app _ ≫ (singleComplexIso G V).hom =
      (singleComplexIso F V).hom ≫
        (HomologicalComplex.single B (ComplexShape.up ℤ) 0).map (α.app V) := by
  refine HomologicalComplex.to_single_hom_ext ?_
  have key {X Y Z W T U : B} {a : X ⟶ Y} {p : Y ⟶ Z} (q : Z ⟶ W) {f : X ⟶ T} (e : U ≅ T)
      {b : T ⟶ Z} (h : f ≫ b = a ≫ p) : a ≫ p ≫ q = (f ≫ e.inv) ≫ e.hom ≫ b ≫ q := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h]
  exact (congrArg (_ ≫ ·) (singleComplexIso_hom_f G V)).trans
    ((key _ _ (α.naturality (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 V).hom)).trans
      (congrArg₂ (· ≫ ·) (singleComplexIso_hom_f F V)
        (HomologicalComplex.single_map_f_self ..)).symm)

/-- The value of a composite of functors on an object in degree zero. -/
theorem map_singleComplexIso_comp (G : B ⥤ C) [G.Additive] :
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (singleComplexIso F V).hom ≫
      (singleComplexIso G (F.obj V)).hom = (singleComplexIso (F ⋙ G) V).hom := by
  refine HomologicalComplex.to_single_hom_ext ?_
  have key {X Z W : B} {T : C} (f : X ⟶ Z) (e : W ≅ Z) (b : G.obj Z ⟶ T) :
      G.map (f ≫ e.inv) ≫ G.map e.hom ≫ b = G.map f ≫ b := by
    rw [← G.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (congrArg₂ (· ≫ ·) (congrArg G.map (singleComplexIso_hom_f F V))
    (singleComplexIso_hom_f G (F.obj V))).trans
      ((key _ _ _).trans (singleComplexIso_hom_f (F ⋙ G) V).symm)

end Complexes

section Derived

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] (F : A ⥤ B)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor on objects in degree zero. -/
def singlePlusIso :
    Plus.singleFunctor A 0 ⋙ F.mapDerivedPlus ≅ F ⋙ Plus.singleFunctor B 0 :=
  ((TStructure.t (C := B)).plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (F.mapDerivedCategorySingleFunctor 0)

variable (V : A)

/-- The value of an exact functor on an object in degree zero, on complexes. -/
theorem ι_map_singlePlusIso : Plus.ι.map ((singlePlusIso F).hom.app V) =
    F.mapDerivedCategoryFactors.hom.app
        ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj V) ≫
      Q.map (singleComplexIso F V).hom :=
  ((TStructure.t (C := B)).plus.fullyFaithfulι.map_preimage _).trans
    ((Iso.inv_comp_eq (F.mapDerivedCategoryFactors.app _)).1
      (F.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app V))

variable {F} in
/-- The value of an exact functor on an object in degree zero is natural in the functor. -/
theorem mapDerivedPlus_app_comp_singlePlusIso {G : A ⥤ B} [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (α : F ⟶ G) :
    (NatTrans.mapDerivedPlus α).app ((Plus.singleFunctor A 0).obj V) ≫
        (singlePlusIso G).hom.app V =
      (singlePlusIso F).hom.app V ≫ (Plus.singleFunctor B 0).map (α.app V) := by
  refine Plus.ι.map_injective ?_
  have h := congrArg Q.map (map_comp_singleComplexIso V α)
  have key {X Y Z T U W : DerivedCategory B} {f : X ⟶ Y} {a : Y ⟶ Z} (g : T ≅ Z) {b : Z ⟶ U}
      {c : Y ⟶ W} {d : W ⟶ U} (h : a ≫ b = c ≫ d) :
      (f ≫ a ≫ g.inv) ≫ g.hom ≫ b = (f ≫ c) ≫ d := by simp [h]
  rw [Q.map_comp, Q.map_comp] at h
  exact (congrArg₂ (· ≫ ·) ((NatTrans.ι_map_mapDerivedPlus_app α _).trans
    (NatTrans.mapDerived_app α _)) (ι_map_singlePlusIso G V)).trans
      ((key (G.mapDerivedCategoryFactors.app _) h).trans
        (congrArg (· ≫ _) (ι_map_singlePlusIso F V)).symm)

/-- The value of a composite of exact functors on an object in degree zero. -/
theorem mapDerivedPlusComp_inv_comp_singlePlusIso (G : B ⥤ C) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] [PreservesFiniteLimits (F ⋙ G)]
    [PreservesFiniteColimits (F ⋙ G)] :
    (F.mapDerivedPlusComp G).inv.app ((Plus.singleFunctor A 0).obj V) ≫
        (singlePlusIso (F ⋙ G)).hom.app V =
      G.mapDerivedPlus.map ((singlePlusIso F).hom.app V) ≫
        (singlePlusIso G).hom.app (F.obj V) := by
  refine Plus.ι.map_injective ?_
  let S := (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj V
  have h₁ := mapDerivedComp_app_Q F G S
  have h₂ := congrArg Q.map (map_singleComplexIso_comp F V G)
  have h₃ := G.mapDerivedCategoryFactors.hom.naturality (singleComplexIso F V).hom
  have h₄ : Plus.ι.map ((F.mapDerivedPlusComp G).inv.app ((Plus.singleFunctor A 0).obj V)) =
      (F.mapDerivedComp G).inv.app (Q.obj S) :=
    ((TStructure.t (C := C)).plus.fullyFaithfulι.map_preimage _).trans (Category.id_comp _)
  have h₅ := (congrArg G.mapDerivedCategory.map (ι_map_singlePlusIso F V)).trans
    (G.mapDerivedCategory.map_comp _ _)
  have key {X Y Z T U W E : DerivedCategory C} {c : X ⟶ Y} {f : Y ⟶ Z} {q : Z ⟶ T} {g : X ⟶ U}
      {g' : U ⟶ Z} {b : Z ⟶ W} {d : W ⟶ T} {e : U ⟶ E} {k : E ⟶ W} (h₁ : c ≫ f = g ≫ g')
      (h₂ : b ≫ d = q) (h₃ : e ≫ k = g' ≫ b) : c ≫ f ≫ q = (g ≫ e) ≫ k ≫ d := by
    rw [reassoc_of% h₁, ← h₂, Category.assoc, reassoc_of% h₃]
  rw [Q.map_comp] at h₂
  exact (congrArg₂ (· ≫ ·) h₄ (ι_map_singlePlusIso (F ⋙ G) V)).trans ((key h₁ h₂ h₃).trans
    (congrArg₂ (· ≫ ·) h₅ (ι_map_singlePlusIso G (F.obj V))).symm)

end Derived

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

section

variable {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [PreservesFiniteLimits (F ⋙ G)] [PreservesFiniteColimits (F ⋙ G)]

/-- A transformation from a composite of exact functors, on an object in degree zero. -/
theorem mapDerivedPlusComp_inv_comp_mapDerivedPlus (α : F ⋙ G ⟶ H) (V : A) :
    ((F.mapDerivedPlusComp G).inv ≫ NatTrans.mapDerivedPlus α).app
        ((Plus.singleFunctor A 0).obj V) ≫ (singlePlusIso H).hom.app V =
      G.mapDerivedPlus.map ((singlePlusIso F).hom.app V) ≫
        (singlePlusIso G).hom.app (F.obj V) ≫ (Plus.singleFunctor C 0).map (α.app V) := by
  have key {X Y Z T W U : DerivedCategory.Plus C} {a : X ⟶ Y} {b : Y ⟶ Z} {c : Z ⟶ T} {d : Y ⟶ W}
      {e : W ⟶ T} {f : X ⟶ U} {g : U ⟶ W} (h₁ : b ≫ c = d ≫ e) (h₂ : a ≫ d = f ≫ g) :
      (a ≫ b) ≫ c = f ≫ g ≫ e := by
    rw [Category.assoc, h₁, reassoc_of% h₂]
  exact key (mapDerivedPlus_app_comp_singlePlusIso V α)
    (mapDerivedPlusComp_inv_comp_singlePlusIso F V G)

end

variable {U : A ⥤ B} {T : C ⥤ B} {Φ : B ⥤ B} [U.Additive] [T.Additive] [Φ.Additive]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  [PreservesFiniteLimits (U ⋙ Φ)] [PreservesFiniteColimits (U ⋙ Φ)]
  [PreservesFiniteLimits (T ⋙ Φ)] [PreservesFiniteColimits (T ⋙ Φ)]

/-- An isomorphism between values of two exact functors that is compatible with transformations is
so on derived categories. -/
theorem exists_mapDerivedPlus_single_iso (α : U ⋙ Φ ⟶ U) (β : T ⋙ Φ ⟶ T) {V : A} {W : C}
    (t : U.obj V ≅ T.obj W) (h : α.app V ≫ t.hom = Φ.map t.hom ≫ β.app W) :
    ∃ c : U.mapDerivedPlus.obj ((Plus.singleFunctor A 0).obj V) ≅
        T.mapDerivedPlus.obj ((Plus.singleFunctor C 0).obj W),
      ((U.mapDerivedPlusComp Φ).inv ≫ NatTrans.mapDerivedPlus α).app _ ≫ c.hom =
        Φ.mapDerivedPlus.map c.hom ≫
          ((T.mapDerivedPlusComp Φ).inv ≫ NatTrans.mapDerivedPlus β).app _ := by
  refine ⟨(singlePlusIso U).app V ≪≫ (Plus.singleFunctor B 0).mapIso t ≪≫
    ((singlePlusIso T).app W).symm, ?_⟩
  have h₁ := mapDerivedPlusComp_inv_comp_mapDerivedPlus α V
  have h₂ := mapDerivedPlusComp_inv_comp_mapDerivedPlus β W
  have h₃ := (singlePlusIso Φ).hom.naturality t.hom
  have h₄ := congrArg (Plus.singleFunctor B 0).map h
  rw [Functor.map_comp, Functor.map_comp] at h₄
  have key (Ψ : Plus B ⥤ Plus B) {X Y Z E Y' Z' : Plus B} (e₁ : X ≅ Y) (s : Y ⟶ Z)
      (e₂ : E ≅ Z) {a : Ψ.obj X ⟶ X} {b : Ψ.obj E ⟶ E} {σ : Ψ.obj Y ⟶ Y'} {τ : Ψ.obj Z ⟶ Z'}
      {p : Y' ⟶ Z'} {f : Y' ⟶ Y} {g : Z' ⟶ Z} (h₁ : a ≫ e₁.hom = Ψ.map e₁.hom ≫ σ ≫ f)
      (h₂ : b ≫ e₂.hom = Ψ.map e₂.hom ≫ τ ≫ g) (h₃ : Ψ.map s ≫ τ = σ ≫ p) (h₄ : f ≫ s = p ≫ g) :
      a ≫ e₁.hom ≫ s ≫ e₂.inv = Ψ.map (e₁.hom ≫ s ≫ e₂.inv) ≫ b := by
    have h₅ : Ψ.map e₂.inv ≫ Ψ.map e₂.hom = 𝟙 _ := by rw [← Ψ.map_comp, e₂.inv_hom_id, Ψ.map_id]
    simp [← cancel_mono e₂.hom, reassoc_of% h₁, h₂, h₄, ← reassoc_of% h₃, reassoc_of% h₅]
  exact key Φ.mapDerivedPlus ((singlePlusIso U).app V) _ ((singlePlusIso T).app W) h₁ h₂ h₃ h₄

end StatementNotions.WebsterWilliamson
