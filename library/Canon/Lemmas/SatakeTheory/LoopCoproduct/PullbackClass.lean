/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.ProductFamily
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImageCoherence

/-!
# Inverse images of classes along composites

Inverse images of classes on closed subsets, along exact functors, compose as the functors do.

## Main definitions

* `SatakeTheory.IsPullbackClass`: a class is the inverse image of a class along an exact functor.

## Main results

* `SatakeTheory.derivedCompIso_hom_app_single`
* `SatakeTheory.IsPullbackClass.comp`, `SatakeTheory.IsPullbackClass.of_comp`
-/

noncomputable section

universe w₁ w₂ w₃ t₁ t₂ t₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits DerivedCategory CategoryTheory.Abelian LanglandsSatake
open StatementNotions.WebsterWilliamson

namespace SatakeTheory

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{t₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{t₂} B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasDerivedCategory.{t₃} C]
  {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C} [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- A composite along a square and a triangle. -/
theorem map_comp_eq_of_square {D E : Type*} [Category* D] [Category* E] {Γ : D ⥤ E} {X Y Y' : D}
    {W W' T T' R R' : E} (a : X ⟶ Y) {e : Y ⟶ Y'} {b : Γ.obj Y ⟶ W} {b' : Γ.obj Y' ⟶ W'} {m : W ⟶ T}
    (i : T' ≅ T) {d : T ⟶ R} {e' : W ⟶ W'} {f : W' ⟶ R'} {s : R' ⟶ R}
    (h : Γ.map e ≫ b' = b ≫ e') (h' : m ≫ d = e' ≫ f ≫ s) :
    (Γ.map a ≫ b ≫ m ≫ i.inv) ≫ i.hom ≫ d = Γ.map (a ≫ e) ≫ (b' ≫ f) ≫ s := by
  simp [h', reassoc_of% h]

/-- The composition of derived functors at an object in degree zero is that of the functors. -/
theorem derivedCompIso_hom_app_single (c : F ⋙ G ≅ H) (V : A) :
    (derivedCompIso c).hom.app ((singleFunctor A 0).obj V) ≫
        (H.mapDerivedCategorySingleFunctor 0).hom.app V =
      G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).hom.app V) ≫
        (G.mapDerivedCategorySingleFunctor 0).hom.app (F.obj V) ≫
          (singleFunctor C 0).map (c.hom.app V) := by
  let S := (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj V
  have hsingle : ∀ {X : A} (x : X ⟶ V) {Y : B} (p : Y ≅ F.obj V) {Z : C} (q : Z ≅ G.obj (F.obj V))
      {Z' : C} (q' : Z' ≅ H.obj V), c.hom.app X ≫ H.map x ≫ q'.inv =
        G.map (F.map x ≫ p.inv) ≫ (G.map p.hom ≫ q.inv) ≫ q.hom ≫ c.hom.app V ≫ q'.inv := by
    intro X x Y p Z q Z' q'
    have h := c.hom.naturality x
    simp only [Functor.comp_map] at h
    simp [← Functor.map_comp_assoc, reassoc_of% h]
  have hc : (Functor.mapHomologicalComplexCompIso c (ComplexShape.up ℤ)).hom.app S ≫
      (H.mapCochainComplexSingleFunctor 0).hom.app V =
      (G.mapHomologicalComplex _).map ((F.mapCochainComplexSingleFunctor 0).hom.app V) ≫
        (G.mapCochainComplexSingleFunctor 0).hom.app (F.obj V) ≫
          (CochainComplex.singleFunctor C 0).map (c.hom.app V) := by
    refine HomologicalComplex.to_single_hom_ext ?_
    simp [S, Functor.mapCochainComplexSingleFunctor,
      CochainComplex.singleFunctor, CochainComplex.singleFunctors]
    simp only [HomologicalComplex.single_map_f_self]
    exact hsingle _ _ _ _
  rw [mapDerivedCategorySingleFunctor_hom_app, mapDerivedCategorySingleFunctor_hom_app,
    mapDerivedCategorySingleFunctor_hom_app]
  refine (congrArg (· ≫ _) (derivedCompIso_hom_app c S)).trans ?_
  exact map_comp_eq_of_square _ (H.mapDerivedCategoryFactors.app S)
    (G.mapDerivedCategoryFactors_hom_naturality ((F.mapCochainComplexSingleFunctor 0).hom.app V))
    ((Q.map_comp _ _).symm.trans ((congrArg Q.map hc).trans
      ((Q.map_comp _ _).trans (congrArg (_ ≫ ·) (Q.map_comp _ _)))))

/-- The inverse image along an exact functor of a map out of an object of the category. -/
def pullbackClass (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {O : A} {O' : B} (ε : O' ⟶ F.obj O) {K : DerivedCategory A}
    (t : (singleFunctor A 0).obj O ⟶ K) :
    (singleFunctor B 0).obj O' ⟶ F.mapDerivedCategory.obj K :=
  (singleFunctor B 0).map ε ≫ (F.mapDerivedCategorySingleFunctor 0).inv.app O ≫
    F.mapDerivedCategory.map t

/-- Let `t : O ⟶ K` and `t' : O' ⟶ K'` be the constant sheaves on closed subsets. The class `y'` of
degree `a` on the second is the **inverse image** of the class `y` on the first: the restriction
from the inverse image of `K` to `K'` carries the inverse image of `y` to it. -/
def IsPullbackClass (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {O : A} {O' : B} (ε : O' ⟶ F.obj O) {K : DerivedCategory A} {K' : DerivedCategory B} {a : ℤ}
    (t : (singleFunctor A 0).obj O ⟶ K) (y : ShiftedHom ((singleFunctor A 0).obj O) K a)
    (t' : (singleFunctor B 0).obj O' ⟶ K') (y' : ShiftedHom ((singleFunctor B 0).obj O') K' a) :
    Prop :=
  ∃ r : F.mapDerivedCategory.obj K ⟶ K', pullbackClass F ε t ≫ r = t' ∧
    pullbackClass F ε y ≫ (F.mapDerivedCategory.commShiftIso a).hom.app K ≫ r⟦a⟧' = y'

/-- The inverse image of a class, on the inverse image of the constant sheaf. -/
theorem isPullbackClass_self {O : A} {O' : B} (ε : O' ⟶ F.obj O) {K : DerivedCategory A} {a : ℤ}
    (t : (singleFunctor A 0).obj O ⟶ K) (y : ShiftedHom ((singleFunctor A 0).obj O) K a) :
    IsPullbackClass F ε t y (pullbackClass F ε t)
      (pullbackClass F ε y ≫ (F.mapDerivedCategory.commShiftIso a).hom.app K) :=
  ⟨𝟙 _, Category.comp_id _, by simp⟩

/-- Inverse images followed by a map. -/
theorem pullbackClass_comp {O : A} {O' : B} (ε : O' ⟶ F.obj O) {K L : DerivedCategory A}
    (t : (singleFunctor A 0).obj O ⟶ K) (g : K ⟶ L) :
    pullbackClass F ε (t ≫ g) = pullbackClass F ε t ≫ F.mapDerivedCategory.map g := by
  simp only [pullbackClass, Functor.map_comp, Category.assoc]

/-- Inverse images followed by the inverse image of a class. -/
theorem pullbackClass_comp_map {O : A} {O' : B} (ε : O' ⟶ F.obj O) {K L : DerivedCategory A}
    {K' : DerivedCategory B} {a : ℤ} (t : (singleFunctor A 0).obj O ⟶ K) (x : ShiftedHom K L a)
    (r : F.mapDerivedCategory.obj L ⟶ K') :
    pullbackClass F ε t ≫ x.map F.mapDerivedCategory ≫ r⟦a⟧' =
      pullbackClass F ε (t ≫ x) ≫ (F.mapDerivedCategory.commShiftIso a).hom.app L ≫ r⟦a⟧' := by
  rw [pullbackClass_comp]
  simp only [ShiftedHom.map, Category.assoc]

variable {O : A} {O' : B} {O'' : C} {ε : O' ⟶ F.obj O} {ε' : O'' ⟶ G.obj O'} {ε'' : O'' ⟶ H.obj O}
  (c : F ⋙ G ≅ H)

/-- **Inverse images along a composite.** -/
theorem pullbackClass_pullbackClass (hε : ε' ≫ G.map ε ≫ c.hom.app O = ε'') {K : DerivedCategory A}
    (t : (singleFunctor A 0).obj O ⟶ K) :
    pullbackClass G ε' (pullbackClass F ε t) ≫ (derivedCompIso c).hom.app K =
      pullbackClass H ε'' t := by
  subst hε
  have h : G.mapDerivedCategory.map ((F.mapDerivedCategorySingleFunctor 0).inv.app O) ≫
      (derivedCompIso c).hom.app ((singleFunctor A 0).obj O) =
        (G.mapDerivedCategorySingleFunctor 0).hom.app (F.obj O) ≫
          (singleFunctor C 0).map (c.hom.app O) ≫
            (H.mapDerivedCategorySingleFunctor 0).inv.app O := by
    rw [← cancel_mono ((H.mapDerivedCategorySingleFunctor 0).hom.app O), Category.assoc,
      derivedCompIso_hom_app_single, ← Functor.map_comp_assoc]
    simp
  have hG := (G.mapDerivedCategorySingleFunctor 0).inv.naturality ε
  have hc := (derivedCompIso c).hom.naturality t
  simp only [Functor.comp_map] at hG hc
  simp only [pullbackClass, Functor.map_comp, Category.assoc]
  rw [hc, reassoc_of% h, ← reassoc_of% hG, Iso.inv_hom_id_app_assoc]

variable {K : DerivedCategory A} {K' : DerivedCategory B} {K'' : DerivedCategory C} {a : ℤ}
  {t : (singleFunctor A 0).obj O ⟶ K} {y : ShiftedHom ((singleFunctor A 0).obj O) K a}
  {t' : (singleFunctor B 0).obj O' ⟶ K'} {y' : ShiftedHom ((singleFunctor B 0).obj O') K' a}
  {t'' : (singleFunctor C 0).obj O'' ⟶ K''} {y'' : ShiftedHom ((singleFunctor C 0).obj O'') K'' a}

/-- Inverse images along a composite and shifts. -/
theorem shift_pullbackClass (hε : ε' ≫ G.map ε ≫ c.hom.app O = ε'')
    (y : ShiftedHom ((singleFunctor A 0).obj O) K a) :
    pullbackClass H ε'' y ≫ (H.mapDerivedCategory.commShiftIso a).hom.app K =
      pullbackClass G ε' (pullbackClass F ε y) ≫
        G.mapDerivedCategory.map ((F.mapDerivedCategory.commShiftIso a).hom.app K) ≫
          (G.mapDerivedCategory.commShiftIso a).hom.app (F.mapDerivedCategory.obj K) ≫
            ((derivedCompIso c).hom.app K)⟦a⟧' := by
  have h := NatTrans.shift_app_comm (derivedCompIso c).hom a K
  rw [Functor.commShiftIso_comp_hom_app, Category.assoc] at h
  rw [← pullbackClass_pullbackClass c hε, Category.assoc, h]

/-- **Inverse images of classes compose.** -/
theorem IsPullbackClass.comp (hε : ε' ≫ G.map ε ≫ c.hom.app O = ε'')
    (h : IsPullbackClass F ε t y t' y') (h' : IsPullbackClass G ε' t' y' t'' y'') :
    IsPullbackClass H ε'' t y t'' y'' := by
  obtain ⟨r, rfl, rfl⟩ := h
  obtain ⟨r', rfl, rfl⟩ := h'
  have hs := shift_pullbackClass c hε y
  have hr := (G.mapDerivedCategory.commShiftIso a).hom.naturality r
  simp only [Functor.comp_map] at hr
  refine ⟨(derivedCompIso c).inv.app K ≫ G.mapDerivedCategory.map r ≫ r', ?_, ?_⟩
  · rw [← pullbackClass_pullbackClass c hε, pullbackClass_comp]
    simp
  · rw [Functor.map_comp, reassoc_of% hs, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
    simp [pullbackClass_comp, reassoc_of% hr]

/-- An inverse image along a composite is one of the inverse image. -/
theorem IsPullbackClass.of_comp (hε : ε' ≫ G.map ε ≫ c.hom.app O = ε'')
    (h : IsPullbackClass H ε'' t y t'' y'') :
    IsPullbackClass G ε' (pullbackClass F ε t)
      (pullbackClass F ε y ≫ (F.mapDerivedCategory.commShiftIso a).hom.app K) t'' y'' := by
  obtain ⟨r, rfl, rfl⟩ := h
  have hs := shift_pullbackClass c hε y
  refine ⟨(derivedCompIso c).hom.app K ≫ r, ?_, ?_⟩
  · rw [← pullbackClass_pullbackClass c hε, Category.assoc]
  · rw [reassoc_of% hs, pullbackClass_comp]
    simp

end SatakeTheory

end
