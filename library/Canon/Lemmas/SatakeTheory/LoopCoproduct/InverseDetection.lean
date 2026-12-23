/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.Cup
import Canon.Lemmas.SatakeTheory.LoopCoproduct.InverseConstant
import Canon.Lemmas.SatakeTheory.LoopCoproduct.LerayHirsch

/-!
# Inverse images of the classes that detect

On the total space of a smooth map with free cohomology over the base, a class on the preimage of a
closed subset that annihilates the inverse images of the classes of some modules restricts to zero
over a smaller closed subset, when these modules detect classes on the base.

## Main results

* `SatakeTheory.IsLerayHirsch.comp_map_eq_zero`
* `SatakeTheory.IsLerayHirsch.eq_zero_of_isClassCup`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Abelian
  DerivedCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake TopologicalSpace

noncomputable section

namespace SatakeTheory

section Abstract

variable {D₀ D : Type*} [Category* D₀] [Category* D] [HasShift D₀ ℤ] [HasShift D ℤ]
  [Preadditive D] {F : D₀ ⥤ D} [F.CommShift ℤ] {K₀ L₀ N : D₀}
  {O K L : D} {t : O ⟶ K} {a i : ℤ} {w : ShiftedHom O K a}

/-- A class that annihilates the image of a class under a functor, as a map to the image. -/
theorem IsClassCup.comp_map_eq_zero (e : K ≅ F.obj K₀) {g : K₀ ⟶ N⟦i⟧}
    (H : IsClassCup t w (t ≫ e.hom ≫ F.map g ≫ (F.commShiftIso i).hom.app N) 0 rfl)
    (ht : Function.Injective fun g : K ⟶ (F.obj N)⟦i⟧ => t ≫ g) :
    (w ≫ e.hom⟦a⟧' ≫ (F.commShiftIso a).inv.app K₀) ≫ F.map (g⟦a⟧' ) = 0 := by
  obtain ⟨g', hg', h⟩ := H
  obtain rfl := ht hg'
  have h₁ := (F.commShiftIso a).inv.naturality g
  simp only [Functor.comp_map] at h₁
  simp only [Category.assoc, ← h₁]
  simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc] at h
  rw [← cancel_mono ((F.commShiftIso a).hom.app _), ← cancel_mono
    (((F.commShiftIso i).hom.app N)⟦a⟧' ), ← cancel_mono ((shiftFunctorAdd' D i a _ rfl).inv.app _)]
  simpa using h

/-- A restriction after an isomorphism with an image. -/
theorem comp_shift_eq_zero_of_map (e : K ≅ F.obj K₀) (e' : L ≅ F.obj L₀) {r : K ⟶ L} {q : K₀ ⟶ L₀}
    (h : r ≫ e'.hom = e.hom ≫ F.map q)
    (hw : (w ≫ e.hom⟦a⟧' ≫ (F.commShiftIso a).inv.app K₀) ≫ F.map (q⟦a⟧' ) = 0) :
    w ≫ r⟦a⟧' = 0 := by
  have h₁ := (F.commShiftIso a).inv.naturality q
  simp only [Functor.comp_map] at h₁
  simp only [Category.assoc, ← h₁, ← Functor.map_comp_assoc, ← h] at hw
  rw [← cancel_mono (e'.hom⟦a⟧' ), ← cancel_mono ((F.commShiftIso a).inv.app _)]
  simpa using hw

end Abstract

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {V X : Over (Spec (CommRingCat.of k))}
  [Smooth V.hom] [Smooth X.hom] [IsProper X.hom] {f : V ⟶ X} [Smooth f.left]
  (hf : IsLerayHirsch f) {Z Z' : Set X.left} (hZ : IsClosed Z) (hZ' : IsClosed Z') (hZZ : Z ⊆ Z')
  {P : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X))}
  (hP : ∀ A, P A → IsHolonomicDModule A) (h : ExtensionsFactor P Z Z')

include hf hZ hZ' hZZ hP h in
/-- **Detection on the total space of a product**: a class on the preimage of `Z'` killed by the
inverse images of all maps to the modules in `P` restricts to zero on the preimage of `Z`. -/
theorem IsLerayHirsch.comp_map_eq_zero
    {K K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    {t' : (singleFunctor _ 0).obj (structureModule X) ⟶ K'}
    {t : (singleFunctor _ 0).obj (structureModule X) ⟶ K} (ht' : IsConstantComplex ⟨Z', hZ'⟩ t')
    (ht : IsConstantComplex ⟨Z, hZ⟩ t) {r : K' ⟶ K} (hr : t' ≫ r = t) {a : ℤ}
    {w : (singleFunctor _ 0).obj (structureModule V) ⟶
      (modulePullback f).mapDerivedCategory.obj (K'⟦a⟧)}
    (hw : ∀ A, P A → ∀ (i : ℤ) (g : K' ⟶ ((singleFunctor _ 0).obj A)⟦i⟧),
      w ≫ (modulePullback f).mapDerivedCategory.map (g⟦a⟧' ) = 0) :
    w ≫ (modulePullback f).mapDerivedCategory.map (r⟦a⟧' ) = 0 := by
  obtain ⟨ι, _, p, ε, hε⟩ := hf
  refine comp_map_eq_zero_of_sumMap (modulePullback f).mapDerivedCategory (hε K' ht'.1.1 a).2
    (κ := Σ (A : Subtype P) (i : ℤ), K' ⟶ ((singleFunctor _ 0).obj A.1)⟦i⟧)
    (fun i => i.2.2⟦a⟧' ) (fun i => (hε _ ((holonomicComplexes X).le_shift i.2.1 _
      (LanglandsStatement.holonomicComplexes_single (X := X) (hP _ i.1.2))) a).1)
    (fun b x hx => ?_) fun i => hw _ i.1.2 _ _
  obtain ⟨y, rfl⟩ := (ShiftedHom.bijective_ofShift (sub_add_cancel a (p b))).2 x
  have h₁ : y ≫ r⟦a - p b⟧' = 0 := h.comp_eq_zero hZ hZ' hZZ ht' ht hr hP fun A hA i g => by
    refine (ShiftedHom.bijective_ofShift (sub_add_cancel a (p b))).1 ?_
    dsimp only
    rw [← ShiftedHom.ofShift_comp]
    refine (hx ⟨⟨A, hA⟩, i, g⟩).trans ?_
    simp [ShiftedHom.ofShift]
  dsimp only
  rw [ShiftedHom.ofShift_comp, h₁]
  simp [ShiftedHom.ofShift]

include hf hZ hZ' hZZ hP h in
/-- **Classes on the total space of a product detected by modules on the base**: a class on the
preimage of `Z'` whose cup products with the inverse images of the classes of the modules in `P` on
`Z'` vanish restricts to zero on the preimage of `Z`. -/
theorem IsLerayHirsch.eq_zero_of_isClassCup (hV : smoothSeparated k V) (hX : smoothSeparated k X)
    (hP' : ∀ A, P A → ∀ x, x ∉ Z' →
      IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj A))
    {K K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf V))}
    {t' : (singleFunctor _ 0).obj (structureModule V) ⟶ K'}
    {t : (singleFunctor _ 0).obj (structureModule V) ⟶ K}
    (ht' : IsConstantComplex (Closeds.preimage ⟨Z', hZ'⟩ f.left.continuous) t')
    (ht : IsConstantComplex (Closeds.preimage ⟨Z, hZ⟩ f.left.continuous) t) {r : K' ⟶ K}
    (hr : t' ≫ r = t) {a : ℤ} {w : ShiftedHom ((singleFunctor _ 0).obj (structureModule V)) K' a}
    (hw : ∀ A, P A → ∀ (i : ℤ)
      (u : ShiftedHom ((singleFunctor _ 0).obj (structureModule X)) ((singleFunctor _ 0).obj A) i),
        IsClassCup t' w (pullbackClass (modulePullback f) (transferPullbackEvalIso f).inv u ≫
          ((modulePullback f).mapDerivedCategory.commShiftIso i).hom.app _) 0 rfl) :
    w ≫ r⟦a⟧' = 0 := by
  let F := (modulePullback f).mapDerivedCategory
  let s' := toConstantComplex X hZ'
  let s := toConstantComplex X hZ
  have hs' : IsConstantComplex ⟨Z', hZ'⟩ s' := isConstantComplex_toConstantComplex X hZ'
  have hs : IsConstantComplex ⟨Z, hZ⟩ s := isConstantComplex_toConstantComplex X hZ
  have hs₀ : holonomicOn X ⟨Z', hZ'⟩ (constantComplex X hZ) := ⟨hs.1.1, supportOutside_mono
    (show Closeds.compl ⟨Z', hZ'⟩ ≤ Closeds.compl ⟨Z, hZ⟩ from Set.compl_subset_compl.2 hZZ)
      hs.1.2⟩
  obtain ⟨q, hq, -⟩ := hs'.2 _ hs₀ s
  obtain ⟨e', he', -⟩ := ht'.existsUnique_iso (hs'.inverseImage hV hX f)
  obtain ⟨e, he, -⟩ := ht.existsUnique_iso (hs.inverseImage hV hX f)
  have hN : ∀ A, P A → ∀ i : ℤ, holonomicOn V (Closeds.preimage ⟨Z', hZ'⟩ f.left.continuous)
      ((F.obj ((singleFunctor _ 0).obj A))⟦i⟧) := fun A hA i => by
    obtain ⟨_, _⟩ := isTriangulated_holonomicOn V (Closeds.preimage ⟨Z', hZ'⟩ f.left.continuous)
    exact (holonomicOn V _).le_shift i _ (holonomicOn_inverseImage f
      ⟨LanglandsStatement.holonomicComplexes_single (X := X) (hP A hA),
        supportOutside_single_of_isZero_stalkAb (R := differentialOperatorSheaf X) (M := A)
          fun x hx => hP' A hA x hx⟩)
  have hr' : r ≫ e.hom = e'.hom ≫ F.map q := by
    have hs₁ : holonomicOn V (Closeds.preimage ⟨Z', hZ'⟩ f.left.continuous)
      (F.obj (constantComplex X hZ)) := holonomicOn_inverseImage f hs₀
    refine (ht'.2 _ hs₁ (t' ≫ e'.hom ≫ F.map q)).unique ?_ rfl
    have h₁ := pullbackClass_comp (F := modulePullback f) (transferPullbackEvalIso f).inv s' q
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom) hr).trans (he.trans
      ((congrArg (pullbackClass (modulePullback f) (transferPullbackEvalIso f).inv) hq).symm.trans
        (h₁.trans ((congrArg (· ≫ F.map q) he').symm.trans (Category.assoc _ _ _))))))
  refine comp_shift_eq_zero_of_map e' e hr' ?_
  refine hf.comp_map_eq_zero hZ hZ' hZZ hP h hs' hs hq fun A hA i g => ?_
  refine IsClassCup.comp_map_eq_zero e' ?_ fun g₁ g₂ h₁ => (ht'.2 _ (hN A hA i) _).unique h₁ rfl
  have h₁ := pullbackClass_comp (F := modulePullback f) (transferPullbackEvalIso f).inv s' g
  have h₂ : pullbackClass (modulePullback f) (transferPullbackEvalIso f).inv (s' ≫ g) ≫
      (F.commShiftIso i).hom.app _ = t' ≫ e'.hom ≫ F.map g ≫ (F.commShiftIso i).hom.app _ :=
    (congrArg (· ≫ (F.commShiftIso i).hom.app _) (h₁.trans (congrArg (· ≫ F.map g) he'.symm))).trans
      ((Category.assoc _ _ _).trans (Category.assoc _ _ _))
  exact cast (congrArg (fun z => IsClassCup t' w z 0 rfl) h₂) (hw A hA i (s' ≫ g))

end SatakeTheory

end
