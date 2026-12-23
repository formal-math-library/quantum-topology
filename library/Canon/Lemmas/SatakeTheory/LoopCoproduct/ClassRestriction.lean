/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyLiftConstant
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ConstantRestriction
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FibreCup

/-!
# Restriction to a fibre by a class of modules

A class of modules whose Gysin map is bijective restricts the classes on a closed subset of a family
to those on the fibre.

## Main results

* `SatakeTheory.LoopCoproduct.restrictsBijectively_derivedClass`: the restriction by a class.
* `SatakeTheory.LoopCoproduct.restrictsBijectively_of_eq`: the same on equal spaces.
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace Abelian
  DerivedCategory DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
  LanglandsSatake

noncomputable section

namespace SatakeTheory.LoopCoproduct

section Class

variable {C₀ : Type*} [Category* C₀] [Abelian C₀] [HasExt.{w} C₀] [HasDerivedCategory C₀]
  {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory C] (j : C₀ ⥤ C)
  [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]

/-- A class whose Gysin map is bijective has the maps of complexes as its multiples. -/
theorem bijective_derivedClass_comp {O : C} {O₀ N : C₀} {c : ℕ} {γ : Ext.{w} O (j.obj O₀) c}
    (h : Function.Bijective (gysinClass j γ (N := N) (m := 0) (add_zero c))) :
    Function.Bijective fun y : (singleFunctor C₀ 0).obj O₀ ⟶ (singleFunctor C₀ 0).obj N =>
      derivedClass j γ ≫ (j.mapDerivedCategory.map y)⟦(c : ℤ)⟧' := by
  refine Eq.mp (congrArg Function.Bijective (funext fun y => ?_))
    ((bijective_derivedClass j O N c).comp (h.comp (Ext.homEquiv.symm.bijective.comp
      (ShiftedHom.homEquiv ((0 : ℕ) : ℤ) Nat.cast_zero).bijective)))
  refine (derivedClass_gysinClass j γ (add_zero c) _).trans ?_
  have hy : (Ext.homEquiv.symm (ShiftedHom.homEquiv ((0 : ℕ) : ℤ) Nat.cast_zero y) :
      Ext.{w} O₀ N 0).hom = .mk₀ _ Nat.cast_zero y := Ext.homEquiv.apply_symm_apply _
  dsimp only [Function.comp_apply]
  rw [hy, ShiftedHom.map_mk₀, ShiftedHom.comp_mk₀]

end Class

section Restriction

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {X T : SmoothVariety k}
  (i : X ⟶ T) [IsClosedImmersion (toSchemeHom i)] (p : T ⟶ X)
  [SmoothOfRelativeDimension 1 p.hom.left] (hip : i ≫ p = 𝟙 X)
  (Φ : SheafOfModules.{u} (differentialOperatorSheaf X.obj) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf T.obj)) [Φ.Additive] [PreservesFiniteLimits Φ]
  [PreservesFiniteColimits Φ]
  (hΦ : ∀ M, IsHolonomicDModule M → Nonempty (Φ.obj M ≅ (pushforwardDModule i.hom).obj M))
  (hext : ∀ M N : SheafOfModules.{u} (differentialOperatorSheaf X.obj),
    IsHolonomicDModule M → IsHolonomicDModule N → ∀ n : ℕ,
      Function.Bijective fun x : Ext.{u} M N n => x.mapExactFunctor Φ)
  {U : T.obj.left.Opens} {V : X.obj.left.Opens}
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u} (restrictSheafRing U (differentialOperatorSheaf T.obj)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u} (restrictSheafRing V (differentialOperatorSheaf X.obj)))]
  (hV : ∀ y : point ⟶ X, pointImage y ∈ V ↔ pointImage (y ≫ i) ∈ U)

include I p hip hΦ hext hV in
/-- **Restriction to a fibre of the classes on a closed subset**, by a class of modules. -/
theorem restrictsBijectively_derivedClass
    {γ : Ext.{u} (structureModule T.obj) (Φ.obj (structureModule X.obj)) 1}
    (hγ : Function.Bijective
      (gysinClass Φ γ (N := structureModule X.obj) (m := 0) (add_zero 1)))
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T.obj))}
    {t : (singleFunctor _ 0).obj (structureModule T.obj) ⟶ K} (ht : IsStructurePart U t)
    {K₀ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X.obj))}
    {t₀ : (singleFunctor _ 0).obj (structureModule X.obj) ⟶ K₀} (ht₀ : IsStructurePart V t₀)
    (h : ∀ (B : Hol.{w} (point (k := k))) (K : Hol.{w} T)
      (t : (I.operations.star (toPoint T)).obj B ⟶ K), IsClosedPart I.operations U t →
        ∀ B' : Hol.{w} (point (k := k)), Function.Bijective fun f :
          (I.operations.star (toPoint T)).obj B' ⟶ K => (I.operations.star i).map f) :
    RestrictsBijectively Φ.mapDerivedCategory (derivedClass Φ γ) t t₀ :=
  restrictsBijectively_of_isStructurePart I i p hip Φ hΦ hext hV (bijective_derivedClass_comp Φ hγ)
    ht ht₀ h

end Restriction

section Constant

attribute [local instance] SheafOfModules.hasExt standardDModuleDerived

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {P : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs P) {X T : SmoothVariety k}
  (i : X ⟶ T) (p : T ⟶ X) [SmoothOfRelativeDimension 1 p.hom.left] (hip : i ≫ p = 𝟙 X)
  {X' T' : Over (Spec (CommRingCat.of k))} (hX : X.obj = X') (hT : T.obj = T') {i' : X' ⟶ T'}
  [Smooth X'.hom] [Smooth T'.hom] (hi : i.hom ≍ i') [IsClosedImmersion i'.left]
  (Φ : SheafOfModules.{u} (differentialOperatorSheaf X') ⥤
    SheafOfModules.{u} (differentialOperatorSheaf T')) [Φ.Additive] [PreservesFiniteLimits Φ]
  [PreservesFiniteColimits Φ]
  (hΦ : ∀ M, IsHolonomicDModule M → Nonempty (Φ.obj M ≅ (pushforwardDModule i').obj M))
  (hext : ∀ M N : SheafOfModules.{u} (differentialOperatorSheaf X'),
    IsHolonomicDModule M → IsHolonomicDModule N → ∀ n : ℕ,
      Function.Bijective fun x : Ext.{u} M N n => x.mapExactFunctor Φ)
  {Z : Closeds T'.left} {U : T.obj.left.Opens} (hU : U ≍ Z.compl)

include I hX hT hi hΦ in
/-- Complexes on the fibre go to complexes on the closed subset, read on equal spaces. -/
theorem holonomicOn_mapDerivedCategory {Z₀ : Closeds X'.left} (hZ : i'.left ⁻¹' Z = Z₀)
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X'))}
    (hK : holonomicOn X' Z₀ K) : holonomicOn T' Z (Φ.mapDerivedCategory.obj K) := by
  subst hX hT
  cases hi
  obtain rfl : Z.preimage i.hom.left.continuous = Z₀ := SetLike.coe_injective hZ
  have : IsClosedImmersion (toSchemeHom i) := ‹IsClosedImmersion i.hom.left›
  let _ := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing Z.compl (differentialOperatorSheaf T.obj)))
  let _ := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing
    (Z.preimage i.hom.left.continuous).compl (differentialOperatorSheaf X.obj)))
  exact supportOutside_mapDerivedCategory I i Φ hΦ (fun y => Iff.rfl) hK

include I p hip hX hT hi hΦ hext hU in
/-- **Restriction to a fibre of the classes on a closed subset**, read on equal spaces. -/
theorem restrictsBijectively_of_eq
    {γ : Ext.{u} (structureModule T') (Φ.obj (structureModule X')) 1} (hγ : Function.Bijective
      (gysinClass Φ γ (N := structureModule X') (m := 0) (add_zero 1)))
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T'))}
    {t : (singleFunctor _ 0).obj (structureModule T') ⟶ K} (ht : IsConstantComplex Z t)
    {K₀ : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X'))}
    {t₀ : (singleFunctor _ 0).obj (structureModule X') ⟶ K₀} {Z₀ : Closeds X'.left}
    (hZ : i'.left ⁻¹' Z = Z₀) (ht₀ : IsConstantComplex Z₀ t₀)
    (h : ∀ (B : Hol.{u + 1} (point (k := k))) (K : Hol.{u + 1} T)
      (t : (I.operations.star (toPoint T)).obj B ⟶ K), IsClosedPart I.operations U t →
        ∀ B' : Hol.{u + 1} (point (k := k)), Function.Bijective fun f :
          (I.operations.star (toPoint T)).obj B' ⟶ K => (I.operations.star i).map f) :
    RestrictsBijectively Φ.mapDerivedCategory (derivedClass Φ γ) t t₀ := by
  subst hX hT
  cases hi
  cases hU
  obtain rfl : Z.preimage i.hom.left.continuous = Z₀ := SetLike.coe_injective hZ
  have : IsClosedImmersion (toSchemeHom i) := ‹IsClosedImmersion i.hom.left›
  let _ := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing Z.compl (differentialOperatorSheaf T.obj)))
  let _ := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing
    (Z.preimage i.hom.left.continuous).compl (differentialOperatorSheaf X.obj)))
  exact restrictsBijectively_derivedClass I i p hip Φ hΦ hext (fun y => Iff.rfl) hγ
    (isStructurePart_of_isConstantComplex ht) (isStructurePart_of_isConstantComplex ht₀) h

end Constant

end SatakeTheory.LoopCoproduct

end
