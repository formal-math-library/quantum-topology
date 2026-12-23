/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.ClosedCohomology.CupProduct
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyCup
import Canon.Lemmas.SatakeTheory.PinningPart2.Commute.LevelPairs

/-!
# Cup products on a level as cup products of families

On a smooth proper variety the classes out of the structure module of an element of the total
pushforward and those of its cup product with a class of a closed subset are cup products of
families.

## Main results

* `SatakeTheory.isFamilyCup_levelClasses`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry DerivedCategory
  TopologicalSpace ClassicalLanglands LanglandsStatement LanglandsSatake
open scoped DirectSum

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left} {hZ : IsClosed Z}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {a : ℕ} {x : closedCohomology X hZ a}

/-- The cup product on the components of one dimension, in degrees written in any way. -/
theorem ambientClass_closedCup_apply {e : ℤ} {h : (pointPushforward X e).obj M}
    {h' : (pointPushforward X (e + a)).obj M} (H : IsCupProduct x h h') {n : ℕ} {i j : ℤ}
    (hi : i = n + e) (hj : i + a = j)
    (g : ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M) i)
    (hg : ∀ m : { m : ℕ // (m : ℤ) = i }, ambientClass n g m = h n ⟨m.1, m.2.trans hi⟩)
    (m : { m : ℕ // (m : ℤ) = j }) :
    ambientClass n (closedCup x g j hj) m =
      h' n ⟨m.1, m.2.trans (by rw [← hj, hi, add_assoc])⟩ := by
  subst hi
  obtain rfl : (n : ℤ) + (e + a) = j := by rw [← hj, add_assoc]
  exact congrFun ((H n).2 g (funext hg)) m

/-- The class on the components of dimension `n` of a class from `Z`, as a map. -/
theorem hom_ambientClass {n m : ℕ}
    (g : ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M) (m : ℤ)) :
    (ambientClass n g ⟨m, rfl⟩).hom = (singleFunctor _ 0).map (structureModuleOfDimι X n) ≫
      toConstantComplex X hZ ≫ g :=
  Ext.homEquiv.apply_symm_apply _

omit [CharZero k] [IsProper X.hom] in
/-- A map out of a part of the structure module before a class. -/
theorem map_comp_hom_eq {n q : ℕ} (u : Ext (structureModule X) M q) :
    (singleFunctor _ 0).map (structureModuleOfDimι X n) ≫ u.hom =
      ((Ext.mk₀ (structureModuleOfDimι X n)).comp u (zero_add q)).hom := by
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]

omit [CharZero k] [IsProper X.hom] in
/-- Extensions of the structure module are determined by the parts of each dimension. -/
theorem ext_parts [QuasiCompact X.hom] {q : ℕ} {u v : Ext (structureModule X) M q}
    (h : ∀ n, (Ext.mk₀ (structureModuleOfDimι X n)).comp u (zero_add q) =
      (Ext.mk₀ (structureModuleOfDimι X n)).comp v (zero_add q)) : u = v :=
  Ext.ext (hom_ext_parts fun n => (map_comp_hom_eq u).trans
    ((congrArg Ext.hom (h n)).trans (map_comp_hom_eq v).symm))

variable [IsAlgClosed k] (hM : IsHolonomicDModule M)
  (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V)

include hM hsupp

/-- A cup product is zero in the dimensions in which the class is. -/
theorem IsCupProduct.apply_eq_zero {e : ℤ} {h : (pointPushforward X e).obj M}
    {h' : (pointPushforward X (e + a)).obj M} (H : IsCupProduct x h h') {n : ℕ} (hn : h n = 0) :
    h' n = 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_equiv_isCupProduct_iff X hZ a
  exact ((hΦ x M hM hsupp e _ _).1 H).apply_eq_zero hM hsupp hn

/-- The cup product of zero is zero. -/
theorem isCupProduct_zero_right (x : closedCohomology X hZ a) (e : ℤ) :
    IsCupProduct x (0 : (pointPushforward X e).obj M) 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_equiv_isCupProduct_iff X hZ a
  refine (hΦ x M hM hsupp e _ _).2 ?_
  obtain ⟨h', hh, -⟩ := existsUnique_isCupProduct hM hsupp (Φ x) (0 : (pointPushforward X e).obj M)
  obtain rfl : h' = 0 := funext fun n => hh.apply_eq_zero hM hsupp rfl
  exact hh

variable [QuasiCompact X.hom]

/-- The classes of an element of one degree and of its cup product are cup products. -/
theorem IsCupProduct.isFamilyCup {e : ℤ} {h : (pointPushforward X e).obj M}
    {h' : (pointPushforward X (e + a)).obj M} (H : IsCupProduct x h h')
    {y y' : (totalPointPushforward X).obj M}
    (hy : y = DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e h)
    (hy' : y' = DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) (e + a) h') :
    IsFamilyCup (toConstantComplex X hZ) (toConstantComplex X hZ ≫ x) (levelClasses X y)
      (levelClasses X y') := by
  have := isTriangulated_supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)
  refine ⟨fun q => ?_, fun q hq => ext_parts fun n => ?_⟩
  · obtain ⟨g, hg⟩ := (bijective_toConstantComplex_comp (hZ := hZ)
      ((holonomicComplexes X).le_shift (q : ℤ) _
        (LanglandsStatement.holonomicComplexes_single (X := X) hM))
      ((supportOutside (Closeds.compl ⟨Z, hZ⟩) (differentialOperatorSheaf X)).le_shift (q : ℤ) _
        (supportOutside_of_isZeroOn hZ hsupp))).2 (levelClasses X y q).hom
    have hpart : ∀ n, ambientClass n g ⟨q, rfl⟩ =
        gradedPre (structureModuleOfDimι X n) (levelClasses X y) q := fun n =>
      Ext.ext ((hom_ambientClass g).trans ((congrArg (_ ≫ ·) hg).trans (map_comp_hom_eq _)))
    refine ⟨g, hg, hom_ext_parts fun n => ?_⟩
    let g' := closedCup x g ((q + a : ℕ) : ℤ) (Nat.cast_add q a).symm
    have h₁ : ambientClass n g' ⟨q + a, rfl⟩ =
        gradedPre (structureModuleOfDimι X n) (levelClasses X y') (q + a) := by
      rw [gradedPre_levelClasses hy' n (q + a)]
      by_cases hq : (q : ℤ) = n + e
      · rw [dif_pos (by push_cast; omega)]
        refine ambientClass_closedCup_apply H hq _ g ?_ ⟨q + a, rfl⟩
        rintro ⟨m, hm⟩
        obtain rfl : m = q := by exact_mod_cast hm
        rw [hpart, gradedPre_levelClasses hy n m, dif_pos hq]
      · rw [dif_neg (by push_cast; omega)]
        refine ambientClass_closedCup_apply (isCupProduct_zero_right hM hsupp x ((q : ℤ) - n))
          (by omega) _ g ?_ ⟨q + a, rfl⟩
        rintro ⟨m, hm⟩
        obtain rfl : m = q := by exact_mod_cast hm
        rw [hpart, gradedPre_levelClasses hy n m, dif_neg hq]
        rfl
    refine Eq.trans ?_ ((hom_ambientClass g').symm.trans
      ((congrArg Ext.hom h₁).trans (map_comp_hom_eq _).symm))
    exact congrArg (_ ≫ ·) (Category.assoc _ _ _)
  · rw [Ext.comp_zero]
    refine (gradedPre_levelClasses hy' n q).trans ?_
    split_ifs with hq'
    · have h0 : h n = 0 := funext fun m => by have := m.2; omega
      rw [H.apply_eq_zero hM hsupp h0]
      rfl
    · rfl

/-- **Cup products on a level as cup products of families**: a linear map that takes cup products
with a class does so on the classes out of the structure module. -/
theorem isFamilyCup_levelClasses
    (T : (totalPointPushforward X).obj M →ₗ[k] (totalPointPushforward X).obj M)
    (hT : ∀ (e : ℤ) (h : (pointPushforward X e).obj M),
      ∃ h' : (pointPushforward X (e + a)).obj M, IsCupProduct x h h' ∧
        T (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e h) =
          DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) (e + a) h')
    (y : (totalPointPushforward X).obj M) :
    IsFamilyCup (toConstantComplex X hZ) (toConstantComplex X hZ ≫ x) (levelClasses X y)
      (levelClasses X (T y)) := by
  refine IsFamilyCup.of_lof (R := k) (β := fun e => ((pointPushforward X e).obj M : Type u))
    (levelClasses X) T (fun e h => ?_) y
  obtain ⟨h', H, hTh⟩ := hT e h
  exact H.isFamilyCup hM hsupp rfl hTh

end SatakeTheory

end
