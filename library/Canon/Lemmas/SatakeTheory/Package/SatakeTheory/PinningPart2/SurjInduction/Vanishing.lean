import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.KilledComposites
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.Classes

/-!
# Cup product with a reaching class detects restrictions

Let `Z' ⊆ Z` be closed, `x` a class on `Z` and `h` a class of a module whose component reaches the
classes with supports in `Z'`, there being none in lower degrees. If `x ∪ h = 0`, then `x`
restricted to `Z'` is zero: the form in which reaching classes make cup product on lowest classes
injective.

## Main results

* `SatakeTheory.restriction_eq_zero_of_closedCup_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.Strata LanglandsSatake

namespace SatakePackage.SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left} {hZ : IsClosed Z} {Z' : Set X.left} (hZ' : IsClosed Z')

/-- **If cup product by `x` kills a reaching class, the restriction of `x` vanishes.** -/
theorem restriction_eq_zero_of_closedCup_eq_zero
    (η : extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed ⟶
      extendByZero hZ'.isLocallyClosed)
    {a : ℕ} (x : Paired.closedCohomology X hZ a) {e : ℤ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (h : (pointPushforward X e).obj M)
    (h0 : ((Paired.closedCup x e).app M).hom h = 0) (n : ℕ) (m : { m : ℕ // (m : ℤ) = (n : ℤ) + e })
    (hreach : Reaches hZ'.isLocallyClosed (h n m) (structureModuleOfDim X n))
    (hlow : ∀ r < m.1, Subsingleton (Ext ((extendByZero hZ'.isLocallyClosed).obj
      (structureModuleOfDim X n)) (structureModuleOfDim X n) r))
    (c : IntExt ((extendByZero hZ'.isLocallyClosed).obj (structureModuleOfDim X n))
      (structureModuleOfDim X n) ((n : ℤ) - ((a : ℤ) - n))) :
    (x n).1 (IntExt.precomp (k := k) (η.app (structureModuleOfDim X n))
      (structureModuleOfDim X n) _ c) = 0 := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  obtain ⟨_, _⟩ := exact_extendByZero X hZ
  obtain ⟨_, _⟩ := exact_extendByZero X hZ'
  exact apply_precomp_eq_zero_of_surjective η (by omega) (x n).1
    (fun b => LinearMap.congr_fun (congrArg Subtype.val (closedCupPart_apply_eq_zero h0 n)) b) m
    hreach hlow c

end SatakePackage.SatakeTheory

end
