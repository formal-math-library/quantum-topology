import Canon.Lemmas.SatakeTheory.ClosedCohomology.AmbientClass

/-!
# The unit of the cohomology of a closed subset

The identity of the constant sheaf on a closed subset is its class of degree zero that restricts to
the unit of a smaller closed subset and changes nothing in a cup product.

## Main definitions

* `SatakeTheory.closedUnit`: the unit of the cohomology of a closed subset.

## Main results

* `SatakeTheory.isRestriction_closedUnit`, `SatakeTheory.isCupProduct_closedUnit`
* `SatakeTheory.isCupProduct_zero`, `SatakeTheory.closedUnit_ne_zero`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement DerivedCategory

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

section Generic

variable {C D : Type*} [Category C] [Category D] [HasShift C ℤ] [HasShift D ℤ]

/-- The identity as a map of degree zero, written as any integer that is zero. -/
theorem mk₀_id_comp_eq (G : C ⥤ D) [G.CommShift ℤ] {K : C} {K' : D} {m d c : ℤ} (hm : m = 0)
    (r : ShiftedHom K' (G.obj K) d) (h : d + m = c) (h' : m + d = c) :
    (ShiftedHom.mk₀ m hm (𝟙 K')).comp r h = r.comp ((ShiftedHom.mk₀ m hm (𝟙 K)).map G) h' := by
  subst hm
  obtain rfl : d = c := by simpa using h
  rw [ShiftedHom.mk₀_id_comp, ShiftedHom.map_mk₀, CategoryTheory.Functor.map_id,
    ShiftedHom.comp_mk₀_id]

end Generic

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left} (hZ : IsClosed Z)

/-- The unit of the cohomology of a closed subset. -/
def closedUnit : closedCohomology X hZ 0 :=
  ShiftedHom.mk₀ (C := DerivedCategory _) _ Nat.cast_zero (𝟙 (constantComplex X hZ))

/-- It restricts to the unit. -/
theorem isRestriction_closedUnit {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [IsProper Y.hom] {i : Y ⟶ X} [PreservesFiniteLimits (pushforwardDModule i)]
    [PreservesFiniteColimits (pushforwardDModule i)] {W : Set Y.left} (hW : IsClosed W) {d : ℕ}
    (γ : Ext (structureModule X) ((pushforwardDModule i).obj (structureModule Y)) d) :
    IsRestriction γ (closedUnit hZ) (closedUnit hW) := fun r _ =>
  mk₀_id_comp_eq (pushforwardDModule i).mapDerivedCategory Nat.cast_zero r _ _

/-- Cup product with the unit changes nothing, in a degree written in two ways. -/
theorem ambientClass_closedCup_closedUnit {n : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {b c : ℤ}
    (g : ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M) b)
    (h : b + (0 : ℕ) = c) (m : { m : ℕ // (m : ℤ) = c }) :
    ambientClass n (closedCup (closedUnit hZ) g c h) m =
      ambientClass n g ⟨m.1, m.2.trans (h.symm.trans (add_zero b))⟩ := by
  obtain rfl : b = c := (add_zero b).symm.trans h
  refine congrFun (congrArg (ambientClass n) ?_) m
  exact ShiftedHom.mk₀_id_comp (C := DerivedCategory _) _ Nat.cast_zero g

/-- **The cup product with the unit.** -/
theorem isCupProduct_closedUnit {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M)
    (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V) {e : ℤ}
    (h : (pointPushforward X e).obj M) : IsCupProduct (closedUnit hZ) h
      fun p m => h p ⟨m.1, m.2.trans (congrArg _ (add_zero e))⟩ := fun p =>
  ⟨exists_ambientClass hM hsupp p (h p), fun g hg => funext fun m =>
    (ambientClass_closedCup_closedUnit _ g _ m).trans (congrFun hg _)⟩

/-- Cup product with the class zero is zero. -/
theorem ambientClass_closedCup_zero {a n : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {b c : ℤ}
    (g : ShiftedHom (constantComplex X hZ) ((singleFunctor _ 0).obj M) b) (h : b + a = c) :
    ambientClass n (closedCup (0 : closedCohomology X hZ a) g c h) = 0 := by
  refine (congrArg (ambientClass n) (ShiftedHom.zero_comp _ _ _ _)).trans ?_
  funext ⟨m, hm⟩
  subst hm
  simpa [ambientClass] using (Equiv.symm_apply_eq Ext.homEquiv).2 (Ext.zero_hom _ _ _).symm

/-- On a module that lives on the closed subset the class zero has the cup product zero. -/
theorem isCupProduct_zero {a : ℕ} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M)
    (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V) {e : ℤ}
    (h : (pointPushforward X e).obj M) : IsCupProduct (0 : closedCohomology X hZ a) h 0 := fun p =>
  ⟨exists_ambientClass hM hsupp p (h p), fun g _ => ambientClass_closedCup_zero hZ g _⟩

/-- The unit is not zero when some module on the closed subset has cohomology. -/
theorem closedUnit_ne_zero {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M)
    (hsupp : ∀ V : X.left.Opens, Disjoint (V : Set X.left) Z → IsZeroOn M V) {e : ℤ}
    {h : (pointPushforward X e).obj M} (hh : h ≠ 0) : closedUnit hZ ≠ 0 := fun h0 => by
  refine hh (funext fun p => ?_)
  obtain ⟨⟨g, hg⟩, H⟩ := isCupProduct_closedUnit hZ hM hsupp h p
  have h1 := H g hg
  rw [h0, ambientClass_closedCup_zero] at h1
  exact funext fun m => (congrFun h1 ⟨m.1, m.2.trans (congrArg _ (add_zero _).symm)⟩).symm

end SatakeTheory

end
