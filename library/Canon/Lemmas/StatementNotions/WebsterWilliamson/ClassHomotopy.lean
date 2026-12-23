import Canon.Lemmas.StatementNotions.WebsterWilliamson.CohomologyRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.HomotopyInvariance

/-!
# Homotopy invariance of inverse images of cohomology classes

Homotopic maps from a Hausdorff space have the same inverse images of cohomology classes.
-/

universe w u

open CategoryTheory TopCat.Sheaf.Microlocal unitInterval

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {k : Type u} [CommRing k] {X Y : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]

/-- Two classes have the same inverse image if and only if the inverse image functor takes them to
the same morphism. -/
theorem pullClass_eq_iff (f : X ⟶ Y) {n : ℤ} (a b : CohomologyClass k Y n) :
    pullClass f a = pullClass f b ↔
      a.map (inverseImagePlus k f) = b.map (inverseImagePlus k f) := by
  rw [pullClass, pullClass, transport, transport, cancel_epi, cancel_mono]

/-- If a space has the constant complexes of another one, its classes are inverse images. -/
theorem pullClass_surjective {f : X ⟶ Y} (h : IsIso (directImageAdjunction k f).unit) (n : ℤ) :
    Function.Surjective (pullClass f : CohomologyClass k Y n → CohomologyClass k X n) := by
  intro b
  have : (inverseImagePlus k f).Full := (directImageAdjunction k f).full_L_of_isSplitEpi_unit_app
  let e := (shiftFunctor _ n).mapIso (pullConstantIso (k := k) f)
  obtain ⟨a, ha⟩ := (inverseImagePlus k f).map_surjective ((pullConstantIso f).hom ≫ b ≫ e.inv ≫
    ((inverseImagePlus k f).commShiftIso n).inv.app (constantPlus k Y))
  refine ⟨a, ?_⟩
  simp [pullClass, transport, ShiftedHom.map, ha, e]

/-- Homotopic maps have the same inverse images of classes. -/
theorem pullClass_cylinderEnd [T2Space X] (h : TopCat.of (X × I) ⟶ Y) {n : ℤ}
    (a : CohomologyClass k Y n) (t t' : I) :
    pullClass (cylinderEnd X t ≫ h) a = pullClass (cylinderEnd X t' ≫ h) a := by
  obtain ⟨b, hb⟩ := pullClass_surjective (isIso_unit_cylinderProj (R := k) (X := X)) n
    (pullClass h a)
  have hp (t : I) : pullClass (cylinderEnd X t ≫ h) a = b := by
    rw [pullClass_comp, ← hb, ← pullClass_comp]
    exact pullClass_id b
  rw [hp, hp]

end StatementNotions.WebsterWilliamson
