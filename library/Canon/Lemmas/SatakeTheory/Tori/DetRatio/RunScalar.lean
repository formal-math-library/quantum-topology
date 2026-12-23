import Canon.LanglandsStatement.DetRatio
import Canon.Lemmas.LanglandsTheory.RunMul.CompositeFamilies
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsSpectral.HK.RunFamilies
import Canon.Lemmas.SatakeTheory.Tori.DetRatio.ConstantSections
import Canon.Lemmas.SatakeTheory.Tori.DetRatio.EqualLattices

/-!
# Relative determinants of runs for a commutative group

For a commutative group the two lattices of adjoint sections of a run are one, as every section
agrees with one at the other node.  So the relative determinant of a run is the algebra,
compatibly with morphisms of chains and with composing runs.

## Main definitions

* `SatakeTheory.Tori.runScalar`: the relative determinant of a run as the algebra.

## Main results

* `SatakeTheory.Tori.runScalar_bijective`: it is a bijection.
* `SatakeTheory.Tori.runScalar_of_isRunPushed`: pushing applies the map of algebras.
* `SatakeTheory.Tori.isRunComposite_of_runScalar_eq_mul`: composing multiplies.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat HopfAlgebra LanglandsStatement
  LanglandsStatement.RankedDet

-- the linter unfolds the relative determinants
set_option linter.unusedSectionVars false

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Coalgebra.IsCocomm k H] {X : Over (Spec (CommRingCat.of k))}

/-- The relative determinant of a run of a commutative group as the algebra: the scalar of the
value at the stage of all agreeing pairs. -/
def runScalar [IsProper X.hom] (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation) :
    A.RunDet D →ₗ[A.algebra] A.algebra :=
  equalScalar (map_agreeing_eq_top A D.agreesOff_before_after) ∘ₗ LanglandsSpectral.runFamily A D

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  [IsSmoothProjectiveCurve X.hom] {A B : ChainPoint.{u, w} X (hopfGroup k H)}

include hH

/-- The scalar is every element of the algebra once. -/
theorem runScalar_bijective (D : RootSet A.operation) : Function.Bijective (runScalar A D) := by
  have h := (bijective_equalScalar (J := A.graphsSumIdeal D.labels)
    (map_agreeing_eq_top A D.agreesOff_before_after)
    (LanglandsSpectral.eq_zero_of_mem_agreeing hH A D.agreesOff_before_after).1
    (LanglandsSpectral.eq_zero_of_mem_agreeing hH A D.agreesOff_before_after).2
    (LanglandsSpectral.exists_stage_le_agreeing hH A D.agreesOff_before_after)).comp
      (LanglandsSpectral.bijective_runFamily hH A D)
  rw [runScalar, LinearMap.coe_comp]
  exact h

/-- **Pushing along a morphism of chains applies the map of algebras to the scalars.** -/
theorem runScalar_of_isRunPushed (f : ChainPoint.Hom A B) {D : RootSet A.operation}
    {D' : RootSet B.operation} (h : RootSet.IsComap f.operation D D') {ω : A.RunDet D}
    {ω' : B.RunDet D'} (hω : ChainPoint.IsRunPushed f h ω ω') :
    runScalar B D' ω' = f.map.hom (runScalar A D ω) :=
  equalScalar_of_isPushedBy (map_agreeing_eq_top A D.agreesOff_before_after)
    (map_agreeing_eq_top B D'.agreesOff_before_after)
    (LanglandsSpectral.eq_zero_of_mem_agreeing hH B D'.agreesOff_before_after).1
      ((LanglandsTheory.isRunPushed_iff_family hH f h ω ω').1 hω)

/-- **Composing runs multiplies their scalars.** -/
theorem runScalar_eq_mul_of_isRunComposite {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) {a₁ : A.RunDet D₁} {a₂ : A.RunDet D₂} {a₃ : A.RunDet D₃}
    (hc : A.IsRunComposite h a₁ a₂ a₃) :
    runScalar A D₃ a₃ = runScalar A D₁ a₁ * runScalar A D₂ a₂ := by
  obtain ⟨η₁, η₂, h₁, h₂, hη⟩ := (LanglandsTheory.RunMul.isRunComposite_iff_family hH h).1 hc
  have hl : ∀ a, ¬ (a ∈ D₃.before.inputs ↔ a ∈ h.middle.inputs) →
      ∀ j, FactorisationOperation.Reaches A.operation a j → j ∈ D₁.labels := fun a ha _ hj =>
    ⟨a, by_contra fun h' => ha ⟨Or.inl, fun h'' => h''.resolve_right h'⟩, hj⟩
  have hr : ∀ a, ¬ (a ∈ h.middle.inputs ↔ a ∈ D₃.after.inputs) →
      ∀ j, FactorisationOperation.Reaches A.operation a j → j ∈ D₂.labels := fun a ha _ hj =>
    ⟨a, by_contra fun h' => ha ⟨fun h'' => h''.imp id fun h₁ => h.subset_left h₁,
      fun h'' => h''.imp id fun h₃ => (h.mem_or_mem h₃).resolve_right h'⟩, hj⟩
  have R₁ := LanglandsTheory.RunMul.isStageRestriction_sectionsRestrict hH A h.labels_left
    h.agreesOff_before_middle D₁.agreesOff_before_after h.before_le_left h.middle_le_left hl
  have R₂ := LanglandsTheory.RunMul.isStageRestriction_sectionsRestrict hH A h.labels_right
    h.agreesOff_middle_after D₂.agreesOff_before_after h.middle_le_right h.after_le_right hr
  have s₁ := map_agreeing_eq_top A h.agreesOff_before_middle
  have s₂ := map_agreeing_eq_top A h.agreesOff_middle_after
  have e₁ : equalScalar s₁ η₁.1 = runScalar A D₁ a₁ := equalScalar_of_isExtensionOf s₁
    (map_agreeing_eq_top A D₁.agreesOff_before_after) R₁.restrict_mem h₁
  have e₂ : equalScalar s₂ η₂.1 = runScalar A D₂ a₂ := equalScalar_of_isExtensionOf s₂
    (map_agreeing_eq_top A D₂.agreesOff_before_after) R₂.restrict_mem h₂
  have e₃ : runScalar A D₃ a₃ = equalScalar s₁ η₁.1 * equalScalar s₂ η₂.1 :=
    equalScalar_of_isComposite s₁ s₂ (map_agreeing_eq_top A D₃.agreesOff_before_after) hη
  exact e₃.trans (congrArg₂ _ e₁ e₂)

/-- Scalars whose product is a third give a composite. -/
theorem isRunComposite_of_runScalar_eq_mul {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) {a₁ : A.RunDet D₁} {a₂ : A.RunDet D₂} {a₃ : A.RunDet D₃}
    (e : runScalar A D₃ a₃ = runScalar A D₁ a₁ * runScalar A D₂ a₂) :
    A.IsRunComposite h a₁ a₂ a₃ := by
  obtain ⟨c, -, hc⟩ := LanglandsTheory.RunMul.exists_bijective_runCompositeMap hH A h
  exact (hc _ _ _).2 ((runScalar_bijective hH D₃).1 (e.trans
    (runScalar_eq_mul_of_isRunComposite hH h ((hc a₁ a₂ _).2 rfl)).symm))

end SatakeTheory.Tori

end
