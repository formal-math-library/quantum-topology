import Canon.LanglandsStatement.DetRatio
import Canon.Lemmas.LanglandsTheory.RunMul.CompositeFamilies
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsSpectral.HK.RunFamilies
import Canon.Lemmas.SatakeTheory.Existence.Idle.Splits
import Canon.Lemmas.SatakeTheory.Tori.DetRatio.EqualLattices

/-!
# Relative determinants of idle runs

The adjoint sections of the bundles before and after an idle run form one lattice, so the relative
determinant of the run is the algebra.  Morphisms of chains apply their map of algebras to the
scalars, and composing two idle runs multiplies them.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 1.

## Main definitions

* `SatakeTheory.IsIdleRun.scalar`: the relative determinant of an idle run as the algebra.

## Main results

* `SatakeTheory.IsIdleRun.bijective_scalar`
* `SatakeTheory.IsIdleRun.scalar_of_isRunPushed`: morphisms of chains.
* `SatakeTheory.IsIdleRun.isRunComposite_iff`: composition.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory
open LanglandsStatement.FactorisationOperation LanglandsStatement.RankedDet HopfAlgebra

-- the linter unfolds the relative determinants
set_option linter.unusedSectionVars false

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Proper

variable [IsProper X.hom] {A : ChainPoint.{u, w} X (hopfGroup k H)}

/-- Bundles that agree around some labels have equal lattices there. -/
theorem isFull_agreeing {L : Set (Label A.operation)} {n n' : ChainNode A.operation}
    (h : ChainNode.AgreesOff n n' L)
    (hd : UnitLocus.NodesAgree A h.around_le (n'.around_le_offPoints L)
      (𝟙 ((n.around L).disc A.points))) : Tori.IsFull (A.agreeing h) := by
  have hd' := hd.symm rfl (𝟙 ((n.around L).disc A.points)) rfl
  obtain ⟨t, ht⟩ := hd
  obtain ⟨t', ht'⟩ := hd'
  refine ⟨top_unique fun s _ => ?_, top_unique fun s _ => ?_⟩
  · exact ⟨(s, DiscSections.pullback (𝟙 (A.discOn L)) t' s),
      (DiscSections.pullback_pullback t' (A.restrict (n'.around_le_offPoints L))
        (A.restrict h.around_le) ht' s).symm, rfl⟩
  · exact ⟨(DiscSections.pullback (𝟙 (A.discOn L)) t s, s),
      DiscSections.pullback_pullback t (A.restrict h.around_le)
        (A.restrict (n'.around_le_offPoints L)) ht s, rfl⟩

variable {D : RootSet A.operation}

/-- The bundles before and after an idle run have equal lattices. -/
theorem IsIdleRun.isFull (hD : IsIdleRun A D) :
    Tori.IsFull (A.agreeing D.agreesOff_before_after) :=
  isFull_agreeing D.agreesOff_before_after hD

/-- The relative determinant of an idle run as the algebra. -/
def IsIdleRun.scalar (hD : IsIdleRun A D) : A.RunDet D →ₗ[A.algebra] A.algebra :=
  Tori.equalScalar hD.isFull ∘ₗ LanglandsSpectral.runFamily A D

end Proper

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {A B : ChainPoint.{u, w} X (hopfGroup k H)}

include hH

/-- **The relative determinant of an idle run is the algebra.** -/
theorem IsIdleRun.bijective_scalar {D : RootSet A.operation} (hD : IsIdleRun A D) :
    Function.Bijective hD.scalar := by
  have h := (Tori.bijective_equalScalar (J := A.graphsSumIdeal D.labels) hD.isFull
    (LanglandsSpectral.eq_zero_of_mem_agreeing hH A D.agreesOff_before_after).1
    (LanglandsSpectral.eq_zero_of_mem_agreeing hH A D.agreesOff_before_after).2
    (LanglandsSpectral.exists_stage_le_agreeing hH A D.agreesOff_before_after)).comp
      (LanglandsSpectral.bijective_runFamily hH A D)
  rw [IsIdleRun.scalar, LinearMap.coe_comp]
  exact h

/-- **Morphisms of chains apply the map of algebras to the scalars.** -/
theorem IsIdleRun.scalar_of_isRunPushed {D : RootSet A.operation} {D' : RootSet B.operation}
    (hD : IsIdleRun A D) (hD' : IsIdleRun B D') (f : ChainPoint.Hom A B)
    (h : RootSet.IsComap f.operation D D') {ω : A.RunDet D} {ω' : B.RunDet D'}
    (hω : ChainPoint.IsRunPushed f h ω ω') : hD'.scalar ω' = f.map.hom (hD.scalar ω) :=
  Tori.equalScalar_of_isPushedBy hD.isFull hD'.isFull
    (LanglandsSpectral.eq_zero_of_mem_agreeing hH B D'.agreesOff_before_after).1
      ((isRunPushed_iff_family hH f h ω ω').1 hω)

variable {D₁ D₂ D₃ : RootSet A.operation} (h₁ : IsIdleRun A D₁) (h₂ : IsIdleRun A D₂)
  (h₃ : IsIdleRun A D₃) (h : RootSet.IsSplit D₁ D₂ D₃)

/-- Composing the relative determinants of idle runs multiplies their scalars. -/
theorem IsIdleRun.scalar_of_isRunComposite {a₁ : A.RunDet D₁} {a₂ : A.RunDet D₂}
    {a₃ : A.RunDet D₃} (hc : A.IsRunComposite h a₁ a₂ a₃) :
    h₃.scalar a₃ = h₁.scalar a₁ * h₂.scalar a₂ := by
  obtain ⟨η₁, η₂, e₁, e₂, hη⟩ := (RunMul.isRunComposite_iff_family hH h).1 hc
  have E₁ := isFull_agreeing h.agreesOff_before_middle ((isIdleRun_left_iff h).1 h₁)
  have E₂ := isFull_agreeing h.agreesOff_middle_after ((isIdleRun_right_iff h).1 h₂)
  have hl : ∀ a, ¬ (a ∈ D₃.before.inputs ↔ a ∈ h.middle.inputs) →
      ∀ j, Reaches A.operation a j → j ∈ D₁.labels := fun a ha _ hj =>
    ⟨a, by_contra fun h' => ha ⟨Or.inl, fun h'' => h''.resolve_right h'⟩, hj⟩
  have hr : ∀ a, ¬ (a ∈ h.middle.inputs ↔ a ∈ D₃.after.inputs) →
      ∀ j, Reaches A.operation a j → j ∈ D₂.labels := fun a ha _ hj =>
    ⟨a, by_contra fun h' => ha ⟨fun h'' => h''.imp id fun h₁ => h.subset_left h₁,
      fun h'' => h''.imp id fun h₃ => (h.mem_or_mem h₃).resolve_right h'⟩, hj⟩
  have R₁ := RunMul.isStageRestriction_sectionsRestrict hH A h.labels_left
    h.agreesOff_before_middle D₁.agreesOff_before_after h.before_le_left h.middle_le_left hl
  have R₂ := RunMul.isStageRestriction_sectionsRestrict hH A h.labels_right
    h.agreesOff_middle_after D₂.agreesOff_before_after h.middle_le_right h.after_le_right hr
  have s₁ := Tori.equalScalar_of_isExtensionOf E₁ h₁.isFull R₁.restrict_mem e₁
  have s₂ := Tori.equalScalar_of_isExtensionOf E₂ h₂.isFull R₂.restrict_mem e₂
  exact (Tori.equalScalar_of_isComposite E₁ E₂ h₃.isFull hη).trans (congrArg₂ (· * ·) s₁ s₂)

/-- **Relative determinants of idle runs compose when their scalars multiply.** -/
theorem IsIdleRun.isRunComposite_iff {a₁ : A.RunDet D₁} {a₂ : A.RunDet D₂} {a₃ : A.RunDet D₃} :
    A.IsRunComposite h a₁ a₂ a₃ ↔ h₃.scalar a₃ = h₁.scalar a₁ * h₂.scalar a₂ := by
  refine ⟨IsIdleRun.scalar_of_isRunComposite hH h₁ h₂ h₃ h, fun e => ?_⟩
  obtain ⟨c, -, hc⟩ := RunMul.exists_bijective_runCompositeMap hH A h
  exact (hc _ _ _).2 ((h₃.bijective_scalar hH).1 (e.trans
    (IsIdleRun.scalar_of_isRunComposite hH h₁ h₂ h₃ h ((hc a₁ a₂ _).2 rfl)).symm))

end SatakeTheory

end
