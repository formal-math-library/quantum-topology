import Canon.Lemmas.StableHomotopy.SpanTheories

/-!
# The class on the stable span behind a comparison class

The comparison (8.18) reads a stable class on the stable span through its positive component.

## Main statements

* `SymmetryType.Stabilization.ReflectionLift.isSpanComparisonClass_iff`: a comparison class of `u` is
  the restriction of a class on the stable span with positive component the suspension of `u`.
-/

open CategoryTheory

noncomputable section

namespace SymmetryType.Stabilization.ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

/-- The class on the stable span that stands for `u` is the one whose positive component is, along
the shift, the suspension of `u`. -/
theorem stableClassesEquiv_symm_eq_iff {J' : SequentialSpectrum.{0}}
    (u : SequentialSpectrum.HomotopyClasses T.madsenTillmann J')
    (y : PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
      SequentialSpectrum.weakEquivalences L.stableSpan (targetSpan J')) :
    (L.stableClassesEquiv J').symm u = y ↔
      SequentialSpectrum.toHomotopyCategory.map T.madsenTillmannShift ≫
        PositivitySpan.toPositive y = SequentialSpectrum.hoSuspension.map u := by
  rw [Equiv.symm_apply_eq]
  show u = Equiv.symm ((Functor.FullyFaithful.ofFullyFaithful
    SequentialSpectrum.hoSuspension.{0}).homEquiv
      (X := SequentialSpectrum.toHomotopyCategory.obj T.madsenTillmann)
      (Y := SequentialSpectrum.toHomotopyCategory.obj J')) _ ↔ _
  refine (Equiv.eq_symm_apply _).trans (eq_comm.trans (iff_of_eq (congrArg (· = _) ?_)))
  exact congrArg (SequentialSpectrum.toHomotopyCategory.map T.madsenTillmannShift ≫ ·)
    (Category.comp_id (PositivitySpan.toPositive y))

/-- `x` is the image of `u` exactly when some class on the stable span with positive component
`u`, suspended, restricts to `x`. -/
theorem isSpanComparisonClass_iff {J : SequentialSpectrum.{0}}
    {u : SequentialSpectrum.HomotopyClasses T.madsenTillmann
      (SequentialSpectrum.suspension^[m + 1 + 1] J)}
    {x : L.SpanTheoryClasses J} :
    L.IsSpanComparisonClass u x ↔
      ∃ y, SequentialSpectrum.toHomotopyCategory.map T.madsenTillmannShift ≫
          PositivitySpan.toPositive y = SequentialSpectrum.hoSuspension.map u ∧
        PositivitySpan.restrict L.stageToStableSpan y = x :=
  ⟨fun h => ⟨_, (L.stableClassesEquiv_symm_eq_iff u _).1 rfl, h⟩, fun ⟨y, hy, h⟩ => by
    rw [IsSpanComparisonClass, comparisonMap, (L.stableClassesEquiv_symm_eq_iff u y).2 hy]
    exact h⟩

end SymmetryType.Stabilization.ReflectionLift
