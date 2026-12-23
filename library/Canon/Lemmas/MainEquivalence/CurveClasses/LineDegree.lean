import Canon.Lemmas.MainEquivalence.Push.LineDegree
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Subsheaves

/-!
# Line bundles on a curve have a degree

## Main results

* `SatakeTheory.MainEquivalence.exists_hasLineDegree`
-/

noncomputable section

universe u

open AlgebraicGeometry ClassicalLanglands

namespace SatakeTheory.MainEquivalence

/-- **A line bundle on a curve has a degree.** -/
theorem exists_hasLineDegree {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] {L : Y.Modules}
    (hL : Scheme.Modules.IsLocallyFreeOfRank 1 L) : ∃ t, Scheme.Modules.HasLineDegree f L t := by
  have := IsSmoothProjectiveCurve.connectedSpace f
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  have : AlgebraicGeometry.IsIntegral Y := CurveBridge.isIntegral_of_connected f
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian Y := ⟨⟩
  obtain ⟨i⟩ := Scheme.Modules.exists_det_one_iso L
  exact ⟨_, (CurveBridge.hasLineDegree_det f hL).of_iso i⟩

end SatakeTheory.MainEquivalence

end
