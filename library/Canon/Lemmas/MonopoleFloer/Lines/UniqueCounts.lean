/-
Maps that count solutions in a region are unique.
-/
import Canon.Lemmas.MonopoleFloer.Lines.RegionMaps
import Canon.Lemmas.MonopoleFloer.Signs.StillNumbers

/-!
# Count maps are unique

The number of solutions for a path of perturbations does not depend on the choices that are made to
count them.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.IsCountMap.eq`
-/

open MonopoleFloer
open FurtherProofs.AdmissibleFloer (mapOfMatrix mapOfMatrix_single_apply)
open scoped ContDiff Manifold

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}
  {X X' : (P.datum s).LabelledDatum lab a}
  {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {b : (ℝ → MonopoleFloer.Field Y) → ℝ}
  {f f' : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)}

/-- **Count maps are unique.** -/
theorem IsCountMap.eq (h : IsCountMap X X' p b f) (h' : IsCountMap X X' p b f') : f = f' := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨r, r', W, F, hF, η, hW, hη, hp, -, rfl⟩ := h
  obtain ⟨t, t', W', F', hF', η', hW', hη', hp', -, rfl⟩ := h'
  have : Finite X'.counted.CriticalClass := X'.isRegular.finite_criticalClass
  have h1 := hW.smul_clockEntries_eq hW' hη hη' hF hF' hp.metric_eq_one hp'.metric_eq_one
    (fun v _ => (hp.term_eq v).trans (hp'.term_eq v).symm)
    (b := fun v => b ((P.datum s).pathEquiv.symm v).2) fun _ _ => rfl
  refine Finsupp.lhom_ext fun g n => Finsupp.ext fun g' => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    mapOfMatrix_single_apply, mapOfMatrix_single_apply, Units.smul_def, Units.smul_def, smul_eq_mul,
    smul_eq_mul, mul_left_comm]
  exact (congrArg (n * ·) (h1 g g')).trans (mul_left_comm ..)

end FurtherProofs.MonopoleKnot.DataPath
