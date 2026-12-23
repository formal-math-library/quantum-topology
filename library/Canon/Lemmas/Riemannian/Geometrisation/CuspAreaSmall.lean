/-
Cusps beyond a large compact set are small.
-/
import Canon.Lemmas.Riemannian.Geometrisation.CuspTubeMetric
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Cusps beyond a large compact set are small

In a hyperbolic manifold of finite volume, cusps whose parts of height greater than `2` avoid a
large compact set have small area, and their cores miss little volume: the parts above height `2`
lie outside the compact set and have volume an eighth of the area.

* `Hyperbolic.CompleteStructure.CuspChart.ofReal_area_le_volumeMeasure`: a set containing the part
  of a cusp above height `2` has at least an eighth of its area as volume.
* `Hyperbolic.CompleteStructure.exists_isCompact_forall_area_le`: for each `ε > 0` a compact set
  such that a family of cusps with it in the core at height `2` has areas and outside volume at
  most `ε`.
-/

open Bundle Metric Set Topology MeasureTheory Riemannian Hyperbolic Filter
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  [MeasurableSpace X] [BorelSpace X] [T2Space X]
  {S : CompleteStructure X}
  {gH : ContMDiffRiemannianMetric (𝓡 3) ∞ E3 (fun x : X => TangentSpace (𝓡 3) x)}

/-- A set has at least an eighth of the area of each cusp whose part above height `2` it
contains. -/
theorem CuspChart.ofReal_area_le_volumeMeasure (C : S.CuspChart)
    (hp : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : E3 => S.proj (UpperHalfSpace.horo.symm y))
    (hg : ∀ y a b : E3, gH.inner (S.proj (UpperHalfSpace.horo.symm y))
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y a)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y b) =
        warpedMetric Real.exp Real.exp y a b)
    {O : Set X} (hO : C.E '' {q | 2 < (q.2.2 : ℝ)} ⊆ O) :
    ENNReal.ofReal (‖C.w‖ * |C.width| / 8) ≤ Riemannian.volumeMeasure gH O := by
  obtain ⟨A, hA, hvA, -, huniq⟩ := C.exists_fundamental_set one_pos
  rw [one_mul] at hvA
  let τ : E3 → E3 := fun z => UpperHalfSpace.horo (moebius C.g
    (UpperHalfSpace.horo.symm (PinchedFilling.cuspAffine C.dir 0 z)))
  have hτ : ContDiff ℝ ∞ τ := (contDiff_horo_isometry (moebius C.g)).comp
    (PinchedFilling.contDiff_cuspAffine _ _)
  have hτm : ∀ y, PullsBackNear (warpedMetric Real.exp Real.exp)
      (warpedMetric Real.exp Real.exp) τ y := fun y => by
    have h := (PinchedFilling.pullsBackNear_cuspAffine C.norm_dir 0 Real.exp y).comp
      (PinchedFilling.pullsBackNear_horo_isometry (moebius C.g) _)
      ((PinchedFilling.contDiff_cuspAffine _ _).contDiffAt.of_le (by simp))
      ((contDiff_horo_isometry _).contDiffAt.of_le (by simp))
    simp only [sub_zero] at h
    exact h
  have hproj : ∀ z, S.proj (UpperHalfSpace.horo.symm (τ z)) = S.proj (C.g •
      UpperHalfSpace.horo.symm (PinchedFilling.cuspAffine C.dir 0 z)) := fun z => by
    show S.proj (UpperHalfSpace.horo.symm (UpperHalfSpace.horo (moebius C.g _))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set piece : Set E3 := {z : E3 | z 0 ∈ Iio (-Real.log 2) ∧ (⟨z 1, z 2⟩ : ℂ) ∈ A}
  have himg : (fun y => S.proj (UpperHalfSpace.horo.symm (τ y))) '' piece ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : z 0 < -Real.log 2 := hz.1
    refine hO ⟨_, ?_, (C.proj_cuspAffine_eq_apply 0 (by linarith : z 0 ≤ 0)).symm.trans
      (hproj z).symm⟩
    simpa [Real.exp_log] using (Real.exp_lt_exp.2 (by linarith : Real.log 2 < -z 0))
  refine le_trans (le_of_eq ?_) (measure_mono himg)
  obtain ⟨hsm, hint⟩ := lintegral_gramDensity_warpedMetric Real.measurable_exp
    Real.measurable_exp measurableSet_Iio hA (I := Iio (-Real.log 2))
  rw [volumeMeasure_image_eq_lintegral_gramDensity isOpen_univ
    (FillingData.inner_mfderiv_proj_comp hp hg hτ hτm).1.contMDiffOn
    (fun y _ => (FillingData.inner_mfderiv_proj_comp hp hg hτ hτm).2 y) hsm (subset_univ _) ?_,
    hint, lintegral_exp_cusp, hvA, ← ENNReal.ofReal_mul (by norm_num)]
  · congr 1
    ring
  intro z hz z' hz' he
  have he' := (hproj z).symm.trans (he.trans (hproj z'))
  have hz0 : z 0 < -Real.log 2 := hz.1
  have hz0' : z' 0 < -Real.log 2 := hz'.1
  obtain ⟨h0, m, n, h1, h2⟩ := PinchedFilling.exists_int_of_proj_cuspAffine_eq _
    C.w_eq C.v_eq 0 (by linarith) (by linarith) he'
  obtain ⟨e1, e2⟩ := huniq z z' m n hz.2 hz'.2 h1 (by rw [one_mul]; exact h2)
  ext k
  fin_cases k <;> simp [h0, e1, e2]

/-- **Cusps beyond a large compact set are small.** -/
theorem exists_isCompact_forall_area_le [SecondCountableTopology X]
    (hp : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : E3 => S.proj (UpperHalfSpace.horo.symm y))
    (hg : ∀ y a b : E3, gH.inner (S.proj (UpperHalfSpace.horo.symm y))
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y a)
      (mfderiv (𝓡 3) (𝓡 3) (fun y : E3 => S.proj (UpperHalfSpace.horo.symm y)) y b) =
        warpedMetric Real.exp Real.exp y a b)
    (hvol : Riemannian.volume gH < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ ∀ {ι : Type} (D : S.FillingData ι), K ⊆ D.core 2 →
      (∀ i, ‖(D.chart i).w‖ * |(D.chart i).width| ≤ ε) ∧
      Riemannian.volumeMeasure gH (interior (D.core 2))ᶜ ≤ ENNReal.ofReal ε := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E3 X
  have hfin : ∀ O : Set X, Riemannian.volumeMeasure gH O ≠ ⊤ := fun O =>
    ((measure_mono (subset_univ O)).trans_lt (volumeMeasure_univ.trans_lt hvol)).ne
  let E := CompactExhaustion.choice X
  have hlim := tendsto_measure_iInter_atTop (μ := Riemannian.volumeMeasure gH)
    (s := fun n => (interior (E n))ᶜ)
    (fun n => isOpen_interior.measurableSet.compl.nullMeasurableSet)
    (fun m n h => compl_subset_compl.2 (interior_mono (E.subset h))) ⟨0, hfin _⟩
  have hempty : (⋂ n, (interior (E n))ᶜ) = ∅ := by
    rw [← compl_iUnion, compl_empty_iff]
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := E.exists_mem x
    exact ⟨n + 1, E.subset_interior_succ n hn⟩
  rw [hempty, measure_empty] at hlim
  obtain ⟨n, hn⟩ :=
    (hlim.eventually_le_const (ENNReal.ofReal_pos.2 (by linarith : 0 < ε / 8))).exists
  refine ⟨E n, E.isCompact n, fun {ι} D hK => ⟨fun i => ?_, ?_⟩⟩
  · have hle := ((D.chart i).ofReal_area_le_volumeMeasure hp hg (O := (interior (E n))ᶜ)
      fun x hx hxE => hK (interior_subset hxE) i hx).trans hn
    have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hle
    linarith
  · exact (measure_mono (compl_subset_compl.2 (interior_mono hK))).trans
      (hn.trans (ENNReal.ofReal_le_ofReal (by linarith)))

end Hyperbolic.CompleteStructure
