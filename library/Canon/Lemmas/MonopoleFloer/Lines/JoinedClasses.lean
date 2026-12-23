/-
The entries of the differential and of the action of a datum come from trajectories.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.MonopoleFloer.Limits.Energy
import Canon.Lemmas.MonopoleFloer.Lines.LabelledData
import Canon.Lemmas.MonopoleFloer.Lines.PersistingLabels

/-!
# Trajectories between the classes of a datum

If an entry of the differential of a datum of monopole Floer theory is not zero, then a trajectory
of index one joins the two classes.  An entry of the action needs a trajectory of index two.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Change.integral_timeDeriv_le`: the energy.
* `FurtherProofs.MonopoleKnot.SliceDatum.Change.areJoined_of_differential`: the differential.
* `FurtherProofs.MonopoleKnot.SliceDatum.Change.areJoined_of_integralCut`: the action.
-/

open MonopoleFloer
open FurtherProofs.AdmissibleFloer (mapOfMatrix_single_apply)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {c : D.Change} {ι : Type*} [Fintype ι]
  {q : ι → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} {B : ℕ → ℝ} {n : ℕ} {ρ : ℝ}

/-- **The energy of a trajectory** is at most a multiple of the fall of the functional. -/
theorem Change.integral_timeDeriv_le {x y : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hz : IsFlowLine D.isLocalFrameOn D.field c.perturbation x y z) {s t : ℝ} (hst : s ≤ t) :
    ∫ τ in s..t, fieldNorm D.frame 0 (timeDeriv 1 z τ) ^ 2 ≤
      4 * (c.datum.functional x - c.datum.functional y) := by
  have h1 (τ : ℝ) : fieldNorm D.frame 0 (timeDeriv 1 z τ) =
      fieldNorm D.frame 0 (gradient D.isLocalFrameOn D.field c.perturbation (z τ)) := by
    rw [hz.flow]
    simp [fieldNorm, derivNormSq]
  simpa only [h1] using integral_gradient_le (D := c.datum) hx hy hz hst

/-- Trajectories of index `k` between two classes join them. -/
private theorem Change.areJoined_of_isTrajectory (hr : c.datum.IsRegular) {i : ι}
    (hi : q i = c.perturbation) (hB0 : 1 ≤ B 0) (hB : ∀ k, 0 ≤ B k) (hρ : 0 ≤ ρ)
    {g g' : c.datum.CriticalClass} {γ : ℝ → BlownUp D.Slice}
    (hγ : IsTrajectory D.isLocalFrameOn D.field c.perturbation g g' γ) {k : ℕ}
    (hk : HasDimension D.isLocalFrameOn D.field c.perturbation γ k) :
    c.AreJoined c q B n ρ (-k) g g' := by
  obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := (isTrajectory_iff (D := c.datum)).1 hγ
  have hxy := (hr.hasDimension_iff hx.isGenerator hy.isGenerator hz).1 hk
  have hxs := hx.isMonopole.smooth
  have hys := hy.isMonopole.smooth
  refine ⟨fun _ => c.perturbation, z, x, y, hi ▸ isBlend_apply hB0 hB hρ i,
    ⟨hz.smooth, fun t _ => hz.flow t⟩, hz.tendsto_atBot, hz.tendsto_atTop, hx, hy, fun l hl => ?_,
    fun s t hst => ?_⟩
  · obtain ⟨m, hm⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := c.datum) hys)
    have h1 := HasDegree.sub_eq_flow hl hm hxs hys
    have h2 : m = l + -k := by omega
    exact h2 ▸ hm
  · have h1 := c.datum.functional_le_of_isFlowLine hxs hys hz
    refine (integral_timeDeriv_le (c := c) hxs hys hz hst).trans ?_
    simp only [value]
    linarith

/-- **The entries of the differential** come from trajectories. -/
theorem Change.areJoined_of_differential (hr : c.datum.IsRegular) (d : c.datum.OrientationData)
    {i : ι} (hi : q i = c.perturbation) (hB0 : 1 ≤ B 0) (hB : ∀ k, 0 ≤ B k) (hρ : 0 ≤ ρ)
    {g g' : c.datum.CriticalClass} (h : c.datum.differential d (.single g 1) g' ≠ 0) :
    c.AreJoined c q B n ρ (-1) g g' := by
  have := hr.finite_criticalClass
  have h1 : c.datum.differential d (.single g 1) g' = integralRigid d g g' :=
    (mapOfMatrix_single_apply _ g 1 g').trans (one_mul _)
  rw [h1, integralRigid_eq_signedCount] at h
  obtain ⟨-, γ, hγ, -, h2, -⟩ := nonempty_of_signedCount_ne_zero h
  exact_mod_cast areJoined_of_isTrajectory hr hi hB0 hB hρ hγ h2

/-- **The entries of the action** come from trajectories. -/
theorem Change.areJoined_of_integralCut (hr : c.datum.IsRegular) (d : c.datum.OrientationData)
    {p : D.Slice} (σ : {σ // IsGenericSection D.isLocalFrameOn D.field c.perturbation p σ})
    {i : ι} (hi : q i = c.perturbation) (hB0 : 1 ≤ B 0) (hB : ∀ k, 0 ≤ B k) (hρ : 0 ≤ ρ)
    {g g' : c.datum.CriticalClass} (h : integralCut d σ (g : CriticalClass _) g' ≠ 0) :
    c.AreJoined c q B n ρ (-2) g g' := by
  rw [integralCut, if_neg fun h => g.notMem_stableClasses h.1] at h
  obtain ⟨-, γ, hγ, h2, -⟩ := nonempty_of_signedCount_ne_zero h
  exact_mod_cast areJoined_of_isTrajectory hr hi hB0 hB hρ hγ h2

end FurtherProofs.MonopoleKnot.SliceDatum
