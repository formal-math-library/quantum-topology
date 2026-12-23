/-
Functions of paths along trajectories through a window of the rate.
-/
import Canon.Lemmas.MonopoleFloer.PathSections.TrajectoryLimits
import Canon.Lemmas.MonopoleFloer.PathSections.WindowIrreducible
import Canon.Lemmas.MonopoleFloer.PathSections.WindowLimits

/-!
# Functions of paths through a window of the rate

The trajectories in moduli spaces of dimension at most two whose rate at time zero is bounded are
sequentially compact up to gauge, and smooth functions of paths are continuous on them.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsInWindow D R γ`: the trajectories.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_subseq_of_isInWindow`: the limits.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- The trajectory lies in a moduli space of dimension at most two, and its rate at time zero is at
most `R`. -/
def IsInWindow (D : SliceDatum) (R : ℝ) (γ : ℝ → BlownUp D.Slice) : Prop :=
  (∃ T, IsLowWithin D.isLocalFrameOn D.field D.perturbation T γ) ∧
    |rate D.isLocalFrameOn D.field D.perturbation (γ 0)| ≤ R

/-- **Trajectories through a window of the rate subconverge**, and so do the values of smooth
functions of paths on them.  Nothing breaks off if the limit lies in a moduli space of dimension
two. -/
theorem exists_subseq_of_isInWindow
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) {R : ℝ}
    {γ : ℕ → ℝ → BlownUp D.Slice} (hγ : ∀ i, D.IsInWindow R (γ i)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ γ₀, D.IsInWindow R γ₀ ∧ ∃ g : ℕ → D.Slice → ℂ,
      (∀ i, g i ∈ gaugeGroup D.Slice) ∧
      TendsToPair D.frame (fun i => (γ (ψ i) 0).gauge D.isLocalFrameOn D.field (g i)) (γ₀ 0) ∧
      (∀ {U : Set (ℝ → BlownUp D.Slice)} {F : (ℝ → BlownUp D.Slice) → ℂ}, IsPathFunction U F →
        γ₀ ∈ U → Tendsto (fun i => F fun t => (γ (ψ i) t).gauge D.isLocalFrameOn D.field (g i))
          atTop (𝓝 (F γ₀))) ∧
      ((∀ t, 0 < (γ₀ t).radius) ∧ HasDimension D.isLocalFrameOn D.field D.perturbation γ₀ 2 ∨
        (∀ t, (γ₀ t).radius = 0) ∧
          HasReducibleDimension D.isLocalFrameOn D.field D.perturbation γ₀ 2 →
        ∃ a b : D.BlownUpClass, IsTrajectory _ _ _ a b γ₀ ∧ (∀ i, IsTrajectory _ _ _ a b (γ (ψ i)) ∧
          ((∀ t, (γ₀ t).radius = 0) → ∀ t, (γ (ψ i) t).radius = 0)) ∧
            MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (fun i => γ (ψ i)) γ₀) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hq := D.isTame
  obtain ⟨ψ, hψ, a, b, hab, γ₀, h1, h2, ⟨g, hg, ht⟩, h3⟩ :=
    (em (HasFlatConnection D.isLocalFrameOn D.field)).elim
      (fun hf => exists_subseq_of_abs_rate_le hf ha R (fun i => (hγ i).1) fun i => (hγ i).2)
      fun hf => exists_subseq_of_not_hasFlatConnection hf ha (fun i => (hγ i).1) fun i => (hγ i).2
  refine ⟨ψ, hψ, γ₀, ⟨h1, h2⟩, g, hg, ht, fun hF h0 => ?_, fun h => ⟨a, b, (h3 h).1,
    fun i => ⟨hab i, fun h0 => (h3 h).2.1 h0 i⟩, (h3 h).2.2⟩⟩
  obtain ⟨T, ⟨a', b', h⟩, -⟩ := h1
  have h4 (i : ℕ) := (hab i).gauge hu hu0 hq (hg i)
  by_cases hf : HasFlatConnection D.isLocalFrameOn D.field
  · exact hF.tendsto hu hu0 hq ha h h0 ht hf h4
  · obtain ⟨A, L, hA⟩ := exists_forall_le_of_not_hasFlatConnection hf ha
    choose T' hT using fun i => (hγ (ψ i)).1
    have h5 (i : ℕ) := hA _ _ ((hT i).gauge hu hu0 hq (hg i))
    exact hF.tendsto_of_le hu hu0 hq ha h h0 ht h4 (fun i => (h5 i).1) fun i => (h5 i).2

end FurtherProofs.MonopoleKnot.SliceDatum
