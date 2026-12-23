/-
Data with the same frames.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantPerturbation
import Canon.Lemmas.MonopoleFloer.Levels.SliceChange
import Canon.Lemmas.MonopoleFloer.Lines.PathDegrees
import Canon.Lemmas.MonopoleFloer.Lines.SquareEntries

/-!
# Data with the same frames

The degree of a pair and the change of frame between two places do not depend on the one-forms of
the data. We use this for data over different spaces of parameters, which have the same frames along
a path.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsMonopolePath.exists_forall_hasDegree_of_frame_eq`:
  **monopoles of one path have one degree**, also for other data with the same frames.
* `FurtherProofs.MonopoleKnot.DataPath.exists_norm_sliceChange_le`: the changes of frame along a
  path have a bound that depends on the frames alone.
-/

open Filter Manifold MonopoleFloer Set Topology UniformSpace
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The degree of a pair depends only on the frame and on the direction. -/
theorem hasDegree_of_frame_eq {P : DataPath Y V} {Q : DataPath Y W} {t : V} {v : W}
    (hf : P.frame t = Q.frame v) (hd : P.direction = Q.direction) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) {k : ℤ} (h : (P.datum t).HasDegree x k) : (Q.datum v).HasDegree x k := by
  obtain ⟨P', hP'⟩ : ∃ P' : DataPath Y ℝ, P' = P.comp (σ := fun _ : ℝ => t) contDiff_const :=
    ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q' : DataPath Y ℝ, Q' = Q.comp (σ := fun _ : ℝ => v) contDiff_const :=
    ⟨_, rfl⟩
  have h1 : P'.frame = Q'.frame := by
    rw [hP', hQ']
    exact funext fun _ => hf
  have h2 : P'.direction = Q'.direction := by rwa [hP', hQ']
  have h3 : (P'.datum 0).HasDegree x k := by
    rw [hP']
    exact h
  suffices h4 : (Q'.datum 0).HasDegree x k by
    rw [hQ'] at h4
    exact h4
  clear hP' hQ' h hf hd
  obtain ⟨frame, a1, a2, direction, a3, a4, form, a5, a6⟩ := P'
  obtain ⟨_, b1, b2, _, b3, b4, form', b5, b6⟩ := Q'
  obtain rfl := h1
  obtain rfl := h2
  exact (SliceDatum.hasDegree_iff_of_const
    (D := (DataPath.mk frame a1 a2 direction a3 a4 form a5 a6).datum 0) rfl (b6 0) hx).2 h3

/-- **The degree along a path of monopoles**, for other data with the same frames. -/
theorem IsMonopolePath.exists_forall_hasDegree_of_frame_eq {X : DataPath Y V} {Q : DataPath Y W}
    {σ : ℝ → V} {S : Set (MonopoleFloer.Field Y)} {z : ℝ → MonopoleFloer.Field Y}
    (h : X.IsMonopolePath σ S z) (hσ : ContDiff ℝ ∞ σ) {γ : unitInterval → W}
    (hf : ∀ v : unitInterval, X.frame (σ v) = Q.frame (γ v)) (hd : X.direction = Q.direction) :
    ∃ i : ℤ, ∀ v : unitInterval, (Q.datum (γ v)).HasDegree (z v) i := by
  obtain ⟨i, hi⟩ := h.exists_forall_hasDegree hσ
  exact ⟨i, fun v => hasDegree_of_frame_eq (hf v) hd (h.1 v v.2).2.1.1.smooth (hi v v.2)⟩

private theorem norm_sliceChange_comp (Q : DataPath Y W) {γ : ℝ → W} (hγ : ContDiff ℝ ∞ γ)
    (v v' : ℝ) : ‖((Q.comp hγ).sliceChange v v').toContinuousLinearMap‖ =
      ‖(Q.sliceChange (γ v) (γ v')).toContinuousLinearMap‖ := rfl

/-- **The changes of frame along a leg** have a bound that depends on the frames only. -/
theorem exists_norm_sliceChange_le (P : DataPath Y ℝ) : ∃ C₀ : ℝ, ∀ {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (Q : DataPath Y W) {γ : ℝ → W} {ψ : ℝ → ℝ},
    ContDiff ℝ ∞ γ → ContDiff ℝ ∞ ψ → (∀ v, Q.frame (γ v) = P.frame (ψ v)) →
    Q.direction = P.direction → (∀ v, Q.form (γ v) = P.form (ψ v)) → ∀ {v v' : ℝ},
    (ψ v = 0 ∨ ψ v = 1) → (ψ v' = 0 ∨ ψ v' = 1) →
      ‖(Q.sliceChange (γ v) (γ v')).toContinuousLinearMap‖ ≤ C₀ := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℝ → ℝ, ∀ s t, N s t = ‖(P.sliceChange s t).toContinuousLinearMap‖ :=
    ⟨_, fun _ _ => rfl⟩
  refine ⟨N 0 0 + N 0 1 + N 1 0 + N 1 1, fun Q γ ψ hγ hψ hf hd hw v v' h h' => ?_⟩
  have h1 : Q.comp hγ = P.comp hψ := eq_of_frame_eq (funext hf) hd (funext hw)
  have h3 (s t) : 0 ≤ N s t := (hN s t).symm ▸ norm_nonneg _
  rw [← norm_sliceChange_comp Q hγ, h1, norm_sliceChange_comp P hψ, ← hN]
  obtain h | h := h <;> obtain h' | h' := h' <;> rw [h, h'] <;>
    linarith [h3 0 0, h3 0 1, h3 1 0, h3 1 1]

end FurtherProofs.MonopoleKnot.DataPath
