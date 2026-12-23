/-
Solutions of the monopole equations for large multiples of stopped fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedBounds
import Canon.Lemmas.SeibergWitten.MovingPath.LineOver
import Canon.Lemmas.SeibergWitten.MovingPath.PathCurrent

/-!
# Solutions for stopped fields

A moving field is stopped at late times, and multiplied by larger and larger numbers. Solutions for
these perturbations form a large sequence, if their energies are bounded. If they are moved to early
or to late times, then the fields tend to the ends of the moving field.

## Main result

* `SeibergWitten.HeegaardPlug.IsMovingField.isLargeSequence`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {A : Set M} {G₁ G₂ : ExactField o} {G : ℝ → ExactField o}

/-- **Solutions for larger and larger multiples of a stopped field** are a large sequence, if their
energies are bounded. This also holds if they are moved in the time, to early or to late times. -/
theorem IsMovingField.isLargeSequence [MeasurableSpace M] [BorelSpace M]
    (h : IsMovingField G A G₁ G₂) {u : (x : M) → TangentSpace (𝓡 3) x} {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {z : ℕ → ℝ → MonopoleFloer.Field M}
    (hz : ∀ n, IsFlowOn G₁.isFrame u
      (fun t _ => (r n • stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t, 0)) univ (z n)) {E : ℝ}
    (hE : ∀ᶠ n in atTop, ∀ s, ∫ p in Icc s (s + 1) ×ˢ univ, MovingPath.energyDensity G₁.isFrame u
      (fun t => r n • stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t) (z n) p.1 p.2
        ∂(volume.prod (frameVolume G₁.frame)) ≤ E * r n) {s : ℕ → ℝ} {F₀ : ℝ → M → Fin 3 → ℝ}
    (hs : s = 0 ∧ F₀ = (fun t => (G t).field) ∨ Tendsto s atTop atBot ∧ F₀ = (fun _ => G₁.field) ∨
      Tendsto s atTop atTop ∧ F₀ = fun _ => G₂.field) :
    MovingPath.IsLargeSequence G₁.isFrame u
      (fun n t => stoppedField G G₁ G₂ (Real.log (r n) ^ 2) (t + s n)) F₀ r
        fun n t => z n (t + s n) := by
  obtain ⟨D, hD⟩ := h.exists_derivSize_stoppedField_le 3
  obtain ⟨h1, h2⟩ := h.isSteady
  have he := G₁.isFrame
  have h3 : HasBoundedDerivs G₁.frame F₀ := by
    rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact h1.toHasBoundedDerivs
    · exact (IsSteady.const he G₁.contMDiff).toHasBoundedDerivs
    · exact (IsSteady.const he G₂.contMDiff).toHasBoundedDerivs
  obtain ⟨D', hD'⟩ := h3.exists_derivSize_le he 1
  refine ⟨hr, fun n => MovingPath.isSmoothFunctionFamily_comp_add_const (hD _).1 (s n),
    h3.contMDiff, fun n => ⟨isSmoothFamily_shift (hz n).1 (s n), fun t _ => ?_⟩, fun t y => ?_,
    ⟨max D' D, fun t y => (hD' t y).trans (le_max_left _ _),
      fun s' => .of_forall fun n t _ y => ?_⟩, ⟨E, fun s' => hE.mono fun n hn => ?_⟩⟩
  · refine Eq.trans ?_ ((hz n).2 (t + s n) trivial)
    exact Prod.ext
      (funext fun y => congrFun (iteratedDeriv_comp_add_const 1 (fun t => (z n t).1 y) (s n)) t)
      (funext fun y => congrFun (iteratedDeriv_comp_add_const 1 (fun t => (z n t).2 y) (s n)) t)
  · have h4 : Tendsto (fun n => (G (t + s n)).field y) atTop (𝓝 (F₀ t y)) := by
      rcases hs with ⟨rfl, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩
      · simp
      · exact (h2 y).1.comp (tendsto_atBot_add_const_left _ t hs)
      · exact (h2 y).2.comp (tendsto_atTop_add_const_left _ t hs)
    refine h4.congr_dist (squeeze_zero' (.of_forall fun n => dist_nonneg) ?_ hr.inv_tendsto_atTop)
    filter_upwards [hr.eventually h.eventually_mul_norm_sub_le, hr.eventually_gt_atTop 0]
      with n hn hrn
    rw [dist_comm, dist_eq_norm, Pi.inv_apply, ← one_div, le_div_iff₀' hrn]
    exact hn _ _
  · exact (MovingPath.derivSize_comp_add_const 3 _ (s n) t y).trans_le
      (((hD _).2 _ _).trans (le_max_right _ _))
  · have := isFiniteMeasure_frameVolume he
    refine le_trans (le_of_eq ?_) (hn (s' + s n))
    rw [add_right_comm, ← MovingPath.setIntegral_comp_add_const]
    refine integral_congr_ae (.of_forall fun p => ?_)
    have h4 (k : Fin 3) : deriv (fun t => (z n (t + s n)).1 p.2 k) p.1 =
        deriv (fun t => (z n t).1 p.2 k) (p.1 + s n) :=
      deriv_comp_add_const (fun t => (z n t).1 p.2 k) (s n) p.1
    simp only [MovingPath.energyDensity, h4]
    rw [gradientNorm_comp_add_const (fun t => (z n t).1) (fun t => (z n t).2)]

/-- Solutions for larger and larger multiples of a stopped field, in a given frame. -/
theorem IsMovingField.isLargeSequence_of_frame_eq [MeasurableSpace M] [BorelSpace M]
    (h : IsMovingField G A G₁ G₂) {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (heG : G₁.frame = e)
    {u : (x : M) → TangentSpace (𝓡 3) x} {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {z : ℕ → ℝ → MonopoleFloer.Field M} (hz : ∀ n, IsFlowOn he u
      (fun t _ => (r n • stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t, 0)) univ (z n)) {E : ℝ}
    (hE : ∀ᶠ n in atTop, ∀ s, ∫ p in Icc s (s + 1) ×ˢ univ, MovingPath.energyDensity he u
      (fun t => r n • stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t) (z n) p.1 p.2
        ∂(volume.prod (frameVolume e)) ≤ E * r n) :
    MovingPath.IsLargeSequence he u (fun n => stoppedField G G₁ G₂ (Real.log (r n) ^ 2))
      (fun t => (G t).field) r z := by
  subst heG
  simpa using h.isLargeSequence hr hz hE (s := 0) (.inl ⟨rfl, rfl⟩)

end SeibergWitten.HeegaardPlug
