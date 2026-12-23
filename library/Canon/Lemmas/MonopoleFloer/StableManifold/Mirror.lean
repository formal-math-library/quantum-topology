/-
Stable manifolds are unstable manifolds on the reversed manifold.
-/
import Canon.Lemmas.MonopoleFloer.Reversal.Trajectory
import Canon.Lemmas.MonopoleFloer.StableManifold.Basic

/-!
# Stable manifolds and the reversed manifold

On the manifold with the reversed orientation the trajectories run backwards.  So the stable
manifolds become the unstable ones there, and their tangent spaces correspond.

## Main results

* `MonopoleFloer.mem_stableManifold_iff`, `MonopoleFloer.mem_stableTangentSpace_iff`
-/

open scoped Manifold ContDiff
open Set Manifold Filter

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {b : CriticalClass he u q}

/-- The half-line trajectories on the reversed manifold run backwards. -/
theorem isHalfTrajectory_reverse {γ : ℝ → BlownUp Y} :
    IsHalfTrajectory he.neg (-u) (reverse q) (Iic 0) atBot (mirrorClass he u q b) (mirrorPath γ) ↔
      IsHalfTrajectory he u q (Ici 0) atTop b γ := by
  have h1 := isSmoothTangentPath_reverse (v := coordinates γ)
  have h2 : (∀ t, IsConfiguration (-e) (mirrorPath γ t)) ↔ ∀ t, IsConfiguration e (γ t) :=
    (Equiv.neg ℝ).forall_congr fun t => isConfiguration_mirror he _
  have h3 : (∀ t ∈ Iic (0 : ℝ), tangentTimeDeriv (coordinates (mirrorPath γ)) t =
      -blownGradient he.neg (-u) (reverse q) (mirrorPath γ t)) ↔
      ∀ t ∈ Ici (0 : ℝ), tangentTimeDeriv (coordinates γ) t = -blownGradient he u q (γ t) := by
    refine (Equiv.neg ℝ).forall_congr fun t => imp_congr (neg_nonneg (a := t)).symm ?_
    rw [coordinates_mirrorPath, tangentTimeDeriv_reverse, mirrorPath, blownGradient_mirror,
      neg_inj, ← mirror_neg, mirror_involutive.injective.eq_iff]
    rfl
  have h4 := exists_tendsToPoint_reverse (a := b) (γ := γ) map_neg_atBot
  exact ⟨fun h => ⟨⟨h1.1 h.1.1, h2.1 h.1.2, h3.1 h.1.3⟩, h4.1 h.2⟩,
    fun h => ⟨⟨h1.2 h.1.1, h2.2 h.1.2, h3.2 h.1.3⟩, h4.2 h.2⟩⟩

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] in
/-- The velocity of the family of the reversed paths. -/
theorem curveVelocity_mirrorPath (Γ : ℝ → ℝ → BlownUp Y) (t : ℝ) :
    curveVelocity (fun s => mirrorPath (Γ s)) t = mirror (curveVelocity Γ (-t)) :=
  Prod.ext (funext₂ fun _ _ => deriv.fun_neg) rfl

/-- The curves of half-line trajectories on the reversed manifold. -/
theorem isHalfTrajectoryCurve_reverse {Γ : ℝ → ℝ → BlownUp Y} :
    IsHalfTrajectoryCurve he.neg (-u) (reverse q) (Iic 0) atBot (mirrorClass he u q b)
      (fun s => mirrorPath (Γ s)) ↔ IsHalfTrajectoryCurve he u q (Ici 0) atTop b Γ := by
  have hs {Γ : ℝ → ℝ → BlownUp Y} (h : IsSmoothPointFamily fun x : Fin 2 → ℝ => Γ (x 0) (x 1)) :
      IsSmoothPointFamily fun x : Fin 2 → ℝ => mirrorPath (Γ (x 0)) (x 1) := by
    have hφ : ContDiff ℝ ∞ fun x : Fin 2 → ℝ => ![x 0, -x 1] := contDiff_pi.2 fun i => by
      fin_cases i <;> [exact contDiff_apply ℝ ℝ 0; exact (contDiff_apply ℝ ℝ 1).neg]
    have hψ : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 3)) ∞
        fun p : (Fin 2 → ℝ) × Y => (![p.1 0, -p.1 1], p.2) :=
      (hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact ⟨⟨(h.1.1.comp hψ).neg, h.1.2.comp hψ⟩, h.2.comp hφ⟩
  have h1 (v : Tangent Y) : tangentInner (-e) (mirror v) (mirror v) = tangentInner e v v := by
    simp [tangentInner, fieldInner, mirror, frameVolume_neg he]
  have h2 : (∃ C, ∀ t ∈ Iic (0 : ℝ),
      tangentInner (-e) (curveVelocity (fun s => mirrorPath (Γ s)) t)
        (curveVelocity (fun s => mirrorPath (Γ s)) t) ≤ C) ↔
      ∃ C, ∀ t ∈ Ici (0 : ℝ), tangentInner e (curveVelocity Γ t) (curveVelocity Γ t) ≤ C := by
    refine exists_congr fun C => (Equiv.neg ℝ).forall_congr fun t =>
      imp_congr (neg_nonneg (a := t)).symm ?_
    rw [curveVelocity_mirrorPath, h1]
    rfl
  refine ⟨fun h => ⟨?_, fun s hs => isHalfTrajectory_reverse.1 (h.isHalfTrajectory s hs),
    h2.1 h.exists_tangentInner_le⟩, fun h => ⟨hs h.isSmoothPointFamily, fun s hs =>
      isHalfTrajectory_reverse.2 (h.isHalfTrajectory s hs), h2.2 h.exists_tangentInner_le⟩⟩
  simpa only [mirrorPath_involutive (Γ _)] using
    hs (Γ := fun s => mirrorPath (Γ s)) h.isSmoothPointFamily

/-- **The stable manifolds are the unstable manifolds on the reversed manifold.** -/
theorem mem_stableManifold_iff {c : BlownUp Y} : c ∈ stableManifold he u q b ↔
    c.mirror ∈ unstableManifold he.neg (-u) (reverse q) (mirrorClass he u q b) := by
  refine (exists_congr fun γ => and_congr isHalfTrajectory_reverse.symm ?_).trans
    (mirrorPath_involutive.surjective.exists (p := fun γ => IsHalfTrajectory he.neg (-u) (reverse q)
      (Iic 0) atBot (mirrorClass he u q b) γ ∧ γ 0 = c.mirror)).symm
  rw [mirrorPath, neg_zero, BlownUp.mirror_involutive.injective.eq_iff]

/-- **The tangent spaces of the stable manifolds** are those of the unstable manifolds on the
reversed manifold. -/
theorem mem_stableTangentSpace_iff {c : BlownUp Y} {w : Tangent Y} :
    w ∈ stableTangentSpace he u q b c ↔ mirror w ∈ unstableTangentSpace he.neg (-u) (reverse q)
      (mirrorClass he u q b) c.mirror := by
  let M : Tangent Y ≃ₗ[ℝ] Tangent Y := (LinearEquiv.neg ℝ).prodCongr (.refl ℝ _)
  have hM : unstableTangentSpace he.neg (-u) (reverse q) (mirrorClass he u q b) c.mirror =
      (stableTangentSpace he u q b c).map M.toLinearMap := by
    rw [stableTangentSpace, Submodule.map_span]
    refine congrArg (Submodule.span ℝ) (Set.ext fun w => ?_)
    have hs : Function.Involutive fun (Γ : ℝ → ℝ → BlownUp Y) s => mirrorPath (Γ s) := fun Γ =>
      funext fun s => mirrorPath_involutive (Γ s)
    refine hs.surjective.exists.trans ?_
    simp only [isHalfTrajectoryCurve_reverse, curveVelocity_mirrorPath, mem_image, mem_ofPred_eq,
      mirrorPath, neg_zero, BlownUp.mirror_involutive.injective.eq_iff]
    exact ⟨fun ⟨Γ, h, h0, hw⟩ => ⟨_, ⟨Γ, h, h0, rfl⟩, hw⟩, fun ⟨_, ⟨Γ, h, h0, rfl⟩, hw⟩ =>
      ⟨Γ, h, h0, hw⟩⟩
  rw [hM, Submodule.mem_map]
  exact ⟨fun h => ⟨w, h, rfl⟩, fun ⟨w', h, h'⟩ => M.injective h' ▸ h⟩

end MonopoleFloer
