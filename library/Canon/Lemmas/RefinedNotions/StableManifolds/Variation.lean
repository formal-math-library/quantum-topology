/-
The velocity of a family of half-trajectories.
-/
import Canon.Lemmas.RefinedNotions.StableManifolds.Gluing

/-!
# Variations of half-trajectories

The derivative in the parameter of a smooth family of half-trajectories solves the linearised
equation.

## Main results

* `RefinedNotions.isTangentAlong_variation`: it is tangent to the blow-up.
* `RefinedNotions.linearisedFlow_variation`: it solves the linearised equation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace RefinedNotions

section Family

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {Γ : ℝ → ℝ → BlownUp Y} (hΓ : IsSmoothPointFamily fun x : Fin 2 → ℝ => Γ (x 0) (x 1))

include hΓ

/-- The points of a family of paths depend smoothly on the time and the parameter. -/
private theorem isSmoothFamily_paths [IsManifold (𝓡 3) ∞ Y] : IsSmoothFamily (fun p : ℝ × ℝ =>
    (((Γ p.2 p.1).form, (Γ p.2 p.1).spinor) : MonopoleFloer.Field Y)) ∧
      ContDiff ℝ ∞ fun p : ℝ × ℝ => (Γ p.2 p.1).radius := by
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => (![p.2, p.1] : Fin 2 → ℝ) := contDiff_pi.2 fun i => by
    fin_cases i
    exacts [contDiff_snd, contDiff_fst]
  exact ⟨isSmoothFamily_comp hΓ.1 hf, hΓ.2.comp hf⟩

/-- The points at a fixed time form a smooth path. -/
theorem isSmoothTangentPath_slice [IsManifold (𝓡 3) ∞ Y] (t : ℝ) :
    IsSmoothTangentPath (coordinates fun s => Γ s t) := by
  obtain ⟨h1, h2⟩ := isSmoothFamily_paths hΓ
  have hf : ContDiff ℝ ∞ fun s : ℝ => (t, s) := contDiff_const.prodMk contDiff_id
  exact ⟨isSmoothFamily_comp h1 hf, h2.comp hf⟩

/-- The velocities in the parameter form a smooth path. -/
theorem isSmoothTangentPath_variation [IsManifold (𝓡 3) ∞ Y] :
    IsSmoothTangentPath fun t => tangentTimeDeriv (coordinates fun s => Γ s t) 0 := by
  obtain ⟨h1, h2⟩ := isSmoothFamily_paths hΓ
  have hf : ContDiff ℝ ∞ fun t : ℝ => (t, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
  have h3 := isSmoothFamily_comp (isSmoothFamily_timeDeriv_family
    (Z := fun t s => ((Γ s t).form, (Γ s t).spinor)) h1 1) hf
  have h4 : ContDiff ℝ ∞ fun t => fderiv ℝ (fun p : ℝ × ℝ => (Γ p.2 p.1).radius) (t, 0) (0, 1) :=
    ((h2.fderiv_right (by simp)).comp hf).clm_apply contDiff_const
  have h5 (t : ℝ) : timeDeriv 1 (fun s => ((Γ s t).form, (Γ s t).spinor)) 0 =
      ((tangentTimeDeriv (coordinates fun s => Γ s t) 0).1,
        (tangentTimeDeriv (coordinates fun s => Γ s t) 0).2.2) := by
    rw [timeDeriv_one]
    exact Prod.ext (funext fun y => deriv_pi fun k => (contDiff_pi.1 (contDiff_of_isSmoothFamily
      (isSmoothTangentPath_slice hΓ t).1 y).1 k).differentiable (by simp) 0) rfl
  have h6 (t : ℝ) : fderiv ℝ (fun p : ℝ × ℝ => (Γ p.2 p.1).radius) (t, 0) (0, 1) =
      (tangentTimeDeriv (coordinates fun s => Γ s t) 0).2.1 :=
    ((h2.differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const 0 t).prodMk (hasDerivAt_id 0))).deriv.symm
  simp only [h5] at h3
  simp only [h6] at h4
  exact ⟨h3, h4⟩

end Family

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {I : Set ℝ} {Γ : ℝ → ℝ → BlownUp Y}
  (hΓ : IsSmoothPointFamily fun x : Fin 2 → ℝ => Γ (x 0) (x 1))
  (h : ∀ᶠ s in 𝓝[≥] 0, IsTrajectoryOn he u (fun _ => q) I (Γ s))

include hΓ h

omit [T2Space Y] in
/-- **The variation of a family of half-trajectories** is tangent to the blow-up. -/
theorem isTangentAlong_variation :
    IsTangentAlong e (Γ 0) fun t => tangentTimeDeriv (coordinates fun s => Γ s t) 0 := by
  have h1 := isSmoothTangentPath_variation hΓ
  refine ⟨h1, fun t => ⟨isSmoothField_slice h1.1 t, ?_⟩⟩
  have hw : IsSmoothFamily fun s => ((0, (Γ s t).spinor) : MonopoleFloer.Field Y) :=
    ⟨contMDiff_const, (isSmoothTangentPath_slice hΓ t).1.2⟩
  have h2 : (fun s => fieldInner e ((0, (Γ s t).spinor) : MonopoleFloer.Field Y)
      (0, (Γ s t).spinor)) =ᶠ[𝓝[≥] 0] fun _ => 1 := h.mono fun s hs => by
    simpa [fieldInner] using (hs.2 t).2.2
  have h3 := (uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv _
    (hasDerivAt_fieldInner_path he hw hw 0).hasDerivWithinAt
      ((hasDerivWithinAt_const _ _ (1 : ℝ)).congr_of_eventuallyEq_of_mem h2 self_mem_Ici)
  simp only [timeDeriv_one, fieldInner, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero, real_inner_comm] at h3
  simp only [tangentTimeDeriv, coordinates]
  linarith

/-- **The variation of a family of half-trajectories** solves the linearised equation. -/
theorem linearisedFlow_variation
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {t : ℝ} (ht : t ∈ I) : linearisedFlow he u q (Γ 0)
      (fun t => tangentTimeDeriv (coordinates fun s => Γ s t) 0) t = 0 := by
  have h1 := isSmoothTangentPath_slice hΓ t
  have hY := nonempty_of_isConfiguration ((h.self_of_nhdsWithin self_mem_Ici).2 t)
  rw [linearisedFlow, ← tangentTimeDeriv_blownGradient hu hu0 hq h1, ← eq_neg_iff_add_eq_zero]
  refine eq_of_tangentAt_eq fun y => ?_
  obtain ⟨h2, h3⟩ := isSmoothFamily_paths hΓ
  have h4 := hasDerivAt_deriv_comm (f := fun p => tangentAt (coordinates (Γ p.2) p.1) y)
    ((contDiff_of_isSmoothFamily h2 y).1.prodMk (h3.prodMk (contDiff_of_isSmoothFamily h2 y).2)) t 0
  have h5 (t : ℝ) : deriv (fun s => tangentAt (coordinates (Γ s) t) y) 0 =
      tangentAt (tangentTimeDeriv (coordinates fun s => Γ s t) 0) y :=
    (hasDerivAt_tangentAt (isSmoothTangentPath_slice hΓ t) y 0).deriv
  simp only [h5] at h4
  rw [(hasDerivAt_tangentAt (isSmoothTangentPath_variation hΓ) y t).deriv] at h4
  have h6 := hasDerivAt_tangentAt (v := fun s => blownGradient he u q (Γ s t))
    (isSmoothFamily_blownGradient hu hu0 hq h1.1 h1.2) y 0
  refine (uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv _ h4.hasDerivWithinAt
    (h6.neg.hasDerivWithinAt.congr_of_eventuallyEq_of_mem (h.mono fun s hs => ?_) self_mem_Ici)
  exact ((hasDerivAt_tangentAt hs.1 y t).deriv.trans (congrArg (tangentAt · y) (hs.3 t ht)) :)

end RefinedNotions
