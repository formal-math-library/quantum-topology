/-
The solutions of the linearised equation with gauge fixing along the trajectories that `U` counts.
-/
import Canon.Lemmas.MonopoleFloer.SectionDeriv
import Canon.Lemmas.MonopoleFloer.Tower.CutTrajectories
import Canon.Lemmas.MonopoleFloer.Tower.ExtendedSolutions

/-!
# Solutions with gauge fixing along the trajectories that `U` counts

A solution of the linearised equation with gauge fixing along a trajectory that a section cuts out
is zero if the derivative of the section vanishes on it.

## Main result

* `MonopoleFloer.HasOneZero.eq_zero_of_pathOperator_eq_zero`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Asymptotics FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero he u q a) (F : DiracBasis he u q a) {σ : BlownUp Y → ℂ}
  (hl : ∀ b r φ η, IsSmoothField (b, φ) → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η → ∀ z : ℂ,
    σ ⟨b, r, fun y => φ y + spinorSMul (direction he u y) z (η y)⟩ =
      σ ⟨b, r, φ⟩ + z * σ ⟨b, r, η⟩)
  (h0 : ∀ c, IsCriticalPoint he u q c → σ c ≠ 0)

include h hl

omit [ConnectedSpace Y] in
/-- The derivative of the section at a zero on a path. -/
private theorem HasOneZero.deriv_toTangent {p : Y} (hσ : IsBasepointSection e (direction he u) p σ)
    {z x : ℤ →₀ ℂ} (hz : z ≠ 0) (hz0 : σ (F.path z 0) = 0) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    deriv (fun s : ℝ => σ ((F.path z 0).move s (toTangent e (F.path z 0)
      (fun y k => -2 * frameDeriv e k f y, fun y => F.variation h z 0 x y +
        f y • spinorSMul (direction he u y) Complex.I ((F.path z 0).spinor y))))) 0 =
      ((√(∫ y, ‖F.flow z 0 y‖ ^ 2 ∂frameVolume e))⁻¹ : ℝ) *
        ∑ k ∈ x.support, x k * σ ⟨a, 0, F.vector k⟩ := by
  have hγ := (F.isConfiguration_path h hz 0).1
  have hg := isSmoothField_orbitDirection (he := he) hf
      (contMDiff_direction he u h.contMDiff_field h.field_ne_zero) hγ
  have h1 : toTangent e (F.path z 0) (fun y k => -2 * frameDeriv e k f y, fun y =>
        F.variation h z 0 x y + f y • spinorSMul (direction he u y) Complex.I
          ((F.path z 0).spinor y)) =
      (1 : ℝ) • (0, 0, F.variation h z 0 x) +
        (1 : ℝ) • gaugeDirection (e := e) he u (F.path z 0) f := by
    have h2 := F.integral_inner_variation h hz x 0
    simp only [toTangent, inner_add_right, real_inner_smul_right, inner_spinorSMul_I, mul_zero,
      add_zero, h2, zero_smul, sub_zero, one_smul]
    refine Prod.ext (zero_add _).symm (Prod.ext (zero_add _).symm rfl)
  have h2 := hσ.deriv_move_add_smul he u (w := gaugeDirection (e := e) he u (F.path z 0) f) hγ
    (v := (0, 0, F.variation h z 0 x))
    ⟨contMDiff_const, (F.isSmoothFunctionFamily_variation h hz x).contMDiff 0⟩ hg 1 1
  have h3 := hσ.deriv_move_gaugeDirection he u hγ hf hg hz0
  rw [h1, h2, h3, smul_zero, add_zero, one_smul, ← h.apply_flow F hl]
  exact h.deriv_apply_move hl hγ.2 ((F.isSmoothFunctionFamily_flow h x).contMDiff 0) hz0 _ _

include h0

/-- **Solutions with gauge fixing** on which the derivative of the section vanishes are zero. -/
theorem HasOneZero.eq_zero_of_pathOperator_eq_zero {p : Y}
    (hσ : IsBasepointSection e (direction he u) p σ) {n : ℤ} {v : ExtendedPath Y}
    (hv : v ∈ weightedPaths Y)
    (hv0 : pathOperator he u q (F.path (F.cut σ n)) (fun _ => 0) v = 0)
    (hv1 : sectionDeriv σ (F.path (F.cut σ n))
      (fun t => toTangent e (F.path (F.cut σ n) t) (v t).2) = 0) : v = 0 := by
  have hs := h.support_cut F h0 n
  have hz : (F.cut σ n).support.Nonempty := by simp [hs]
  have hz0 := Finsupp.support_nonempty_iff.1 hz
  obtain ⟨x, hx, B, hB, hBc, hB', hvB⟩ := h.exists_eq_variation_add_gauge F hz hv hv0
  rw [sectionDeriv, hvB, h.deriv_toTangent F hl hσ hz0 (h.apply_path_cut F hl h0 n)
    (hB.contMDiff 0)] at hv1
  have h1 : (√(∫ y, ‖F.flow (F.cut σ n) 0 y‖ ^ 2 ∂frameVolume e))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (F.integral_norm_sq_flow_pos h hz0 0)).ne'
  have h2 := h.eq_smul_cut F h0 (n := n) (fun k hk => by
    have h3 := hx k hk
    simp [hs] at h3
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega) ((mul_eq_zero.1 hv1).resolve_left (Complex.ofReal_ne_zero.2 h1))
  set w := x (n + 1) / σ ⟨a, 0, F.vector n⟩
  refine h.eq_zero_of_eq_gauge F hz hv hv0 (B := fun t y => B t y + w.im)
    (hB.add contMDiff_const) (fun c hc => (hBc c hc).add ?_) (fun t y => (hB' t y).add_const _)
      fun t => ?_
  · refine isBigO_top.2 ⟨|w.im|, fun p => le_mul_of_one_le_right (abs_nonneg _) ?_⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.one_le_exp (by positivity)
  · rw [hvB, h2, F.variation_smul_self h hz0]
    refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
    · simp [frameDeriv_fun_add e k ((hB.contMDiff t).mdifferentiableAt (x := y) (by simp))
        mdifferentiableAt_const, frameDeriv_fun_const]
    · simp only [add_smul]
      exact add_comm _ _

end MonopoleFloer
