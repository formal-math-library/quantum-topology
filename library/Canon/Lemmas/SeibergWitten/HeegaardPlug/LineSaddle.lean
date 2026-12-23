/-
Lines that run into a saddle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChartForms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Collar
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Lines that run into a saddle

The lines through a surface run into the saddle `(-w, 2 y)` in the coordinates `(w, y)` of a ball.
The lines of the points of a curve `C` end at the zero, in the plane `y = 0`, and have different
directions.

## Main definitions

* `SeibergWitten.HeegaardPlug.saddlePoint u A R`: the points of a line of the saddle.
* `SeibergWitten.HeegaardPlug.IsLineSaddle`: lines that run into a saddle.

## Main results

* `SeibergWitten.HeegaardPlug.IsLineSaddle.forall_foot_eq`: lines that stay near the zero.
* `SeibergWitten.HeegaardPlug.IsLineSaddle.foot_mem`,
  `SeibergWitten.HeegaardPlug.IsLineSaddle.exists_direction`,
  `SeibergWitten.HeegaardPlug.IsLineSaddle.direction_unique`: the lines that end at the zero.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The point at the distance `R` from the axis on the line with the direction `u` and the area
`A` of the saddle `(-w, 2 y)`. -/
def saddlePoint (u : ℂ) (A R : ℝ) : ℂ × ℝ := (R * u, A / R ^ 2)

/-- The points of the flat ball as points of lines of the saddle. -/
theorem flatPoint_eq (σ ρ w R : ℝ) (z : ℂ) : flatPoint σ ρ w R z =
    saddlePoint (exp (2 * π * z.re / w * I)) (σ * w * z.im / (π * ρ ^ 2)) R := by
  rw [flatPoint, saddlePoint, div_div]

/-- The lines of the saddle are parametrised by the distance from the axis, which falls. -/
theorem hasDerivAt_saddlePoint (u : ℂ) (A : ℝ) {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt (saddlePoint u A) ((-R⁻¹) • (-(saddlePoint u A R).1, 2 * (saddlePoint u A R).2))
      R := by
  have h1 : HasDerivAt (fun R : ℝ => (R : ℂ) * u) u R := by
    simpa using ((hasDerivAt_id R).ofReal_comp).mul_const u
  have h2 : HasDerivAt (fun R : ℝ => A / R ^ 2) (-(2 * A / R ^ 3)) R := by
    have h := (hasDerivAt_const R A).fun_div (hasDerivAt_pow 2 R) (pow_ne_zero 2 hR)
    refine h.congr_deriv ?_
    field_simp
    ring
  refine (h1.prodMk h2).congr_deriv ?_
  have h3 : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR
  refine Prod.ext ?_ ?_
  · simp [saddlePoint, h3]
  · simp [saddlePoint]
    field_simp

/-- Points of lines near the zero. -/
theorem saddlePoint_mem_ball {u : ℂ} (hu : ‖u‖ = 1) {A R r : ℝ} (hR : R ∈ Ioo 0 r)
    (hA : |A| < r * R ^ 2) : saddlePoint u A R ∈ ball 0 r := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
  refine ⟨?_, ?_⟩
  · rw [saddlePoint, norm_mul, hu, mul_one, norm_real, Real.norm_of_nonneg hR.1.le]
    exact hR.2
  · rw [saddlePoint, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hR.1 2),
      div_lt_iff₀ (pow_pos hR.1 2)]
    exact hA

/-- The lines `e (p, ·)` of a surface run along the saddle `(-w, 2 y)` in the coordinates `f`. Those
of the points `p` of `C` end at the zero `f 0` at the time zero, the others go on. -/
structure IsLineSaddle (e : OpenPartialHomeomorph (S × ℝ) M) (f : OpenPartialHomeomorph (ℂ × ℝ) M)
    (O C : Set S) (r : ℝ) : Prop where
  isSmoothChart_line : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e
  isSmoothChart : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f
  mem_source_iff (q : S × ℝ) : q ∈ e.source ↔ q.1 ∈ O ∧ |q.2| < 1 / 4 ∧ (0 ≤ q.2 → q.1 ∉ C)
  pos : 0 < r
  ball_subset : ball 0 r ⊆ f.source
  mfderiv_apply (p : ℂ × ℝ) (hp : p ∈ f.source) (h : f p ∈ e.target) : ∃ k : ℝ, 0 < k ∧
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (e.symm (f p)) ((0 : ℂ), (1 : ℝ)) =
      k • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (-p.1, 2 * p.2)
  tendsto_time : Tendsto (fun x => (e.symm x).2) (𝓝[e.target] f 0) (𝓝 0)
  abs_time_le (p : ℂ × ℝ) (hp : p ∈ ball 0 r) (h : f p ∈ e.target) : |(e.symm (f p)).2| ≤ 1 / 8
  tendsto_line (p : S) (hp : p ∈ C) : Tendsto (fun s => e (p, s)) (𝓝[<] 0) (𝓝 (f 0))
  subset : C ⊆ O

namespace IsLineSaddle

variable {e : OpenPartialHomeomorph (S × ℝ) M} {f : OpenPartialHomeomorph (ℂ × ℝ) M} {O C : Set S}
  {r : ℝ}

/-- In the coordinates along the lines the saddle is a positive multiple of the time field. -/
theorem exists_mfderiv_symm (h : IsLineSaddle e f O C r) {p : ℂ × ℝ} (hp : p ∈ f.source)
    (hp' : f p ∈ e.target) : ∃ k : ℝ, 0 < k ∧
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun p => e.symm (f p)) p (-p.1, 2 * p.2) =
        ((0 : ℂ), k) := by
  obtain ⟨k, hk, h1⟩ := h.mfderiv_apply p hp hp'
  refine ⟨k⁻¹, inv_pos.2 hk, ?_⟩
  have h2 : e.MDifferentiable (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) :=
    ⟨h.isSmoothChart_line.contMDiffOn.mdifferentiableOn (by simp),
      h.isSmoothChart_line.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have h3 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun p => e.symm (f p)) p
      (-p.1, 2 * p.2) = mfderiv (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) e.symm (f p)
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p (-p.1, 2 * p.2)) :=
    congrArg (fun L : ℂ × ℝ →L[ℝ] ℂ × ℝ => L (-p.1, 2 * p.2)) (mfderiv_comp p
      (h2.mdifferentiableAt_symm hp') ((h.isSmoothChart.contMDiffOn.contMDiffAt
        (f.open_source.mem_nhds hp)).mdifferentiableAt (by simp)))
  have h4 : mfderiv (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) e.symm (f p)
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (e.symm (f p)) ((0 : ℂ), (1 : ℝ))) =
        ((0 : ℂ), (1 : ℝ)) := by
    refine Eq.trans ?_ (congrArg (fun L : ℂ × ℝ →L[ℝ] ℂ × ℝ => L ((0 : ℂ), (1 : ℝ)))
      (h2.symm_comp_deriv (e.map_target hp')))
    exact (congrArg (fun x : M => (mfderiv (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) e.symm x :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ) (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e
        (e.symm (f p)) ((0 : ℂ), (1 : ℝ)))) (e.right_inv hp')).symm
  rw [h3]
  rw [h1] at h4
  have h5 := congrArg (fun v : ℂ × ℝ => k⁻¹ • v) h4
  refine Eq.trans ?_ (h5.trans ?_)
  · refine Eq.trans ?_ (map_smul (mfderiv (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) e.symm (f p)) k⁻¹ _)
    rw [inv_smul_smul₀ hk.ne']
  · simp

/-- In the coordinates of the saddle the lines of the surface run along the saddle. -/
theorem exists_hasDerivAt (h : IsLineSaddle e f O C r) {p : S} {s : ℝ} (hs : (p, s) ∈ e.source)
    (hf : e (p, s) ∈ f.target) : ∃ k : ℝ, 0 < k ∧ HasDerivAt (fun s => f.symm (e (p, s)))
      (k • (-(f.symm (e (p, s))).1, 2 * (f.symm (e (p, s))).2)) s := by
  set q := f.symm (e (p, s))
  have hfq : f q = e (p, s) := f.right_inv hf
  have hq : q ∈ f.source := f.map_target hf
  obtain ⟨k, hk, h1⟩ := h.mfderiv_apply q hq (hfq ▸ e.map_source hs)
  refine ⟨k, hk, ?_⟩
  have h2 : f.MDifferentiable 𝓘(ℝ, ℂ × ℝ) (𝓡 3) :=
    ⟨h.isSmoothChart.contMDiffOn.mdifferentiableOn (by simp),
      h.isSmoothChart.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have h3 := (h2.mdifferentiableAt_symm hf).hasMFDerivAt.comp s
    (((h.isSmoothChart_line.eventually_contMDiffAt hs).self_of_nhds.mdifferentiableAt
      (by simp)).hasMFDerivAt.comp s ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) p s).prodMk
        (hasMFDerivAt_id s)))
  set L₁ : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (p, s)
  set L₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) f.symm (e (p, s))
  have h4 : HasFDerivAt (fun s => f.symm (e (p, s)))
      (L₂ ∘L L₁ ∘L (0 : ℝ →L[ℝ] ℂ).prod (.id ℝ ℝ)) s := hasMFDerivAt_iff_hasFDerivAt.1 h3
  refine h4.hasDerivAt.congr_deriv ?_
  set v : ℂ × ℝ := (-q.1, 2 * q.2)
  set L₃ : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f q
  have h5 : L₁ (0, 1) = k • L₃ v := by
    refine Eq.trans ?_ h1
    exact congrArg (fun x : S × ℝ => (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) e x :
      ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (0, 1)) (by rw [hfq, e.left_inv hs])
  have h6 : L₂ (L₃ v) = v := by
    refine Eq.trans ?_ (congrArg (fun L : ℂ × ℝ →L[ℝ] ℂ × ℝ => L v) (h2.symm_comp_deriv hq))
    exact congrArg (fun x : M => (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) f.symm x :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ) (L₃ v)) hfq.symm
  change L₂ (L₁ (0, 1)) = k • v
  rw [h5, map_smul, h6]

/-- The zero is not on a line. -/
theorem notMem (h : IsLineSaddle e f O C r) : f 0 ∉ e.target := by
  intro h0
  obtain ⟨k, hk, h1⟩ := h.exists_mfderiv_symm (h.ball_subset (mem_ball_self h.pos)) h0
  have h2 : ((-(0 : ℂ × ℝ).1, 2 * (0 : ℂ × ℝ).2) : ℂ × ℝ) = 0 := by simp
  rw [h2] at h1
  exact hk.ne (congrArg Prod.snd ((map_zero _).symm.trans h1))

/-- The place and the time depend smoothly on the point of the saddle. -/
theorem mdifferentiableAt_symm (h : IsLineSaddle e f O C r) {p : ℂ × ℝ} (hp : p ∈ f.source)
    (hp' : f p ∈ e.target) :
    MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun p => e.symm (f p)) p :=
  ((h.isSmoothChart_line.symm.eventually_contMDiffAt hp').self_of_nhds.comp p
    (h.isSmoothChart.eventually_contMDiffAt hp).self_of_nhds).mdifferentiableAt (by simp)

/-- The place has derivative zero along a line of the saddle. -/
theorem hasMFDerivAt (h : IsLineSaddle e f O C r) {u : ℂ} {A R : ℝ} (hR : R ≠ 0)
    (hp : saddlePoint u A R ∈ f.source) (hp' : f (saddlePoint u A R) ∈ e.target) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun R => (e.symm (f (saddlePoint u A R))).1) R
      (0 : ℝ →L[ℝ] ℂ) := by
  have h1 := (hasDerivAt_saddlePoint u A hR).hasFDerivAt.hasMFDerivAt
  have h2 := (h.mdifferentiableAt_symm hp hp').hasMFDerivAt
  have h3 := (hasMFDerivAt_fst _).comp R (h2.comp R h1)
  obtain ⟨k, hk, h4⟩ := h.exists_mfderiv_symm hp hp'
  refine h3.congr_mfderiv ?_
  refine ContinuousLinearMap.ext_ring ?_
  set v : ℂ × ℝ := (-(saddlePoint u A R).1, 2 * (saddlePoint u A R).2)
  set L : ℂ × ℝ →L[ℝ] ℂ × ℝ := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun p => e.symm (f p))
    (saddlePoint u A R)
  change (L ((1 : ℝ) • -R⁻¹ • v)).1 = 0
  rw [one_smul, map_smul, show L v = (0, k) from h4, Prod.smul_fst, smul_zero]

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- The place does not change along a line of the saddle. -/
theorem eventually_foot_eq (h : IsLineSaddle e f O C r) {u : ℂ} {A R : ℝ} (hR : 0 < R)
    (hp : saddlePoint u A R ∈ f.source) (hp' : f (saddlePoint u A R) ∈ e.target) :
    ∀ᶠ R' in 𝓝 R, (saddlePoint u A R' ∈ f.source ∧ f (saddlePoint u A R') ∈ e.target) ∧
      (e.symm (f (saddlePoint u A R'))).1 = (e.symm (f (saddlePoint u A R))).1 := by
  have h1 : ∀ᶠ R' in 𝓝 R, saddlePoint u A R' ∈ f.source ∧ f (saddlePoint u A R') ∈ e.target := by
    have h2 := (hasDerivAt_saddlePoint u A hR.ne').continuousAt
    have h3 := h2.eventually (f.open_source.mem_nhds hp)
    exact h3.and ((h2.tendsto.comp tendsto_id).eventually
      ((f.continuousAt hp).eventually (e.open_target.mem_nhds hp')))
  have h0 : (0 : ℝ →L[ℝ] ℂ) = (1 : ℝ →L[ℝ] ℝ).smulRight (0 : ℂ) :=
    ContinuousLinearMap.ext fun x => (smul_zero x).symm
  refine h1.and ?_
  refine isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless (I := 𝓘(ℝ, ℂ))
    (v := fun _ => (0 : ℂ)) ?_ ?_ ?_ ?_
  · exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℂ) : S → Type _)).contMDiffAt
  · filter_upwards [h1, lt_mem_nhds hR] with R' hR' hR0
    exact (h.hasMFDerivAt hR0.ne' hR'.1 hR'.2).congr_mfderiv h0
  · filter_upwards with R'
    exact (hasMFDerivAt_const _ _).congr_mfderiv h0
  · rfl

variable [T2Space M]

/-- Near the zero a line of the saddle is on a line of the surface if one of its points is. -/
theorem forall_foot_eq (h : IsLineSaddle e f O C r) {u : ℂ} (hu : u ≠ 0) {A : ℝ} {J : Set ℝ}
    (hJ : IsPreconnected J) (hJr : ∀ R ∈ J, 0 < R ∧ saddlePoint u A R ∈ ball 0 r) {R₀ : ℝ}
    (h₀ : R₀ ∈ J) (he : f (saddlePoint u A R₀) ∈ e.target) : ∀ R ∈ J,
      f (saddlePoint u A R) ∈ e.target ∧
        (e.symm (f (saddlePoint u A R))).1 = (e.symm (f (saddlePoint u A R₀))).1 := by
  set p := (e.symm (f (saddlePoint u A R₀))).1
  set G : Set ℝ := {R | (0 < R ∧ saddlePoint u A R ∈ f.source ∧ f (saddlePoint u A R) ∈ e.target) ∧
    (e.symm (f (saddlePoint u A R))).1 = p}
  have hG : IsOpen G := by
    refine isOpen_iff_mem_nhds.2 fun R hR => ?_
    filter_upwards [h.eventually_foot_eq hR.1.1 hR.1.2.1 hR.1.2.2, lt_mem_nhds hR.1.1] with R' h1 h2
    exact ⟨⟨h2, h1.1⟩, h1.2.trans hR.2⟩
  have hp : p ∈ O := ((h.mem_source_iff _).1 (e.map_target he)).1
  refine fun R hR => ((hJ.subset_of_closure_inter_subset hG ⟨R₀, h₀, ⟨(hJr R₀ h₀).1,
    h.ball_subset (hJr R₀ h₀).2, he⟩, rfl⟩ ?_) hR).imp (fun h1 => h1.2.2) id
  rintro R ⟨hR, hRJ⟩
  obtain ⟨x, hxG, hx⟩ := mem_closure_iff_seq_limit.1 hR
  have hc := (hasDerivAt_saddlePoint u A (hJr R hRJ).1.ne').continuousAt
  have hfx : Tendsto (fun n => f (saddlePoint u A (x n))) atTop (𝓝 (f (saddlePoint u A R))) :=
    (f.continuousAt (h.ball_subset (hJr R hRJ).2)).tendsto.comp (hc.tendsto.comp hx)
  have h1 : ∀ᶠ n in atTop, (e.symm (f (saddlePoint u A (x n)))).2 ∈ Icc (-(1 / 8) : ℝ) (1 / 8) := by
    filter_upwards [(hc.tendsto.comp hx).eventually (isOpen_ball.mem_nhds (hJr R hRJ).2)] with n hn
    exact abs_le.1 (h.abs_time_le _ hn (hxG n).1.2.2)
  obtain ⟨s, hs, φ, hφ, hφs⟩ := isCompact_Icc.tendsto_subseq' h1.frequently
  have h2 (n : ℕ) : e (p, (e.symm (f (saddlePoint u A (x n)))).2) = f (saddlePoint u A (x n)) := by
    rw [← (hxG n).2]
    exact e.right_inv (hxG n).1.2.2
  have h3 (n : ℕ) : (p, (e.symm (f (saddlePoint u A (x n)))).2) ∈ e.source := by
    rw [← (hxG n).2]
    exact e.map_target (hxG n).1.2.2
  by_cases hps : (p, s) ∈ e.source
  · have h4 : f (saddlePoint u A R) = e (p, s) := by
      refine tendsto_nhds_unique (hfx.comp hφ.tendsto_atTop) ?_
      refine (((e.continuousAt hps).tendsto.comp (tendsto_const_nhds.prodMk_nhds hφs))).congr
        fun n => h2 (φ n)
    refine ⟨⟨(hJr R hRJ).1, h.ball_subset (hJr R hRJ).2, h4 ▸ e.map_source hps⟩, ?_⟩
    rw [h4, e.left_inv hps]
  · exfalso
    have h4 : 0 ≤ s ∧ p ∈ C := by
      by_contra h4
      refine hps ((h.mem_source_iff _).2 ⟨hp, (abs_le.2 hs).trans_lt (by norm_num), fun h5 h6 =>
        h4 ⟨h5, h6⟩⟩)
    have h5 (n : ℕ) : (e.symm (f (saddlePoint u A (x n)))).2 < 0 :=
      not_le.1 fun h5 => ((h.mem_source_iff _).1 (h3 n)).2.2 h5 h4.2
    have h6 : s = 0 := le_antisymm (le_of_tendsto' hφs fun n => (h5 _).le) h4.1
    have h7 := tendsto_nhds_unique (hfx.comp hφ.tendsto_atTop) (((h.tendsto_line p h4.2).comp
      (tendsto_nhdsWithin_iff.2 ⟨h6 ▸ hφs, .of_forall fun n => h5 (φ n)⟩)).congr fun n => h2 (φ n))
    have h8 := f.injOn (h.ball_subset (hJr R hRJ).2) (h.ball_subset (mem_ball_self h.pos)) h7
    exact mul_ne_zero (ofReal_ne_zero.2 (hJr R hRJ).1.ne') hu (congrArg Prod.fst h8)

/-- A line of the saddle in the plane `y = 0` runs into the zero. -/
theorem forall_foot_eq_zero (h : IsLineSaddle e f O C r) {u : ℂ} (hu : ‖u‖ = 1) {R₀ : ℝ}
    (h₀ : R₀ ∈ Ioo 0 r) (he : f (saddlePoint u 0 R₀) ∈ e.target) : ∀ R ∈ Ioo 0 r,
      f (saddlePoint u 0 R) ∈ e.target ∧
        (e.symm (f (saddlePoint u 0 R))).1 = (e.symm (f (saddlePoint u 0 R₀))).1 :=
  h.forall_foot_eq (norm_ne_zero_iff.1 (hu ▸ one_ne_zero)) isPreconnected_Ioo (fun R hR => ⟨hR.1,
    saddlePoint_mem_ball hu hR (by rw [abs_zero]; exact mul_pos h.pos (pow_pos hR.1 2))⟩) h₀ he

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space M] in
/-- Lines in the plane `y = 0` tend to the zero. -/
theorem tendsto_saddlePoint_zero (h : IsLineSaddle e f O C r) (u : ℂ) :
    Tendsto (fun R => f (saddlePoint u 0 R)) (𝓝[>] 0) (𝓝 (f 0)) := by
  have h1 : Tendsto (saddlePoint u 0) (𝓝 0) (𝓝 0) := by
    have h2 : saddlePoint u 0 = fun R : ℝ => ((R : ℂ) * u, (0 : ℝ)) :=
      funext fun R => by rw [saddlePoint, zero_div]
    rw [h2]
    have h3 : Continuous fun R : ℝ => ((R : ℂ) * u, (0 : ℝ)) := by fun_prop
    exact h3.tendsto' 0 0 (Prod.ext (by simp) rfl)
  exact ((f.continuousAt (h.ball_subset (mem_ball_self h.pos))).tendsto.comp h1).mono_left
    nhdsWithin_le_nhds

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space M] in
/-- The time tends to zero along a line in the plane `y = 0`. -/
theorem tendsto_time_zero (h : IsLineSaddle e f O C r) {u : ℂ}
    (he : ∀ R ∈ Ioo 0 r, f (saddlePoint u 0 R) ∈ e.target) :
    Tendsto (fun R => (e.symm (f (saddlePoint u 0 R))).2) (𝓝[>] 0) (𝓝 0) :=
  h.tendsto_time.comp (tendsto_nhdsWithin_iff.2 ⟨h.tendsto_saddlePoint_zero u, by
    filter_upwards [Ioo_mem_nhdsGT h.pos] with R hR using he R hR⟩)

/-- The lines that run into the zero belong to the curve `C`. -/
theorem foot_mem (h : IsLineSaddle e f O C r) {u : ℂ} (hu : ‖u‖ = 1) {R : ℝ} (hR : R ∈ Ioo 0 r)
    (he : f (saddlePoint u 0 R) ∈ e.target) : (e.symm (f (saddlePoint u 0 R))).1 ∈ C := by
  by_contra hC
  have h1 := h.forall_foot_eq_zero hu hR he
  set p := (e.symm (f (saddlePoint u 0 R))).1
  have hp : (p, (0 : ℝ)) ∈ e.source := (h.mem_source_iff _).2
    ⟨((h.mem_source_iff _).1 (e.map_target he)).1, by norm_num, fun _ => hC⟩
  have h2 := (e.continuousAt hp).tendsto.comp
    ((tendsto_const_nhds (x := p)).prodMk_nhds (h.tendsto_time_zero fun R hR => (h1 R hR).1))
  have h3 : f 0 = e (p, 0) := by
    refine tendsto_nhds_unique (h.tendsto_saddlePoint_zero u) (h2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT h.pos] with R' hR'
    change e (p, (e.symm (f (saddlePoint u 0 R'))).2) = _
    rw [← (h1 R' hR').2]
    exact e.right_inv (h1 R' hR').1
  exact h.notMem (h3 ▸ e.map_source hp)

/-- The lines of the points of the curve `C` run into the zero in the plane `y = 0`. -/
theorem exists_direction (h : IsLineSaddle e f O C r) {p : S} (hp : p ∈ C) : ∃ u : ℂ, ‖u‖ = 1 ∧
    ∀ R ∈ Ioo 0 r, f (saddlePoint u 0 R) ∈ e.target ∧ (e.symm (f (saddlePoint u 0 R))).1 = p := by
  have h0 : (0 : ℂ × ℝ) ∈ f.source := h.ball_subset (mem_ball_self h.pos)
  have h1 : Tendsto (fun s => f.symm (e (p, s))) (𝓝[<] 0) (𝓝 0) := by
    have h1 := (f.continuousAt_symm (f.map_source h0)).tendsto.comp (h.tendsto_line p hp)
    rwa [f.left_inv h0] at h1
  have h2 : ∀ᶠ s in 𝓝[<] (0 : ℝ), (p, s) ∈ e.source ∧ e (p, s) ∈ f.target ∧
      f.symm (e (p, s)) ∈ ball 0 r := by
    filter_upwards [(h.tendsto_line p hp).eventually (f.open_target.mem_nhds (f.map_source h0)),
      h1.eventually (ball_mem_nhds 0 h.pos), Ioo_mem_nhdsLT (show (-(1 / 4) : ℝ) < 0 by norm_num)]
      with s h3 h4 h5
    exact ⟨(h.mem_source_iff _).2 ⟨h.subset hp, abs_lt.2 ⟨h5.1, h5.2.trans (by norm_num)⟩,
      fun h6 => (h5.2.not_ge h6).elim⟩, h3, h4⟩
  obtain ⟨l, hl, h3⟩ := (mem_nhdsLT_iff_exists_Ioo_subset (a := (0 : ℝ))).1 h2
  have h4 : MonotoneOn (fun s => (f.symm (e (p, s))).2 ^ 2) (Ioo l 0) := by
    have h5 (s : ℝ) (hs : s ∈ Ioo l 0) : ∃ k : ℝ, 0 < k ∧ HasDerivAt
        (fun s => (f.symm (e (p, s))).2 ^ 2) (4 * k * (f.symm (e (p, s))).2 ^ 2) s := by
      obtain ⟨k, hk, h5⟩ := h.exists_hasDerivAt (h3 hs).1 (h3 hs).2.1
      refine ⟨k, hk, ?_⟩
      have h6 := (hasFDerivAt_snd.comp_hasDerivAt s h5).fun_pow 2
      refine h6.congr_deriv ?_
      simp
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Ioo l 0) (fun s hs => ?_) (fun s hs => ?_)
      fun s hs => ?_
    · obtain ⟨k, -, h6⟩ := h5 s hs
      exact h6.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at hs
      obtain ⟨k, -, h6⟩ := h5 s hs
      exact h6.differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hs
      obtain ⟨k, hk, h6⟩ := h5 s hs
      rw [h6.deriv]
      positivity
  have h5 (s : ℝ) (hs : s ∈ Ioo l 0) : (f.symm (e (p, s))).2 = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))
    have h6 : Tendsto (fun s => (f.symm (e (p, s))).2 ^ 2) (𝓝[<] 0) (𝓝 0) := by
      have h6 := ((continuous_snd.tendsto (0 : ℂ × ℝ)).comp h1).pow 2
      simpa [Function.comp_def] using h6
    refine ge_of_tendsto h6 ?_
    filter_upwards [Ioo_mem_nhdsLT hs.2] with s' hs'
    exact h4 hs ⟨hs.1.trans hs'.1, hs'.2⟩ hs'.1.le
  obtain ⟨s, hs⟩ : (Ioo l 0).Nonempty := nonempty_Ioo.2 hl
  set q := f.symm (e (p, s))
  have hfq : f q = e (p, s) := f.right_inv (h3 hs).2.1
  have hq : q.1 ≠ 0 := fun hq => h.notMem (by
    rw [← show q = 0 from Prod.ext hq (h5 s hs), hfq]
    exact e.map_source (h3 hs).1)
  have hqn := norm_pos_iff.2 hq
  have h6 : saddlePoint (q.1 / ‖q.1‖) 0 ‖q.1‖ = q := by
    refine Prod.ext (mul_div_cancel₀ _ (ofReal_ne_zero.2 hqn.ne')) ?_
    rw [saddlePoint, zero_div]
    exact (h5 s hs).symm
  have h7 : ‖q.1 / ‖q.1‖‖ = 1 := by
    rw [norm_div, norm_real, norm_norm, div_self hqn.ne']
  refine ⟨q.1 / ‖q.1‖, h7, fun R hR => ?_⟩
  have h8 := h.forall_foot_eq_zero h7 (R₀ := ‖q.1‖) ⟨hqn, (norm_fst_le q).trans_lt
    (mem_ball_zero_iff.1 (h3 hs).2.2)⟩ (by rw [h6, hfq]; exact e.map_source (h3 hs).1) R hR
  rw [h6, hfq, e.left_inv (h3 hs).1] at h8
  exact h8

/-- A line that runs into the zero has one direction. -/
theorem direction_unique (h : IsLineSaddle e f O C r) {u u' : ℂ} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    {R R' : ℝ} (hR : R ∈ Ioo 0 r) (hR' : R' ∈ Ioo 0 r) (he : f (saddlePoint u 0 R) ∈ e.target)
    (he' : f (saddlePoint u' 0 R') ∈ e.target)
    (heq : (e.symm (f (saddlePoint u 0 R))).1 = (e.symm (f (saddlePoint u' 0 R'))).1) :
    u = u' := by
  have h1 {u : ℂ} (hu : ‖u‖ = 1) {R : ℝ} (hR : R ∈ Ioo 0 r)
      (he : f (saddlePoint u 0 R) ∈ e.target) :
      (e.symm (f (saddlePoint u 0 R))).2 < 0 ∧ ∀ m ∈ Ico (e.symm (f (saddlePoint u 0 R))).2 0,
        ∃ R₁ ∈ Ioo 0 r, (e.symm (f (saddlePoint u 0 R₁))).2 = m := by
    have h2 := h.forall_foot_eq_zero hu hR he
    refine ⟨not_le.1 fun h3 => ((h.mem_source_iff _).1 (e.map_target he)).2.2 h3
      (h.foot_mem hu hR he), fun m hm => ?_⟩
    have h3 : ContinuousOn (fun R => (e.symm (f (saddlePoint u 0 R))).2) (Ioo 0 r) := by
      intro R hR
      have h4 := saddlePoint_mem_ball hu hR (A := 0)
        (by rw [abs_zero]; exact mul_pos h.pos (pow_pos hR.1 2))
      have h5 : ContinuousAt (fun R => f (saddlePoint u 0 R)) R :=
        (f.continuousAt (h.ball_subset h4)).comp (hasDerivAt_saddlePoint u 0 hR.1.ne').continuousAt
      have h6 : ContinuousAt (fun R => e.symm (f (saddlePoint u 0 R))) R :=
        (e.continuousAt_symm (h2 R hR).1).tendsto.comp h5
      exact h6.snd.continuousWithinAt
    have h4 := (isPreconnected_Ioo.image _ h3).ordConnected
    have h5 : ∀ᶠ R in 𝓝[>] (0 : ℝ), m < (e.symm (f (saddlePoint u 0 R))).2 ∧ R ∈ Ioo 0 r :=
      ((h.tendsto_time_zero fun R hR => (h2 R hR).1).eventually (lt_mem_nhds hm.2)).and
        (Ioo_mem_nhdsGT h.pos)
    obtain ⟨R₂, h6, h7⟩ := h5.exists
    exact h4.out (mem_image_of_mem _ hR) (mem_image_of_mem _ h7) ⟨hm.1, h6.le⟩
  set m := max (e.symm (f (saddlePoint u 0 R))).2 (e.symm (f (saddlePoint u' 0 R'))).2
  have hm : m < 0 := max_lt (h1 hu hR he).1 (h1 hu' hR' he').1
  obtain ⟨R₁, hR₁, h2⟩ := (h1 hu hR he).2 m ⟨le_max_left _ _, hm⟩
  obtain ⟨R₂, hR₂, h3⟩ := (h1 hu' hR' he').2 m ⟨le_max_right _ _, hm⟩
  have h4 := h.forall_foot_eq_zero hu hR he R₁ hR₁
  have h5 := h.forall_foot_eq_zero hu' hR' he' R₂ hR₂
  have h6 := e.symm.injOn h4.1 h5.1 (Prod.ext (h4.2.trans (heq.trans h5.2.symm)) (h2.trans h3.symm))
  have h7 {u : ℂ} (hu : ‖u‖ = 1) {R : ℝ} (hR : R ∈ Ioo 0 r) : saddlePoint u 0 R ∈ f.source :=
    h.ball_subset (saddlePoint_mem_ball hu hR
      (by rw [abs_zero]; exact mul_pos h.pos (pow_pos hR.1 2)))
  have h8 : (R₁ : ℂ) * u = R₂ * u' := congrArg Prod.fst (f.injOn (h7 hu hR₁) (h7 hu' hR₂) h6)
  have h9 : R₁ = R₂ := by
    have h9 := congrArg norm h8
    rwa [norm_mul, norm_mul, hu, hu', mul_one, mul_one, norm_real, norm_real,
      Real.norm_of_nonneg hR₁.1.le, Real.norm_of_nonneg hR₂.1.le] at h9
  rw [h9] at h8
  exact mul_left_cancel₀ (ofReal_ne_zero.2 hR₂.1.ne') h8

end IsLineSaddle

end SeibergWitten.HeegaardPlug
