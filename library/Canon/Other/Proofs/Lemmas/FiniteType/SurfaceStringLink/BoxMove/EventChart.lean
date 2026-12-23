import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Component
import Canon.Other.Proofs.Lemmas.FiniteType.Box.SubBox
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Charts in which a component stands upright at a meeting

At a transverse meeting a bar has a chart, equal to the given one on the bar and at the slots, in
which the component met is a vertical line: space is turned about the axis of the bar and sheared
along horizontal planes.

## Main definitions

* `Canon.SlabTangle.barTurn`: a turn about the axis of the bar by an angle depending on the place;
* `Canon.SlabTangle.barShift`: a horizontal shift depending on the place and the height.

## Main results

* `Canon.SlabTangle.BarFamily.exists_upright`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N : ℕ}

/-- An injective change of space with injective differential that is the identity near some point
keeps an embedding positive. -/
theorem isPositiveEmbedding_comp_of_eq_self {e Θ : V → V}
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) e) (hΘ : ContDiff ℝ ∞ Θ)
    (hinj : Injective Θ) (hd : ∀ x, Injective (fderiv ℝ Θ x)) {y₀ : V}
    (h₀ : Θ =ᶠ[𝓝 y₀] id) :
    Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ Θ) := by
  have hc : Continuous fun y => (fderiv ℝ Θ y).det :=
    ContinuousLinearMap.continuous_det.comp (hΘ.continuous_fderiv (by simp))
  have hne : ∀ y, (fderiv ℝ Θ y).det ≠ 0 := fun y hy => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero hy).ne'
    exact hv0 (hd y (by simpa using hv))
  have h1 : (fderiv ℝ Θ y₀).det = 1 := by
    rw [h₀.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  have hpos : ∀ x, 0 < (fderiv ℝ Θ x).det := fun x => by
    by_contra hx
    obtain ⟨y, -, hy⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ y₀)
      hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hx, by rw [h1]; exact zero_le_one⟩)
    exact hne y hy
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving (he.2.1.comp hΘ.contMDiff)
    (he.1.injective.comp hinj) (he.isOrientationPreserving.comp (fun x => ?_)
      (he.2.1.mdifferentiable (by simp)) (hΘ.contMDiff.mdifferentiable (by simp)))
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv]
  exact hpos x

/-- The turn about the axis of the bar by the angle `θ x` at the place `x`. -/
def barTurn (θ : ℝ → ℝ) (x : V) : V :=
  !₂[x 0, Real.cos (θ (x 0)) * x 1 - Real.sin (θ (x 0)) * (x 2 - 1 / 2),
    1 / 2 + (Real.sin (θ (x 0)) * x 1 + Real.cos (θ (x 0)) * (x 2 - 1 / 2))]

/-- The horizontal shift by `(A x z, B x z)` at the place `x` and the height `z`. -/
def barShift (A B : ℝ → ℝ → ℝ) (x : V) : V :=
  !₂[x 0 + A (x 0) (x 2), x 1 + B (x 0) (x 2), x 2]

theorem barTurn_of_eq_zero {θ : ℝ → ℝ} {x : V} (h : θ (x 0) = 0) : barTurn θ x = x := by
  ext i
  fin_cases i <;> simp [barTurn, h]

theorem barTurn_barPoint (θ : ℝ → ℝ) (x : ℝ) : barTurn θ (barPoint x) = barPoint x := by
  simp [barTurn, barPoint]

theorem barTurn_neg (θ : ℝ → ℝ) (x : V) : barTurn (-θ) (barTurn θ x) = x := by
  have h := Real.sin_sq_add_cos_sq (θ (x 0))
  ext i
  fin_cases i <;> simp [barTurn]
  · linear_combination x 1 * h
  · linear_combination (x 2 - 2⁻¹) * h

theorem contDiff_barTurn {θ : ℝ × V → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun r : ℝ × V => barTurn (fun _ => θ r) r.2 := by
  have hc : ∀ i, ContDiff ℝ ∞ fun r : ℝ × V => r.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [barTurn]
  · exact hc 0
  · exact ((Real.contDiff_cos.comp hθ).mul (hc 1)).sub
      ((Real.contDiff_sin.comp hθ).mul ((hc 2).sub contDiff_const))
  · exact contDiff_const.add (((Real.contDiff_sin.comp hθ).mul (hc 1)).add
      ((Real.contDiff_cos.comp hθ).mul ((hc 2).sub contDiff_const)))

theorem contDiff_barTurn_fixed {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (barTurn θ) :=
  (contDiff_barTurn (θ := fun r => θ (r.2 0)) (hθ.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd))).comp
    (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)

theorem injective_fderiv_barTurn {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (x : V) :
    Injective (fderiv ℝ (barTurn θ) x) := by
  have h := (((contDiff_barTurn_fixed hθ.neg).differentiable (by simp) _).hasFDerivAt.comp x
    ((contDiff_barTurn_fixed hθ).differentiable (by simp) x).hasFDerivAt)
  rw [show barTurn (fun x => -θ x) ∘ barTurn θ = id from funext (barTurn_neg θ)] at h
  exact LeftInverse.injective fun v =>
    (DFunLike.congr_fun (h.unique (hasFDerivAt_id x)) v)

theorem barShift_barPoint {A B : ℝ → ℝ → ℝ} {x : ℝ} (hA : A x (1 / 2) = 0) (hB : B x (1 / 2) = 0) :
    barShift A B (barPoint x) = barPoint x := by
  simp only [one_div] at hA hB
  simp [barShift, barPoint, hA, hB]

theorem barShift_of_eq_zero {A B : ℝ → ℝ → ℝ} {x : V} (hA : A (x 0) (x 2) = 0)
    (hB : B (x 0) (x 2) = 0) : barShift A B x = x := by
  ext i
  fin_cases i <;> simp [barShift, hA, hB]

theorem contDiff_barShift {A B : ℝ → ℝ → ℝ} (hA : ContDiff ℝ ∞ fun r : ℝ × ℝ => A r.1 r.2)
    (hB : ContDiff ℝ ∞ fun r : ℝ × ℝ => B r.1 r.2) : ContDiff ℝ ∞ (barShift A B) := by
  have hc : ∀ i, ContDiff ℝ ∞ fun x : V => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [barShift]
  · exact (hc 0).add (hA.comp ((hc 0).prodMk (hc 2)))
  · exact (hc 1).add (hB.comp ((hc 0).prodMk (hc 2)))
  · exact hc 2

/-- A horizontal shift that moves no place over another is injective and has injective
differential. -/
theorem barShift_injective {A B : ℝ → ℝ → ℝ} (hA : ContDiff ℝ ∞ fun r : ℝ × ℝ => A r.1 r.2)
    (hB : ContDiff ℝ ∞ fun r : ℝ × ℝ => B r.1 r.2)
    (hd : ∀ z x, 0 < 1 + deriv (fun y => A y z) x) :
    Injective (barShift A B) ∧ ∀ x, Injective (fderiv ℝ (barShift A B) x) := by
  have hAz : ∀ z x, HasDerivAt (fun y => A y z) (deriv (fun y => A y z) x) x := fun z x =>
    ((hA.comp (f := fun y : ℝ => (y, z)) (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp) x).hasDerivAt
  have hmono : ∀ z, StrictMono fun y => y + A y z := fun z =>
    strictMono_of_deriv_pos fun x => by
      rw [((hasDerivAt_id' x).fun_add (hAz z x)).deriv]
      exact hd z x
  refine ⟨fun a b e => ?_, fun x => (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  · have h0 := congrArg (fun y : V => y 0) e
    have h1 := congrArg (fun y : V => y 1) e
    have h2 := congrArg (fun y : V => y 2) e
    simp [barShift] at h0 h1 h2
    rw [h2] at h0 h1
    have e0 := (hmono _).injective h0
    rw [e0] at h1
    ext i
    fin_cases i <;> simp [e0, h2]
    linarith
  · have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h := ((contDiff_barShift hA hB).differentiable (by simp) x).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hline (by simp)
    rw [hv] at h
    have hi : ∀ i, HasDerivAt (fun s : ℝ => barShift A B (x + s • v) i) 0 0 := fun i => by
      simpa [comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    have hv2 : v 2 = 0 := (hi 2).unique (by
      simpa [barShift] using ((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (x 2)) |>.symm
    have hy : HasDerivAt (fun s : ℝ => x 0 + s * v 0) (v 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (x 0)
    have hA0 := hy.fun_add ((hAz (x 2) (x 0)).comp_of_eq 0 hy (by simp))
    have hv0 : v 0 = 0 := by
      have e := (hi 0).unique (by simpa [barShift, comp_def, hv2] using hA0)
      have := hd (x 2) (x 0)
      by_contra hne
      exact hne (eq_zero_of_ne_zero_of_mul_left_eq_zero this.ne' (by linear_combination -e))
    have hv1 : v 1 = 0 := by
      refine (hi 1).unique ?_ |>.symm
      simpa [barShift, hv0, hv2] using
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (x 1)).add_const (B (x 0) (x 2))
    ext i
    fin_cases i <;> simp [hv0, hv1, hv2]

namespace BarFamily

variable {d : MoveData n h N} (F : BarFamily d)

/-- The gap between the bar and a component at a time, a place and a parameter. -/
def gap (k : Fin n ⊕ Fin h) (r : ℝ × ℝ × ℝ) : V :=
  F.chart r.1 (barPoint r.2.1) - (F.tangle r.1).component k r.2.2

theorem contDiff_gap (k : Fin n ⊕ Fin h) : ContDiff ℝ ∞ (F.gap k) := by
  have hb : ContDiff ℝ ∞ (barPoint : ℝ → V) := by
    refine contDiff_euclidean.2 fun l => ?_
    fin_cases l <;> simp [barPoint] <;> fun_prop
  exact (F.smooth_chart.comp (contDiff_fst.prodMk (hb.comp (contDiff_fst.comp contDiff_snd)))).sub
    ((F.contDiff_component_uncurry k).comp (f := fun r : ℝ × ℝ × ℝ => (r.1, r.2.2))
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))

/-- At a transverse meeting there is a chart equal to the given one on the bar and on the vertical
lines over the slots, joined to it among such charts, in which the component met is vertical. -/
theorem exists_upright {q : ℝ × ℝ × (Fin n ⊕ Fin h) × ℝ} (hq : q ∈ F.meetings)
    (ht : q.2.2.2 ∈ Ioo (0 : ℝ) 1) (htr : F.IsTransverse q) :
    ∃ W : ℝ → V → V, ContDiff ℝ ∞ (uncurry W) ∧
      (∀ (τ : ℝ) (e : V → V), Skein.IsPositiveEmbedding (standardOrientation 3) e →
        Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ W τ)) ∧
      (∀ τ x, W τ (barPoint x) = barPoint x) ∧
      (∀ τ (p : Fin (N + 2)) z, W τ !₂[((p : ℕ) : ℝ) + 1, 0, z] = !₂[((p : ℕ) : ℝ) + 1, 0, z]) ∧
      (∀ x, W 0 x = x) ∧
      ∃ ε > (0 : ℝ), ∀ z, |z - 1 / 2| < ε → ∃ t ∈ Ioo (0 : ℝ) 1,
        (F.tangle q.1).component q.2.2.1 t = F.chart q.1 (W 1 !₂[q.2.1, 0, z]) := by
  obtain ⟨s₀, x₀, k₀, t₀⟩ := q
  obtain ⟨-, -, hxp, he⟩ := hq
  simp only at ht hxp he ⊢
  set e := F.chart s₀
  set comp := (F.tangle s₀).component k₀
  have hpos := F.isPositiveEmbedding s₀
  have hes : ContDiff ℝ ∞ e := F.smooth_chart.comp (contDiff_prodMk_right s₀)
  have hcs : ContDiff ℝ ∞ comp := (F.tangle s₀).contDiff_component k₀
  -- the component seen in the chart
  have hbij : Bijective (fderiv ℝ e (barPoint x₀)) := by
    rw [← mfderiv_eq_fderiv]
    exact hpos.bijective_mfderiv _
  obtain ⟨ψ, hψx, -, hψe, -, hψs⟩ :=
    exists_smoothChart isOpen_univ hes.contDiffOn (mem_univ (barPoint x₀)) hbij
  have hψt : comp t₀ ∈ ψ.target := he ▸ hψe hψx ▸ ψ.map_source hψx
  set u : ℝ → V := fun t => ψ.symm (comp t)
  have hu₀ : u t₀ = barPoint x₀ := by
    simp only [u]
    rw [← he, ← hψe hψx, ψ.left_inv hψx]
  have hev : ∀ᶠ t in 𝓝 t₀, comp t ∈ ψ.target :=
    hcs.continuous.continuousAt.preimage_mem_nhds (ψ.open_target.mem_nhds hψt)
  have hue : ∀ᶠ t in 𝓝 t₀, e (u t) = comp t := hev.mono fun t h => by
    simp only [u]
    rw [← hψe (ψ.map_target h), ψ.right_inv h]
  have hus : ContDiffAt ℝ ∞ u t₀ :=
    ((hψs.contDiffAt (ψ.open_target.mem_nhds hψt)).comp t₀ hcs.contDiffAt)
  set w := deriv u t₀
  have hud : HasDerivAt u w t₀ := (hus.differentiableAt (by simp)).hasDerivAt
  have hew : fderiv ℝ e (barPoint x₀) w = deriv comp t₀ :=
    (((hes.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq t₀ hud hu₀.symm)
      |>.congr_of_eventuallyEq (hue.mono fun t h => h.symm)).deriv.symm
  -- by transversality it is not along the axis
  have hw : w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    by_contra hw
    push Not at hw
    have hbar : HasDerivAt (fun τ : ℝ => barPoint (x₀ + τ * w 0)) w 0 := by
      have hw' : w = w 0 • EuclideanSpace.single 0 1 := by
        ext i
        fin_cases i <;> simp [hw.1, hw.2]
      rw [hw']
      simp only [barPoint]
      have : (fun τ : ℝ => (!₂[x₀ + τ * (w 0 • (EuclideanSpace.single 0 1 : V)) 0, 0, 1 / 2] : V)) =
          fun τ => barPoint x₀ + τ • (w 0 • (EuclideanSpace.single 0 1 : V)) := by
        funext τ
        ext i
        fin_cases i <;> simp [barPoint]
      rw [this]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (w 0 • (EuclideanSpace.single 0 1 : V))).const_add (barPoint x₀)
    have hx' : HasDerivAt (fun τ : ℝ => x₀ + τ * w 0) (w 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w 0)).const_add x₀
    have ht' : HasDerivAt (fun τ : ℝ => t₀ + τ) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add t₀
    have hline : HasDerivAt (fun τ : ℝ => ((s₀, x₀ + τ * w 0, t₀ + τ) : ℝ × ℝ × ℝ))
        ((0, w 0, 1) : ℝ × ℝ × ℝ) 0 :=
      (hasDerivAt_const (0 : ℝ) s₀).prodMk (hx'.prodMk ht')
    have h₁ := ((F.contDiff_gap k₀).differentiable (by simp) (s₀, x₀, t₀)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have h₂ : HasDerivAt (fun τ : ℝ => F.gap k₀ (s₀, x₀ + τ * w 0, t₀ + τ))
        (fderiv ℝ e (barPoint x₀) w - deriv comp t₀) 0 :=
      ((hes.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hbar (by simp)).sub
        (by simpa [comp_def] using
          ((hcs.differentiable (by simp) t₀).hasDerivAt).scomp_of_eq (0 : ℝ) ht' (by simp))
    rw [hew, sub_self] at h₂
    have := htr ((h₁.unique h₂).trans (map_zero _).symm)
    simp at this
  -- the turn
  set ζ : ℂ := ⟨w 2, -w 1⟩ with hζ
  have hζ0 : ζ ≠ 0 := fun h => by
    simp [hζ, Complex.ext_iff] at h
    exact hw.elim (fun h' => h' h.2) fun h' => h' h.1
  set r : ℝ := ‖ζ‖
  have hr : 0 < r := norm_pos_iff.2 hζ0
  have hc₁ : w 2 = r * Real.cos ζ.arg := (Complex.norm_mul_cos_arg ζ).symm
  have hc₂ : -w 1 = r * Real.sin ζ.arg := (Complex.norm_mul_sin_arg ζ).symm
  obtain ⟨ρ, hρ, hρp⟩ : ∃ ρ > (0 : ℝ), ∀ p : Fin (N + 2), ρ < |((p : ℕ) : ℝ) + 1 - x₀| :=
    (((eventually_all.2 fun p : Fin (N + 2) => eventually_lt_nhds
      (abs_pos.2 (sub_ne_zero.2 (hxp p).symm))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists.imp
      fun ρ h => ⟨h.2, h.1⟩
  set χ : ContDiffBump x₀ := ⟨ρ / 2, ρ, by linarith, by linarith⟩ with hχ
  have hχp : ∀ p : Fin (N + 2), χ (((p : ℕ) : ℝ) + 1) = 0 := fun p =>
    χ.zero_of_le_dist (by rw [Real.dist_eq]; exact (hρp p).le)
  set θ : ℝ → ℝ := fun x => ζ.arg * χ x
  set y : ℝ → V := fun t => barTurn (-θ) (u t)
  have hys : ContDiffAt ℝ ∞ y t₀ :=
    (contDiff_barTurn_fixed (contDiff_const.mul χ.contDiff).neg).contDiffAt.comp t₀ hus
  have hy₀ : y t₀ = barPoint x₀ := by simp [y, hu₀, barTurn_barPoint]
  have hyd : HasDerivAt (fun t => y t 1) 0 t₀ ∧ HasDerivAt (fun t => y t 2) r t₀ := by
    have hi : ∀ i, HasDerivAt (fun t => u t i) (w i) t₀ := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t₀ hud
    have hnear : ∀ᶠ t in 𝓝 t₀, θ (u t 0) = ζ.arg := by
      have h0 : u t₀ 0 ∈ Metric.ball x₀ (ρ / 2) := by simp [hu₀, barPoint, hρ]
      refine ((hi 0).continuousAt.eventually (Metric.isOpen_ball.mem_nhds h0)).mono fun t h => ?_
      simp [θ, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall h)]
    constructor
    · refine ((((hi 1).const_mul (Real.cos ζ.arg)).add
        (((hi 2).sub_const (1 / 2)).const_mul (Real.sin ζ.arg))).congr_deriv ?_
        ).congr_of_eventuallyEq (hnear.mono fun t h => ?_)
      · rw [hc₁, show w 1 = -(r * Real.sin ζ.arg) by linarith]
        ring
      · simp [y, barTurn, h]
    · refine (((((hi 1).const_mul (-Real.sin ζ.arg)).add
        (((hi 2).sub_const (1 / 2)).const_mul (Real.cos ζ.arg))).const_add (1 / 2)).congr_deriv ?_
        ).congr_of_eventuallyEq (hnear.mono fun t h => ?_)
      · rw [hc₁, show w 1 = -(r * Real.sin ζ.arg) by linarith]
        linear_combination r * Real.sin_sq_add_cos_sq ζ.arg
      · simp [y, barTurn, h]
  -- the height as parameter
  obtain ⟨U, hUc, hU, htU⟩ : ∃ U : Set ℝ, ContDiffOn ℝ ∞ y U ∧ IsOpen U ∧ t₀ ∈ U := by
    obtain ⟨U, hU, hUo, hU₀⟩ := _root_.eventually_nhds_iff.1 hev
    exact ⟨U, (contDiff_barTurn_fixed (contDiff_const.mul χ.contDiff).neg).comp_contDiffOn
      (hψs.comp hcs.contDiffOn fun t h => hU t h), hUo, hU₀⟩
  obtain ⟨φ, hφt, hφU, hφe, -, hφs⟩ :=
    exists_smoothChart (f := fun t => y t 2) hU
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hUc) htU (by
        have hD : ∀ v : ℝ, fderiv ℝ (fun t => y t 2) t₀ v = v * r := fun v => by
          rw [hyd.2.hasFDerivAt.fderiv]; simp
        exact ⟨fun a b h => by simpa [hD, hr.ne'] using h,
          fun v => ⟨v / r, by simp [hD, hr.ne']⟩⟩)
  have hy₂ : y t₀ 2 = 1 / 2 := by simp [hy₀, barPoint]
  have hhalf : (1 / 2 : ℝ) ∈ φ.target := by
    rw [← hy₂, ← show φ t₀ = y t₀ 2 from hφe hφt]
    exact φ.map_source hφt
  have hφ₀ : φ.symm (1 / 2) = t₀ := by
    rw [← hy₂, ← show φ t₀ = y t₀ 2 from hφe hφt, φ.left_inv hφt]
  set c : ℝ → V := fun z => y (φ.symm z)
  have hc₀ : c (1 / 2) = barPoint x₀ := by simp only [c, hφ₀, hy₀]
  have hcc : ContDiffOn ℝ ∞ c φ.target :=
    hUc.comp hφs fun z hz => hφU (φ.map_target hz)
  have hcz : ∀ᶠ z in 𝓝 (1 / 2 : ℝ), z ∈ φ.target ∧ c z 2 = z ∧ φ.symm z ∈ Ioo (0 : ℝ) 1 ∧
      e (barTurn θ (c z)) = comp (φ.symm z) := by
    have hs := (φ.continuousAt_symm hhalf).tendsto
    rw [hφ₀] at hs
    filter_upwards [φ.open_target.mem_nhds hhalf, hs.eventually (Ioo_mem_nhds ht.1 ht.2),
      hs.eventually hue] with z hz hzt hzu
    refine ⟨hz, ?_, hzt, ?_⟩
    · show (fun t => y t 2) (φ.symm z) = z
      rw [← hφe (φ.map_target hz), φ.right_inv hz]
    · have e' : barTurn θ (c z) = u (φ.symm z) := by
        have h := barTurn_neg (-θ) (u (φ.symm z))
        rwa [neg_neg] at h
      rw [e', hzu]
  -- the shear
  obtain ⟨B, hB⟩ := (χ.hasCompactSupport.deriv).exists_bound_of_continuous
    (χ.contDiff.continuous_deriv (n := 1) le_rfl)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨ε, hε, hεz⟩ := Metric.eventually_nhds_iff.1 (hcz.and
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.comp
      (hcc.continuousOn.continuousAt (φ.open_target.mem_nhds hhalf))).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (show (0 : ℝ) < min (ρ / 2) (1 / (2 * (B + 1))) by positivity)))))
  have hc1z : c 2⁻¹ 0 = x₀ ∧ c 2⁻¹ 1 = 0 := by
    rw [← one_div, hc₀]
    simp [barPoint]
  set ν : ContDiffBump (1 / 2 : ℝ) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩ with hν
  have hglob : ∀ i a, ContDiff ℝ ∞ fun z => ν z * (c z i - a) := fun i a => by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Metric.ball (1 / 2 : ℝ) ε
    · exact ν.contDiff.contDiffAt.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z
          (hcc.contDiffAt (φ.open_target.mem_nhds (hεz hz).1.1))).sub contDiffAt_const)
    · have hzero : (fun z => ν z * (c z i - a)) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        have hz' : z ∈ (Metric.closedBall (1 / 2 : ℝ) (ε / 2))ᶜ := fun h => hz
          (lt_of_le_of_lt (Metric.mem_closedBall.1 h) (by linarith : ε / 2 < ε))
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz'] with w hw
        rw [ν.zero_of_le_dist (not_le.1 (fun h => hw (Metric.mem_closedBall.2 h))).le, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hsmall : ∀ z, |ν z * (c z 0 - x₀)| ≤ 1 / (2 * (B + 1)) ∧
      (|z - 1 / 2| < ε → |c z 0 - x₀| < ρ / 2) := fun z => by
    have hmem : |z - 1 / 2| < ε → |c z 0 - x₀| < min (ρ / 2) (1 / (2 * (B + 1))) := fun hz => by
      simpa [hc1z.1, Real.dist_eq, comp_def] using
        (hεz (by rwa [Real.dist_eq]) : _ ∧ _).2
    refine ⟨?_, fun hz => (hmem hz).trans_le (min_le_left _ _)⟩
    by_cases hz : |z - 1 / 2| < ε
    · rw [abs_mul, abs_of_nonneg ν.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) ν.le_one).trans
        ((hmem hz).le.trans (min_le_right _ _))
    · rw [ν.zero_of_le_dist (by
        rw [Real.dist_eq]; simp only [ν]; linarith [not_lt.1 hz] : ν.rOut ≤ dist z (1 / 2))]
      simp
      positivity
  set A : ℝ → ℝ → ℝ → ℝ := fun τ x z =>
    Real.smoothTransition τ * χ x * (ν z * (c z 0 - x₀))
  set B' : ℝ → ℝ → ℝ → ℝ := fun τ x z => Real.smoothTransition τ * χ x * (ν z * (c z 1 - 0))
  have hAs : ∀ τ, ContDiff ℝ ∞ fun r : ℝ × ℝ => A τ r.1 r.2 := fun τ =>
    (contDiff_const.mul (χ.contDiff.comp contDiff_fst)).mul ((hglob 0 x₀).comp contDiff_snd)
  have hBs : ∀ τ, ContDiff ℝ ∞ fun r : ℝ × ℝ => B' τ r.1 r.2 := fun τ =>
    (contDiff_const.mul (χ.contDiff.comp contDiff_fst)).mul ((hglob 1 0).comp contDiff_snd)
  have hderiv : ∀ τ z x, 0 < 1 + deriv (fun y => A τ y z) x := fun τ z x => by
    have hd : deriv (fun y => A τ y z) x =
        Real.smoothTransition τ * deriv χ x * (ν z * (c z 0 - x₀)) :=
      ((((χ.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt.const_mul
        (Real.smoothTransition τ)).mul_const _).deriv
    rw [hd]
    have h1 : |Real.smoothTransition τ * deriv χ x * (ν z * (c z 0 - x₀))| ≤ 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg τ)]
      calc _ ≤ 1 * B * (1 / (2 * (B + 1))) :=
            mul_le_mul (mul_le_mul (Real.smoothTransition.le_one τ) (hB x) (abs_nonneg _)
              zero_le_one) (hsmall z).1 (abs_nonneg _) (by positivity)
        _ ≤ 1 / 2 := by
          rw [one_mul, mul_one_div, div_le_iff₀ (by positivity)]
          linarith
    linarith [(abs_le.1 h1).1]
  set W : ℝ → V → V := fun τ v =>
    barTurn (fun x => Real.smoothTransition τ * θ x) (barShift (A τ) (B' τ) v)
  refine ⟨W, ?_, fun τ e' he' => ?_, fun τ x => ?_, fun τ p z => ?_, fun x => ?_,
    ε / 4, by linarith, fun z hz => ?_⟩
  · have hT := Real.smoothTransition.contDiff.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := V))
      (n := ∞)
    have hc : ∀ i, ContDiff ℝ ∞ fun r : ℝ × V => r.2 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    have hS : ContDiff ℝ ∞ fun r : ℝ × V => barShift (A r.1) (B' r.1) r.2 := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i <;> simp [barShift]
      · exact (hc 0).add ((hT.mul (χ.contDiff.comp (hc 0))).mul ((hglob 0 x₀).comp (hc 2)))
      · exact (hc 1).add ((hT.mul (χ.contDiff.comp (hc 0))).mul ((hglob 1 0).comp (hc 2)))
      · exact hc 2
    have hθ' : ContDiff ℝ ∞ fun r : ℝ × V => Real.smoothTransition r.1 * θ (r.2 0) :=
      hT.mul (contDiff_const.mul (χ.contDiff.comp (hc 0)))
    exact (contDiff_barTurn hθ').comp (contDiff_fst.prodMk hS)
  · have hfar : ∀ v : V, ρ < v 0 - x₀ → W τ v = v := fun v hv => by
      have hz : χ (v 0) = 0 := χ.zero_of_le_dist (by
        rw [Real.dist_eq]; exact hv.le.trans (le_abs_self _))
      have hs : barShift (A τ) (B' τ) v = v :=
        barShift_of_eq_zero (by simp [A, hz]) (by simp [B', hz])
      simp only [W, hs]
      exact barTurn_of_eq_zero (by simp [θ, hz])
    obtain ⟨hi, hdi⟩ := barShift_injective (hAs τ) (hBs τ) (hderiv τ)
    have hθs : ContDiff ℝ ∞ fun x => Real.smoothTransition τ * θ x :=
      contDiff_const.mul (contDiff_const.mul χ.contDiff)
    refine isPositiveEmbedding_comp_of_eq_self he'
      ((contDiff_barTurn_fixed hθs).comp (contDiff_barShift (hAs τ) (hBs τ)))
      ((LeftInverse.injective (barTurn_neg _)).comp hi) (fun v => ?_)
      (y₀ := !₂[x₀ + 2 * ρ, 0, 0]) ?_
    · rw [show W τ = barTurn (fun x => Real.smoothTransition τ * θ x) ∘ barShift (A τ) (B' τ) from
        rfl, fderiv_comp v ((contDiff_barTurn_fixed hθs).differentiable (by simp) _)
        ((contDiff_barShift (hAs τ) (hBs τ)).differentiable (by simp) _)]
      exact (injective_fderiv_barTurn hθs _).comp (hdi v)
    · refine Filter.eventually_of_mem ((isOpen_lt continuous_const (by fun_prop :
        Continuous fun v : V => v 0 - x₀)).mem_nhds ?_) fun v hv => hfar v hv
      simp; linarith
  · have hA : A τ x (1 / 2) = 0 ∧ B' τ x (1 / 2) = 0 := by simp [A, B', hc1z.1, hc1z.2]
    simp only [W, barShift_barPoint hA.1 hA.2, barTurn_barPoint]
  · have hA : A τ (((p : ℕ) : ℝ) + 1) z = 0 ∧ B' τ (((p : ℕ) : ℝ) + 1) z = 0 := by
      simp [A, B', hχp]
    simp only [W, barShift_of_eq_zero (x := !₂[((p : ℕ) : ℝ) + 1, 0, z])
      (by simpa using hA.1) (by simpa using hA.2)]
    exact barTurn_of_eq_zero (by simp [θ, hχp])
  · simp only [W]
    rw [barShift_of_eq_zero (by simp [A]) (by simp [B']), barTurn_of_eq_zero (by simp)]
  · have hz' : |z - 1 / 2| < ε := by linarith
    obtain ⟨⟨-, hz2, hzt, hze⟩, -⟩ := hεz (by rwa [Real.dist_eq] : dist z (1 / 2) < ε)
    refine ⟨φ.symm z, hzt, ?_⟩
    have hν1 : ν z = 1 := ν.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq]; exact hz.le)
    have hs : barShift (A 1) (B' 1) !₂[x₀, 0, z] = c z := by
      ext i
      fin_cases i <;>
        simp [barShift, A, B', Real.smoothTransition.one, χ.one_of_mem_closedBall
          (Metric.mem_closedBall_self χ.rIn_pos.le), hν1, hz2]
    simp only [W, hs, Real.smoothTransition.one, one_mul]
    exact hze.symm

end BarFamily

end Canon.SlabTangle
