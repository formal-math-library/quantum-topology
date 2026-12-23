/-
Sliding an arc of a core system through the transversal meetings with the rest.
-/
import Canon.Lemmas.Skein.Homotopy.EventChart
import Canon.Lemmas.Skein.Homotopy.Section
import Canon.Lemmas.Skein.Homotopy.Sweep
import Canon.Lemmas.Skein.SmallCube

/-!
# Sliding an arc through transversal meetings

Let an arc of a core system slide along a field of directions in a chart
(`Skein.Homotopy.IsSlide`).  At a meeting of the slid arc with a curve of the rest of the system
at which the velocity of the slid arc, the direction of the slide and the velocity of the curve
are linearly independent, the map `(u, v, z) ↦ α (s + u) + (τ + z) • D (s + u) + Y (t + v) - Y t`
(`Skein.Homotopy.eventMap`) is a local diffeomorphism of `ℝ³`; rescaled, it is a chart in which
the slid arcs just before and just after the meeting and the curve form flat crossings of
opposite signs.  Hence the systems before and after the meeting are related by every core
relation (`Skein.Homotopy.CoreRelation`).  Such meetings are isolated, so finitely many, and
sweeping the amount of the slide from `0` to `1` through them one at a time shows that the system
is related to its slide by `1`.

## Main definitions and results

* `Skein.Homotopy.eventMap`, `Skein.Homotopy.injective_fderiv_eventMap`: the map of the local
  model and its derivative at the origin.
* `Skein.Homotopy.IsSlide.exists_local_model`: the local model at a transversal meeting.
* `Skein.Homotopy.IsSlide.isFlatCrossing_slide`, `Skein.Homotopy.IsSlide.rel_slide_of_crossing`:
  the slides before and after a transversal meeting are flat crossings of opposite signs, and
  related by every core relation.
* `Skein.Homotopy.IsSlide.finite_meetingSet`: transversal meetings are finitely many.
* `Skein.Homotopy.IsSlide.rel_slide_one`: a core system is related to its slide by the amount
  `1`, if all meetings are transversal and none has the amount `1`.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein.Homotopy

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### The map of the local model -/

/-- The **map of the local model** of an arc `α` sliding along the field of directions `D` past
a curve `Y` of `ℝ³`, at the parameters `s`, `t` and the amount `τ`: the point `(u, v, z)` goes to
the point of the slid arc at the parameter `s + u` and the amount `τ + z`, translated by
`Y (t + v) - Y t`. -/
def eventMap (α D Y : ℝ → EuclideanSpace ℝ (Fin 3)) (s τ t : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  α (s + q 0) + (τ + q 2) • D (s + q 0) + (Y (t + q 1) - Y t)

/-- The map of the local model on the plane `v = 0`: the slid arcs. -/
theorem eventMap_vec_zero (α D Y : ℝ → EuclideanSpace ℝ (Fin 3)) (s τ t u z : ℝ) :
    eventMap α D Y s τ t !₂[u, 0, z] = α (s + u) + (τ + z) • D (s + u) := by
  simp [eventMap]

/-- The map of the local model on the axis `u = z = 0`, at a meeting: the curve. -/
theorem eventMap_vec_axis {α D Y : ℝ → EuclideanSpace ℝ (Fin 3)} {s τ t : ℝ}
    (hp : α s + τ • D s = Y t) (v : ℝ) : eventMap α D Y s τ t !₂[0, v, 0] = Y (t + v) := by
  simp [eventMap, hp]

/-- The map of the local model is smooth where the curve is. -/
theorem contDiffOn_eventMap {α D Y : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ ∞ α)
    (hD : ContDiff ℝ ∞ D) {V : Set ℝ} (hY : ContDiffOn ℝ ∞ Y V) (s τ t : ℝ) :
    ContDiffOn ℝ ∞ (eventMap α D Y s τ t) {q | t + q 1 ∈ V} := by
  have hproj : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => α (s + q 0) :=
    hα.comp (contDiff_const.add (hproj 0))
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => (τ + q 2) • D (s + q 0) :=
    (contDiff_const.add (hproj 2)).smul (hD.comp (contDiff_const.add (hproj 0)))
  have h3 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => Y (t + q 1))
      {q | t + q 1 ∈ V} :=
    hY.comp (contDiff_const.add (hproj 1)).contDiffOn fun q hq => hq
  exact (h1.add h2).contDiffOn.add (h3.sub contDiffOn_const)

/-- The derivative of the map of the local model at the origin. -/
theorem hasFDerivAt_eventMap {α D Y : ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ} (τ : ℝ)
    (hα : DifferentiableAt ℝ α s) (hD : DifferentiableAt ℝ D s) (hY : DifferentiableAt ℝ Y t) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (eventMap α D Y s τ t) L 0 ∧
      ∀ v : EuclideanSpace ℝ (Fin 3),
        L v = v 0 • (deriv α s + τ • deriv D s) + v 2 • D s + v 1 • deriv Y t := by
  have hp : ∀ k : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q k)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => s + q 0)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := (hp 0).const_add s
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => τ + q 2)
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := (hp 2).const_add τ
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => t + q 1)
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := (hp 1).const_add t
  have hα' : HasFDerivAt α (ContinuousLinearMap.toSpanSingleton ℝ (deriv α s))
      (s + (0 : EuclideanSpace ℝ (Fin 3)) 0) := by
    simpa using hα.hasDerivAt.hasFDerivAt
  have hD' : HasFDerivAt D (ContinuousLinearMap.toSpanSingleton ℝ (deriv D s))
      (s + (0 : EuclideanSpace ℝ (Fin 3)) 0) := by
    simpa using hD.hasDerivAt.hasFDerivAt
  have hY' : HasFDerivAt Y (ContinuousLinearMap.toSpanSingleton ℝ (deriv Y t))
      (t + (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    simpa using hY.hasDerivAt.hasFDerivAt
  have hαc := hα'.comp (0 : EuclideanSpace ℝ (Fin 3)) h0
  have hDc := hD'.comp (0 : EuclideanSpace ℝ (Fin 3)) h0
  have hYc := hY'.comp (0 : EuclideanSpace ℝ (Fin 3)) h1
  have hsm := h2.smul hDc
  refine ⟨_, (hαc.add hsm).add (hYc.sub_const (Y t)), fun v => ?_⟩
  have hproj : ∀ k : Fin 3,
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v = v k := fun _ => rfl
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, hproj, PiLp.zero_apply, add_zero, Function.comp_apply]
  module

/-- At a meeting at which the velocity of the slid arc, the direction of the slide and the
velocity of the curve are linearly independent, the map of the local model has injective
derivative at the origin. -/
theorem injective_fderiv_eventMap {α D Y : ℝ → EuclideanSpace ℝ (Fin 3)} {s τ t : ℝ}
    (hα : DifferentiableAt ℝ α s) (hD : DifferentiableAt ℝ D s) (hY : DifferentiableAt ℝ Y t)
    (hli : LinearIndependent ℝ ![deriv α s + τ • deriv D s, D s, deriv Y t]) :
    Injective (fderiv ℝ (eventMap α D Y s τ t) 0) := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_eventMap τ hα hD hY
  rw [hL.fderiv]
  refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
  rw [hLv] at hv
  have h3 := Fintype.linearIndependent_iff.1 hli ![v 0, v 2, v 1]
    (by simpa [Fin.sum_univ_three] using hv)
  have h0 := h3 0
  have h1 := h3 1
  have h2 := h3 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  ext k
  fin_cases k <;> simp [h0, h1, h2]

/-! ### The local model -/

/-- **The local model at a transversal meeting.**  Let the arc of a slide, slid by the amount
`τ`, meet the curve `c j` at the parameters `s` and `t`, and suppose that the velocity of the slid
arc, the direction of the slide and the velocity of `c j`, read in the chart `ψ`, are linearly
independent.  Then there are a sign `σ` and a size `η > 0` such that on the cube `|u|, |v|, |z| < η`
the map of the local model is injective; the curve `c j` near `t` is the image of the axis
`u = z = 0`; no other point of the system lies in the image of the cube; and for all `a`, `b`, `d`
up to `η / 5` the map `(x, y, z) ↦ ψ (Φ (a x, b y, σ d z))`, for `|x|, |y|, |z| ≤ 4`, extends to
a smooth injective orientation-preserving map `ℝ³ → M`. -/
theorem IsSlide.exists_local_model [T2Space M] {o : Manifold.Orientation I M} {n : ℕ}
    {c : Fin n → ℝ → M} {ψ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {m ρ ρ' : ℝ}
    {α D : ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) {s τ : ℝ} {j : Fin n} {t : ℝ}
    (hmeet : ψ (α s + τ • D s) = c j t)
    (hli : LinearIndependent ℝ ![deriv α s + τ • deriv D s, D s,
      deriv (fun t' => fibreInv ψ (c j t')) t]) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∃ η > 0,
      InjOn (eventMap α D (fun t' => fibreInv ψ (c j t')) s τ t)
        {q : EuclideanSpace ℝ (Fin 3) | ∀ k, |q k| < η} ∧
      (∀ v, |v| < η →
        c j (t + v) = ψ (eventMap α D (fun t' => fibreInv ψ (c j t')) s τ t !₂[0, v, 0])) ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), (∀ k, |q k| < η) → ∀ j' t',
        ψ (eventMap α D (fun t' => fibreInv ψ (c j t')) s τ t q) = c j' t' → q 0 = 0 ∧ q 2 = 0) ∧
      ∀ a b d : ℝ, 0 < a → 0 < b → 0 < d → 5 * a ≤ η → 5 * b ≤ η → 5 * d ≤ η →
        ∃ φ : EuclideanSpace ℝ (Fin 3) → M, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ ∧
          Injective φ ∧ (Manifold.Orientation.euclidean 3).Preserves o φ ∧
          ∀ q : EuclideanSpace ℝ (Fin 3), (∀ k, |q k| ≤ 4) →
            φ q = ψ (eventMap α D (fun t' => fibreInv ψ (c j t')) s τ t
              !₂[a * q 0, b * q 1, σ * d * q 2]) := by
  set Y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t' => fibreInv ψ (c j t') with hYdef
  set V : Set ℝ := {t' | c j t' ∈ range ψ} with hV
  have hVo : IsOpen V :=
    (isOpen_range_of_preserves h.contMDiff h.preserves).preimage (h.isCoreSystem.1 j).continuous
  have hYs : ContDiffOn ℝ ∞ Y V :=
    contDiffOn_fibreInv_comp h.contMDiff h.injective h.preserves (h.isCoreSystem.1 j)
  have htV : t ∈ V := ⟨_, hmeet⟩
  have hYt : α s + τ • D s = Y t := by
    simp only [hYdef]
    rw [← hmeet, fibreInv_apply_of_injective h.injective]
  have hYV : ∀ t' ∈ V, ψ (Y t') = c j t' := by
    rintro t' ⟨q, hq⟩
    simp only [hYdef]
    rw [← hq, fibreInv_apply_of_injective h.injective]
  set Φ := eventMap α D Y s τ t with hΦ
  set Ω : Set (EuclideanSpace ℝ (Fin 3)) := {q | t + q 1 ∈ V} with hΩ
  have hcont1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => t + q 1 :=
    continuous_const.add (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  have hΩo : IsOpen Ω := hVo.preimage hcont1
  have h0Ω : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Ω := by
    simpa [hΩ] using htV
  have hΦs : ContDiffOn ℝ ∞ Φ Ω := contDiffOn_eventMap h.contDiff_arc h.contDiff_field hYs s τ t
  have hinj0 : Injective (fderiv ℝ Φ 0) :=
    injective_fderiv_eventMap (h.contDiff_arc.differentiable (by simp) s)
      (h.contDiff_field.differentiable (by simp) s)
      ((hYs.contDiffAt (hVo.mem_nhds htV)).differentiableAt (by simp)) hli
  obtain ⟨σ, hσ, η₁, hη₁, hsub, hinj, hchart⟩ :=
    exists_chart_of_injective_fderiv o h.contMDiff h.injective h.preserves hΩo h0Ω hΦs hinj0
  obtain ⟨N, hNo, hN, hNmem⟩ := h.isCoreSystem.exists_isOpen_forall_abs_lt j t hη₁
  -- near the origin the image of the local model lies in `N`
  have hcont : ContinuousAt (fun q => ψ (Φ q)) 0 :=
    h.contMDiff.continuous.continuousAt.comp (hΦs.continuousOn.continuousAt (hΩo.mem_nhds h0Ω))
  have hΦ0 : ψ (Φ 0) = c j t := by
    rw [← hmeet, hΦ]
    simp [eventMap]
  have hnhds : (fun q => ψ (Φ q)) ⁻¹' N ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3)) :=
    hcont.preimage_mem_nhds (by rw [hΦ0]; exact hNo.mem_nhds hN)
  obtain ⟨η₂, hη₂, hcube⟩ := exists_pos_cube_subset hnhds
  have haxis : ∀ v : ℝ, |v| < η₁ → c j (t + v) = ψ (Φ !₂[0, v, 0]) := by
    intro v hv
    have hmemΩ : (!₂[0, v, 0] : EuclideanSpace ℝ (Fin 3)) ∈ Ω := hsub fun k => by
      fin_cases k <;> simp [hη₁, hv]
    have h1 : t + v ∈ V := by simpa [hΩ] using hmemΩ
    rw [hΦ, eventMap_vec_axis hYt, hYV _ h1]
  refine ⟨σ, hσ, min η₁ η₂, lt_min hη₁ hη₂,
    hinj.mono fun q hq k => (hq k).trans_le (min_le_left _ _),
    fun v hv => haxis v (hv.trans_le (min_le_left _ _)), fun q hq j' t' heq => ?_,
    fun a b d ha hb hd ha' hb' hd' => hchart a b d ha hb hd (ha'.trans (min_le_left _ _))
      (hb'.trans (min_le_left _ _)) (hd'.trans (min_le_left _ _))⟩
  -- the system meets the image of the cube only along the axis
  have hqN : c j' t' ∈ N := by
    rw [← heq]
    exact hcube q fun k => ((hq k).trans_le (min_le_right _ _)).le
  obtain ⟨hj', k, hk⟩ := hNmem j' t' hqN
  have h1 : c j' t' = ψ (Φ !₂[0, t' + k - t, 0]) := by
    rw [← haxis _ hk, hj', show t + (t' + k - t) = t' + k by ring,
      h.isCoreSystem.apply_add_intCast]
  have h2 : Φ q = Φ !₂[0, t' + k - t, 0] := h.injective (heq.trans h1)
  have h3 : q = !₂[0, t' + k - t, 0] :=
    hinj (fun k => (hq k).trans_le (min_le_left _ _))
      (fun i => by fin_cases i <;> simp [hη₁, hk]) h2
  rw [h3]
  simp

/-! ### The crossing at a transversal meeting -/

/-- The absolute value of a product with a positive factor. -/
theorem abs_mul_le_of_pos {a x r : ℝ} (ha : 0 < a) (hx : |x| ≤ r) : |a * x| ≤ a * r := by
  rw [abs_mul, abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left hx ha.le

/-- **The slab of the linear form of a slide.**  Let a curve `Y` of `ℝ³` be continuous at `t`,
and let the parameters within `ρ₁` of `s` lie in the window of a slide.  Then for `v` small, no
point of the arc of the slide at a parameter of the window farther than `ρ₁` from `s` has the
value of the linear form of a point of the arc at a parameter within `ρ₁ / 2` of `s`, translated
by `Y (t + v) - Y t`. -/
theorem IsSlide.exists_slab {o : Manifold.Orientation I M} {n : ℕ}
    {c : Fin n → ℝ → M} {ψ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {m ρ ρ' : ℝ}
    {α D : ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) {s ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁ρ : ρ₁ < ρ - |s - m|)
    {Y : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hY : ContinuousAt Y t) :
    ∃ b₀ > 0, ∀ s' u v : ℝ, |s' - m| < ρ → ρ₁ < |s' - s| → |u| ≤ ρ₁ / 2 → |v| ≤ b₀ →
      ℓ (α s') ≠ ℓ (α (s + u)) + (ℓ (Y (t + v)) - ℓ (Y t)) := by
  have hball : ∀ x : ℝ, |x - s| ≤ ρ₁ → x ∈ Metric.ball m ρ := fun x hx => by
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 := abs_sub_le x s m
    linarith
  have hmono := h.strictMonoOn
  have hp1 : s + ρ₁ ∈ Metric.ball m ρ :=
    hball _ (by rw [add_sub_cancel_left, abs_of_pos hρ₁])
  have hp2 : s + ρ₁ / 2 ∈ Metric.ball m ρ :=
    hball _ (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  have hm1 : s - ρ₁ ∈ Metric.ball m ρ :=
    hball _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hρ₁])
  have hm2 : s - ρ₁ / 2 ∈ Metric.ball m ρ :=
    hball _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith)
  -- the gap of the linear form over the ends of the window
  set g : ℝ := min (ℓ (α (s + ρ₁)) - ℓ (α (s + ρ₁ / 2)))
    (ℓ (α (s - ρ₁ / 2)) - ℓ (α (s - ρ₁))) with hg
  have hgpos : 0 < g :=
    lt_min (sub_pos.2 (hmono hp2 hp1 (by linarith))) (sub_pos.2 (hmono hm1 hm2 (by linarith)))
  have hc : ContinuousAt (fun t' => ℓ (Y t')) t := ℓ.continuous.continuousAt.comp hY
  obtain ⟨d, hd, hdY⟩ := Metric.continuousAt_iff.1 hc g hgpos
  refine ⟨d / 2, half_pos hd, fun s' u v hs' hfar hu hv heq => ?_⟩
  have h2 : |ℓ (Y (t + v)) - ℓ (Y t)| < g := by
    have h1 := hdY (x := t + v) (by rw [Real.dist_eq, add_sub_cancel_left]; linarith)
    rwa [Real.dist_eq] at h1
  have hs'win : s' ∈ Metric.ball m ρ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hs'
  have huwin : s + u ∈ Metric.ball m ρ := hball _ (by rw [add_sub_cancel_left]; linarith)
  rcases lt_abs.1 hfar with hgt | hlt
  · have ha : ℓ (α (s + ρ₁)) < ℓ (α s') := hmono hp1 hs'win (by linarith)
    have hb' : ℓ (α (s + u)) ≤ ℓ (α (s + ρ₁ / 2)) :=
      hmono.monotoneOn huwin hp2 (by linarith [(abs_le.1 hu).2])
    have hg1 : g ≤ ℓ (α (s + ρ₁)) - ℓ (α (s + ρ₁ / 2)) := min_le_left _ _
    linarith [(abs_lt.1 h2).2]
  · have ha : ℓ (α s') < ℓ (α (s - ρ₁)) := hmono hs'win hm1 (by linarith)
    have hb' : ℓ (α (s - ρ₁ / 2)) ≤ ℓ (α (s + u)) :=
      hmono.monotoneOn hm2 huwin (by linarith [(abs_le.1 hu).1])
    have hg1 : g ≤ ℓ (α (s - ρ₁ / 2)) - ℓ (α (s - ρ₁)) := min_le_right _ _
    linarith [(abs_lt.1 h2).1]

/-- **A slide near a transversal meeting is a flat crossing.**  In the local model of a slide at
a meeting `(s, τ)` with the curve `c j` at the parameter `t`, let `φ` be a chart which on the cube
`|x|, |y|, |z| ≤ 4` is `(x, y, z) ↦ ψ (Φ (r₀ x, b y, σ ε z))`, for sizes `r₀`, `b`, `ε` small
against the size `η` of the local model and the length `ρ₁` of a window about `s`.  If within
`ρ₁` of `s` the amount is `θ = τ + κ ε hill ((· - s) / r₀)`, with `κ = ±1`, the slid system is a
flat crossing in `φ` with the sign `κ σ`. -/
theorem IsSlide.isFlatCrossing_slide {o : Manifold.Orientation I M} {n : ℕ}
    {c : Fin n → ℝ → M} {ψ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {m ρ ρ' : ℝ}
    {α D : ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) {s τ : ℝ} {j : Fin n} {t : ℝ}
    (hw : ¬(j = i₀ ∧ ∃ k : ℤ, |t + k - m| < ρ)) {σ η : ℝ} (hσ : |σ| = 1)
    (hinj : InjOn (eventMap α D (fun t' => fibreInv ψ (c j t')) s τ t)
      {q : EuclideanSpace ℝ (Fin 3) | ∀ k, |q k| < η})
    (hrest : ∀ v, |v| < η →
      c j (t + v) = ψ (eventMap α D (fun t' => fibreInv ψ (c j t')) s τ t !₂[0, v, 0]))
    (haxis : ∀ q : EuclideanSpace ℝ (Fin 3), (∀ k, |q k| < η) → ∀ j' t',
      ψ (eventMap α D (fun t' => fibreInv ψ (c j t')) s τ t q) = c j' t' → q 0 = 0 ∧ q 2 = 0)
    {ρ₁ r₀ b ε : ℝ} (hr₀ : 0 < r₀) (hb : 0 < b) (hε : 0 < ε) (h8r₀ : 8 * r₀ ≤ ρ₁)
    (hρ₁η : ρ₁ < η) (hρ₁ρ : ρ₁ < ρ - |s - m|) (h5b : 5 * b ≤ η) (h5bρ : 5 * b ≤ ρ - ρ')
    (h5ε : 5 * ε ≤ η)
    (hslab : ∀ s' u v : ℝ, |s' - m| < ρ → ρ₁ < |s' - s| → |u| ≤ ρ₁ / 2 → |v| ≤ 4 * b →
      ℓ (α s') ≠ ℓ (α (s + u)) +
        (ℓ (fibreInv ψ (c j (t + v))) - ℓ (fibreInv ψ (c j t))))
    {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : ∀ q : EuclideanSpace ℝ (Fin 3), (∀ k, |q k| ≤ 4) →
      φ q = ψ (eventMap α D (fun t' => fibreInv ψ (c j t')) s τ t
        !₂[r₀ * q 0, b * q 1, σ * ε * q 2]))
    {κ : ℝ} {θ : ℝ → ℝ} (hκ : |κ| = 1)
    (hθ : ∀ s', |s' - s| ≤ ρ₁ → θ s' = τ + κ * ε * hill ((s' - s) / r₀)) :
    IsFlatCrossing (slide c ψ i₀ m ρ α D θ) φ i₀ j s r₀ t b (κ * σ) := by
  set Y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t' => fibreInv ψ (c j t') with hYdef
  set Φ := eventMap α D Y s τ t with hΦ
  have hσσ : σ * σ = 1 := by
    have h1 := abs_mul_abs_self σ
    rw [hσ] at h1
    linarith
  have hwin : ∀ x : ℝ, |x - s| ≤ ρ₁ → |x - m| < ρ := fun x hx => by
    have h1 := abs_sub_le x s m
    linarith
  have hℓΦ : ∀ q : EuclideanSpace ℝ (Fin 3),
      ℓ (Φ q) = ℓ (α (s + q 0)) + (ℓ (Y (t + q 1)) - ℓ (Y t)) := by
    intro q
    rw [hΦ, eventMap, map_add, h.apply_add_smul, map_sub]
  refine ⟨hr₀.ne', hb.ne', fun x hx => ?_, fun y hy => ?_, fun i s'' q hq heq => ?_⟩
  · -- the bent strand
    have hx4 : |x| ≤ 4 := abs_le.2 hx
    have h1 : |s + r₀ * x - s| ≤ ρ₁ := by
      rw [add_sub_cancel_left]
      exact (abs_mul_le_of_pos hr₀ hx4).trans (by linarith)
    have h2 : |κ * σ * hill x| ≤ 4 := by
      rw [abs_mul, abs_mul, hκ, hσ, one_mul, one_mul, abs_of_nonneg (hill_nonneg x)]
      linarith [hill_le_one x]
    have h3 : (!₂[r₀ * (!₂[x, 0, κ * σ * hill x] : EuclideanSpace ℝ (Fin 3)) 0,
        b * (!₂[x, 0, κ * σ * hill x] : EuclideanSpace ℝ (Fin 3)) 1,
        σ * ε * (!₂[x, 0, κ * σ * hill x] : EuclideanSpace ℝ (Fin 3)) 2] :
        EuclideanSpace ℝ (Fin 3)) = !₂[r₀ * x, 0, κ * ε * hill x] := by
      ext k
      fin_cases k
      · simp
      · simp
      · change σ * ε * (κ * σ * hill x) = κ * ε * hill x
        linear_combination (κ * ε * hill x) * hσσ
    rw [h.slide_of_abs_lt θ (hwin _ h1), hθ _ h1, add_sub_cancel_left,
      mul_div_cancel_left₀ x hr₀.ne', hφ _ (abs_vec3_le hx4 (by simp) h2), h3, hΦ,
      eventMap_vec_zero]
  · -- the straight strand
    have hy4 : |y| ≤ 4 := abs_le.2 hy
    have hby : |b * y| ≤ b * 4 := abs_mul_le_of_pos hb hy4
    have hrestpar : j = i₀ → ∀ k : ℤ, ρ' ≤ |t + b * y + k - m| := by
      intro hj k
      have h1 : ρ ≤ |t + k - m| := by
        by_contra hlt
        exact hw ⟨hj, k, not_le.1 hlt⟩
      have h2 := abs_sub (t + b * y + k - m) (b * y)
      rw [show t + b * y + k - m - b * y = t + k - m by ring] at h2
      linarith
    have h3 : (!₂[r₀ * (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) 0,
        b * (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) 1,
        σ * ε * (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) 2] :
        EuclideanSpace ℝ (Fin 3)) = !₂[0, b * y, 0] := by
      ext k
      fin_cases k <;> simp
    rw [h.slide_of_forall_le θ j hrestpar, hrest _ (by linarith),
      hφ _ (abs_vec3_le (by simp) hy4 (by simp)), h3]
  · -- the points in the box
    have hφq := hφ q hq
    set q' : EuclideanSpace ℝ (Fin 3) := !₂[r₀ * q 0, b * q 1, σ * ε * q 2] with hq'
    have hq'0 : q' 0 = r₀ * q 0 := rfl
    have hq'1 : q' 1 = b * q 1 := rfl
    have hq'2 : q' 2 = σ * ε * q 2 := rfl
    have hq'η : ∀ k, |q' k| < η := by
      intro k
      fin_cases k
      · change |r₀ * q 0| < η
        exact (abs_mul_le_of_pos hr₀ (hq 0)).trans_lt (by linarith)
      · change |b * q 1| < η
        exact (abs_mul_le_of_pos hb (hq 1)).trans_lt (by linarith)
      · change |σ * ε * q 2| < η
        rw [mul_assoc, abs_mul, hσ, one_mul]
        exact (abs_mul_le_of_pos hε (hq 2)).trans_lt (by linarith)
    rw [hφq] at heq
    by_cases hwin' : i = i₀ ∧ ∃ k : ℤ, |s'' + k - m| < ρ
    · obtain ⟨rfl, k, hk⟩ := hwin'
      rw [h.slide_of_abs_add_lt θ hk] at heq
      have heq' := h.injective heq
      by_cases hnear : |s'' + k - s| ≤ ρ₁
      · -- a parameter near the meeting: a point of the bent strand
        left
        rw [hθ _ hnear] at heq'
        have h1 : Φ !₂[s'' + k - s, 0, κ * ε * hill ((s'' + k - s) / r₀)] = Φ q' := by
          rw [← heq', hΦ, eventMap_vec_zero, add_sub_cancel]
        have h2 : (!₂[s'' + k - s, 0, κ * ε * hill ((s'' + k - s) / r₀)] :
            EuclideanSpace ℝ (Fin 3)) = q' := by
          refine hinj (fun k' => ?_) hq'η h1
          fin_cases k'
          · change |s'' + k - s| < η
            linarith
          · change |(0 : ℝ)| < η
            rw [abs_zero]
            linarith
          · change |κ * ε * hill ((s'' + k - s) / r₀)| < η
            rw [mul_assoc, abs_mul, hκ, one_mul]
            refine (abs_mul_le_of_pos (r := 1) hε ?_).trans_lt (by linarith)
            rw [abs_of_nonneg (hill_nonneg _)]
            exact hill_le_one _
        have h20 : s'' + k - s = r₀ * q 0 :=
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h2
        have h21 : (0 : ℝ) = b * q 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h2
        have h22 : κ * ε * hill ((s'' + k - s) / r₀) = σ * ε * q 2 :=
          congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h2
        have h23 : (s'' + k - s) / r₀ = q 0 := by
          rw [h20, mul_div_cancel_left₀ _ hr₀.ne']
        rw [h23] at h22
        refine ⟨(mul_eq_zero.1 h21.symm).resolve_left hb.ne', ?_⟩
        have h24 : ε * (q 2 - κ * σ * hill (q 0)) = 0 := by
          linear_combination (-σ) * h22 - (ε * q 2) * hσσ
        have h25 := (mul_eq_zero.1 h24).resolve_left hε.ne'
        linarith
      · -- a parameter far from the meeting: the linear form separates
        exfalso
        refine hslab (s'' + k) (q' 0) (q' 1) hk (not_le.1 hnear) ?_ ?_ ?_
        · rw [hq'0]
          exact (abs_mul_le_of_pos hr₀ (hq 0)).trans (by linarith)
        · rw [hq'1, mul_comm 4 b]
          exact abs_mul_le_of_pos hb (hq 1)
        · have h1 := hℓΦ q'
          rw [← heq', h.apply_add_smul] at h1
          exact h1
    · -- a parameter outside the window: a point of the straight strand
      rw [slide_of_not θ hwin'] at heq
      obtain ⟨h0, h2⟩ := haxis q' hq'η i s'' heq.symm
      rw [hq'0] at h0
      rw [hq'2] at h2
      refine Or.inr ⟨(mul_eq_zero.1 h0).resolve_left hr₀.ne', ?_⟩
      have h3 : ε * q 2 = 0 := by
        linear_combination σ * h2 - (ε * q 2) * hσσ
      exact (mul_eq_zero.1 h3).resolve_left hε.ne'

/-- Two slides which are flat crossings at the same meeting and whose amounts differ only at the
parameters of the bump of the bent strand have the same points outside the image of the standard
ball. -/
theorem IsSlide.slide_eq_of_notMem_image {o : Manifold.Orientation I M} {n : ℕ}
    {c : Fin n → ℝ → M} {ψ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {m ρ ρ' : ℝ}
    {α D : ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) {θ θ' : ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin 3) → M}
    {j : Fin n} {s r₀ t b ε' : ℝ} (hr₀ : 0 < r₀) (hε' : |ε'| = 1)
    (hfl : IsFlatCrossing (slide c ψ i₀ m ρ α D θ) φ i₀ j s r₀ t b ε')
    (hd : ∀ s', θ s' ≠ θ' s' → |(s' - s) / r₀| < 1) {x : M} (hx : x ∉ φ '' standardBall)
    {i : Fin n} {s'' : ℝ} (heq : slide c ψ i₀ m ρ α D θ i s'' = x) :
    slide c ψ i₀ m ρ α D θ' i s'' = x := by
  by_cases hwin' : i = i₀ ∧ ∃ k : ℤ, |s'' + k - m| < ρ
  · obtain ⟨rfl, k, hk⟩ := hwin'
    rw [h.slide_of_abs_add_lt θ' hk]
    rw [h.slide_of_abs_add_lt θ hk] at heq
    by_cases hne : θ (s'' + k) = θ' (s'' + k)
    · rw [← hne, heq]
    · exfalso
      have h2 := hd _ hne
      have h3 := hfl.strand_over ((s'' + k - s) / r₀) (abs_le.1 (by linarith))
      have h4 : s + r₀ * ((s'' + k - s) / r₀) = s'' + k := by
        field_simp
        ring
      rw [h4, h.slide_of_abs_lt θ hk, heq] at h3
      refine hx ⟨_, fun k' => ?_, h3.symm⟩
      refine abs_vec3_le (by linarith) (by simp) ?_ k'
      rw [abs_mul, hε', one_mul, abs_of_nonneg (hill_nonneg _)]
      linarith [hill_le_one ((s'' + k - s) / r₀)]
  · rw [slide_of_not θ' hwin']
    rwa [slide_of_not θ hwin'] at heq

/-- **The crossing at a transversal meeting.**  Let `(s, τ)` be a meeting of a slide with the
curve `c j` at the parameter `t`, at which the velocity of the slid arc, the direction of the
slide and the velocity of `c j`, read in the chart, are linearly independent.  Then for every
`δ > 0` there are `ρ₁ < δ`, `r₀ < ρ₁` and `ε₀ > 0` such that for `0 < ε ≤ ε₀` any two amounts
`θm`, `θp` missing the meetings, which within `ρ₁` of `s` are `τ - ε hill ((· - s) / r₀)` and
`τ + ε hill ((· - s) / r₀)` and which agree elsewhere, give slid systems related by every core
relation: the arc has passed through the curve `c j`. -/
theorem IsSlide.rel_slide_of_crossing [T2Space M] {o : Manifold.Orientation I M} {n : ℕ}
    {c : Fin n → ℝ → M} {ψ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {m ρ ρ' : ℝ}
    {α D : ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) (r : CoreRelation o)
    {s τ : ℝ} (hs : |s - m| < ρ) {j : Fin n} {t : ℝ}
    (hw : ¬(j = i₀ ∧ ∃ k : ℤ, |t + k - m| < ρ)) (hmeet : ψ (α s + τ • D s) = c j t)
    (hli : LinearIndependent ℝ ![deriv α s + τ • deriv D s, D s,
      deriv (fun t' => fibreInv ψ (c j t')) t])
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ₁ > 0, ρ₁ < δ ∧ ∃ r₀ > 0, r₀ < ρ₁ ∧ ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ θm θp : ℝ → ℝ, ContDiff ℝ ∞ θm → ContDiff ℝ ∞ θp →
      (∀ s', (s', θm s') ∉ meetingSet c ψ i₀ m ρ α D) →
      (∀ s', (s', θp s') ∉ meetingSet c ψ i₀ m ρ α D) →
      (∀ s', |s' - s| ≤ ρ₁ → θm s' = τ - ε * hill ((s' - s) / r₀) ∧
        θp s' = τ + ε * hill ((s' - s) / r₀)) →
      (∀ s', ρ₁ ≤ |s' - s| → θm s' = θp s') →
      r.Rel (slide c ψ i₀ m ρ α D θm) (slide c ψ i₀ m ρ α D θp) := by
  obtain ⟨σ, hσ, η, hη, hinj, hrest, haxis, hchart⟩ := h.exists_local_model hmeet hli
  -- the curve is continuous in the chart
  have hYc : ContinuousAt (fun t' => fibreInv ψ (c j t')) t := by
    have hVo : IsOpen {t' | c j t' ∈ range ψ} :=
      (isOpen_range_of_preserves h.contMDiff h.preserves).preimage
        (h.isCoreSystem.1 j).continuous
    exact (contDiffOn_fibreInv_comp h.contMDiff h.injective h.preserves
      (h.isCoreSystem.1 j)).continuousOn.continuousAt (hVo.mem_nhds ⟨_, hmeet⟩)
  -- the length of the window about the meeting
  obtain ⟨ρ₁, hρ₁pos, hρ₁δ, hρ₁η, hρ₁ρ⟩ :
      ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < δ ∧ ρ₁ < η ∧ ρ₁ < ρ - |s - m| := by
    have hmin1 : min (min δ η) (ρ - |s - m|) ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have hmin2 : min (min δ η) (ρ - |s - m|) ≤ η := (min_le_left _ _).trans (min_le_right _ _)
    have hmin3 : min (min δ η) (ρ - |s - m|) ≤ ρ - |s - m| := min_le_right _ _
    have hminpos : 0 < min (min δ η) (ρ - |s - m|) := lt_min (lt_min hδ hη) (by linarith)
    exact ⟨min (min δ η) (ρ - |s - m|) / 2, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨b₀, hb₀, hslab⟩ := h.exists_slab hρ₁pos hρ₁ρ hYc
  -- the sizes of the box
  obtain ⟨b, hbpos, hb5b₀, hb5η, hb5ρ⟩ :
      ∃ b : ℝ, 0 < b ∧ 5 * b ≤ b₀ ∧ 5 * b ≤ η ∧ 5 * b ≤ ρ - ρ' := by
    have hbmin1 : min (min b₀ η) (ρ - ρ') ≤ b₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hbmin2 : min (min b₀ η) (ρ - ρ') ≤ η := (min_le_left _ _).trans (min_le_right _ _)
    have hbmin3 : min (min b₀ η) (ρ - ρ') ≤ ρ - ρ' := min_le_right _ _
    have hbminpos : 0 < min (min b₀ η) (ρ - ρ') := lt_min (lt_min hb₀ hη) (sub_pos.2 h.lt)
    exact ⟨min (min b₀ η) (ρ - ρ') / 5, by linarith, by linarith, by linarith, by linarith⟩
  have hr₀pos : 0 < ρ₁ / 8 := by linarith
  refine ⟨ρ₁, hρ₁pos, hρ₁δ, ρ₁ / 8, hr₀pos, by linarith, η / 5, by positivity,
    fun ε hε hεle θm θp hθm hθp hevm hevp hform hfar => ?_⟩
  obtain ⟨φ, hφs, hφi, hφo, hφ⟩ :=
    hchart (ρ₁ / 8) b ε hr₀pos hbpos hε (by linarith) hb5η (by linarith)
  have hcm := h.isCoreSystem_slide hθm hevm
  have hcp := h.isCoreSystem_slide hθp hevp
  have hslab' : ∀ s' u v : ℝ, |s' - m| < ρ → ρ₁ < |s' - s| → |u| ≤ ρ₁ / 2 → |v| ≤ 4 * b →
      ℓ (α s') ≠ ℓ (α (s + u)) +
        (ℓ (fibreInv ψ (c j (t + v))) - ℓ (fibreInv ψ (c j t))) :=
    fun s' u v hs' hfar' hu hv => hslab s' u v hs' hfar' hu (by linarith)
  -- both slid systems are flat crossings
  have keyp : IsFlatCrossing (slide c ψ i₀ m ρ α D θp) φ i₀ j s (ρ₁ / 8) t b (1 * σ) :=
    h.isFlatCrossing_slide hw hσ hinj hrest haxis hr₀pos hbpos hε (by linarith) hρ₁η hρ₁ρ hb5η
      (by linarith) (by linarith) hslab' hφ (by simp) fun s' hs' => by
        rw [(hform s' hs').2]
        ring
  have keym : IsFlatCrossing (slide c ψ i₀ m ρ α D θm) φ i₀ j s (ρ₁ / 8) t b (-1 * σ) :=
    h.isFlatCrossing_slide hw hσ hinj hrest haxis hr₀pos hbpos hε (by linarith) hρ₁η hρ₁ρ hb5η
      (by linarith) (by linarith) hslab' hφ (by simp) fun s' hs' => by
        rw [(hform s' hs').1]
        ring
  -- the two amounts differ only on the bump
  have hdiff : ∀ s', θm s' ≠ θp s' → |(s' - s) / (ρ₁ / 8)| < 1 := by
    intro s' hne
    have h1 : |s' - s| < ρ₁ := by
      by_contra hge
      exact hne (hfar s' (not_lt.1 hge))
    by_contra hge
    obtain ⟨hm, hp⟩ := hform s' h1.le
    rw [hill_of_one_le (not_lt.1 hge)] at hm hp
    exact hne (by rw [hm, hp]; ring)
  have houtp : ∀ i s', slide c ψ i₀ m ρ α D θp i s' ∉ φ '' standardBall →
      slide c ψ i₀ m ρ α D θm i s' = slide c ψ i₀ m ρ α D θp i s' := fun i s' hx =>
    h.slide_eq_of_notMem_image hr₀pos (by simp [hσ]) keyp
      (fun s'' hne => hdiff s'' (Ne.symm hne)) hx rfl
  have houtm : ∀ i s', slide c ψ i₀ m ρ α D θm i s' ∉ φ '' standardBall →
      slide c ψ i₀ m ρ α D θp i s' = slide c ψ i₀ m ρ α D θm i s' := fun i s' hx =>
    h.slide_eq_of_notMem_image hr₀pos (by simp [hσ]) keym hdiff hx rfl
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hσ with hσ1 | hσ1
  · rw [hσ1, one_mul] at keyp
    rw [hσ1, mul_one] at keym
    exact r.symm (r.of_isFlatCrossing hcp hcm hφs hφi hφo keyp keym houtp houtm)
  · rw [hσ1, one_mul] at keyp
    rw [hσ1, neg_mul_neg, one_mul] at keym
    exact r.of_isFlatCrossing hcm hcp hφs hφi hφo keym keyp houtm houtp

/-! ### Sliding through transversal meetings -/

/-- **Transversal meetings are finitely many.**  If at every meeting of a slide with an amount
in `[0, 1]` the velocity of the slid arc, the direction of the slide and the velocity of the
curve met, read in the chart, are linearly independent, there are only finitely many such
meetings. -/
theorem IsSlide.finite_meetingSet [T2Space M] {o : Manifold.Orientation I M} {n : ℕ}
    {c : Fin n → ℝ → M} {ψ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {m ρ ρ' : ℝ}
    {α D : ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ)
    (hli : ∀ s τ, |s - m| < ρ → τ ∈ Icc (0 : ℝ) 1 → ∀ j t,
      ¬(j = i₀ ∧ ∃ k : ℤ, |t + k - m| < ρ) → ψ (α s + τ • D s) = c j t →
      LinearIndependent ℝ ![deriv α s + τ • deriv D s, D s,
        deriv (fun t' => fibreInv ψ (c j t')) t]) :
    {e ∈ meetingSet c ψ i₀ m ρ α D | e.2 ∈ Icc (0 : ℝ) 1}.Finite := by
  set F : Set (ℝ × ℝ) := {e ∈ meetingSet c ψ i₀ m ρ α D | e.2 ∈ Icc (0 : ℝ) 1} with hF
  set K : Set M := {x | ∃ j t, ¬(j = i₀ ∧ ∃ k : ℤ, |t + k - m| < ρ) ∧ c j t = x} with hK
  have hKcl : IsClosed K := (h.isCoreSystem.isCompact_setOf_not_window i₀ m ρ).isClosed
  have hG : Continuous fun e : ℝ × ℝ => ψ (α e.1 + e.2 • D e.1) :=
    h.contMDiff.continuous.comp ((h.contDiff_arc.continuous.comp continuous_fst).add
      (continuous_snd.smul (h.contDiff_field.continuous.comp continuous_fst)))
  -- the meetings form a compact set
  have hFeq : F = (Icc (m - ρ') (m + ρ') ×ˢ Icc (0 : ℝ) 1) ∩
      (fun e : ℝ × ℝ => ψ (α e.1 + e.2 • D e.1)) ⁻¹' K := by
    ext e
    constructor
    · rintro ⟨he, he2⟩
      have h1 := abs_lt.1 (h.abs_sub_lt_of_mem_meetingSet he)
      obtain ⟨-, j, t, hw, heq⟩ := he
      exact ⟨⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, he2⟩, j, t, hw, heq.symm⟩
    · rintro ⟨⟨he1, he2⟩, j, t, hw, heq⟩
      refine ⟨⟨?_, j, t, hw, heq.symm⟩, he2⟩
      rw [abs_lt]
      constructor <;> linarith [he1.1, he1.2, h.lt]
  have hFc : IsCompact F := by
    rw [hFeq]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right (hKcl.preimage hG)
  -- an infinite set of meetings would accumulate at a meeting
  by_contra hinf
  obtain ⟨x, hxF, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hFc subset_rfl
  obtain ⟨⟨hs, j, t, hw, hmeet⟩, hx2⟩ := hxF
  obtain ⟨σ, -, η, hη, -, -, haxis, -⟩ :=
    h.exists_local_model hmeet (hli x.1 x.2 hs hx2 j t hw hmeet)
  have hU : {e : ℝ × ℝ | |e.1 - x.1| < η ∧ |e.2 - x.2| < η} ∈ 𝓝 x := by
    have hopen : IsOpen {e : ℝ × ℝ | |e.1 - x.1| < η ∧ |e.2 - x.2| < η} := by
      have h1 : IsOpen {e : ℝ × ℝ | |e.1 - x.1| < η} :=
        isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {e : ℝ × ℝ | |e.2 - x.2| < η} :=
        isOpen_lt (by fun_prop) continuous_const
      exact h1.inter h2
    refine hopen.mem_nhds ⟨?_, ?_⟩
    · rw [sub_self, abs_zero]
      exact hη
    · rw [sub_self, abs_zero]
      exact hη
  obtain ⟨y, ⟨⟨hy1, hy2⟩, hyF⟩, hyx⟩ := accPt_iff_nhds.1 hacc _ hU
  obtain ⟨⟨hsy, j', t', hw', hmeet'⟩, -⟩ := hyF
  have h1 := haxis !₂[y.1 - x.1, 0, y.2 - x.2] (fun k => by
    fin_cases k
    · exact hy1
    · change |(0 : ℝ)| < η
      rw [abs_zero]
      exact hη
    · exact hy2) j' t' (by rw [eventMap_vec_zero, add_sub_cancel, add_sub_cancel]; exact hmeet')
  have h10 : y.1 - x.1 = 0 := h1.1
  have h12 : y.2 - x.2 = 0 := h1.2
  exact hyx (Prod.ext (sub_eq_zero.1 h10) (sub_eq_zero.1 h12))

/-- **Sliding through transversal meetings.**  If at every meeting of a slide with an amount in
`[0, 1]` the velocity of the slid arc, the direction of the slide and the velocity of the curve
met, read in the chart, are linearly independent, and there is no meeting with the amount `1`,
the system is related to its slide by the amount `1` by every core relation. -/
theorem IsSlide.rel_slide_one [T2Space M] {o : Manifold.Orientation I M} {n : ℕ}
    {c : Fin n → ℝ → M} {ψ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n} {m ρ ρ' : ℝ}
    {α D : ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (h : IsSlide o c ψ i₀ m ρ ρ' α D ℓ) (r : CoreRelation o)
    (hli : ∀ s τ, |s - m| < ρ → τ ∈ Icc (0 : ℝ) 1 → ∀ j t,
      ¬(j = i₀ ∧ ∃ k : ℤ, |t + k - m| < ρ) → ψ (α s + τ • D s) = c j t →
      LinearIndependent ℝ ![deriv α s + τ • deriv D s, D s,
        deriv (fun t' => fibreInv ψ (c j t')) t])
    (h1 : ∀ s, (s, (1 : ℝ)) ∉ meetingSet c ψ i₀ m ρ α D) :
    r.Rel c (slide c ψ i₀ m ρ α D fun _ => 1) := by
  have key : r.Rel (slide c ψ i₀ m ρ α D fun _ => 0) (slide c ψ i₀ m ρ α D fun _ => 1) :=
    sweep (Ev := meetingSet c ψ i₀ m ρ α D) (h.finite_meetingSet hli) h.zero_notMem_meetingSet h1
      (fun θ θ' => r.Rel (slide c ψ i₀ m ρ α D θ) (slide c ψ i₀ m ρ α D θ'))
      (fun θ θ' hr => r.symm hr)
      (fun θ₁ θ₂ θ₃ hθ₂ hev h12 h23 => r.trans (h.isCoreSystem_slide hθ₂ hev) h12 h23)
      (fun θ₀ θ₁ hθ₀ hθ₁ hev => h.rel_slide_of_segment r hθ₀ hθ₁ hev)
      (fun e he he2 δ hδ => by
        obtain ⟨hs, j, t, hw, hmeet⟩ := he
        exact h.rel_slide_of_crossing r hs hw hmeet
          (hli e.1 e.2 hs ⟨he2.1.le, he2.2.le⟩ j t hw hmeet) hδ)
  rwa [h.slide_zero] at key

end Skein.Homotopy
