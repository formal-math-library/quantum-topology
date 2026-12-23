import Canon.Lemmas.AndersenKashaev.Parameter
import Canon.Lemmas.RefinedNotions.AngledVolume.ComplexAngles
import Canon.QuantumTeichmuller.KnotTriangulations
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Partition values along a complex line of shapes

The partition values of a closed non-degenerate triangulation along a line of shapes `α + wβ` extend
holomorphically to the strip over the shapes, and are bounded there by the decay of the integrand
alone.

## Main definitions

* `RefinedNotions.AngledVolume.lineIntegrand`: the integrand at the angles `α + wβ`.
* `RefinedNotions.AngledVolume.lineStrip`: the strip over the shapes.

## Main results

* `RefinedNotions.AngledVolume.exists_lineValue`
-/

noncomputable section

open Complex MeasureTheory Filter Topology Finset QuantumTeichmuller OrderedTriangulation
open scoped Real Uniformity

namespace RefinedNotions.AngledVolume

/-- Exponential decay from a displaced centre is decay like any power. -/
theorem exists_exp_neg_sum_le {ι : Type*} [Fintype ι] {d : ℝ} (hd : 0 < d) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u s : ι → ℝ, Real.exp (-(d * ∑ i, |u i - s i|)) ≤
      C * (1 + ‖s‖) ^ r * (1 + ‖u‖) ^ (-(r : ℝ)) := by
  refine ⟨Real.exp d * r.factorial / d ^ r, by positivity, fun u s => ?_⟩
  set y : ℝ := ‖u - s‖ with hy
  have hy0 : 0 ≤ y := norm_nonneg _
  have h1 : y ≤ ∑ i, |u i - s i| :=
    (pi_norm_le_iff_of_nonneg (sum_nonneg fun i _ => abs_nonneg _)).2 fun i =>
      single_le_sum (f := fun i => |u i - s i|) (fun i _ => abs_nonneg _) (mem_univ i)
  have h2 := Real.pow_div_factorial_le_exp (d * (1 + y)) (by positivity) r
  have h3 : 1 + ‖u‖ ≤ (1 + ‖s‖) * (1 + y) := by
    have h4 : ‖u‖ ≤ y + ‖s‖ := by simpa [hy] using norm_add_le (u - s) s
    nlinarith [norm_nonneg s]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity), mul_pow] at h2
  calc _ ≤ Real.exp (-(d * y)) * ((1 + ‖s‖) * (1 + y)) ^ r := by gcongr
    _ = Real.exp (-(d * y)) * (1 + ‖s‖) ^ r / d ^ r * (d ^ r * (1 + y) ^ r) := by
        rw [mul_pow]
        field_simp
    _ ≤ Real.exp (-(d * y)) * (1 + ‖s‖) ^ r / d ^ r * (Real.exp (d * (1 + y)) * r.factorial) := by
        gcongr
    _ = _ := by
        rw [show d * (1 + y) = d + d * y by ring, Real.exp_add, Real.exp_neg]
        field_simp

variable {X : OrderedTriangulation} {b : ℂ} {Q : ℝ}

/-- The integrand of the partition function at the angles `α + wβ`, where `w` is complex. -/
def lineIntegrand (α : X.Shape) (β : X.Tet → Fin 3 → ℝ) (b : ℂ) (Q : ℝ) (w : ℂ)
    (x : X.Face → ℝ) : ℂ :=
  ∏ t, lineWeight b Q (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π) (β t 0 / π) (β t 2 / π)
    (X.shearVar x t) (x (X.face t 0)) w

/-- The strip of the complex numbers `w` for which the real parts of `α + wβ` are positive. -/
def lineStrip (α : X.Shape) (β : X.Tet → Fin 3 → ℝ) : Set ℂ :=
  {w | ∀ t j, 0 < α.angle t j + w.re * β t j}

theorem isOpen_lineStrip (α : X.Shape) (β : X.Tet → Fin 3 → ℝ) : IsOpen (lineStrip α β) := by
  simp only [lineStrip, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun t => isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const (by fun_prop)

/-- At a real point of the line the integrand is that of the shape. -/
theorem lineIntegrand_ofReal (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {α γ : X.Shape}
    {β : X.Tet → Fin 3 → ℝ} {r : ℝ} (h : ∀ t j, γ.angle t j = α.angle t j + r * β t j)
    (x : X.Face → ℝ) : lineIntegrand α β b Q r x = γ.integrand b x := by
  rw [γ.integrand_eq_prod hQ hb]
  refine prod_congr rfl fun t _ => ?_
  rw [lineWeight_ofReal hQ, h, h, add_div, add_div, mul_div_assoc, mul_div_assoc]
  rfl

/-- The phase of a translation. -/
theorem lineIntegrand_add (hQ : 0 < Q) (α : X.Shape) (β : X.Tet → Fin 3 → ℝ) (w : ℂ)
    {n : X.Face → ℝ} (hn : X.shearVar n = 0) (x : X.Face → ℝ) :
    lineIntegrand α β b Q w (x + n) =
      lineIntegrand α β b Q w x * exp ((X.phaseForm n x : ℝ) * I) := by
  rw [lineIntegrand, lineIntegrand, phaseForm_apply, mul_sum, ofReal_sum, sum_mul, exp_sum,
    ← prod_mul_distrib]
  refine prod_congr rfl fun t _ => ?_
  have h1 : X.shearVar (x + n) t = X.shearVar x t := by
    have := congrFun hn t
    simp only [shearVar, Pi.zero_apply] at this
    simp only [shearVar, Pi.add_apply]
    linarith
  rw [h1, Pi.add_apply, lineWeight_add_right hQ]

/-- The angles over `π` at a point of the strip. -/
theorem mem_lineStrip {α : X.Shape} {β : X.Tet → Fin 3 → ℝ} (hβ : ∀ t, ∑ j, β t j = 0) {w : ℂ}
    (hw : w ∈ lineStrip α β) (t : X.Tet) :
    0 < α.angle t 0 / π + w.re * (β t 0 / π) ∧ 0 < α.angle t 2 / π + w.re * (β t 2 / π) ∧
      0 < 1 - (α.angle t 0 / π + w.re * (β t 0 / π)) - (α.angle t 2 / π + w.re * (β t 2 / π)) := by
  have e : ∀ j, α.angle t j / π + w.re * (β t j / π) = (α.angle t j + w.re * β t j) / π :=
    fun j => by ring
  have h0 := α.sum_angle t
  have h1 := hβ t
  rw [Fin.sum_univ_three] at h0 h1
  have e' : 1 - (α.angle t 0 / π + w.re * (β t 0 / π)) - (α.angle t 2 / π + w.re * (β t 2 / π)) =
      (α.angle t 1 + w.re * β t 1) / π := by
    rw [eq_div_iff Real.pi_ne_zero]
    field_simp
    linear_combination -h0 - w.re * h1
  rw [e', e, e]
  exact ⟨div_pos (hw t 0) Real.pi_pos, div_pos (hw t 2) Real.pi_pos, div_pos (hw t 1) Real.pi_pos⟩

section

variable (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {α : X.Shape} {β : X.Tet → Fin 3 → ℝ}
  (hβ : ∀ t, ∑ j, β t j = 0)
include hQ hb hβ

/-- The integrand depends continuously on the complex angles and the face variables. -/
theorem continuousAt_lineIntegrand {w : ℂ} (hw : w ∈ lineStrip α β) (x : X.Face → ℝ) :
    ContinuousAt (fun p : ℂ × (X.Face → ℝ) => lineIntegrand α β b Q p.1 p.2) (w, x) := by
  refine tendsto_finsetProd _ fun t _ => ?_
  obtain ⟨h0, h2, h1⟩ := mem_lineStrip hβ hw t
  have h3 := continuousAt_lineWeight hQ hb (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π)
    (β t 0 / π) (β t 2 / π) (p := (w, X.shearVar x t, x (X.face t 0))) h0 (by linarith)
  have h4 : Continuous fun p : ℂ × (X.Face → ℝ) =>
      ((p.1, X.shearVar p.2 t, p.2 (X.face t 0)) : ℂ × ℝ × ℝ) := by
    unfold shearVar
    fun_prop
  exact ContinuousAt.comp_of_eq (f := fun p : ℂ × (X.Face → ℝ) =>
    ((p.1, X.shearVar p.2 t, p.2 (X.face t 0)) : ℂ × ℝ × ℝ)) h3 h4.continuousAt rfl

/-- The integrand is continuous in the face variables. -/
theorem continuous_lineIntegrand {w : ℂ} (hw : w ∈ lineStrip α β) :
    Continuous (lineIntegrand α β b Q w) :=
  continuous_iff_continuousAt.2 fun x => ContinuousAt.comp
    (f := fun x : X.Face → ℝ => ((w, x) : ℂ × (X.Face → ℝ)))
    (continuousAt_lineIntegrand hQ hb hβ hw x) (by fun_prop)

/-- The integrand is holomorphic in the complex angles. -/
theorem differentiableAt_lineIntegrand {w : ℂ} (hw : w ∈ lineStrip α β) (x : X.Face → ℝ) :
    DifferentiableAt ℂ (fun w => lineIntegrand α β b Q w x) w := by
  refine DifferentiableAt.fun_finsetProd fun t _ => ?_
  obtain ⟨h0, h2, h1⟩ := mem_lineStrip hβ hw t
  exact differentiableAt_lineWeight hQ hb _ _ _ _ _ _ _ h0 (by linarith)

/-- The integrand decays like any power, locally uniformly in the complex angles. -/
theorem exists_norm_lineIntegrand_le {w₀ : ℂ} (hw : w₀ ∈ lineStrip α β) (r : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w in 𝓝 w₀, ∀ x, ‖lineIntegrand α β b Q w x‖ ≤
      K * (1 + ‖X.shearVar x‖) ^ (-(r : ℝ)) := by
  choose d C hd hC using fun t => exists_norm_lineWeight_le hQ hb (X.sign t)
    (mem_lineStrip hβ hw t).1 (mem_lineStrip hβ hw t).2.1 (mem_lineStrip hβ hw t).2.2
  obtain ⟨e, he, hed⟩ : ∃ e : ℝ, 0 < e ∧ ∀ t, e ≤ d t := by
    rcases isEmpty_or_nonempty X.Tet with hE | hN
    · exact ⟨1, one_pos, fun t => isEmptyElim t⟩
    · obtain ⟨t₀, ht₀⟩ := Finite.exists_min d
      exact ⟨d t₀, hd t₀, ht₀⟩
  obtain ⟨K, hK0, hK⟩ := exists_exp_neg_sum_le (ι := X.Tet) he r
  refine ⟨Real.exp (∑ t, C t) * K, by positivity, ?_⟩
  filter_upwards [eventually_all.2 hC] with w hw x
  have h1 := hK (X.shearVar x) 0
  simp only [Pi.zero_apply, sub_zero, norm_zero, add_zero, one_pow, mul_one] at h1
  rw [lineIntegrand, norm_prod, mul_assoc]
  calc _ ≤ ∏ t, Real.exp (C t - e * |X.shearVar x t|) :=
        prod_le_prod (fun t _ => norm_nonneg _) fun t _ => (hw t _ _).trans <|
          Real.exp_le_exp.2 (sub_le_sub_left (mul_le_mul_of_nonneg_right (hed t) (abs_nonneg _)) _)
    _ = Real.exp (∑ t, C t) * Real.exp (-(e * ∑ t, |X.shearVar x t|)) := by
        rw [← Real.exp_sum, ← Real.exp_add, sum_sub_distrib, mul_sum, sub_eq_add_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

end

/-- The decay variables of a closed triangulation are the arguments of the dilogarithms. -/
theorem norm_decayForm (hc : X.IsClosed) (x : X.Face → ℝ) : ‖X.decayForm x‖ = ‖X.shearVar x‖ := by
  have : IsEmpty X.BoundaryFace := ⟨fun s => hc _ s.2⟩
  rw [decayForm_apply, Prod.norm_def, norm_of_subsingleton (X.boundaryValues x)]
  exact max_eq_left (norm_nonneg _)

/-- The damping is integrable against the delta factors. -/
theorem integrable_gaussianDamping (hX : Function.Surjective X.faceForms) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => gaussianDamping (X := X) ε x) X.constraintMeasure := by
  obtain ⟨ν, hν, hmap⟩ := exists_map_subtype_eq_constraintMeasure hX
  have h := DampedIntegral.integrable_damped ν (lt_add_one _)
    (0 : LinearMap.ker X.faceForms →L[ℝ] ℝ) (dampingMap ε ∘ₗ (LinearMap.ker X.faceForms).subtype)
    (fun v _ h => Subtype.ext (eq_zero_of_dampingMap hε h)) 0 (F := fun _ => 1) continuous_const
    (K := 1) (by simp)
  rw [← hmap, integrable_map_measure (continuous_gaussianDamping ε).aestronglyMeasurable
    measurable_subtype_coe.aemeasurable]
  refine h.norm.congr (.of_forall fun v => ?_)
  simp [gaussianDamping_eq hε.le, abs_of_pos (Real.exp_pos _), -ofReal_exp]

/-- The integral of the integrand at complex angles, damped by a Gaussian. -/
def dampedValue (α : X.Shape) (β : X.Tet → Fin 3 → ℝ) (b : ℂ) (Q ε : ℝ) (w : ℂ) : ℂ :=
  ∫ x, lineIntegrand α β b Q w x * gaussianDamping ε x ∂X.constraintMeasure

section

variable (hX : X.IsNondegenerate) (hc : X.IsClosed) (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
  {α : X.Shape} {β : X.Tet → Fin 3 → ℝ} (hβ : ∀ t, ∑ j, β t j = 0)
include hX hc hQ hb hβ

/-- The damped integrals converge as the damping tends to zero, locally uniformly in the complex
angles. -/
theorem exists_tendsto_dampedValue {w₀ : ℂ} (hw₀ : w₀ ∈ lineStrip α β) :
    ∃ Z, Tendsto (fun p : ℝ × ℂ => dampedValue α β b Q p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 w₀) (𝓝 Z) := by
  obtain ⟨K, -, hK⟩ := exists_norm_lineIntegrand_le hQ hb hβ hw₀ X.decayExponent
  obtain ⟨Z, hZ⟩ := hX.exists_bound_and_limit.2 (lineIntegrand α β b Q w₀)
  have hmem : ∀ᶠ p : ℝ × ℂ in 𝓝[>] 0 ×ˢ 𝓝 w₀, p.2 ∈ lineStrip α β :=
    tendsto_snd.eventually ((isOpen_lineStrip α β).mem_nhds hw₀)
  have hpos : ∀ᶠ p : ℝ × ℂ in 𝓝[>] 0 ×ˢ 𝓝 w₀, 0 < p.1 :=
    tendsto_fst.eventually (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
  have e1 : ∀ v : X.Face → ℝ, Tendsto (fun p : (ℝ × ℂ) × (X.Face → ℝ) => (p.1.1, p.2))
      ((𝓝[>] 0 ×ˢ 𝓝 w₀) ×ˢ 𝓝 v) (𝓝[>] 0 ×ˢ 𝓝 v) := fun v => tendsto_fst.prodMap tendsto_id
  have e2 : ∀ v : X.Face → ℝ, Tendsto (fun p : (ℝ × ℂ) × (X.Face → ℝ) => (p.1.2, p.2))
      ((𝓝[>] 0 ×ˢ 𝓝 w₀) ×ˢ 𝓝 v) (𝓝 (w₀, v)) := fun v => by
    rw [nhds_prod_eq]
    exact tendsto_snd.prodMap tendsto_id
  have h := hZ (ℝ × ℂ) (EuclideanSpace ℝ X.Face) (𝓝[>] 0 ×ˢ 𝓝 w₀) (fun p => dampingMap p.1)
    (fun _ => 0) (fun _ => 0) (fun p => lineIntegrand α β b Q p.2) K
    (hpos.mono fun p hp n _ hn => eq_zero_of_dampingMap hp hn)
    (fun v => by simpa only [Function.comp_def] using (tendsto_dampingMap v).comp (e1 v))
    tendsto_const_nhds tendsto_const_nhds
    (hmem.mono fun p hp => continuous_lineIntegrand hQ hb hβ hp)
    (Eventually.of_forall fun p v n hn => by
      rw [lineIntegrand_add hQ α β p.2 (mem_silentSpace.1 hn).2.1]
      simp)
    ((tendsto_snd.eventually hK).mono fun p hp v => by
      rw [norm_decayForm hc]
      exact hp v)
    fun v => by
      have h := (continuousAt_lineIntegrand hQ hb hβ hw₀ v).tendsto.comp (e2 v)
      simpa only [Function.comp_def] using h
  refine ⟨Z, h.congr' (hpos.mono fun p hp => ?_)⟩
  simp only [dampedValue, gaussianDamping_eq hp.le]

omit hc in
/-- The damped integrals are holomorphic in the complex angles. -/
theorem differentiableAt_dampedValue {ε : ℝ} (hε : 0 < ε) {w₀ : ℂ} (hw₀ : w₀ ∈ lineStrip α β) :
    DifferentiableAt ℂ (dampedValue α β b Q ε) w₀ := by
  obtain ⟨K, -, hK⟩ := exists_norm_lineIntegrand_le hQ hb hβ hw₀ 0
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hK.and ((isOpen_lineStrip α β).mem_nhds hw₀))
  refine AndersenKashaev.differentiableAt_integral_of_dominated hr (fun w hw => ?_)
    ((integrable_gaussianDamping hX.1 hε).const_mul K) fun x w hw => ⟨?_, ?_⟩
  · exact ((continuous_lineIntegrand hQ hb hβ (hball w hw).2).mul (continuous_ofReal.comp
      (continuous_gaussianDamping ε))).aestronglyMeasurable
  · exact (differentiableAt_lineIntegrand hQ hb hβ (hball w hw).2 x).mul_const _
  · have h := (hball w hw).1 x
    rw [norm_mul, norm_real, gaussianDamping, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    simpa using h

end

/-- A locally uniform limit of holomorphic functions is holomorphic. -/
theorem exists_differentiableOn_of_tendsto {F : ℝ → ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hF : ∀ ε > 0, ∀ w ∈ S, DifferentiableAt ℂ (F ε) w)
    (h : ∀ w₀ ∈ S, ∃ Z, Tendsto (fun p : ℝ × ℂ => F p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 w₀) (𝓝 Z)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G S ∧
      ∀ w ∈ S, Tendsto (fun ε => F ε w) (𝓝[>] 0) (𝓝 (G w)) := by
  choose! G hG using h
  have hGw : ∀ w ∈ S, Tendsto (fun ε => F ε w) (𝓝[>] 0) (𝓝 (G w)) := fun w hw =>
    (hG w hw).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hGc : ∀ w₀ ∈ S, Tendsto G (𝓝[S] w₀) (𝓝 (G w₀)) := fun w₀ hw₀ => by
    refine (closed_nhds_basis _).tendsto_right_iff.2 fun V hV => ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (eventually_swap_iff.1 ((hG w₀ hw₀).eventually hV.1)).curry, self_mem_nhdsWithin]
      with w hw hwS
    exact hV.2.mem_of_tendsto (hGw w hwS) hw
  refine ⟨G, TendstoLocallyUniformlyOn.differentiableOn (φ := 𝓝[>] (0 : ℝ)) (F := F)
    (tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun w₀ hw₀ => ?_) ?_ hS, hGw⟩
  · have h1 := (hGc w₀ hw₀).comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)))
    have h2 := (hG w₀ hw₀).mono_left (prod_mono le_rfl (nhdsWithin_le_nhds (s := S)))
    exact (h1.prodMk_nhds h2).mono_right (nhds_le_uniformity _)
  · filter_upwards [self_mem_nhdsWithin] with ε hε w hw
    exact (hF ε hε w hw).differentiableWithinAt

/-- **Partition values along a complex line of shapes.** -/
theorem exists_lineValue (hX : X.IsNondegenerate) (hc : X.IsClosed) :
    ∃ B : ℝ, ∀ (b : ℂ) (Q : ℝ), 0 < Q → b + b⁻¹ = (Q : ℂ) → ∀ (α : X.Shape)
      (β : X.Tet → Fin 3 → ℝ), (∀ t, ∑ j, β t j = 0) → ∃ G : ℂ → ℂ,
        DifferentiableOn ℂ G (lineStrip α β) ∧
        (∀ (r : ℝ) (γ : X.Shape) (z : ℂ), (∀ t j, γ.angle t j = α.angle t j + r * β t j) →
          γ.HasPartitionValue b z → G r = z) ∧
        ∀ w ∈ lineStrip α β, ∀ K, (∀ x, ‖lineIntegrand α β b Q w x‖ ≤
          K * (1 + ‖X.shearVar x‖) ^ (-(X.decayExponent : ℝ))) → ‖G w‖ ≤ B * K := by
  obtain ⟨B, hB⟩ := hX.exists_bound_and_limit.1
  refine ⟨B, fun b Q hQ hb α β hβ => ?_⟩
  obtain ⟨G, hG, hGw⟩ := exists_differentiableOn_of_tendsto (isOpen_lineStrip α β)
    (fun ε hε w hw => differentiableAt_dampedValue hX hQ hb hβ hε hw)
    fun w hw => exists_tendsto_dampedValue hX hc hQ hb hβ hw
  refine ⟨G, hG, fun r γ z hγ hz => ?_, fun w hw K hK => ?_⟩
  · have hr : (r : ℂ) ∈ lineStrip α β := fun t j => by
      rw [ofReal_re, ← hγ]
      exact γ.angle_pos t j
    refine tendsto_nhds_unique (hGw r hr) (hz.2.2.2.1.congr fun ε => ?_)
    simp only [dampedValue, lineIntegrand_ofReal hQ hb hγ]
  · refine le_of_tendsto (hGw w hw).norm ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h := hB (EuclideanSpace ℝ X.Face) (dampingMap ε) 0 0 (lineIntegrand α β b Q w) K
      (fun n _ hn => eq_zero_of_dampingMap hε hn) (continuous_lineIntegrand hQ hb hβ hw)
      (fun v n hn => by
        rw [lineIntegrand_add hQ α β w (mem_silentSpace.1 hn).2.1]
        simp)
      fun v => by
        rw [norm_decayForm hc]
        exact hK v
    simp only [← gaussianDamping_eq (le_of_lt hε)] at h
    exact h.2

end RefinedNotions.AngledVolume

end
