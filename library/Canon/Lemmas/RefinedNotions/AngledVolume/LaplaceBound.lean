import Canon.Lemmas.RefinedNotions.AngledVolume.Directions
import Canon.Lemmas.RefinedNotions.AngledVolume.Rate
import Canon.Lemmas.RefinedNotions.AngledVolume.StripBound

/-!
# Partition values that are Laplace transforms

Let the partition values of an ideal triangulation be the Laplace transforms of functions `J ℏ` at a
linear function of the angles, up to phases.  Then the volume of a fully balanced shape bounds these
transforms on a vertical line.

## Main definitions

* `RefinedNotions.AngledVolume.HasLaplaceValues`

## Main results

* `RefinedNotions.AngledVolume.exists_norm_laplace_le`
-/

noncomputable section

open Complex Filter Finset MeasureTheory QuantumTeichmuller OrderedTriangulation Topology
open scoped Real

namespace RefinedNotions.AngledVolume

section

variable {f : ℝ → ℂ} {s c d u v : ℝ}

/-- The integrands at the points of a segment are dominated by those at its ends. -/
theorem norm_mul_exp_le_add {z : ℂ} (hz : z.re ∈ Set.Icc u v) (x : ℝ) :
    ‖f x * exp (-(x * (d + c * z)) / s)‖ ≤
      ‖f x * Real.exp (-(x * (d + c * u)) / s)‖ + ‖f x * Real.exp (-(x * (d + c * v)) / s)‖ := by
  have h : ∀ t : ℝ, -(x * (d + c * t)) / s = -(x * d) / s + t * (-(x * c) / s) := fun t => by ring
  rw [norm_mul, norm_mul, norm_mul, ← mul_add, norm_exp, norm_real, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    show (-(x * (d + c * z)) / s : ℂ).re = -(x * (d + c * z.re)) / s by simp, h, h u, h v]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases le_total 0 (-(x * c) / s) with h0 | h0
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le
      (Real.exp_le_exp.2 (add_le_add_right (mul_le_mul_of_nonneg_right hz.2 h0) _))
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.2
      (add_le_add_right (mul_le_mul_of_nonpos_right hz.1 h0) _)) (Real.exp_pos _).le

variable (hf : Continuous f) (hu : Integrable fun x : ℝ => f x * Real.exp (-(x * (d + c * u)) / s))
  (hv : Integrable fun x : ℝ => f x * Real.exp (-(x * (d + c * v)) / s))

include hf hu hv

/-- The Laplace transform is holomorphic between two points where it converges. -/
theorem differentiableAt_laplace {z : ℂ} (hz : z.re ∈ Set.Ioo u v) :
    DifferentiableAt ℂ (fun z => laplace f s (d + c * z)) z := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.preimage continuous_re) z hz
  exact AndersenKashaev.differentiableAt_integral_of_dominated hr
    (fun w _ => (hf.mul (by fun_prop)).aestronglyMeasurable) (hu.norm.add hv.norm) fun x w hw =>
      ⟨by fun_prop, norm_mul_exp_le_add (Set.Ioo_subset_Icc_self (hball hw)) x⟩

/-- It is analytic on the real points between. -/
theorem analyticOnNhd_laplace :
    AnalyticOnNhd ℝ (fun t : ℝ => laplace f s (d + c * t)) (Set.Ioo u v) := fun t ht =>
  ((DifferentiableOn.analyticAt (s := re ⁻¹' Set.Ioo u v)
    (fun _ hz => (differentiableAt_laplace hf hu hv hz).differentiableWithinAt)
    ((isOpen_Ioo.preimage continuous_re).mem_nhds ht)).restrictScalars (𝕜 := ℝ)).comp
      (ofRealCLM.analyticAt t)

/-- It is continuous up to the two points. -/
theorem continuousOn_laplace :
    ContinuousOn (fun t : ℝ => laplace f s (d + c * t)) (Set.Icc u v) :=
  continuousOn_of_dominated (fun _ _ => (hf.mul (by fun_prop)).aestronglyMeasurable)
    (fun t ht => .of_forall (norm_mul_exp_le_add (z := t) ht)) (hu.norm.add hv.norm)
    (.of_forall fun x => by fun_prop)

end

variable {X : OrderedTriangulation} {J : ℝ → ℝ → ℂ} {l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ}
  {p : MvPolynomial (X.Tet × Fin 3) ℝ}

/-- The partition values of the fully balanced shapes are the Laplace transforms of `J ℏ` at `l`, up
to phases, for all real parameters. -/
def HasLaplaceValues (X : OrderedTriangulation) (J : ℝ → ℝ → ℂ)
    (l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ) (p : MvPolynomial (X.Tet × Fin 3) ℝ) : Prop :=
  ∀ b ħ : ℝ, 0 < b → ħ = ((b + b⁻¹) ^ 2)⁻¹ → ∀ α : X.Shape, α.IsFullyBalanced →
    Integrable (fun x : ℝ => J ħ x * Real.exp (-(x * l α.angle) / √ħ)) ∧
    α.HasPartitionValue b (exp (I * (MvPolynomial.eval (fun s => α.angle s.1 s.2) p : ℝ) / ħ) *
      laplace (J ħ) √ħ (l α.angle))

/-- The shape of a real point of the strip. -/
def lineShape (α : X.Shape) (v : (X.Tet → ℝ) × (X.Tet → ℝ)) (r : ℝ)
    (hr : (r : ℂ) ∈ lineStrip α (direction X v)) : X.Shape where
  angle t j := α.angle t j + r * direction X v t j
  angle_pos := hr
  sum_angle t := by rw [sum_add_distrib, ← mul_sum, sum_direction, α.sum_angle, mul_zero, add_zero]

theorem isFullyBalanced_lineShape {α : X.Shape} (hα : α.IsFullyBalanced)
    {v : (X.Tet → ℝ) × (X.Tet → ℝ)} (hv : v ∈ balancedDirections X) {r : ℝ}
    (hr : (r : ℂ) ∈ lineStrip α (direction X v)) : (lineShape α v r hr).IsFullyBalanced := by
  refine fun e => ⟨(hα e).1, ?_⟩
  have h1 : ∀ γ : X.Shape, γ.weight e = edgeSum X γ.angle e := fun γ => by
    rw [edgeSum_apply, Shape.weight]
  have h2 : (lineShape α v r hr).angle = α.angle + r • direction X v := rfl
  rw [h1, h2, map_add, map_smul, show edgeSum X (direction X v) = 0 from hv, smul_zero, add_zero,
    ← h1, (hα e).2]

theorem convex_lineStrip (α : X.Shape) (β : X.Tet → Fin 3 → ℝ) : Convex ℝ (lineStrip α β) := by
  refine convex_iff_forall_pos.2 fun w hw z hz a b ha hb hab t j => ?_
  have h1 := mul_pos ha (hw t j)
  have h2 := mul_pos hb (hz t j)
  rw [add_re, real_smul, real_smul, re_ofReal_mul, re_ofReal_mul]
  linear_combination h1 + h2 + α.angle t j * hab

/-- Every small `ℏ` comes from a small parameter. -/
theorem eventually_exists_parameter {b₀ : ℝ} (hb₀ : 0 < b₀) :
    ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ b, 0 < b ∧ b < b₀ ∧ ħ = ((b + b⁻¹) ^ 2)⁻¹ := by
  have hc : ContinuousOn (fun b : ℝ => (b / (1 + b ^ 2)) ^ 2) (Set.Icc 0 b₀) :=
    (Continuous.pow (continuous_id.div (by fun_prop) fun b => by positivity) 2).continuousOn
  filter_upwards [Ioo_mem_nhdsGT (show 0 < (b₀ / (1 + b₀ ^ 2)) ^ 2 by positivity)] with ħ hħ
  obtain ⟨b, ⟨hb, hb'⟩, h⟩ := intermediate_value_Ioo hb₀.le hc (by simpa using hħ)
  refine ⟨b, hb, hb', h.symm.trans ?_⟩
  have hb0 := hb.ne'
  field_simp
  ring

/-- A holomorphic function on the strip over the shapes that is a Laplace transform at the shapes is
one on the strip. -/
theorem eqOn_laplace {G P : ℂ → ℂ} {f : ℝ → ℂ} {c ħ : ℝ} (hf : Continuous f) {α : X.Shape}
    {β : X.Tet → Fin 3 → ℝ} (hG : DifferentiableOn ℂ G (lineStrip α β))
    (hP : Differentiable ℂ P) (h : ∀ r : ℝ, (r : ℂ) ∈ lineStrip α β →
      Integrable (fun x : ℝ => f x * Real.exp (-(x * (c + r)) / √ħ)) ∧
        G r = exp (I * P r / ħ) * laplace f √ħ (c + r)) :
    Set.EqOn G (fun w => exp (I * P w / ħ) * laplace f √ħ (c + w)) (lineStrip α β) := by
  have hS := isOpen_lineStrip α β
  have h0 : (0 : ℂ) ∈ lineStrip α β := fun t j => by simpa using α.angle_pos t j
  have hL : DifferentiableOn ℂ (fun w => laplace f √ħ (c + w)) (lineStrip α β) := fun w hw => by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hS w hw
    have hmem : ∀ s : ℝ, |s| < r → ((w.re + s : ℝ) : ℂ) ∈ lineStrip α β := fun s hs t j => by
      have := hball (show w + s ∈ Metric.ball w r by simpa using hs) t j
      simpa using this
    have h1 := (h _ (hmem (-(r / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith))).1
    have h2 := (h _ (hmem (r / 2) (by rw [abs_of_pos] <;> linarith))).1
    rw [← one_mul (w.re + _)] at h1 h2
    have h3 := differentiableAt_laplace (z := w) hf h1 h2 ⟨by linarith, by linarith⟩
    simp only [ofReal_one, one_mul] at h3
    exact h3.differentiableWithinAt
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (z₀ := 0) (hG.analyticOnNhd hS)
    (DifferentiableOn.analyticOnNhd (DifferentiableOn.mul (by fun_prop) hL) hS)
    (convex_lineStrip α β).isPreconnected h0 ?_
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r hr => ofReal_ne_zero.2 hr)
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous_ofReal.continuousAt.preimage_mem_nhds
    (hS.mem_nhds (by simpa using h0)))] with r hr
  exact (h r hr).2

/-- The bound of the Laplace transforms on a vertical line, from one fully balanced shape and one
direction. -/
theorem exists_norm_laplace_le (hX : X.IsNondegenerate) (hJ : ∀ ħ > 0, Continuous (J ħ))
    (h : HasLaplaceValues X J l p) {α : X.Shape} (hα : α.IsFullyBalanced)
    {v : (X.Tet → ℝ) × (X.Tet → ℝ)} (hv : v ∈ balancedDirections X) (hlv : l (direction X v) = 1)
    {p₀ p₁ p₂ : ℝ} (hp : ∀ w : ℂ, MvPolynomial.aeval (fun s : X.Tet × Fin 3 =>
      (α.angle s.1 s.2 : ℂ) + w * direction X v s.1 s.2) p = p₀ + w * p₁ + w ^ 2 * p₂) {η : ℝ}
    (hη : 0 < η) : ∃ C : ℝ, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ s : ℝ,
      ‖laplace (J ħ) √ħ (l α.angle + s * I)‖ ≤ C * Real.exp ((-(shapeVolume α - η) / (2 * π) +
        (shapeSlope α (direction X v) + p₁) * s + η * |s|) / ħ) := by
  have hc : X.IsClosed := (h 1 _ one_pos rfl α hα).2.1
  obtain ⟨B, hB⟩ := exists_lineValue hX hc
  obtain ⟨C, b₀, hb₀, hC⟩ := exists_norm_lineIntegrand_mul_I_le α (direction X v) hη
    X.decayExponent
  refine ⟨B * C, (eventually_exists_parameter hb₀).mono fun ħ ⟨b, hb, hb', hħ⟩ s => ?_⟩
  have hQ : 0 < b + b⁻¹ := by positivity
  have hħ0 : 0 < ħ := hħ ▸ by positivity
  have hQħ : (b + b⁻¹) ^ 2 = ħ⁻¹ := by rw [hħ, inv_inv]
  obtain ⟨G, hG, hGv, hGb⟩ := hB b (b + b⁻¹) hQ (by push_cast; rfl) α (direction X v)
    (sum_direction X v)
  have hl : ∀ r hr, l (lineShape α v r hr).angle = l α.angle + r := fun r hr => by
    rw [show (lineShape α v r hr).angle = α.angle + r • direction X v from rfl, map_add, map_smul,
      hlv, smul_eq_mul, mul_one]
  have hmem : (s * I : ℂ) ∈ lineStrip α (direction X v) := fun t j => by
    simpa using α.angle_pos t j
  have hE := eqOn_laplace (G := G) (P := fun w => p₀ + w * p₁ + w ^ 2 * p₂) (c := l α.angle)
    (ħ := ħ) (hJ ħ hħ0) hG (by fun_prop) (fun r hr => ?_) hmem
  · have hb1 := hGb _ hmem _ (hC b hb hb' s)
    have e : (I * (p₀ + s * I * p₁ + (s * I) ^ 2 * p₂) / ħ).re = -(s * p₁ / ħ) := by
      rw [div_ofReal_re, show I * (p₀ + s * I * p₁ + (s * I) ^ 2 * p₂) =
        ((-(s * p₁) : ℝ) : ℂ) + ((p₀ - s ^ 2 * p₂ : ℝ) : ℂ) * I by
          push_cast
          linear_combination (s * p₁ + s ^ 2 * p₂ * I : ℂ) * I_sq, add_re, ofReal_re,
        re_ofReal_mul, I_re, mul_zero, add_zero, neg_div]
    rw [hE, norm_mul, norm_exp, e, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hb1
    refine hb1.trans_eq ?_
    rw [hQħ, show ∀ y z B C : ℝ, Real.exp y * (B * (C * Real.exp z)) = B * C * Real.exp (y + z) from
      fun y z B C => by rw [Real.exp_add]; ring]
    congr 2
    field_simp
    ring
  · have h1 := h b ħ hb hħ _ (isFullyBalanced_lineShape hα hv hr)
    rw [hl] at h1
    refine ⟨h1.1, (hGv r _ _ (fun t j => rfl) h1.2).trans ?_⟩
    rw [ofReal_add, ← hp r, ← MvPolynomial.coe_aeval_eq_eval]
    have e := MvPolynomial.aeval_algebraMap_apply (A := ℝ) (B := ℂ)
      (fun s : X.Tet × Fin 3 => (lineShape α v r hr).angle s.1 s.2) p
    simp only [Function.comp_def, coe_algebraMap] at e
    simp only [RingHom.coe_coe]
    rw [← e]
    simp [lineShape]

end RefinedNotions.AngledVolume

end
