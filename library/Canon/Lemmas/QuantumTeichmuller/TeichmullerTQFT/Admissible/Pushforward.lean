/-
Partition functions as push-forwards of the product of the weights.
-/
import Canon.Lemmas.Analysis.OscillatoryIntegral.Extension
import Canon.Lemmas.Analysis.OscillatoryIntegral.Strip
import Canon.Lemmas.Analysis.SchwartzProduct
import Canon.Lemmas.ComplementaryLemmas.Weil.Euclidean
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Nondegenerate

/-!
# Partition functions as push-forwards

Andersen and Kashaev glue tetrahedra by multiplying their weights as tempered distributions of all
face variables, extending the product continuously to smooth functions that decay in the boundary
variables only, and evaluating it at functions of the boundary variables.  On an admissible
triangulation this extension exists and gives the partition function, the limit of the integrals
damped by Gaussians.

## Main results

* `QuantumTeichmuller.exists_schwartzMap_extWeight`
* `QuantumTeichmuller.OrderedTriangulation.Shape.isConvergent_iff_exists_pushforward`
-/

open Complex Filter Finset MeasureTheory OscillatoryIntegral Topology
open scoped ContDiff Real SchwartzMap

namespace QuantumTeichmuller

variable {b : ℂ} {Q : ℝ}

/-- At `x₀ = 0` the weight of a shaped tetrahedron is a Schwartz function of `x₃ - x₂`. -/
theorem exists_schwartzMap_extWeight (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (ε : ℤˣ) {a₁ a₃ : ℝ}
    (h₁ : 0 < a₁) (h₃ : 0 < a₃) (h : a₁ + a₃ < 1) :
    ∃ φ : 𝓢(ℝ, ℂ), ∀ u : ℝ, φ u = extWeight b Q ε a₁ a₃ u 0 := by
  set m := min (a₁ / 2) ((1 - a₁ - a₃) / 2)
  have hm : 0 < m := lt_min (by linarith) (by linarith)
  have hm₁ : m ≤ a₁ / 2 := min_le_left _ _
  have hm₂ : m ≤ (1 - a₁ - a₃) / 2 := min_le_right _ _
  have hQ2 : 0 < Q / 2 := by positivity
  have hε : |((ε : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  refine exists_schwartzMap_eq (f := fun z => extWeight b Q ε a₁ a₃ z 0) (δ := Q / 2 * m)
    (by positivity) (fun z hz => ?_) fun r => ?_
  · have hs : |((ε : ℤ) : ℝ) * z.im| < Q / 2 * m := by rwa [abs_mul, hε, one_mul]
    have hs' := abs_lt.1 hs
    have h := differentiableAt_extWeight_line hQ hb ε a₁ a₃ 0 0 1 0 (z := z) (by
      rw [mul_one, abs_lt]
      constructor <;> nlinarith)
    simpa using h
  · obtain ⟨C, hC⟩ := exists_norm_extWeight_bounds hQ hb (half_pos h₁)
    set d := π * Q * min a₃ ((1 - a₁ - a₃) / 2)
    have hd : 0 < d := mul_pos (by positivity) (lt_min h₃ (by linarith))
    refine ⟨Real.exp (C + d) * r.factorial / d ^ r, fun z hz => ?_⟩
    set s := ((ε : ℤ) : ℝ) * z.im / (Q / 2)
    have hs : |s| < m := by
      rw [abs_div, abs_mul, hε, one_mul, abs_of_pos hQ2, div_lt_iff₀' hQ2]
      exact hz
    have hs' := abs_lt.1 hs
    have h1 : ‖extWeight b Q ε a₁ a₃ z 0‖ = ‖extWeight b Q ε (a₁ + s) a₃ z.re (0 : ℝ)‖ := by
      have h := extWeight_add_mul_I (b := b) hQ ε a₁ a₃ a₃ z.im 0 z.re 0
      rw [re_add_im, ofReal_zero, zero_mul, add_zero] at h
      rw [h, norm_mul, norm_mul, norm_exp_ofReal_mul_I, ← ofReal_exp, norm_real]
      simp [s]
    have h2 : weightRate Q (a₁ + s) a₃ z.re ≤ -(d * |z.re|) := by
      have hπ : 0 < π * Q := by positivity
      have e : -(d * |z.re|) = π * Q * -(min a₃ ((1 - a₁ - a₃) / 2) * |z.re|) := by
        simp only [d]
        ring
      rw [weightRate, e]
      refine mul_le_mul_of_nonneg_left ?_ hπ.le
      have h3 := min_le_left a₃ ((1 - a₁ - a₃) / 2)
      have h4 := min_le_right a₃ ((1 - a₁ - a₃) / 2)
      rcases le_total z.re 0 with hu | hu
      · rw [max_eq_right hu, abs_of_nonpos hu]
        nlinarith
      · rw [max_eq_left hu, abs_of_nonneg hu]
        nlinarith
    have h3 := Real.pow_div_factorial_le_exp (d * (1 + |z.re|)) (by positivity) r
    rw [div_le_iff₀ (by positivity), mul_pow] at h3
    rw [h1, le_div_iff₀ (by positivity)]
    calc _ ≤ (1 + |z.re|) ^ r * Real.exp (-(d * |z.re|) + C) * d ^ r := by
          gcongr
          exact (hC ε (a₁ + s) a₃ (by linarith) (by linarith) z.re 0).2.trans
            (Real.exp_le_exp.2 (by linarith))
      _ = (d ^ r * (1 + |z.re|) ^ r) * Real.exp (-(d * |z.re|) + C) := by ring
      _ ≤ (Real.exp (d * (1 + |z.re|)) * r.factorial) * Real.exp (-(d * |z.re|) + C) := by gcongr
      _ = Real.exp (d * (1 + |z.re|) + (-(d * |z.re|) + C)) * r.factorial := by
        rw [Real.exp_add (d * (1 + |z.re|))]
        ring
      _ = _ := by
        congr 2
        ring

namespace OrderedTriangulation

variable {X : OrderedTriangulation}

/-- The pairing of the phases is a quadratic form, so it has temperate growth. -/
theorem hasTemperateGrowth_phaseForm :
    (fun x : X.Face → ℝ => X.phaseForm x x).HasTemperateGrowth := by
  simp only [phaseForm_apply, shearVar]
  have h : ∀ f : X.Face, (fun x : X.Face → ℝ => x f).HasTemperateGrowth := fun f =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X.Face => ℝ) f).hasTemperateGrowth
  exact (Function.HasTemperateGrowth.const _).mul (Function.HasTemperateGrowth.sum fun t _ =>
    (Function.HasTemperateGrowth.const _).mul ((h _).mul ((h _).sub (h _))))

/-- The integrand of a partition function decays, with its derivatives, in the arguments of the
dilogarithms. -/
theorem Shape.exists_hasUniformDecay_integrand (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (α : X.Shape) : ∃ a, HasUniformDecay (fun x => ∏ t, (1 + ‖X.shearVar x t‖)) a
      fun _ : Unit => α.integrand b := by
  have hα : ∀ t, ∃ φ : 𝓢(ℝ, ℂ), ∀ u : ℝ,
      φ u = extWeight b Q (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π) u 0 := fun t => by
    have h := α.sum_angle t
    rw [Fin.sum_univ_three] at h
    refine exists_schwartzMap_extWeight hQ hb _ (α.angle_div_pi_mem t).1
      (div_pos (α.angle_pos t 2) Real.pi_pos) ?_
    rw [← add_div, div_lt_one Real.pi_pos]
    linarith [α.angle_pos t 1]
  choose φ hφ using hα
  let L : X.Tet → (X.Face → ℝ) →L[ℝ] ℝ := fun t =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X.Face => ℝ) (X.face t 3) -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X.Face => ℝ) (X.face t 2)
  have hF : α.integrand b = fun x => cexp (X.phaseForm x x * I) * ∏ t, φ t (L t x) := by
    funext x
    rw [α.integrand_eq_prod hQ hb, phaseForm_apply, mul_sum, ofReal_sum, sum_mul, exp_sum,
      ← prod_mul_distrib]
    refine prod_congr rfl fun t _ => ?_
    have h := extWeight_add_right (b := b) (Q := Q) (X.sign t) (α.angle t 0 / π) (α.angle t 2 / π)
      (X.shearVar x t) 0 (x (X.face t 0))
    rw [zero_add, ofReal_zero, ← hφ, mul_comm] at h
    exact h
  obtain ⟨a, ha⟩ := exists_hasUniformDecay_one (ι := Unit)
    (ComplementaryLemmas.Weil.hasTemperateGrowth_cexp.comp (hasTemperateGrowth_phaseForm (X := X)))
  obtain ⟨a', ha'⟩ := exists_hasUniformDecay_prod (ι := Unit) univ φ L
  have h := ha.mul ha' (fun _ => zero_le_one) fun x => prod_nonneg fun t _ => by positivity
  simp only [one_mul] at h
  rw [hF]
  exact ⟨_, h⟩

/-- A Schwartz function of the face variables is integrable against the product of the weights. -/
theorem Shape.integrable_integrand_mul (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : Function.Surjective X.faceForms) (α : X.Shape) (ψ : 𝓢(X.Face → ℝ, ℂ)) :
    Integrable (fun x => α.integrand b x * ψ x) X.constraintMeasure := by
  obtain ⟨ν, hν, hmap⟩ := exists_map_subtype_eq_constraintMeasure hX
  obtain ⟨M, hM⟩ := α.exists_norm_integrand_le hQ hb
  have hc := α.continuous_integrand hQ hb
  obtain ⟨_, h⟩ := AndersenKashaev.exists_clm_eq_integral_comp ν
    (LinearMap.ker X.faceForms).subtypeL Subtype.val_injective (hc.comp continuous_subtype_val)
    fun v => hM v
  rw [← hmap]
  exact (integrable_map_measure (hc.mul ψ.continuous).aestronglyMeasurable
    measurable_subtype_coe.aemeasurable).2 (h ψ).1

/-- **The product of the weights as a functional on functions that do not decay.**  Integration
against the product of the tetrahedral weights extends to smooth functions that decay in the
variables of the boundary faces only. -/
theorem Shape.exists_extension (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (hX : X.IsNondegenerate)
    (α : X.Shape) : ∃ T : ((X.Face → ℝ) → ℂ) →ₗ[ℂ] ℂ,
      (∀ ψ : (X.Face → ℝ) → ℂ, Integrable (fun x => α.integrand b x * ψ x) X.constraintMeasure →
        T ψ = ∫ x, α.integrand b x * ψ x ∂X.constraintMeasure) ∧
      IsBoundedlyContinuous X.boundaryValues T := by
  let V : Submodule ℝ (X.Face → ℝ) := LinearMap.ker X.faceForms
  obtain ⟨ν, hν, hmap⟩ : ∃ ν : Measure V, ν.IsAddHaarMeasure ∧
    ν.map Subtype.val = X.constraintMeasure := exists_map_subtype_eq_constraintMeasure hX.1
  let ι : V →L[ℝ] X.Face → ℝ := V.subtypeL
  let N : Submodule ℝ V := X.silentSpace.comap V.subtype
  let β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := X.phaseForm.domRestrict₁₂ V V
  have h0 : ∀ n ∈ N, ∀ n' ∈ N, β n n' = 0 := fun n _ n' hn' => by
    have h := (mem_silentSpace.1 hn').2.1
    change X.phaseForm n n' = 0
    rw [phaseForm_apply, show X.shearVar (n' : X.Face → ℝ) = 0 from h]
    simp
  have hβ : ∀ n ∈ N, β n = 0 → n = 0 := fun n hn h => Subtype.ext <| by
    obtain ⟨h1, h2, h3⟩ := mem_silentSpace.1 hn
    exact hX.2 n h1 h3 h2 fun v hv => LinearMap.congr_fun h ⟨v, hv⟩
  obtain ⟨a, ha⟩ := α.exists_hasUniformDecay_integrand hQ hb
  obtain ⟨T, hT, hT'⟩ := OscillatoryIntegral.exists_extension ν (N := N) (β := β) h0 hβ
    (F := fun v => α.integrand b v)
    (fun v n hn => α.integrand_add hQ hb (mem_silentSpace.1 hn).2.1 v)
    (ha.comp (fun x => prod_nonneg fun t _ => by positivity) ι)
    ((ContinuousLinearMap.fst ℝ _ _).comp (X.decayForm.comp ι)) (fun v => one_add_norm_le_prod _)
    ((ContinuousLinearMap.snd ℝ _ _).comp (X.decayForm.comp ι))
    (fun n hn => (mem_silentSpace.1 hn).2.2) fun v h1 h2 => mem_silentSpace.2 ⟨v.2, h1, h2⟩
  refine ⟨T ∘ₗ LinearMap.funLeft ℂ ℂ Subtype.val, fun ψ hψ => ?_, hT'.comp ι fun _ => le_rfl⟩
  have hι : MeasurableEmbedding (Subtype.val : V → X.Face → ℝ) :=
    .subtype_coe V.closed_of_finiteDimensional.measurableSet
  rw [← hmap] at hψ ⊢
  exact (hT _ (hι.integrable_map_iff.1 hψ)).trans
    (hι.integral_map fun x => α.integrand b x * ψ x).symm

/-- **The value of the extension.**  A functional that extends the integration against the product
of the weights, continuously for bounded pointwise convergence, has the partition function as its
value on functions of the boundary variables. -/
theorem Shape.eq_partitionFunction (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (hX : X.IsNondegenerate)
    (α : X.Shape) {T : ((X.Face → ℝ) → ℂ) → ℂ}
    (hT : ∀ ψ : 𝓢(X.Face → ℝ, ℂ), T ψ = ∫ x, α.integrand b x * ψ x ∂X.constraintMeasure)
    (hT' : IsBoundedlyContinuous X.boundaryValues T) (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) :
    T (fun x => φ (X.boundaryValues x)) = α.partitionFunction b φ := by
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hε : ∀ j, 0 < ε j := fun j => by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨g, hg⟩ := SchwartzMap.exists_eq_prod_gaussian X.Face
  let P : (X.Face → ℝ) →L[ℝ] X.BoundaryFace → ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp X.decayForm
  let M : (X.Face → ℝ) →L[ℝ] X.Face → ℝ := √2 • ContinuousLinearMap.id ℝ (X.Face → ℝ)
  have hgM : ∀ j x, g (ε j • M x) = gaussianDamping (ε j ^ 2) x := fun j x => by
    rw [hg, gaussianDamping, mul_sum, Real.exp_sum, ofReal_prod]
    refine prod_congr rfl fun f _ => ?_
    congr 2
    rw [show (ε j • M x) f = ε j * (√2 * x f) from rfl, mul_pow, mul_pow,
      Real.sq_sqrt zero_le_two]
    ring
  have hχ : ∀ j, ∃ χ : 𝓢(X.Face → ℝ, ℂ), ∀ x, χ x = φ (P x) * g (ε j • M x) := fun j =>
    SchwartzMap.exists_eq_mul_comp P (ε j • M) (fun x y h => smul_right_injective _
      (Real.sqrt_pos.2 two_pos).ne' (smul_right_injective _ (hε j).ne' (congrArg Prod.snd h))) φ g
  choose χ hχ using hχ
  have h1 := hT'.tendsto_cutoff φ P (fun _ => le_rfl) (g := g) (by simp [hg]) M
  refine tendsto_nhds_unique h1 ?_
  have h2 : ∀ j : ℕ, (fun x => φ (P x) * g ((1 / ((j : ℝ) + 1)) • M x)) = χ j := fun j =>
    funext fun x => (hχ j x).symm
  simp only [h2, hT, hχ, hgM, ← mul_assoc]
  exact (α.tendsto_gaussianDamping hQ hb hX φ).comp (tendsto_nhdsWithin_iff.2
    ⟨by simpa using hε0.pow 2, Eventually.of_forall fun j => pow_pos (hε j) 2⟩)

/-- **The partition function is the push-forward of the product of the weights.**  On an admissible
triangulation it converges to `Z` if and only if integration against the product of the tetrahedral
weights extends from Schwartz functions of all face variables to a linear functional `T` on smooth
functions that decay, with their derivatives, in the variables of the boundary faces only,
continuous for pointwise convergence with common bounds, and `Z φ` is the value of `T` at `φ` as a
function of all face variables.

The space `S(ℝⁿ)_m` of the source, with its seminorms, lies in this space of functions. -/
theorem Shape.isConvergent_iff_exists_pushforward (hX : X.IsAdmissible) (hb : 0 < b.re)
    (hb' : (b + b⁻¹).im = 0) (α : X.Shape) (Z : 𝓢(X.BoundaryFace → ℝ, ℂ) → ℂ) :
    (α.IsConvergent b ∧ ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), α.partitionFunction b φ = Z φ) ↔
      ∃ T : ((X.Face → ℝ) → ℂ) →ₗ[ℂ] ℂ,
        (∀ ψ : 𝓢(X.Face → ℝ, ℂ), T ψ = ∫ x, α.integrand b x * ψ x ∂X.constraintMeasure) ∧
        IsBoundedlyContinuous X.boundaryValues T ∧
        ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), T (fun x => φ (X.boundaryValues x)) = Z φ := by
  have hQ : 0 < (b + b⁻¹).re := add_pos hb (AndersenKashaev.inv_re_pos hb)
  have hbQ : b + b⁻¹ = ((b + b⁻¹).re : ℂ) := Complex.ext rfl hb'
  refine ⟨fun ⟨_, hZ⟩ => ?_, fun ⟨T, hT, hT', hZ⟩ =>
    ⟨α.isConvergent_of_isNondegenerate hQ hbQ hX.isNondegenerate, fun φ =>
      (α.eq_partitionFunction hQ hbQ hX.isNondegenerate hT hT' φ).symm.trans (hZ φ)⟩⟩
  obtain ⟨T, hT, hT'⟩ := α.exists_extension hQ hbQ hX.isNondegenerate
  have hT'' := fun ψ : 𝓢(X.Face → ℝ, ℂ) =>
    hT ψ (α.integrable_integrand_mul hQ hbQ hX.isNondegenerate.1 ψ)
  exact ⟨T, hT'', hT', fun φ =>
    (α.eq_partitionFunction hQ hbQ hX.isNondegenerate hT'' hT' φ).trans (hZ φ)⟩

end OrderedTriangulation

end QuantumTeichmuller
