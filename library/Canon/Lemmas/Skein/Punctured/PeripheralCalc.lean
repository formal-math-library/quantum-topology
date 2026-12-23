/-
Directions in which a differentiable map repeats a value.
-/
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Directions in which a differentiable map repeats a value

If a differentiable map `f` takes its value at `q₀` again at points `q ≠ q₀` arbitrarily near
`q₀`, then its derivative at `q₀` kills a nonzero vector.  If moreover a second function `g`
separates the derivative, and the value is repeated at points with `g q > g q₀` and at points
with `g q < g q₀`, all in a half space `ℓ (q - q₀) ≤ 0`, then the kernel direction lies in the
hyperplane `ℓ = 0`.
-/

open Filter Topology

namespace Skein.Punctured

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If a map differentiable at `q₀` takes the value `f q₀` at points `q ≠ q₀` arbitrarily near
`q₀`, then its derivative at `q₀` vanishes on a nonzero vector. -/
theorem exists_ker_of_frequently_eq {f : E → Y} {f' : E →L[ℝ] Y} {q₀ : E}
    (hf : HasFDerivAt f f' q₀) (h : ∃ᶠ q in 𝓝[≠] q₀, f q = f q₀) : ∃ u, u ≠ 0 ∧ f' u = 0 := by
  by_contra hne
  have hker : LinearMap.ker (f' : E →ₗ[ℝ] Y) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra hu0
    exact hne ⟨u, hu0, hu⟩
  obtain ⟨K, -, hK⟩ := (f' : E →ₗ[ℝ] Y).exists_antilipschitzWith hker
  exact h (hf.eventually_ne ⟨K, hK⟩)

omit [FiniteDimensional ℝ E] in
/-- Let the pair of the continuous linear maps `f'` and `g'` be bounded below with constant `K`,
and let `u₀` be a vector with `f' u₀ = 0` and `g' u₀ = 1`.  If `‖f' v‖` and `‖Δ - g' v‖` are at
most `c ‖v‖`, where `K c ≤ 1 / 2`, then the value at `v` of a linear form `ℓ` differs from
`Δ ℓ u₀` by at most `2 K c ‖ℓ‖ ‖u₀‖ |Δ|`. -/
theorem abs_apply_sub_mul_le {f' : E →L[ℝ] Y} {g' : E →L[ℝ] ℝ} {v u₀ : E} {K c Δ : ℝ}
    (hc : 0 ≤ c) (hK : ∀ x, ‖x‖ ≤ K * ‖f'.prod g' x‖) (hKc : K * c ≤ 1 / 2)
    (hfu : f' u₀ = 0) (hgu : g' u₀ = 1) (ℓ : E →L[ℝ] ℝ) (hF : ‖f' v‖ ≤ c * ‖v‖)
    (hG : ‖Δ - g' v‖ ≤ c * ‖v‖) :
    |ℓ v - Δ * ℓ u₀| ≤ 2 * (K * c) * ‖ℓ‖ * ‖u₀‖ * |Δ| := by
  have hK0 : 0 ≤ K := by
    by_contra hneg
    have h1 := hK u₀
    have h2 : ‖f'.prod g' u₀‖ = 1 := by
      rw [ContinuousLinearMap.prod_apply, hfu, hgu, Prod.norm_def]
      simp
    rw [h2, mul_one] at h1
    exact hneg (le_trans (norm_nonneg _) h1)
  -- the image of `v - Δ • u₀` under the pair of the maps is small
  have hfw : f' (v - Δ • u₀) = f' v := by
    rw [map_sub, map_smul, hfu, smul_zero, sub_zero]
  have hgw : g' (v - Δ • u₀) = -(Δ - g' v) := by
    rw [map_sub, map_smul, hgu, smul_eq_mul, mul_one]
    ring
  have h1 : ‖f'.prod g' (v - Δ • u₀)‖ ≤ c * ‖v‖ := by
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def, hfw, hgw, norm_neg]
    exact max_le hF hG
  have h2 : ‖v - Δ • u₀‖ ≤ K * c * ‖v‖ := by
    calc ‖v - Δ • u₀‖ ≤ K * ‖f'.prod g' (v - Δ • u₀)‖ := hK _
      _ ≤ K * (c * ‖v‖) := mul_le_mul_of_nonneg_left h1 hK0
      _ = K * c * ‖v‖ := by ring
  have h3 : ‖v‖ ≤ ‖v - Δ • u₀‖ + |Δ| * ‖u₀‖ := by
    calc ‖v‖ = ‖v - Δ • u₀ + Δ • u₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - Δ • u₀‖ + ‖Δ • u₀‖ := norm_add_le _ _
      _ = ‖v - Δ • u₀‖ + |Δ| * ‖u₀‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  have hu0 : 0 ≤ ‖u₀‖ := norm_nonneg u₀
  have hΔ0 : 0 ≤ |Δ| := abs_nonneg Δ
  have hℓ0 : 0 ≤ ‖ℓ‖ := norm_nonneg ℓ
  have h5 : ‖v‖ ≤ 2 * (|Δ| * ‖u₀‖) := by nlinarith
  have h6 : ℓ v - Δ * ℓ u₀ = ℓ (v - Δ • u₀) := by
    rw [map_sub, map_smul, smul_eq_mul]
  rw [h6]
  have hKc0 : 0 ≤ K * c := mul_nonneg hK0 hc
  calc |ℓ (v - Δ • u₀)| = ‖ℓ (v - Δ • u₀)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖ℓ‖ * ‖v - Δ • u₀‖ := ℓ.le_opNorm _
    _ ≤ ‖ℓ‖ * (K * c * ‖v‖) := mul_le_mul_of_nonneg_left h2 hℓ0
    _ ≤ ‖ℓ‖ * (K * c * (2 * (|Δ| * ‖u₀‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hKc0) hℓ0
    _ = 2 * (K * c) * ‖ℓ‖ * ‖u₀‖ * |Δ| := by ring

/-- Let `f` and `g` be differentiable at `q₀`, with derivatives `f'` and `g'` which have no
common nonzero kernel vector, and let `ℓ` be a linear form.  If arbitrarily near `q₀` there are
points `q` with `f q = f q₀`, `g q₀ < g q` and `ℓ (q - q₀) ≤ 0`, and points `q` with
`f q = f q₀`, `g q < g q₀` and `ℓ (q - q₀) ≤ 0`, then there is a vector `u` with `f' u = 0`,
`g' u = 1` and `ℓ u = 0`. -/
theorem exists_ker_of_frequently_eq_of_le {f : E → Y} {g : E → ℝ} {f' : E →L[ℝ] Y}
    {g' : E →L[ℝ] ℝ} {q₀ : E} (hf : HasFDerivAt f f' q₀) (hg : HasFDerivAt g g' q₀)
    (hinj : ∀ u, f' u = 0 → g' u = 0 → u = 0) (ℓ : E →L[ℝ] ℝ)
    (hpos : ∃ᶠ q in 𝓝 q₀, f q = f q₀ ∧ g q₀ < g q ∧ ℓ (q - q₀) ≤ 0)
    (hneg : ∃ᶠ q in 𝓝 q₀, f q = f q₀ ∧ g q < g q₀ ∧ ℓ (q - q₀) ≤ 0) :
    ∃ u, f' u = 0 ∧ g' u = 1 ∧ ℓ u = 0 := by
  -- a kernel vector of `f'`, normalised by `g'`
  have h1 : ∃ᶠ q in 𝓝[≠] q₀, f q = f q₀ := by
    rw [frequently_nhdsWithin_iff]
    refine hpos.mono fun q hq => ⟨hq.1, ?_⟩
    rintro rfl
    exact lt_irrefl _ hq.2.1
  obtain ⟨u₁, hu₁, hfu₁⟩ := exists_ker_of_frequently_eq hf h1
  have hgu₁ : g' u₁ ≠ 0 := fun h0 => hu₁ (hinj u₁ hfu₁ h0)
  have hfu₀ : f' ((g' u₁)⁻¹ • u₁) = 0 := by rw [map_smul, hfu₁, smul_zero]
  have hgu₀ : g' ((g' u₁)⁻¹ • u₁) = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hgu₁]
  refine ⟨(g' u₁)⁻¹ • u₁, hfu₀, hgu₀, ?_⟩
  generalize (g' u₁)⁻¹ • u₁ = u₀ at hfu₀ hgu₀
  -- the pair of the derivatives is bounded below
  have hker : LinearMap.ker (f'.prod g' : E →ₗ[ℝ] Y × ℝ) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have hu' : f'.prod g' u = 0 := hu
    rw [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hu'
    exact hinj u hu'.1 hu'.2
  obtain ⟨K, hK0, hK⟩ := (f'.prod g' : E →ₗ[ℝ] Y × ℝ).exists_antilipschitzWith hker
  have hKb : ∀ v, ‖v‖ ≤ (K : ℝ) * ‖f'.prod g' v‖ := fun v =>
    ZeroHomClass.bound_of_antilipschitz (f'.prod g' : E →ₗ[ℝ] Y × ℝ) hK v
  have hK0' : (0 : ℝ) < K := by exact_mod_cast hK0
  -- the estimate for every small `c`
  have key : ∀ c : ℝ, 0 < c → (K : ℝ) * c ≤ 1 / 2 →
      |ℓ u₀| ≤ 2 * ((K : ℝ) * c) * ‖ℓ‖ * ‖u₀‖ := by
    intro c hc hKc
    have hev : ∀ᶠ q in 𝓝 q₀, ‖f q - f q₀ - f' (q - q₀)‖ ≤ c * ‖q - q₀‖ ∧
        ‖g q - g q₀ - g' (q - q₀)‖ ≤ c * ‖q - q₀‖ :=
      (hf.isLittleO.bound hc).and (hg.isLittleO.bound hc)
    obtain ⟨q, ⟨hq1, hq2, hq3⟩, hqf, hqg⟩ := (hpos.and_eventually hev).exists
    obtain ⟨q', ⟨hq'1, hq'2, hq'3⟩, hq'f, hq'g⟩ := (hneg.and_eventually hev).exists
    rw [hq1, sub_self, zero_sub, norm_neg] at hqf
    rw [hq'1, sub_self, zero_sub, norm_neg] at hq'f
    have b1 := abs_apply_sub_mul_le hc.le hKb hKc hfu₀ hgu₀ ℓ hqf hqg
    have b2 := abs_apply_sub_mul_le hc.le hKb hKc hfu₀ hgu₀ ℓ hq'f hq'g
    have hΔ : 0 < g q - g q₀ := sub_pos.2 hq2
    have hΔ' : g q' - g q₀ < 0 := sub_neg.2 hq'2
    rw [abs_of_pos hΔ] at b1
    rw [abs_of_neg hΔ'] at b2
    have c1 := (abs_le.1 b1).1
    have c2 := (abs_le.1 b2).1
    rw [abs_le]
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      nlinarith
    · by_contra hlt
      rw [not_le] at hlt
      nlinarith
  -- let `c` tend to zero
  by_contra hne
  have hpos' : 0 < |ℓ u₀| := abs_pos.2 hne
  set M : ℝ := 2 * (K : ℝ) * ‖ℓ‖ * ‖u₀‖ with hMdef
  have hM : 0 ≤ M := by positivity
  set c : ℝ := min (1 / (2 * (K : ℝ))) (|ℓ u₀| / (2 * (M + 1))) with hcdef
  have hc1 : (0 : ℝ) < 1 / (2 * (K : ℝ)) := by positivity
  have hc2 : 0 < |ℓ u₀| / (2 * (M + 1)) := by positivity
  have hc : 0 < c := lt_min hc1 hc2
  have hKc : (K : ℝ) * c ≤ 1 / 2 := by
    calc (K : ℝ) * c ≤ (K : ℝ) * (1 / (2 * (K : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hK0'.le
      _ = 1 / 2 := by field_simp
  have h2 : |ℓ u₀| ≤ 2 * ((K : ℝ) * c) * ‖ℓ‖ * ‖u₀‖ := key c hc hKc
  have h3 : 2 * ((K : ℝ) * c) * ‖ℓ‖ * ‖u₀‖ = M * c := by
    rw [hMdef]
    ring
  have h4 : M * c ≤ M * (|ℓ u₀| / (2 * (M + 1))) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hM
  have h5 : M * (|ℓ u₀| / (2 * (M + 1))) < |ℓ u₀| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end Skein.Punctured
