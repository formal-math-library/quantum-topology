/-
Functionals that are locally a multiple of the integral.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Area.Functional
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Area.Local

/-!
# Local multiples of the integral

A functional that vanishes on the differentials of the one-forms of compact support in an open disc
is a multiple of the integral there. So it has a multiplicity, like a domain of a Heegaard diagram.

* `SeibergWitten.HeegaardPlug.IsMultiple`: this relation.
* `SeibergWitten.HeegaardPlug.exists_isMultiple`: the multiplicity exists.
* `SeibergWitten.HeegaardPlug.isMultiple_zero`: it is zero where a positive two-form is in the
  kernel.
-/

open Filter Set Topology FloerAnalysis.CPT
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- Near every point there is a nonnegative smooth two-form of compact support that is positive at
the point. -/
theorem exists_bump_density [CompactSpace S] {N : Set S} {p : S} (hN : N ∈ 𝓝 p) :
    ∃ c : S → ℝ, IsSmoothDensity c ∧ (∀ q, 0 ≤ c q) ∧ 0 < c p ∧
      ∃ K, IsCompact K ∧ K ⊆ N ∧ ∀ q ∉ K, c q = 0 := by
  obtain ⟨b, hb, hb0⟩ := exists_pos_density (S := S)
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) p).mem_iff.1 hN
  exact ⟨fun q => f q * b q, hb.mul f.contMDiff, fun q => mul_nonneg f.nonneg (hb0 q).le,
    mul_pos (by simp) (hb0 p), tsupport f, (isClosed_tsupport _).isCompact, hf, fun q hq =>
      (congrArg (· * b q) (image_eq_zero_of_notMem_tsupport hq)).trans (zero_mul _)⟩

/-- On the two-forms of compact support in `N` the functional `L` is `r` times the functional
`J`. -/
def IsMultiple (L J : (S → ℝ) →ₗ[ℝ] ℝ) (N : Set S) (r : ℝ) : Prop :=
  ∀ c, IsSmoothDensity c → ∀ K, IsCompact K → K ⊆ N → (∀ p ∉ K, c p = 0) → L c = r * J c

variable {L J : (S → ℝ) →ₗ[ℝ] ℝ} {N N' : Set S} {r r' : ℝ}

/-- The factor does not depend on the open set. -/
theorem IsMultiple.eq [CompactSpace S]
    (hJ : ∀ c, IsSmoothDensity c → (∀ p, 0 ≤ c p) → (∃ p, c p ≠ 0) → 0 < J c)
    (h : IsMultiple L J N r) (h' : IsMultiple L J N' r') {p : S} (hN : N ∈ 𝓝 p) (hN' : N' ∈ 𝓝 p) :
    r = r' := by
  obtain ⟨c, hc, hc0, hcp, K, hK, hKN, h0⟩ := exists_bump_density (inter_mem hN hN')
  refine mul_right_cancel₀ (hJ c hc hc0 ⟨p, hcp.ne'⟩).ne' ?_
  rw [← h c hc K hK (fun q hq => (hKN hq).1) h0, ← h' c hc K hK (fun q hq => (hKN hq).2) h0]

/-- On a rectangle in a chart a functional that vanishes on the exact two-forms with a primitive of
support in the rectangle is a multiple of the integral. -/
theorem exists_isMultiple [CompactSpace S]
    (hJ0 : ∀ lam : S → ℂ →L[ℝ] ℝ, IsSmoothForm lam → J (curl lam) = 0)
    (hJ : ∀ c, IsSmoothDensity c → (∀ p, 0 ≤ c p) → (∃ p, c p ≠ 0) → 0 < J c)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S)
    {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) (hR : Icc x₀ x₁ ×ℂ Icc y₀ y₁ ⊆ φ.target)
    (hL : ∀ M : ℂ → ℂ →L[ℝ] ℝ, ContDiff ℝ ∞ M → (∀ w ∉ Icc x₀ x₁ ×ℂ Icc y₀ y₁, M w = 0) →
      L (curl (localForm φ M)) = 0) :
    ∃ r, IsMultiple L J (φ.source ∩ φ ⁻¹' (Icc x₀ x₁ ×ℂ Icc y₀ y₁)) r := by
  have hRc : IsCompact (Icc x₀ x₁ ×ℂ Icc y₀ y₁) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨σ, hσ, hσ0, hσ1⟩ := exists_bump x₀ x₁ hx
  obtain ⟨ρ, hρ, hρ0, hρ1⟩ := exists_bump y₀ y₁ hy
  set β : S → ℝ := localDensity φ fun z => σ z.re * ρ z.im with hβ
  have key : ∀ c, IsSmoothDensity c → ∀ K, IsCompact K →
      K ⊆ φ.source ∩ φ ⁻¹' (Icc x₀ x₁ ×ℂ Icc y₀ y₁) → (∀ p ∉ K, c p = 0) →
      ∃ a, L c = a * L β ∧ J c = a * J β := by
    intro c hc K hK hKN h0
    obtain ⟨f, hf, hf0, rfl⟩ := exists_eq_localDensity hφ hc hK (fun p hp => (hKN hp).1) h0
    have hf0' : ∀ w ∉ Icc x₀ x₁ ×ℂ Icc y₀ y₁, f w = 0 := fun w hw =>
      hf0 w fun ⟨p, hp, hpw⟩ => hw (hpw ▸ (hKN hp).2)
    obtain ⟨M, a, hM, hM0, heq⟩ := exists_eq_planarCurl_add_bump hσ hρ hσ0 hρ0
      (hσ1 _ _ le_rfl le_rfl) (hρ1 _ _ le_rfl le_rfl) hf hf0'
    have h1 : localDensity φ (fun z => a * (σ z.re * ρ z.im)) = a • β := by
      funext p
      by_cases hp : p ∈ φ.source
      · simp [hβ, localDensity, indicator_of_mem hp, mul_assoc]
      · simp [hβ, localDensity, indicator_of_notMem hp]
    have h2 := curl_localForm hφ hRc hR hM hM0
    refine ⟨a, ?_, ?_⟩
    · rw [localDensity_eq_add heq, h1, map_add, map_smul, ← h2, hL M hM hM0, zero_add, smul_eq_mul]
    · rw [localDensity_eq_add heq, h1, map_add, map_smul, ← h2,
        hJ0 _ (isSmoothForm_localForm hφ hRc hR hM hM0), zero_add, smul_eq_mul]
  have hβ0 : J β ≠ 0 := by
    set w : ℂ := ⟨(x₀ + x₁) / 2, (y₀ + y₁) / 2⟩
    have hw : Ioo x₀ x₁ ×ℂ Ioo y₀ y₁ ∈ 𝓝 w := (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
      ⟨⟨by simp only [w]; linarith, by simp only [w]; linarith⟩,
        ⟨by simp only [w]; linarith, by simp only [w]; linarith⟩⟩
    have hw' : Icc x₀ x₁ ×ℂ Icc y₀ y₁ ∈ 𝓝 w := mem_of_superset hw fun z hz =>
      ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    have hwt := hR (mem_of_mem_nhds hw')
    have hN : φ.source ∩ φ ⁻¹' (Icc x₀ x₁ ×ℂ Icc y₀ y₁) ∈ 𝓝 (φ.symm w) :=
      inter_mem (φ.open_source.mem_nhds (φ.map_target hwt))
        ((φ.continuousAt (φ.map_target hwt)).preimage_mem_nhds (by rwa [φ.right_inv hwt]))
    obtain ⟨c, hc, hc0, hcp, K, hK, hKN, h0⟩ := exists_bump_density hN
    obtain ⟨a, -, h1⟩ := key c hc K hK hKN h0
    intro h2
    rw [h2, mul_zero] at h1
    exact (hJ c hc hc0 ⟨_, hcp.ne'⟩).ne' h1
  refine ⟨L β / J β, fun c hc K hK hKN h0 => ?_⟩
  obtain ⟨a, h1, h2⟩ := key c hc K hK hKN h0
  rw [h1, h2]
  field_simp

/-- The functional vanishes where a two-form in its kernel is positive. -/
theorem isMultiple_zero [CompactSpace S] {K : Set S} {k : S → ℝ}
    (hL : ∀ k, IsSmoothDensity k → (∀ p ∈ K, 0 < k p) → 0 < L k)
    (hK : IsCompact K) (hk : IsSmoothDensity k) (h : ∀ p ∈ K, 0 ≤ k p)
    (hN : ∀ p ∈ K, p ∈ N → 0 < k p) (hk0 : L k = 0) : IsMultiple L J N 0 := by
  intro c hc K' hK' hKN h0
  have hcont : ContinuousOn (fun p => c p / k p) (K ∩ K') := fun p hp =>
    (continuousAt_div hc hk (hN p hp.1 (hKN hp.2)).ne').continuousWithinAt
  obtain ⟨C, hC⟩ := (hK.inter hK').exists_bound_of_continuousOn hcont
  have key : ∀ p ∈ K, |c p| ≤ |C| * k p := by
    intro p hp
    by_cases hp' : p ∈ K'
    · have h1 := hN p hp (hKN hp')
      have h2 := (hC p ⟨hp, hp'⟩).trans (le_abs_self C)
      rwa [Real.norm_eq_abs, abs_div, abs_of_pos h1, div_le_iff₀ h1] at h2
    · rw [h0 p hp', abs_zero]
      exact mul_nonneg (abs_nonneg C) (h p hp)
  have hs : ∀ r : ℝ, IsSmoothDensity (|C| • k + r • c) := fun r =>
    (smoothDensity S).add_mem ((smoothDensity S).smul_mem _ hk) ((smoothDensity S).smul_mem _ hc)
  have h1 := nonneg_of_forall_pos hL (hs 1) fun p hp => by
    have := (abs_le.1 (key p hp)).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have h2 := nonneg_of_forall_pos hL (hs (-1)) fun p hp => by
    have := (abs_le.1 (key p hp)).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  rw [map_add, map_smul, map_smul, hk0, smul_zero, zero_add, smul_eq_mul] at h1 h2
  linarith

end SeibergWitten.HeegaardPlug
