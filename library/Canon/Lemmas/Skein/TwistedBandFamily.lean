/-
Families of annuli as families of annuli and Möbius bands.
-/
import Canon.Lemmas.Skein.CableInvariance
import Canon.Skein.Module
import Canon.Skein.TwistedBand

/-!
# Bands of period one as twisted bands

A family of bands whose first variable has period `1` is, with this variable read modulo `2π`, a
family of annuli and Möbius bands; the set swept out and the lengthwise pieces stay the same.

## Main results

* `Skein.IsBandFamily.isTwistedBandFamily`: the family of annuli and Möbius bands.
* `Skein.FramedLink.exists_isTwistedBandFamily`: a framed link is swept out by such a family.
* `Skein.IsCrossStrip.comp_div_two_pi`: a lengthwise piece of a band stays one.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-- Reading the first variable modulo `2π` instead of modulo `1` does not change the subset
swept out by a family of bands. -/
theorem bandSet_comp_div_two_pi {X : Type*} {n : ℕ} (b : Fin n → ℝ × ℝ → X) :
    bandSet (fun i (x : ℝ × ℝ) => b i (x.1 / (2 * Real.pi), x.2)) = bandSet b := by
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s / (2 * Real.pi), t, ht, rfl⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    refine ⟨i, 2 * Real.pi * s, t, ht, ?_⟩
    show b i (2 * Real.pi * s / (2 * Real.pi), t) = b i (s, t)
    rw [mul_div_cancel_left₀ _ hpi]

/-- A family of pairwise disjoint embedded annuli, with its first variable read modulo `1`, is a
family of annuli and Möbius bands, without Möbius bands, once the first variable is read modulo
`2π`. -/
theorem IsBandFamily.isTwistedBandFamily {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    IsTwistedBandFamily I fun i (x : ℝ × ℝ) => b i (x.1 / (2 * Real.pi), x.2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hg : ∀ p : ℝ × ℝ, HasFDerivAt (fun x : ℝ × ℝ => (x.1 / (2 * Real.pi), x.2))
      (((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
      p := by
    intro p
    have e : (fun x : ℝ × ℝ => (x.1 / (2 * Real.pi), x.2)) =
        ⇑(((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      funext x
      simp [div_eq_inv_mul]
    rw [e]
    exact ContinuousLinearMap.hasFDerivAt _
  refine ⟨fun i => (h1 i).comp (contMDiff_iff_contDiff.2 (by fun_prop)),
    fun i => Or.inl fun s u => ?_, fun i s u hu => ?_, ?_,
    fun i s u hu => h5 i _ u (abs_le.2 hu)⟩
  · have e : (s + 2 * Real.pi) / (2 * Real.pi) = s / (2 * Real.pi) + 1 := by
      field_simp
    show b i ((s + 2 * Real.pi) / (2 * Real.pi), u) = b i (s / (2 * Real.pi), u)
    rw [e, h2]
  · refine injective_mfderiv_comp_of_injective (h1 i) (s, u) (hg _).differentiableAt
      (h3 i _ u (abs_le.2 hu)) ?_
    rw [(hg _).fderiv]
    rintro ⟨a, c⟩ ⟨a', c'⟩ h
    simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul,
      ContinuousLinearMap.coe_fst', Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_snd',
      Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hpi.ne') h.1) h.2
  · rintro ⟨i, s, u⟩ ⟨hs, hu⟩ ⟨j, s', u'⟩ ⟨hs', hu'⟩ h
    obtain ⟨hij, huu, k, hk⟩ := h4 i j _ u _ u' (abs_le.2 hu) (abs_le.2 hu') h
    have hs1 : s / (2 * Real.pi) < 1 := (div_lt_one hpi).2 hs.2
    have hs0 : 0 ≤ s / (2 * Real.pi) := div_nonneg hs.1 hpi.le
    have hs1' : s' / (2 * Real.pi) < 1 := (div_lt_one hpi).2 hs'.2
    have hs0' : 0 ≤ s' / (2 * Real.pi) := div_nonneg hs'.1 hpi.le
    have hk0 : k = 0 := by
      have h6 : (k : ℝ) < 1 := by linarith
      have h7 : (-1 : ℝ) < k := by linarith
      have h8 : k < 1 := by exact_mod_cast h6
      have h9 : -1 < k := by exact_mod_cast h7
      omega
    rw [hk0, Int.cast_zero, add_zero] at hk
    have hss : s = s' := by
      have := congrArg (fun x => x * (2 * Real.pi)) hk
      simp only [div_mul_cancel₀ _ hpi.ne'] at this
      exact this.symm
    rw [hij, huu, hss]

/-- A framed link, a union of annuli, is swept out by a family of annuli and Möbius bands. -/
theorem FramedLink.exists_isTwistedBandFamily (L : FramedLink I M) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsTwistedBandFamily I b ∧ (L : Set M) = bandSet b := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  exact ⟨n, _, hb.isTwistedBandFamily, by rw [bandSet_comp_div_two_pi]; exact hL⟩

omit [T2Space M] [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- A lengthwise piece of a band is a lengthwise piece of the same band with its first variable
read modulo `2π`. -/
theorem IsCrossStrip.comp_div_two_pi {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsCrossStrip b φ σ) :
    IsCrossStrip (fun i (x : ℝ × ℝ) => b i (x.1 / (2 * Real.pi), x.2)) φ σ := by
  obtain ⟨i, t₀, c, e, hc, he, h⟩ := h
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  refine ⟨i, 2 * Real.pi * t₀, 2 * Real.pi * c, e, mul_ne_zero hpi hc, he, fun t ht s hs => ?_⟩
  have e1 : (2 * Real.pi * t₀ + 2 * Real.pi * c * t) / (2 * Real.pi) = t₀ + c * t := by
    field_simp
  show b i ((2 * Real.pi * t₀ + 2 * Real.pi * c * t) / (2 * Real.pi), e * s) = φ (σ (t, s))
  rw [e1]
  exact h t ht s hs

end Skein
