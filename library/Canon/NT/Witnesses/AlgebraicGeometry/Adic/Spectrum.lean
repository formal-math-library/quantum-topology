import Canon.AlgebraicGeometry.Adic.Spectrum
import Canon.AlgebraicGeometry.Adic.Spectrum.Sanity
import Mathlib.NumberTheory.Padics.PadicIntegers

noncomputable section

open Filter Topology Metric

namespace NT.Witnesses.AlgebraicGeometry.Adic.Spectrum

/-- The `2`-adic absolute value `|x|₂ = ‖x‖` on `ℚ₂`. -/
abbrev absValue₂ : AbsoluteValue ℚ_[2] ℝ := NormedField.toAbsoluteValue ℚ_[2]

theorem norm_two : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
  rw [show ((2 : ℚ_[2])) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]
  norm_num

/-- Model: `|·|₂` makes `ℚ₂` a nonarchimedean field (Scholze–Weinstein, Definition 4.2.3). -/
theorem definesNonarchimedeanField₂ : absValue₂.DefinesNonarchimedeanField := by
  have hv : ∀ a : ℚ_[2], absValue₂ a = ‖a‖ := fun _ => rfl
  refine ⟨IsUltrametricDist.isNonarchimedean_norm, ?_, fun x => ?_, fun u hu => ?_⟩
  · refine ⟨2, two_ne_zero, ?_⟩
    rw [hv, norm_two]
    norm_num
  · convert Metric.nhds_basis_ball (x := x) using 1
    ext ε y
    simp only [hv, Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
  · exact cauchySeq_tendsto_of_complete
      (Metric.cauchySeq_iff.2 fun ε hε => by simpa only [ge_iff_le, dist_eq_norm, hv] using hu ε hε)

/-- Model: `ℚ₂` is a nonarchimedean field. -/
theorem isNonarchimedeanField₂ : IsNonarchimedeanField ℚ_[2] :=
  ⟨⟨absValue₂, definesNonarchimedeanField₂⟩⟩

/-- `ℤ₂ = {|x|₂ ≤ 1}` as a valuation subring of `ℚ₂`. -/
def valuationSubring₂ : ValuationSubring ℚ_[2] :=
  { PadicInt.subring 2 with
    mem_or_inv_mem' := fun a => by
      rcases le_total ‖a‖ 1 with h | h
      · exact Or.inl h
      · exact Or.inr (show ‖a⁻¹‖ ≤ 1 by rw [norm_inv]; exact inv_le_one_of_one_le₀ h) }

/-- `2 ∈ ℤ₂`. -/
def two₂ : PadicInt.subring 2 :=
  ⟨2, by rw [PadicInt.mem_subring_iff, norm_two]; norm_num⟩

theorem mem_span_two_pow_iff (x : PadicInt.subring 2) (n : ℕ) :
    x ∈ Ideal.span {two₂} ^ n ↔ ‖(x : ℚ_[2])‖ ≤ 2⁻¹ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    have hc : ‖(c : ℚ_[2])‖ ≤ 1 := c.2
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, norm_mul, norm_pow]
    rw [show ((two₂ : PadicInt.subring 2) : ℚ_[2]) = 2 from rfl, norm_two]
    exact mul_le_of_le_one_right (by positivity) hc
  · intro hx
    have h2 : (2 : ℚ_[2]) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
    refine ⟨⟨(x : ℚ_[2]) / 2 ^ n, ?_⟩, Subtype.ext ?_⟩
    · rw [PadicInt.mem_subring_iff, norm_div, norm_pow, norm_two, div_le_one (by positivity)]
      exact hx
    · simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
      rw [show ((two₂ : PadicInt.subring 2) : ℚ_[2]) = 2 from rfl, mul_div_cancel₀ _ h2]

theorem isAdic_span_two : IsAdic (Ideal.span {two₂}) := by
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · have : ((Ideal.span {two₂} ^ n : Ideal (PadicInt.subring 2)) : Set (PadicInt.subring 2)) =
        Subtype.val ⁻¹' closedBall (0 : ℚ_[2]) (2⁻¹ ^ n) := by
      ext x
      simp only [SetLike.mem_coe, mem_span_two_pow_iff, Set.mem_preimage, mem_closedBall,
        dist_zero_right]
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _ (by positivity)).preimage continuous_subtype_val
  · rw [nhds_subtype, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.1 ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨n, fun x hx => hts (hεt ?_)⟩
    rw [SetLike.mem_coe, mem_span_two_pow_iff] at hx
    simpa only [mem_ball, ZeroMemClass.coe_zero, dist_zero_right] using hx.trans_lt hn

/-- `ℤ₂` is a ring of definition of `ℚ₂`, with ideal of definition `2ℤ₂`. -/
theorem isRingOfDefinition₂ : (PadicInt.subring 2).IsRingOfDefinition := by
  refine ⟨?_, Ideal.span {two₂}, Submodule.fg_span_singleton _, isAdic_span_two⟩
  have : (PadicInt.subring 2 : Set ℚ_[2]) = closedBall 0 1 := by
    ext x; simp only [SetLike.mem_coe, PadicInt.mem_subring_iff, mem_closedBall, dist_zero_right]
  rw [this]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

/-- `ℚ₂` is a Huber ring. -/
theorem isHuberRing₂ : IsHuberRing ℚ_[2] :=
  { exists_isRingOfDefinition := ⟨_, isRingOfDefinition₂⟩ }

theorem isPseudoUniformizer_two : IsPseudoUniformizer (2 : ℚ_[2]) :=
  ⟨isUnit_iff_ne_zero.2 two_ne_zero,
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [norm_two]; norm_num)⟩

/-- `ℚ₂` is a Tate ring, with pseudo-uniformizer `2`. -/
theorem isTateRing₂ : IsTateRing ℚ_[2] :=
  { toIsHuberRing := isHuberRing₂
    exists_isPseudoUniformizer := ⟨2, isPseudoUniformizer_two⟩ }

/-- The Huber pair `(ℚ₂, ℤ₂)`. -/
def huberPair₂ : HuberPair ℚ_[2] where
  isHuberRing := isHuberRing₂
  plus := valuationSubring₂.toSubring
  isRingOfIntegralElements := by
    refine ⟨isRingOfDefinition₂.1,
      (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := valuationSubring₂) ℚ_[2]).mp
        inferInstance, fun x hx U hU => ?_⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨ball 0 ε, ball_mem_nhds _ hε, ?_⟩
    rintro v hv _ ⟨n, rfl⟩
    have hx' : ‖x‖ ≤ 1 := hx
    apply hεU
    simp only [mem_ball, dist_zero_right, norm_mul, norm_pow] at hv ⊢
    exact (mul_le_of_le_one_right (norm_nonneg v) (pow_le_one₀ (norm_nonneg x) hx')).trans_lt hv

/-- Model: `(ℚ₂, ℤ₂)` is an affinoid field (Scholze–Weinstein, Definition 4.2.4). -/
theorem isAffinoidField₂ : huberPair₂.IsAffinoidField :=
  isAffinoidField_of_plus_eq definesNonarchimedeanField₂ huberPair₂ rfl

instance : IsAdicComplete (Ideal.span {two₂}) (PadicInt.subring 2) := by
  have h : IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[2]) ℤ_[2] := inferInstance
  rw [PadicInt.maximalIdeal_eq_span_p] at h
  exact h

/-- Model: `ℚ₂` is topologically henselian: `ℤ₂` is henselian along `2ℤ₂`. -/
theorem isTopologicallyHenselian₂ : IsTopologicallyHenselian ℚ_[2] :=
  @isTopologicallyHenselian_of_isAdicComplete ℚ_[2] _ _ isTateRing₂ _ isRingOfDefinition₂ two₂
    isPseudoUniformizer_two _

end NT.Witnesses.AlgebraicGeometry.Adic.Spectrum
