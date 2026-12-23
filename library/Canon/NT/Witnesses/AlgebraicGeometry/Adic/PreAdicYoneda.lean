import Canon.AlgebraicGeometry.Adic.PreAdicYoneda
import Canon.AlgebraicGeometry.Adic.PreAdicYoneda.Sanity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Valuation.LocalSubring

noncomputable section

open Metric Filter Topology

namespace NT.Witnesses.AlgebraicGeometry.Adic.PreAdicYoneda

theorem norm_two : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
  rw [show ((2 : ℚ_[2])) = ((2 : ℕ) : ℚ_[2]) by norm_num, Padic.norm_p]
  norm_num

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

/-- `ℤ₂` carries the `2ℤ₂`-adic topology. -/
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

/-- The Huber pair `(ℚ₂, ℤ₂)`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 2.2.12. -/
def huberPair₂ : HuberPair ℚ_[2] where
  isHuberRing := { exists_isRingOfDefinition := ⟨_, isRingOfDefinition₂⟩ }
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

/-- `ℚ₂` is complete in the sense of `CompleteHuberPair`: a filter that is Cauchy for the
neighbourhoods of `0` is metrically Cauchy, hence converges. -/
theorem complete₂ (F : Filter ℚ_[2]) (hF : F.NeBot)
    (hC : ∀ V ∈ 𝓝 (0 : ℚ_[2]), ∃ S ∈ F, ∀ x ∈ S, ∀ y ∈ S, x - y ∈ V) : ∃ a, F ≤ 𝓝 a := by
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨hF, fun ε hε => ?_⟩)
  obtain ⟨S, hS, hS'⟩ := hC (ball 0 ε) (ball_mem_nhds _ hε)
  refine ⟨S, hS, fun x hx y hy => ?_⟩
  have := hS' x hx y hy
  rwa [mem_ball, dist_zero_right, ← dist_eq_norm] at this

/-- The complete Huber pair `(ℚ₂, ℤ₂)`: `ℚ₂` with the `2`-adic topology and `A⁺ = ℤ₂`, an object
of `CAff`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §3.4, unnumbered (construction
preceding Definition 3.4.1); Definition 2.2.12. -/
def Q₂ : CompleteHuberPair.{0} where
  carrier := ℚ_[2]
  pair := huberPair₂
  t2Space := inferInstance
  complete := complete₂

/-- The complete Huber pair `(ℤ, ℤ)` of the discrete ring `ℤ`, an object of `CAff`. -/
def intPair : CompleteHuberPair.{0} := CompleteHuberPair.ofDiscrete ℤ

/-- The morphism `(ℤ, ℤ) → (ℚ₂, ℤ₂)` of `CAff`: the canonical ring map `ℤ → ℚ₂`, continuous since
`ℤ` is discrete, sending `ℤ` into `ℤ₂`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §3.4, unnumbered (construction
preceding Definition 3.4.1). -/
def intToPadic₂ : CompleteHuberPair.Hom intPair Q₂ where
  toRingHom := Int.castRingHom ℚ_[2]
  continuous := continuous_of_discreteTopology (α := ℤ)
  map_plus a _ := Padic.norm_int_le_one a

end NT.Witnesses.AlgebraicGeometry.Adic.PreAdicYoneda

