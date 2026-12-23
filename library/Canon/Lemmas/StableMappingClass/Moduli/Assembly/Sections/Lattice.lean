/-
Periods of nearly equal moduli.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Compactness.Compact

/-!
# Periods near a given modulus

The periods `m + k τ` of moduli `τ` in a neighbourhood of a point of the upper half plane are
uniformly discrete: a converging family of periods has constant coefficients eventually.  So
multiplications carrying the periods of nearby moduli into each other are near the finitely many
ones of the limit, and only the identity is left when it is the only one fixing a given point.

## Main definitions

* `IsPeriod τ z`: `z` is a period.
* `MapsPeriods c τ τ'`: multiplication by `c` carries periods onto periods.
* `IsGenericModulus τ`, `IsRigidPoint τ u`: no multiplication but the obvious ones.

## Main results

* `exists_eventually_eq_periods`, `isOpen_notPeriod`.
* `exists_tendsto_mapsPeriods`, `eventually_eq_one_of_mapsPeriods`.
-/

open Filter Topology Set

noncomputable section

namespace StableMappingClass.Moduli

/-- A period of the modulus `τ`. -/
def IsPeriod (τ z : ℂ) : Prop :=
  ∃ m k : ℤ, z = m + k * τ

/-- Zero is a period. -/
theorem isPeriod_zero (τ : ℂ) : IsPeriod τ 0 :=
  ⟨0, 0, by simp⟩

/-- One is a period. -/
theorem isPeriod_one (τ : ℂ) : IsPeriod τ 1 :=
  ⟨1, 0, by simp⟩

/-- The modulus is a period. -/
theorem isPeriod_self (τ : ℂ) : IsPeriod τ τ :=
  ⟨0, 1, by simp⟩

/-- The negative of a period is a period. -/
theorem IsPeriod.neg {τ z : ℂ} (h : IsPeriod τ z) : IsPeriod τ (-z) := by
  obtain ⟨m, k, rfl⟩ := h
  exact ⟨-m, -k, by push_cast; ring⟩

/-- A sum of periods is a period. -/
theorem IsPeriod.add {τ z w : ℂ} (h : IsPeriod τ z) (h' : IsPeriod τ w) : IsPeriod τ (z + w) := by
  obtain ⟨m, k, rfl⟩ := h
  obtain ⟨m', k', rfl⟩ := h'
  exact ⟨m + m', k + k', by push_cast; ring⟩

/-- A number is a period exactly when its negative is. -/
theorem isPeriod_neg_iff {τ z : ℂ} : IsPeriod τ (-z) ↔ IsPeriod τ z :=
  ⟨fun h => neg_neg z ▸ h.neg, IsPeriod.neg⟩

/-- A short period vanishes. -/
theorem IsPeriod.eq_zero_of_norm_lt {τ z : ℂ} (h : IsPeriod τ z) (h₁ : ‖z‖ < 1)
    (h₂ : ‖z‖ < τ.im) : z = 0 := by
  obtain ⟨m, k, rfl⟩ := h
  have hk : k = 0 := by
    by_contra hk
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have := Complex.abs_im_le_norm ((m : ℂ) + k * τ)
    simp [abs_mul, abs_of_pos (lt_of_le_of_lt (norm_nonneg _) h₂)] at this
    nlinarith [norm_nonneg ((m : ℂ) + k * τ)]
  subst hk
  simp only [Int.cast_zero, zero_mul, add_zero, Complex.norm_intCast] at h₁ ⊢
  have : |m| < 1 := by exact_mod_cast h₁
  simp [Int.abs_lt_one_iff.1 this]

/-- The coefficients of a period are bounded by it. -/
theorem abs_le_of_norm_le {τ : ℂ} {δ R B : ℝ} (hδ : 0 < δ) (hτ : δ ≤ τ.im) (hR : ‖τ‖ ≤ R)
    {m k : ℤ} (h : ‖(m : ℂ) + k * τ‖ ≤ B) : |(k : ℝ)| ≤ B / δ ∧ |(m : ℝ)| ≤ B + B / δ * R := by
  have hk : |(k : ℝ)| ≤ B / δ := by
    rw [le_div_iff₀ hδ]
    have h' := (Complex.abs_im_le_norm _).trans h
    simp [abs_mul, abs_of_pos (hδ.trans_le hτ)] at h'
    nlinarith [abs_nonneg (k : ℝ)]
  refine ⟨hk, ?_⟩
  calc |(m : ℝ)| = ‖((m : ℂ) + k * τ) - k * τ‖ := by simp
    _ ≤ ‖(m : ℂ) + k * τ‖ + ‖(k : ℂ) * τ‖ := norm_sub_le _ _
    _ ≤ B + B / δ * R := add_le_add h <| by
      rw [norm_mul, Complex.norm_intCast]
      exact mul_le_mul hk hR (norm_nonneg _) (div_nonneg ((norm_nonneg _).trans h) hδ.le)

variable {α : Type*} {l : Filter α} {τ : α → ℂ} {τ₀ : ℂ}

/-- **Converging periods** have constant coefficients eventually. -/
theorem exists_eventually_eq_periods [l.NeBot] (h₀ : 0 < τ₀.im) (hτ : Tendsto τ l (𝓝 τ₀))
    {z : α → ℂ} {z₀ : ℂ} (hz : Tendsto z l (𝓝 z₀)) (h : ∀ᶠ a in l, IsPeriod (τ a) (z a)) :
    ∃ m k : ℤ, z₀ = m + k * τ₀ ∧ ∀ᶠ a in l, z a = m + k * τ a := by
  set U := Ultrafilter.of l
  have hU : (U : Filter α) ≤ l := Ultrafilter.of_le l
  set B := ‖z₀‖ + 1
  set R := ‖τ₀‖ + 1
  set δ := τ₀.im / 2
  obtain ⟨N, hN⟩ : ∃ N : ℤ, max (B / δ) (B + B / δ * R) ≤ (N : ℝ) := ⟨_, Int.le_ceil _⟩
  have hbd : ∀ᶠ a in (U : Filter α), ∃ p ∈ Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N,
      z a = p.1 + p.2 * τ a := by
    filter_upwards [hU h, (hz.norm.mono_left hU).eventually_le_const (lt_add_one ‖z₀‖),
      (hτ.norm.mono_left hU).eventually_le_const (lt_add_one ‖τ₀‖),
      (((Complex.continuous_im.tendsto _).comp hτ).mono_left hU).eventually_const_le
        (show δ < τ₀.im by simp only [δ]; linarith)]
      with a ⟨m, k, hmk⟩ h₁ h₂ h₃
    obtain ⟨hk, hm⟩ := abs_le_of_norm_le (half_pos h₀) h₃ h₂ (hmk ▸ h₁)
    refine ⟨(m, k), Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 ?_),
      Finset.mem_Icc.2 (abs_le.1 ?_)⟩, hmk⟩
    · exact_mod_cast hm.trans ((le_max_right _ _).trans hN)
    · exact_mod_cast hk.trans ((le_max_left _ _).trans hN)
  obtain ⟨⟨m, k⟩, -, hp⟩ := (Ultrafilter.eventually_exists_mem_iff
    (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N).finite_toSet).1 hbd
  have hlim : z₀ = m + k * τ₀ := tendsto_nhds_unique (hz.mono_left hU)
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul (hτ.mono_left hU))).congr'
      (hp.mono fun a ha => ha.symm))
  refine ⟨m, k, hlim, ?_⟩
  have hd : Tendsto (fun a => z a - (m + k * τ a)) l (𝓝 0) := by
    rw [← sub_self z₀]
    nth_rw 2 [hlim]
    exact hz.sub (tendsto_const_nhds.add (tendsto_const_nhds.mul hτ))
  filter_upwards [h, hd.norm.eventually_lt_const (show ‖(0 : ℂ)‖ < min 1 (τ₀.im / 2) by
      simpa using lt_min one_pos (half_pos h₀)),
    ((Complex.continuous_im.tendsto _).comp hτ).eventually_const_lt
      (show τ₀.im / 2 < τ₀.im by linarith)] with a ha h₁ h₂
  exact sub_eq_zero.1 ((ha.add (show IsPeriod (τ a) (-(m + k * τ a)) from
    ⟨-m, -k, by push_cast; ring⟩)).eq_zero_of_norm_lt (lt_min_iff.1 h₁).1
      ((lt_min_iff.1 h₁).2.trans h₂))

/-- Not being a period is an open condition. -/
theorem isOpen_notPeriod : IsOpen {p : ℂ × ℂ | 0 < p.1.im ∧ ¬IsPeriod p.1 p.2} := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨h₀, hp⟩ => ?_
  refine ((Complex.continuous_im.comp continuous_fst).tendsto p).eventually_const_lt h₀ |>.and ?_
  by_contra hne
  have : NeBot (𝓝 p ⊓ 𝓟 {q : ℂ × ℂ | IsPeriod q.1 q.2}) := by
    refine frequently_mem_iff_neBot.1 ?_
    simpa [Filter.not_eventually] using hne
  obtain ⟨m, k, hmk, -⟩ := exists_eventually_eq_periods (α := ℂ × ℂ) h₀
    ((continuous_fst.tendsto p).mono_left inf_le_left)
    ((continuous_snd.tendsto p).mono_left inf_le_left)
    (mem_inf_of_right (mem_principal_self _))
  exact hp ⟨m, k, hmk⟩

/-- Multiplication by `c` carries the periods of `τ` onto those of `τ'`. -/
def MapsPeriods (c τ τ' : ℂ) : Prop :=
  c ≠ 0 ∧ ∀ z, IsPeriod τ' (c * z) ↔ IsPeriod τ z

/-- A modulus whose periods admit no multiplication but the signs. -/
def IsGenericModulus (τ : ℂ) : Prop :=
  ∀ m k m' : ℤ, k ≠ 0 → (k : ℂ) * τ ^ 2 + m * τ - m' ≠ 0

/-- A point fixed modulo periods by no multiplication carrying periods onto periods but the
identity. -/
def IsRigidPoint (τ u : ℂ) : Prop :=
  ¬IsPeriod τ u ∧ ∀ c, MapsPeriods c τ τ → IsPeriod τ (c * u - u) → c = 1

/-- Multiplications of nearby periods converge along ultrafilters, and carry periods of the limit
to periods. -/
theorem exists_tendsto_periods (U : Ultrafilter α) (h₀ : 0 < τ₀.im) {τ' c : α → ℂ}
    (hτ : Tendsto τ U (𝓝 τ₀)) (hτ' : Tendsto τ' U (𝓝 τ₀))
    (hc : ∀ᶠ a in (U : Filter α), MapsPeriods (c a) (τ a) (τ' a)) :
    ∃ m k m' k' : ℤ, (m : ℂ) + k * τ₀ ≠ 0 ∧
      ((m : ℂ) + k * τ₀) * τ₀ = m' + k' * τ₀ ∧ Tendsto c U (𝓝 ((m : ℂ) + k * τ₀)) ∧
      ∀ᶠ a in (U : Filter α), c a = m + k * τ' a ∧ c a * τ a = m' + k' * τ' a := by
  set η := min 1 (τ₀.im / 2)
  have hη : 0 < η := lt_min one_pos (half_pos h₀)
  have him : ∀ {σ : α → ℂ}, Tendsto σ U (𝓝 τ₀) → ∀ᶠ a in (U : Filter α), τ₀.im / 2 < (σ a).im :=
    fun hσ => ((Complex.continuous_im.tendsto _).comp hσ).eventually_const_lt (by linarith)
  -- the multiplier is bounded above and below
  have hbd : ∀ᶠ a in (U : Filter α), ‖c a‖ ∈ Icc η η⁻¹ := by
    filter_upwards [hc, him hτ, him hτ'] with a ⟨hne, h⟩ h₁ h₂
    refine ⟨not_lt.1 fun hlt => hne ?_, not_lt.1 fun hlt => ?_⟩
    · exact (show IsPeriod (τ' a) (c a) by simpa using (h 1).2 (isPeriod_one _)).eq_zero_of_norm_lt
        (hlt.trans_le (min_le_left _ _)) ((hlt.trans_le (min_le_right _ _)).trans h₂)
    · have hinv : ‖(c a)⁻¹‖ < η := by
        rw [norm_inv]
        exact inv_lt_of_inv_lt₀ hη hlt
      refine inv_ne_zero hne (((h (c a)⁻¹).1 ?_).eq_zero_of_norm_lt
        (hinv.trans_le (min_le_left _ _)) ((hinv.trans_le (min_le_right _ _)).trans h₁))
      rw [mul_inv_cancel₀ hne]
      exact isPeriod_one _
  obtain ⟨c₀, -, hc₀⟩ := (isCompact_closedBall (0 : ℂ) η⁻¹).ultrafilter_le_nhds (U.map c)
    (le_principal_iff.2 <| hbd.mono fun a ha => by simpa using ha.2)
  change Tendsto c U (𝓝 c₀) at hc₀
  have hc₀0 : η ≤ ‖c₀‖ := ge_of_tendsto hc₀.norm (hbd.mono fun a ha => ha.1)
  obtain ⟨m, k, hmk, hev⟩ := exists_eventually_eq_periods h₀ hτ' hc₀
    (hc.mono fun a ha => by simpa using (ha.2 1).2 (isPeriod_one _))
  obtain ⟨m', k', hmk', hev'⟩ := exists_eventually_eq_periods h₀ hτ' (hc₀.mul hτ)
    (hc.mono fun a ha => (ha.2 _).2 (isPeriod_self _))
  subst hmk
  exact ⟨m, k, m', k', norm_pos_iff.1 (hη.trans_le hc₀0), hmk', hc₀, hev.and hev'⟩

/-- **Multiplications of nearby periods converge**, along ultrafilters, to one of the limit. -/
theorem exists_tendsto_mapsPeriods (U : Ultrafilter α) (h₀ : 0 < τ₀.im) {τ' c : α → ℂ}
    (hτ : Tendsto τ U (𝓝 τ₀)) (hτ' : Tendsto τ' U (𝓝 τ₀))
    (hc : ∀ᶠ a in (U : Filter α), MapsPeriods (c a) (τ a) (τ' a)) :
    ∃ m k m' k' : ℤ, MapsPeriods ((m : ℂ) + k * τ₀) τ₀ τ₀ ∧
      ((m : ℂ) + k * τ₀) * τ₀ = m' + k' * τ₀ ∧ Tendsto c U (𝓝 ((m : ℂ) + k * τ₀)) ∧
      ∀ᶠ a in (U : Filter α), c a = m + k * τ' a ∧ c a * τ a = m' + k' * τ' a := by
  obtain ⟨m, k, m', k', hne, heq, hlim, hev⟩ := exists_tendsto_periods U h₀ hτ hτ' hc
  obtain ⟨a, b, a', b', -, heq', hlim', -⟩ := exists_tendsto_periods U h₀ hτ' hτ
    (c := fun x => (c x)⁻¹) (hc.mono fun x hx => ⟨inv_ne_zero hx.1, fun z =>
      (hx.2 _).symm.trans (by rw [mul_inv_cancel_left₀ hx.1])⟩)
  have hinv : ((a : ℂ) + b * τ₀) = ((m : ℂ) + k * τ₀)⁻¹ :=
    tendsto_nhds_unique hlim' (hlim.inv₀ hne)
  refine ⟨m, k, m', k', ⟨hne, fun z => ⟨fun ⟨x, y, h⟩ => ⟨x * a + y * a', x * b + y * b', ?_⟩,
    fun ⟨x, y, h⟩ => ⟨x * m + y * m', x * k + y * k', ?_⟩⟩⟩, heq, hlim, hev⟩
  · rw [eq_inv_mul_iff_mul_eq₀ hne |>.2 h, ← hinv]
    push_cast
    linear_combination (y : ℂ) * heq'
  · rw [h]
    push_cast
    linear_combination (y : ℂ) * heq

/-- **Generic moduli**: nearby ones with the same periods up to a multiplication are equal and
the multiplication is a sign. -/
theorem eventually_eq_of_mapsPeriods (h₀ : 0 < τ₀.im) (hgen : IsGenericModulus τ₀) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (τ₀, τ₀), ∀ c : ℂ, MapsPeriods c p.1 p.2 → (c = 1 ∨ c = -1) ∧ p.2 = p.1 := by
  by_contra hne
  simp only [not_eventually, not_forall, exists_prop] at hne
  have := frequently_iff_neBot.1 hne
  obtain ⟨U, hUle, hU⟩ : ∃ U : Ultrafilter (ℂ × ℂ), (U : Filter (ℂ × ℂ)) ≤ 𝓝 (τ₀, τ₀) ∧
      ∀ᶠ p in (U : Filter (ℂ × ℂ)), ∃ c, MapsPeriods c p.1 p.2 ∧
        ¬((c = 1 ∨ c = -1) ∧ p.2 = p.1) :=
    ⟨_, (Ultrafilter.of_le _).trans inf_le_left,
      Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))⟩
  have : Inhabited (ℂ × ℂ) := ⟨0⟩
  choose! c hc hbad using fun (p : ℂ × ℂ)
    (h : ∃ c : ℂ, MapsPeriods c p.1 p.2 ∧ ¬((c = 1 ∨ c = -1) ∧ p.2 = p.1)) => h
  obtain ⟨m, k, m', k', ⟨hne₀, -⟩, heq, -, hev⟩ := exists_tendsto_mapsPeriods U h₀
    ((continuous_fst.tendsto _).mono_left hUle) ((continuous_snd.tendsto _).mono_left hUle)
    (hU.mono hc)
  obtain rfl : k = 0 := by
    by_contra hk
    refine hgen (m - k') k m' hk ?_
    push_cast
    linear_combination heq
  simp only [Int.cast_zero, zero_mul, add_zero] at heq hne₀ hev
  have him := congrArg Complex.im heq
  simp at him
  have hmk : m = k' := him.resolve_right h₀.ne'
  subst hmk
  have hm' : m' = 0 := by exact_mod_cast (show (m' : ℂ) = 0 by linear_combination -heq)
  subst hm'
  obtain ⟨p, hp, hpU, hp1⟩ := (hev.and (hU.and (((Complex.continuous_im.comp
    continuous_fst).tendsto _).mono_left hUle |>.eventually_const_lt h₀))).exists
  simp only [Int.cast_zero, zero_add] at hp
  have hm0 : (m : ℂ) ≠ 0 := by simpa using hne₀
  have h₂ : p.2 = p.1 := by
    rw [hp.1] at hp
    exact (mul_left_cancel₀ hm0 hp.2).symm
  refine hbad p hpU ⟨?_, h₂⟩
  obtain ⟨a, b, hab⟩ := ((hc p hpU).2 (c p)⁻¹).1 (by
    rw [mul_inv_cancel₀ (hc p hpU).1]; exact isPeriod_one _)
  rw [hp.1] at hab ⊢
  have hb : b = 0 := by
    have := congrArg Complex.im hab
    simp [Complex.inv_im] at this
    exact_mod_cast this.resolve_right hp1.ne'
  subst hb
  simp only [Int.cast_zero, zero_mul, add_zero] at hab
  have hma : m * a = 1 := by
    exact_mod_cast (show (m : ℂ) * a = 1 by rw [← hab, mul_inv_cancel₀ hm0])
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hma with rfl | rfl <;> simp

/-- **Generic points**: nearby moduli and points with the same periods up to a multiplication
carrying one point to the other are equal, and the multiplication is the identity. -/
theorem eventually_eq_one_of_mapsPeriods (h₀ : 0 < τ₀.im) {u₀ : ℂ} (hu : IsRigidPoint τ₀ u₀) :
    ∀ᶠ p : (ℂ × ℂ) × (ℂ × ℂ) in 𝓝 ((τ₀, u₀), (τ₀, u₀)), ∀ c : ℂ, MapsPeriods c p.1.1 p.2.1 →
      IsPeriod p.2.1 (c * p.1.2 - p.2.2) → c = 1 ∧ p.2 = p.1 := by
  by_contra hne
  simp only [not_eventually, not_forall, exists_prop] at hne
  have := frequently_iff_neBot.1 hne
  obtain ⟨U, hUle, hU⟩ : ∃ U : Ultrafilter ((ℂ × ℂ) × (ℂ × ℂ)),
      (U : Filter ((ℂ × ℂ) × (ℂ × ℂ))) ≤ 𝓝 ((τ₀, u₀), (τ₀, u₀)) ∧
      ∀ᶠ p in (U : Filter ((ℂ × ℂ) × (ℂ × ℂ))), ∃ c, MapsPeriods c p.1.1 p.2.1 ∧
        IsPeriod p.2.1 (c * p.1.2 - p.2.2) ∧ ¬(c = 1 ∧ p.2 = p.1) :=
    ⟨_, (Ultrafilter.of_le _).trans inf_le_left,
      Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))⟩
  have : Inhabited ((ℂ × ℂ) × (ℂ × ℂ)) := ⟨0⟩
  choose! c hc hper hbad using fun (p : (ℂ × ℂ) × (ℂ × ℂ)) (h : ∃ c : ℂ, MapsPeriods c p.1.1 p.2.1 ∧
    IsPeriod p.2.1 (c * p.1.2 - p.2.2) ∧ ¬(c = 1 ∧ p.2 = p.1)) => h
  have t₁ : Tendsto (fun p : (ℂ × ℂ) × (ℂ × ℂ) => p.1.1) U (𝓝 τ₀) :=
    ((continuous_fst.comp continuous_fst).tendsto _).mono_left hUle
  have t₂ : Tendsto (fun p : (ℂ × ℂ) × (ℂ × ℂ) => p.1.2) U (𝓝 u₀) :=
    ((continuous_snd.comp continuous_fst).tendsto _).mono_left hUle
  have t₃ : Tendsto (fun p : (ℂ × ℂ) × (ℂ × ℂ) => p.2.1) U (𝓝 τ₀) :=
    ((continuous_fst.comp continuous_snd).tendsto _).mono_left hUle
  have t₄ : Tendsto (fun p : (ℂ × ℂ) × (ℂ × ℂ) => p.2.2) U (𝓝 u₀) :=
    ((continuous_snd.comp continuous_snd).tendsto _).mono_left hUle
  obtain ⟨m, k, m', k', hmaps, heq, hlim, hev⟩ := exists_tendsto_mapsPeriods U h₀ t₁ t₃ (hU.mono hc)
  have hu₁ : Tendsto (fun p => c p * p.1.2 - p.2.2) U (𝓝 (((m : ℂ) + k * τ₀) * u₀ - u₀)) :=
    (hlim.mul t₂).sub t₄
  obtain ⟨a, b, hab, hev₂⟩ := exists_eventually_eq_periods h₀ t₃ hu₁ (hU.mono hper)
  have hone : (m : ℂ) + k * τ₀ = 1 := hu.2 _ hmaps ⟨a, b, hab⟩
  have key : ∀ {x y : ℤ}, (x : ℂ) + y * τ₀ = 0 → x = 0 ∧ y = 0 := fun {x y} h => by
    have hy : y = 0 := by simpa [h₀.ne'] using congrArg Complex.im h
    subst hy
    exact ⟨by simpa using h, rfl⟩
  obtain ⟨hm, rfl⟩ := key (x := m - 1) (y := k) (by push_cast; linear_combination hone)
  obtain rfl : m = 1 := by omega
  simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero, sub_self, one_mul] at heq hab hev
  obtain ⟨rfl, hk'⟩ := key (x := m') (y := k' - 1) (by push_cast; linear_combination -heq)
  obtain rfl : k' = 1 := by omega
  obtain ⟨rfl, rfl⟩ := key hab.symm
  simp only [Int.cast_zero, zero_mul, add_zero] at hev₂
  obtain ⟨p, hp, hp', hpU⟩ := (hev.and (hev₂.and hU)).exists
  simp only [Int.cast_one, Int.cast_zero, zero_add, one_mul] at hp
  rw [hp.1, one_mul] at hp'
  refine hbad p hpU ⟨hp.1, Prod.ext ?_ (sub_eq_zero.1 hp').symm⟩
  rw [← hp.2, hp.1, one_mul]

/-- Being a generic point is an open condition. -/
theorem eventually_isRigidPoint (h₀ : 0 < τ₀.im) {u₀ : ℂ} (hu : IsRigidPoint τ₀ u₀) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (τ₀, u₀), 0 < q.1.im ∧ IsRigidPoint q.1 q.2 := by
  filter_upwards [isOpen_notPeriod.eventually_mem (show (τ₀, u₀) ∈ _ from ⟨h₀, hu.1⟩),
    ((continuous_id.prodMk continuous_id).tendsto (τ₀, u₀)).eventually
      (eventually_eq_one_of_mapsPeriods h₀ hu)] with q hq h
  exact ⟨hq.1, hq.2, fun c hc hcu => (h c hc hcu).1⟩

/-- Generic moduli are dense. -/
theorem dense_isGenericModulus : Dense {τ : ℂ | IsGenericModulus τ} := by
  refine Dense.mono ?_ ((countable_iUnion fun p : ℤ × ℤ × ℤ => Set.Finite.countable
    (s := {τ : ℂ | p.2.1 ≠ 0 ∧ (p.2.1 : ℂ) * τ ^ 2 + p.1 * τ - p.2.2 = 0}) ?_).dense_compl ℝ)
  · exact fun τ hτ m k m' hk h => hτ (mem_iUnion.2 ⟨(m, k, m'), hk, h⟩)
  by_cases hp : p.2.1 = 0
  · simp [hp]
  refine (Polynomial.finite_setOfPred_isRoot (p := Polynomial.C (p.2.1 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (p.1 : ℂ) * Polynomial.X - Polynomial.C (p.2.2 : ℂ)) fun h => hp ?_).subset
    fun τ hτ => by simpa [Polynomial.IsRoot] using hτ.2
  have h2 := congrArg (fun q => Polynomial.coeff q 2) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at h2
  simpa using h2

/-- Generic points are dense. -/
theorem dense_isRigidPoint (τ : ℂ) : Dense {u : ℂ | IsRigidPoint τ u} := by
  refine Dense.mono ?_
    (((countable_range fun p : ℤ × ℤ => (p.1 : ℂ) + p.2 * τ).union (countable_range
      fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
        ((p.2.1 : ℂ) + p.2.2 * τ) / ((p.1.1 : ℂ) + p.1.2 * τ - 1))).dense_compl ℝ)
  refine fun u hu => ⟨fun ⟨m, k, h⟩ => hu (Or.inl ⟨(m, k), h.symm⟩), fun c hc ⟨a, b, h⟩ => ?_⟩
  obtain ⟨m, k, hmk⟩ := (hc.2 1).2 (isPeriod_one τ)
  rw [mul_one] at hmk
  by_contra hne
  rw [hmk] at h hne
  exact hu (Or.inr ⟨((m, k), (a, b)),
    (div_eq_iff (sub_ne_zero.2 hne)).2 (by linear_combination -h)⟩)

end StableMappingClass.Moduli
