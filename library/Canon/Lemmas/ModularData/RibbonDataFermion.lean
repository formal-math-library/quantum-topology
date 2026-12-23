/-
Ribbon data whose only labels of dimension one are the unit and a fermion.
-/
import Canon.Lemmas.ModularData.RibbonRestrict

/-!
# Ribbon data with a single fermion

`ModularData.IsRibbonData.false_of_forall_natDim_eq_one_eq_or_eq`: there are no ribbon data
with natural dimensions and trivial Müger centre, of dimension `p ^ a * q ^ b`, in which every
set of labels closed under the fusion rule other than the set of the unit has a label of
dimension one other than the unit, whose only labels of dimension one are the unit and a label
`δ` of twist `-1`, and which have a label of dimension other than one.

The steps:

* `eq_one_or_eq_of_symmetric`: a set of labels closed under the fusion rule whose members
  centralize each other lies in `{one, δ}` (on such a set the twist is multiplicative, and the
  labels of twist one are closed under the fusion rule);
* `exists_odd_natDim`: a set closed under the fusion rule that `δ` centralizes, not inside
  `{one, δ}`, has a label of odd dimension outside `{one, δ}`;
* `exists_norm_S_eq_of_prime_pow`, `S_eq_of_norm_S_eq`: for a label `x` of odd prime power
  dimension that does not centralize such a set `K`, there is a label `y` of `K` outside
  `{one, δ}` with `‖S x y‖ = n x * n y`, and then the labels of the product of `y` and its dual
  centralize `x`;
* `eq_one_or_eq_of_cent_fermion`: by descent, every set closed under the fusion rule that `δ`
  centralizes lies in `{one, δ}`; applied to the centralizer of `{one, δ}`, of dimension half
  the dimension of the whole, this is absurd.
-/

namespace ModularData

open Finset
open scoped ComplexConjugate

/-- An odd divisor other than `1` of an even number `p ^ a * q ^ b`, for primes `p` and `q`, is
a power of an odd prime. -/
private theorem exists_odd_prime_pow_of_dvd {p q a b d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h2 : 2 ∣ p ^ a * q ^ b) (hd : d ∣ p ^ a * q ^ b) (hodd : Odd d) (hd1 : d ≠ 1) :
    ∃ r m, r.Prime ∧ r ≠ 2 ∧ d = r ^ m := by
  have key : ∀ {p q a b : ℕ}, q.Prime → p = 2 → d ∣ p ^ a * q ^ b →
      ∃ r m, r.Prime ∧ r ≠ 2 ∧ d = r ^ m := by
    intro p q a b hq hp2 hd
    subst hp2
    have hcop : Nat.Coprime d (2 ^ a) := Nat.Coprime.pow_right a (Nat.coprime_two_right.mpr hodd)
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hq).mp (hcop.dvd_of_dvd_mul_left hd)
    refine ⟨q, m, hq, fun hq2 => ?_, hm⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact hd1 (by rw [hm, h0, pow_zero])
    · rw [hm, hq2] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) (Nat.even_pow.mpr ⟨even_two, h0.ne'⟩)
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h3 | h3
  · exact key hq ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.prime_two.dvd_of_dvd_pow h3)).symm hd
  · exact key hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
      (Nat.prime_two.dvd_of_dvd_pow h3)).symm (by rwa [mul_comm] at hd)

namespace IsRibbonData

variable {I : Type*} [Fintype I] {N : I → I → I → ℕ} {dual : I → I} {one : I} {n : I → ℕ}
  {θ : I → ℂ} {S : Matrix I I ℂ}

/-- **Symmetric sets.** Suppose that every set of labels closed under the fusion rule, other
than the set of the unit, has a label of dimension one other than the unit, and that the only
labels of dimension one are the unit and a label `δ` of twist `-1`. Then a set of labels closed
under the fusion rule whose members centralize each other has no label other than the unit
and `δ`. -/
theorem eq_one_or_eq_of_symmetric (h : IsRibbonData N dual one n θ S)
    (hB : ∀ Q : I → Prop, IsFusionClosed N dual one Q → (∃ x, Q x ∧ x ≠ one) →
      ∃ x, Q x ∧ x ≠ one ∧ n x = 1)
    {δ : I} (hδ : θ δ = -1) (hinv : ∀ x, n x = 1 → x = one ∨ x = δ)
    {T : I → Prop} (hT : IsFusionClosed N dual one T)
    (hsym : ∀ x y, T x → T y → S x y = n x * n y) {x : I} (hx : T x) : x = one ∨ x = δ := by
  classical
  have hmul : ∀ x y z, T x → T y → N x y z ≠ 0 → θ z = θ x * θ y := fun x y z hx hy hz =>
    h.twist_eq_mul_of_S_eq (hsym x y hx hy) hz
  have hsq : ∀ x, T x → θ x * θ x = 1 := fun x hx => by
    have h1 := hmul x (dual x) one hx (hT.dual_mem x hx) (by rw [h.hN1]; exact one_ne_zero)
    rw [h.hθ1, h.hθdual] at h1
    exact h1.symm
  -- the labels of twist one in `T` are closed under the fusion rule
  have hT1 : IsFusionClosed N dual one fun x => T x ∧ θ x = 1 :=
    ⟨⟨hT.one_mem, h.hθ1⟩, fun x hx => ⟨hT.dual_mem x hx.1, (h.hθdual x).trans hx.2⟩,
      fun x y z hx hy hz => ⟨hT.mul_mem x y z hx.1 hy.1 hz, by
        rw [hmul x y z hx.1 hy.1 hz, hx.2, hy.2, one_mul]⟩⟩
  have h4 : ∀ z, T z → θ z = 1 → z = one := by
    intro z hz hθz
    by_contra hne
    obtain ⟨g, hg, hg1, hgn⟩ := hB _ hT1 ⟨z, ⟨hz, hθz⟩, hne⟩
    rcases hinv g hgn with h5 | h5
    · exact hg1 h5
    · rw [h5, hδ] at hg
      norm_num at hg
  have h5 : n x * n x = 1 := by
    have h6 := h.hn x (dual x)
    rw [h.hndual, sum_eq_single one (fun z _ hz => ?_) (fun h7 => absurd (mem_univ _) h7),
      h.hN1, h.hn1] at h6
    · exact h6
    · have h0 : N x (dual x) z = 0 := by
        by_contra h0
        refine hz (h4 z (hT.mul_mem x (dual x) z hx (hT.dual_mem x hx) h0) ?_)
        rw [hmul x (dual x) z hx (hT.dual_mem x hx) h0, h.hθdual, hsq x hx]
      rw [h0, zero_mul]
  exact hinv x (Nat.eq_one_of_mul_eq_one_right h5)

/-- A label `δ` of dimension one and twist `-1` that centralizes `x` does not fix `x`. -/
theorem N_eq_zero_of_twist_eq_neg_one (h : IsRibbonData N dual one n θ S) {δ : I}
    (hδ : θ δ = -1) (hδn : n δ = 1) {x : I} (hx : S δ x = n x) : N x (dual x) δ = 0 := by
  by_contra h0
  rw [h.hfrob, h.hdual] at h0
  have h1 := h.twist_eq_mul_of_S_eq (x := δ) (y := x) (z := x)
    (by rw [hx, hδn, Nat.cast_one, one_mul]) h0
  rw [hδ] at h1
  have h2 : θ x = 0 := by linear_combination (1 / 2 : ℂ) * h1
  exact h.twist_ne_zero x h2

/-- **Parity.** Let `δ` be a label of dimension one and twist `-1` that centralizes a set `K`
of labels closed under the fusion rule. If `K` has a label other than the unit and `δ`, it has
one of odd dimension. -/
theorem exists_odd_natDim (h : IsRibbonData N dual one n θ S) {δ : I} (hδ : θ δ = -1)
    (hδn : n δ = 1) {K : I → Prop} (hK : IsFusionClosed N dual one K)
    (hδK : ∀ x, K x → S δ x = n x) (hne : ∃ x, K x ∧ x ≠ one ∧ x ≠ δ) :
    ∃ x, K x ∧ x ≠ one ∧ x ≠ δ ∧ Odd (n x) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hxK, hx1, hxδ⟩ := hne
  have hxe : Even (n x) := Nat.not_odd_iff_even.mp (hcon x hxK hx1 hxδ)
  have hδx : N x (dual x) δ = 0 := h.N_eq_zero_of_twist_eq_neg_one hδ hδn (hδK x hxK)
  have h2 := h.hn x (dual x)
  rw [h.hndual, ← add_sum_erase univ _ (mem_univ one), h.hN1, h.hn1] at h2
  have h3 : Even (∑ z ∈ univ.erase one, N x (dual x) z * n z) := by
    refine even_sum _ fun z hz => ?_
    by_cases hzδ : z = δ
    · rw [hzδ, hδx, zero_mul]
      exact ⟨0, rfl⟩
    · by_cases h0 : N x (dual x) z = 0
      · rw [h0, zero_mul]
        exact ⟨0, rfl⟩
      · exact (Nat.not_odd_iff_even.mp (hcon z (hK.mul_mem x (dual x) z hxK
          (hK.dual_mem x hxK) h0) (ne_of_mem_erase hz) hzδ)).mul_left _
  have h4 : Even (1 * 1 + ∑ z ∈ univ.erase one, N x (dual x) z * n z) := h2 ▸ hxe.mul_right _
  rw [Nat.even_add] at h4
  exact absurd (h4.mpr h3) (by decide)

/-- Twice the inverse of an odd prime number, with a sign, is not an algebraic integer. -/
private theorem not_isIntegral_neg_two_div_prime {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ¬ IsIntegral ℤ (-2 / (r : ℂ)) := by
  intro hint
  have e : (-2 / (r : ℂ)) = algebraMap ℚ ℂ (-2 / (r : ℚ)) := by simp
  rw [e, isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective] at hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  have h1 : (y : ℚ) * r = -2 := by
    have : (y : ℚ) = -2 / (r : ℚ) := by simpa using hy
    rw [this]
    field_simp
  have h2 : y * (r : ℤ) = -2 := by exact_mod_cast h1
  have h3 : (r : ℤ) ∣ 2 := ⟨-y, by linarith⟩
  have h4 : r ∣ 2 := by exact_mod_cast h3
  exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h4)

/-- **The coprime step.** Let `K` be a set of labels closed under the fusion rule with a label
`δ` of dimension one other than the unit, and let `x` be a label whose dimension is a power of
an odd prime, that is centralized by `δ` and does not centralize `K`. Then `K` has a label `y`
other than the unit and `δ` with `‖S x y‖ = n x * n y`. -/
theorem exists_norm_S_eq_of_prime_pow (h : IsRibbonData N dual one n θ S) {K : I → Prop}
    (hK : IsFusionClosed N dual one K) {δ : I} (hδK : K δ) (hδ1 : δ ≠ one) (hδn : n δ = 1)
    {x : I} (hxδ : S x δ = n x) (hxc : ¬ Cent n S K x) {r m : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hx : n x = r ^ m) : ∃ y, K y ∧ y ≠ one ∧ y ≠ δ ∧ ‖S x y‖ = (n x : ℝ) * n y := by
  classical
  by_contra hcon
  push Not at hcon
  have hx0 := h.natCast_ne_zero x
  have key := h.sum_natCast_mul_S hK x
  rw [if_neg hxc] at key
  -- every other term is a multiple of `r`
  have hterm : ∀ u, K u → u ≠ one → u ≠ δ →
      ∃ c : ℂ, IsIntegral ℤ c ∧ (n u : ℂ) * (S x u / n x) = r * c := by
    intro u hu hu1 huδ
    have hint : IsIntegral ℤ (S x u / n x) :=
      isIntegral_of_mul_eq_sum (χ := fun y => S x y / n x) (h.row_mul x) (h.row_ne_zero x) u
    by_cases hru : r ∣ n u
    · obtain ⟨k, hk⟩ := hru
      refine ⟨k * (S x u / n x), (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (k : ℤ))).mul
        hint, ?_⟩
      rw [hk]
      push_cast
      ring
    · have hcop : Nat.Coprime (n x) (n u) := by
        rw [hx]
        exact Nat.Coprime.pow_left m ((Nat.Prime.coprime_iff_not_dvd hr).mpr hru)
      rcases h.S_eq_zero_or_norm_eq_of_coprime x u hcop with h0 | h0
      · exact ⟨0, isIntegral_zero, by rw [h0, zero_div, mul_zero, mul_zero]⟩
      · exact absurd h0 (hcon u hu hu1 huδ)
  choose! c hc1 hc2 using hterm
  have hsplit : ∑ u with K u, (n u : ℂ) * (S x u / n x) =
      2 + r * ∑ u ∈ ((univ.filter K).erase one).erase δ, c u := by
    rw [← add_sum_erase _ _ (mem_filter.mpr ⟨mem_univ one, hK.one_mem⟩),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hδ1, mem_filter.mpr ⟨mem_univ δ, hδK⟩⟩),
      h.hn1, hδn, h.S_one, hxδ, div_self hx0, mul_sum, ← add_assoc]
    congr 1
    · norm_num
    · refine sum_congr rfl fun u hu => ?_
      have hu' := mem_erase.mp hu
      have hu'' := mem_erase.mp hu'.2
      exact hc2 u (mem_filter.mp hu''.2).2 hu''.1 hu'.1
  have hzero : ∑ u with K u, (n u : ℂ) * (S x u / n x) = 0 := by
    have h1 : ∑ u with K u, (n u : ℂ) * (S x u / n x) =
        (∑ u with K u, (n u : ℂ) * S x u) / n x := by
      rw [sum_div]
      exact sum_congr rfl fun u _ => by rw [mul_div_assoc]
    rw [h1, key, zero_div]
  rw [hzero] at hsplit
  have hint : IsIntegral ℤ (∑ u ∈ ((univ.filter K).erase one).erase δ, c u) :=
    IsIntegral.sum _ fun u hu => by
      have hu' := mem_erase.mp hu
      have hu'' := mem_erase.mp hu'.2
      exact hc1 u (mem_filter.mp hu''.2).2 hu''.1 hu'.1
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
  have e : ∑ u ∈ ((univ.filter K).erase one).erase δ, c u = -2 / (r : ℂ) := by
    rw [eq_div_iff hr0]
    linear_combination -hsplit
  rw [e] at hint
  exact not_isIntegral_neg_two_div_prime hr hr2 hint

/-- If `‖S x y‖ = n x * n y`, every label that occurs in the product of `y` and its dual
centralizes `x`. -/
theorem S_eq_of_norm_S_eq (h : IsRibbonData N dual one n θ S) {x y w : I}
    (hxy : ‖S x y‖ = (n x : ℝ) * n y) (hw : N y (dual y) w ≠ 0) : S x w = n x * n w := by
  have hx0 := h.natCast_ne_zero x
  have hxR : (n x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (h.hnpos x).ne'
  have h0 : S x (dual y) / n x = conj (S x y / n x) := by
    rw [h.S_dual_right, map_div₀, Complex.conj_natCast]
  have h1 : S x y / n x * (S x (dual y) / n x) = (((n y : ℝ) * (n (dual y) : ℝ) : ℝ) : ℂ) := by
    rw [h0, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, hxy, Complex.norm_natCast,
      mul_div_cancel_left₀ _ hxR, h.hndual]
    push_cast
    ring
  have h2 := eq_of_mul_eq_ofReal (δ := fun x => (n x : ℝ)) h.natCast_mul_real
    (fun x => Nat.cast_pos.mpr (h.hnpos x)) (χ := fun y => S x y / n x) (h.row_mul x) h1 hw
  rw [div_eq_iff hx0] at h2
  rw [h2]
  push_cast
  ring

/-- **Descent.** Suppose that the data have trivial Müger centre and dimension
`p ^ a * q ^ b`, that every set of labels closed under the fusion rule, other than the set of
the unit, has a label of dimension one other than the unit, and that the only labels of
dimension one are the unit and a label `δ` of twist `-1`. Then a set of labels closed under
the fusion rule that `δ` centralizes has no label other than the unit and `δ`. -/
theorem eq_one_or_eq_of_cent_fermion (h : IsRibbonData N dual one n θ S)
    (hnd : ∀ x, (∀ y, S x y = n x * n y) → x = one)
    (hB : ∀ Q : I → Prop, IsFusionClosed N dual one Q → (∃ x, Q x ∧ x ≠ one) →
      ∃ x, Q x ∧ x ≠ one ∧ n x = 1)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hdim : ∑ x, n x ^ 2 = p ^ a * q ^ b)
    {δ : I} (hδ : θ δ = -1) (hinv : ∀ x, n x = 1 → x = one ∨ x = δ) (K : I → Prop)
    (hK : IsFusionClosed N dual one K) (hδK : ∀ x, K x → S δ x = n x) {x : I} (hx : K x) :
    x = one ∨ x = δ := by
  classical
  have hδ1 : δ ≠ one := fun h1 => by
    rw [h1, h.hθ1] at hδ
    norm_num at hδ
  suffices H : ∀ (k : ℕ) (K : I → Prop) [DecidablePred K], (univ.filter K).card = k →
      IsFusionClosed N dual one K → (∀ x, K x → S δ x = n x) → ∀ x, K x → x = one ∨ x = δ from
    H _ K rfl hK hδK x hx
  clear hx x hδK hK K
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro K _ hk hK hδK x hx
  by_contra hcon
  push Not at hcon
  -- `δ` is a label of `K`, of dimension one
  obtain ⟨g, hgK, hg1, hgn⟩ := hB K hK ⟨x, hx, hcon.1⟩
  have hgδ : g = δ := (hinv g hgn).resolve_left hg1
  rw [hgδ] at hgK hgn
  -- a label of `K` of odd prime power dimension
  obtain ⟨X, hXK, hX1, hXδ, hXodd⟩ :=
    h.exists_odd_natDim hδ hgn hK hδK ⟨x, hx, hcon.1, hcon.2⟩
  have h2D : 2 ∣ p ^ a * q ^ b := by
    have h1 := h.sum_sq_dvd_sum_sq hnd h.isFusionClosed_natDim_eq_one
    have hf : univ.filter (fun x => n x = 1) = {one, δ} := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      exact ⟨hinv z, fun hz => by rcases hz with rfl | rfl; exacts [h.hn1, hgn]⟩
    rwa [hf, sum_pair hδ1.symm, h.hn1, hgn, hdim] at h1
  obtain ⟨r, m, hr, hr2, hXr⟩ := exists_odd_prime_pow_of_dvd hp hq h2D
    (hdim ▸ (dvd_pow_self (n X) two_ne_zero).trans (h.sq_dvd_sum_sq hnd X)) hXodd
    fun hX => (hinv X hX).elim hX1 hXδ
  -- `X` does not centralize `K`
  have hXc : ¬ Cent n S K X := fun hXc =>
    (h.eq_one_or_eq_of_symmetric hB hδ hinv (T := fun z => K z ∧ Cent n S K z)
      ⟨⟨hK.one_mem, (h.isFusionClosed_cent K).one_mem⟩,
        fun z hz => ⟨hK.dual_mem z hz.1, (h.isFusionClosed_cent K).dual_mem z hz.2⟩,
        fun u v z hu hv hz => ⟨hK.mul_mem u v z hu.1 hv.1 hz,
          (h.isFusionClosed_cent K).mul_mem u v z hu.2 hv.2 hz⟩⟩
      (fun u v hu hv => hu.2 v hv.1) (x := X) ⟨hXK, hXc⟩).elim hX1 hXδ
  obtain ⟨Y, hYK, hY1, hYδ, hXY⟩ := h.exists_norm_S_eq_of_prime_pow hK hgK hδ1 hgn
    (by rw [h.S_symm]; exact hδK X hXK) hXc hr hr2 hXr
  -- a label of the product of `Y` and its dual, other than the unit and `δ`
  obtain ⟨W, hW, hW1, hWδ⟩ : ∃ W, N Y (dual Y) W ≠ 0 ∧ W ≠ one ∧ W ≠ δ := by
    by_contra hall
    push Not at hall
    have h1 := h.hn Y (dual Y)
    rw [h.hndual, sum_eq_single one (fun z _ hz => ?_) (fun h7 => absurd (mem_univ _) h7),
      h.hN1, h.hn1] at h1
    · exact (hinv Y (Nat.eq_one_of_mul_eq_one_right h1)).elim hY1 hYδ
    · by_cases h0 : N Y (dual Y) z = 0
      · rw [h0, zero_mul]
      · rw [hall z h0 hz, h.N_eq_zero_of_twist_eq_neg_one hδ hgn (hδK Y hYK), zero_mul]
  -- the labels of `K` that centralize `X` form a smaller set, with the label `W`
  have hK1 : IsFusionClosed N dual one fun z => K z ∧ Cent n S (fun u => u = X) z :=
    ⟨⟨hK.one_mem, (h.isFusionClosed_cent _).one_mem⟩,
      fun z hz => ⟨hK.dual_mem z hz.1, (h.isFusionClosed_cent _).dual_mem z hz.2⟩,
      fun u v z hu hv hz => ⟨hK.mul_mem u v z hu.1 hv.1 hz,
        (h.isFusionClosed_cent _).mul_mem u v z hu.2 hv.2 hz⟩⟩
  have hWK1 : K W ∧ Cent n S (fun u => u = X) W :=
    ⟨hK.mul_mem Y (dual Y) W hYK (hK.dual_mem Y hYK) hW, fun u hu => by
      rw [hu, h.S_symm, h.S_eq_of_norm_S_eq hXY hW, mul_comm]⟩
  refine (ih _ ?_ _ rfl hK1 (fun z hz => hδK z hz.1) W hWK1).elim hW1 hWδ
  rw [← hk]
  obtain ⟨u, huK, hu⟩ : ∃ u, K u ∧ S X u ≠ n X * n u := by
    by_contra hall
    push Not at hall
    exact hXc fun u hu => hall u hu
  refine card_lt_card ⟨fun z hz => mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2.1⟩,
    fun hsub => ?_⟩
  have h1 := (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ u, huK⟩))).2.2 X rfl
  exact hu (by rw [h.S_symm, h1, mul_comm])

/-- **Ribbon data with a single fermion.** There are no ribbon data with natural dimensions
and trivial Müger centre, of dimension `p ^ a * q ^ b` for primes `p` and `q`, in which every
set of labels closed under the fusion rule other than the set of the unit has a label of
dimension one other than the unit, whose only labels of dimension one are the unit and a
label `δ` of twist `-1`, and which have a label of dimension other than one. -/
theorem false_of_forall_natDim_eq_one_eq_or_eq (h : IsRibbonData N dual one n θ S)
    (hnd : ∀ x, (∀ y, S x y = n x * n y) → x = one)
    (hB : ∀ Q : I → Prop, IsFusionClosed N dual one Q → (∃ x, Q x ∧ x ≠ one) →
      ∃ x, Q x ∧ x ≠ one ∧ n x = 1)
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hdim : ∑ x, n x ^ 2 = p ^ a * q ^ b)
    {δ : I} (hδ : θ δ = -1) (hinv : ∀ x, n x = 1 → x = one ∨ x = δ) (hnp : ∃ x, n x ≠ 1) :
    False := by
  classical
  have hδ1 : δ ≠ one := fun h1 => by
    rw [h1, h.hθ1] at hδ
    norm_num at hδ
  obtain ⟨x, hx⟩ := hnp
  have hx1 : x ≠ one := fun hx1 => hx (hx1 ▸ h.hn1)
  -- `δ` has dimension one
  obtain ⟨g, -, hg1, hgn⟩ := hB (fun _ => True)
    ⟨trivial, fun _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩ ⟨x, trivial, hx1⟩
  have hδn : n δ = 1 := by
    rw [← (hinv g hgn).resolve_left hg1]
    exact hgn
  have hxδ : x ≠ δ := fun hx1 => hx (hx1 ▸ hδn)
  -- the centralizer of the labels of dimension one lies in `{one, δ}`
  have hcent : ∀ z, Cent n S (fun x => n x = 1) z → z = one ∨ z = δ := fun z hz =>
    h.eq_one_or_eq_of_cent_fermion hnd hB hp hq hdim hδ hinv _ (h.isFusionClosed_cent _)
      (fun u hu => by rw [h.S_symm, hu δ hδn, hδn, Nat.cast_one, mul_one]) hz
  have key := h.sum_sq_mul_sum_sq_cent hnd h.isFusionClosed_natDim_eq_one
  have hf : univ.filter (fun x => n x = 1) = {one, δ} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact ⟨hinv z, fun hz => by rcases hz with rfl | rfl; exacts [h.hn1, hδn]⟩
  have h1 : ∑ u ∈ ({one, δ} : Finset I), n u ^ 2 = 2 := by
    rw [sum_pair hδ1.symm, h.hn1, hδn]
    rfl
  have h2 : ∑ u with Cent n S (fun x => n x = 1) u, n u ^ 2 ≤ 2 := by
    refine le_of_le_of_eq (sum_le_sum_of_subset fun z hz => ?_) h1
    rw [mem_insert, mem_singleton]
    exact hcent z (mem_filter.mp hz).2
  have h3 : 6 ≤ ∑ u, n u ^ 2 := by
    have hx2 : 2 ≤ n x := by
      have := h.hnpos x
      omega
    have h4 : ∑ u ∈ ({x, one, δ} : Finset I), n u ^ 2 ≤ ∑ u, n u ^ 2 :=
      sum_le_sum_of_subset (subset_univ _)
    rw [sum_insert (by simp [hx1, hxδ]), h1] at h4
    nlinarith
  rw [hf, h1] at key
  omega

end IsRibbonData

end ModularData
