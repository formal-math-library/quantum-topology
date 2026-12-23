import Canon.Lemmas.SmallIndexSubfactors.GHJ.NotSelfDual.Pairing
import Canon.Lemmas.Subfactor.Gap.ForkOfChain

/-!
# Sums and inner products of the rows of the pairing

The element `P` that is `1` modulo the ideal of level four pairs with a branch `q` of the dual to
`-λ ^ 4 * tr q / tr ν`. As the pairing is a multiple of an isometry and its part in the ideal of
the dual is proportional to the trace, two orthogonal branches of the first level have rows with
a prescribed inner product.

## Main results

* `SmallIndexSubfactors.GHJ.IsThreeChain.pairing_of_one_sub_mem`: the sum of a column.
* `SmallIndexSubfactors.GHJ.IsThreeChain.sum_conj_pairing_mul`: the inner product of two rows.
-/

open LambdaLattice

namespace SmallIndexSubfactors.GHJ

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- An element that kills the ideal sees an element of `A 0 k` as the scalar it is modulo that
ideal. -/
theorem tr_mul_eq_of_sub_mem {k : ℕ} {a x : 𝔄} {c : ℂ}
    (ha : ∀ t ∈ L.basicIdeal k, a * t = 0) (hx : x - c • 1 ∈ L.basicIdeal k) :
    L.tr (a * x) = c * L.tr a := by
  have h := ha _ hx
  rw [mul_sub, mul_smul_comm, mul_one, sub_eq_zero] at h
  rw [h, map_smul, smul_eq_mul]

namespace IsThreeChain

variable {ν F : 𝔄} (h : IsThreeChain L ν F)
include h

/-- **The sum of a column.** An element that is `1` modulo the ideal of level four and is killed
by it pairs with a branch `q` of the dual to `-λ ^ 4 * tr q / tr ν`. -/
theorem pairing_of_one_sub_mem {P q : 𝔄} (hP : 1 - P ∈ L.basicIdeal 4)
    (hPJ : ∀ j ∈ L.basicIdeal 4, j * P = 0) (hq : q ∈ L.alg 1 5) (hqp : IsStarProjection q)
    (hqJ : ∀ j ∈ L.dualIdeal 4, q * j = 0) :
    pairing L P q = -(((L.modulus : ℂ)⁻¹ ^ 2) ^ 4 * L.tr q / L.tr ν) := by
  obtain ⟨tμ, htμ, hμ⟩ := L.exists_tr_eq_pos h.top₂.proj h.top₂_ne_zero
  have hμ0 : L.tr (1 - L.e 1) ≠ 0 := by rw [hμ]; exact Complex.ofReal_ne_zero.2 htμ.ne'
  have e2 := (mul_e_eq_zero hqp hqJ (j := 2) le_rfl (by omega)).1
  have e3 := (mul_e_eq_zero hqp hqJ (j := 3) (by omega) (by omega)).1
  have e4 := (mul_e_eq_zero hqp hqJ (j := 4) (by omega) le_rfl).1
  set c : ℂ := (L.tr (1 - L.e 1))⁻¹ with hc
  set lam : ℂ := (L.modulus : ℂ)⁻¹ ^ 2 with hlam
  have c13 : q * (L.e 1 * L.e 3) = 0 := by
    rw [L.e_mul_comm 1 3 le_rfl (by omega), ← mul_assoc, e3, zero_mul]
  have c4 : ∀ x ∈ L.alg 0 3, q * (x * L.e 4) = 0 := fun x hx => by
    rw [← L.e_mul_comm_of_mem (by omega) hx, ← mul_assoc, e4, zero_mul]
  -- `q ν e₃ = c q e₁ e₂ e₃`
  have s1 : q * (1 - L.e 1) * L.e 3 = 0 := by
    rw [mul_assoc, sub_mul, one_mul, mul_sub, e3, c13, sub_zero]
  have s2 : q * (1 - L.e 1) * L.e 2 * (1 - L.e 1) * L.e 3 = -(q * L.e 1 * L.e 2 * L.e 3) := by
    have : q * (1 - L.e 1) * L.e 2 = -(q * L.e 1 * L.e 2) := by
      rw [mul_sub, mul_one, sub_mul, e2, zero_sub]
    rw [this, neg_mul, mul_sub, mul_one, mul_assoc q, mul_assoc q,
      L.e_mul_e_succ_mul_e 1 le_rfl, mul_smul_comm, neg_mul, sub_mul, smul_mul_assoc, mul_assoc q,
      mul_assoc q (L.e 1), c13, smul_zero, sub_zero]
  have s3 : q * ν * L.e 3 = c • (q * L.e 1 * L.e 2 * L.e 3) := by
    rw [h.top_eq, mul_sub, sub_mul, s1, zero_sub, mul_smul_comm, smul_mul_assoc,
      show q * ((1 - L.e 1) * L.e 2 * (1 - L.e 1)) * L.e 3 =
        q * (1 - L.e 1) * L.e 2 * (1 - L.e 1) * L.e 3 by simp only [mul_assoc], s2, smul_neg,
      neg_neg]
  -- the element `X = q e₁ e₂ e₃ e₄` absorbs `ν`
  set X : 𝔄 := q * L.e 1 * L.e 2 * L.e 3 * L.e 4 with hX
  have X1 : X * L.e 1 = 0 := by
    calc X * L.e 1 = q * L.e 1 * L.e 2 * L.e 3 * (L.e 4 * L.e 1) := by
          simp only [hX, mul_assoc]
      _ = q * L.e 1 * L.e 2 * (L.e 3 * L.e 1) * L.e 4 := by
          rw [← L.e_mul_comm 1 4 le_rfl (by omega)]
          simp only [mul_assoc]
      _ = q * (L.e 1 * L.e 2 * L.e 1) * L.e 3 * L.e 4 := by
          rw [← L.e_mul_comm 1 3 le_rfl (by omega)]
          simp only [mul_assoc]
      _ = 0 := by
          rw [L.e_mul_e_succ_mul_e 1 le_rfl, mul_smul_comm, smul_mul_assoc, mul_assoc q, c13,
            smul_zero, zero_mul]
  have X2 : X * L.e 2 = 0 := by
    calc X * L.e 2 = q * L.e 1 * L.e 2 * L.e 3 * (L.e 4 * L.e 2) := by
          simp only [hX, mul_assoc]
      _ = q * L.e 1 * (L.e 2 * L.e 3 * L.e 2) * L.e 4 := by
          rw [← L.e_mul_comm 2 4 (by omega) (by omega)]
          simp only [mul_assoc]
      _ = 0 := by
          rw [L.e_mul_e_succ_mul_e 2 (by omega), mul_smul_comm, smul_mul_assoc,
            mul_assoc (q * L.e 1), L.e_mul_comm 2 4 (by omega) (by omega), ← mul_assoc,
            mul_assoc q, L.e_mul_comm 1 4 le_rfl (by omega), ← mul_assoc q, e4, zero_mul,
            zero_mul, smul_zero]
  have Xν : X * ν = X := by
    rw [h.top_eq, mul_sub, mul_sub, mul_one, X1, sub_zero, mul_smul_comm, ← mul_assoc,
      ← mul_assoc, mul_sub X, mul_one, X1, sub_zero, X2, zero_mul, smul_zero, sub_zero]
  have Xend : X * L.e 3 * L.e 2 * L.e 1 = lam ^ 3 • (q * L.e 1) := by
    calc X * L.e 3 * L.e 2 * L.e 1
        = q * L.e 1 * L.e 2 * (L.e 3 * L.e 4 * L.e 3) * L.e 2 * L.e 1 := by
          simp only [hX, mul_assoc]
      _ = lam • (q * L.e 1 * (L.e 2 * L.e 3 * L.e 2) * L.e 1) := by
          rw [L.e_mul_e_succ_mul_e 3 (by omega)]
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, hlam]
      _ = (lam * lam) • (q * (L.e 1 * L.e 2 * L.e 1)) := by
          rw [L.e_mul_e_succ_mul_e 2 (by omega)]
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc, hlam]
      _ = _ := by
          rw [L.e_mul_e_succ_mul_e 1 le_rfl, mul_smul_comm, smul_smul]
          congr 1
          ring
  -- the top of level four
  have hP' := eq_sub_wenzl (k := 3) (by omega) h.top₂ h.top h.ne_zero hP hPJ
  rw [LambdaLattice.wenzl] at hP'
  set d : ℂ := L.tr (1 - L.e 1) / L.tr ν with hd
  have hqw : q * P * word L = -((d * c * lam ^ 3) • (q * L.e 1)) := by
    have t1 : q * ν * word L = 0 := by
      rw [word, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc q, c4 ν h.top.mem, zero_mul,
        zero_mul, zero_mul]
    have t2 : q * (ν * L.e 3 * ν) * word L = (c * lam ^ 3) • (q * L.e 1) := by
      calc q * (ν * L.e 3 * ν) * word L
          = q * ν * L.e 3 * (ν * L.e 4) * L.e 3 * L.e 2 * L.e 1 := by
            simp only [word, mul_assoc]
        _ = c • (X * ν * L.e 3 * L.e 2 * L.e 1) := by
            rw [s3, ← L.e_mul_comm_of_mem (by omega) h.top.mem]
            simp only [smul_mul_assoc, hX, mul_assoc]
        _ = _ := by rw [Xν, Xend, smul_smul]
    rw [hP', mul_sub, sub_mul, t1, zero_sub, mul_smul_comm, smul_mul_assoc, t2, smul_smul,
      mul_assoc d]
  rw [pairing, hqw, map_neg, map_smul, smul_eq_mul, L.tr_mul_e_one (by omega) hq, hd, hc]
  field_simp
  ring

/-- An element of `A 1 4` is a scalar modulo the ideal of level four. -/
theorem exists_sub_smul_mem_of_mem_one_four {x : 𝔄} (hx : x ∈ L.alg 1 4) :
    ∃ c : ℂ, x - c • 1 ∈ L.basicIdeal 4 := by
  obtain ⟨c, hc⟩ := h.dualTop.dec x hx
  exact ⟨c, L.dualIdeal_le_basicIdeal_succ 3 hc⟩

/-- Against the ideal of the dual, the pairing of a branch is a fixed multiple of its trace. -/
theorem exists_tr_mul_word_eq {j : 𝔄} (hj : j ∈ L.dualIdeal 4) :
    ∃ c : ℂ, ∀ a ∈ L.alg 0 4, (∀ t ∈ L.basicIdeal 4, a * t = 0) →
      L.tr (j * a * word L) = c * L.tr a := by
  obtain ⟨y, hy, rfl⟩ := hj
  refine Submodule.span_induction (p := fun (y : L.dualCarrier) _ => ∃ c : ℂ, ∀ a ∈ L.alg 0 4,
    (∀ t ∈ L.basicIdeal 4, a * t = 0) → L.tr ((y : 𝔄) * a * word L) = c * L.tr a) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    have hu' : (u : 𝔄) ∈ L.alg 1 5 := hu
    have hv' : (v : 𝔄) ∈ L.alg 1 5 := hv
    have hcoe : ((u * L.dual.e (4 - 1) * v : L.dualCarrier) : 𝔄) = u * L.e 4 * v := by
      change (u : 𝔄) * ((L.dual.e 3 : L.dualCarrier) : 𝔄) * v = _
      rw [L.dual_e (by omega)]
    obtain ⟨u', hu'', hue⟩ := L.exists_mem_mul_e_eq (i := 1) (j := 4) (by omega) hu'
    obtain ⟨v', hv'', hve⟩ := L.exists_mem_mul_e_eq (i := 1) (j := 4) (by omega) (star_mem hv')
    have hev : L.e 4 * (v : 𝔄) = L.e 4 * star v' := by
      have := congrArg star hve
      rw [star_mul, star_mul, star_star,
        (L.e_isStarProjection 4 (by omega)).isSelfAdjoint.star_eq] at this
      exact this.symm
    set r : 𝔄 := L.e 3 * L.e 2 * L.e 1 with hr
    have hr4 : r * u' ∈ L.alg 0 4 := mul_mem (mul_mem (mul_mem
      (L.e_mem_alg_zero (by omega) (by omega)) (L.e_mem_alg_zero (by omega) (by omega)))
      (L.e_mem_alg_zero le_rfl (by omega))) (L.alg_mono _ _ _ _ (by omega) le_rfl hu'')
    obtain ⟨c₁, hc₁⟩ := h.top.dec _ (L.cond_mem 0 3 (r * u'))
    obtain ⟨c₂, hc₂⟩ := h.exists_sub_smul_mem_of_mem_one_four (star_mem hv'')
    refine ⟨((L.modulus : ℂ)⁻¹ ^ 2) * (c₁ * c₂), fun a ha hat => ?_⟩
    have hv4 : star v' ∈ L.alg 0 4 := L.alg_mono _ _ _ _ (by omega) le_rfl (star_mem hv'')
    have hmem : star v' * a * L.cond 0 3 (r * u') ∈ L.alg 0 4 :=
      mul_mem (mul_mem hv4 ha) (L.mem_alg_zero_of_le (by omega) (L.cond_mem _ _ _))
    have hdec : L.cond 0 3 (r * u') * star v' - (c₁ * c₂) • 1 ∈ L.basicIdeal 4 := by
      rw [show L.cond 0 3 (r * u') * star v' - (c₁ * c₂) • (1 : 𝔄) =
        (L.cond 0 3 (r * u') - c₁ • 1) * star v' + c₁ • (star v' - c₂ • 1) by
          rw [sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul]; abel]
      exact add_mem (L.mul_mem_basicIdeal' hv4 (L.basicIdeal_le_succ 3 hc₁))
        (Submodule.smul_mem _ _ hc₂)
    rw [hcoe]
    calc L.tr (u * L.e 4 * v * a * word L)
        = L.tr (u' * (L.e 4 * star v' * a * L.e 4 * r)) := by
          rw [mul_assoc (u : 𝔄), hev, ← mul_assoc, ← hue, hr, word]
          simp only [mul_assoc]
      _ = L.tr (L.e 4 * star v' * a * (L.e 4 * (r * u'))) := by
          rw [L.tr_mul_comm]
          simp only [mul_assoc]
      _ = L.tr (star v' * a * (L.e 4 * (r * u') * L.e 4)) := by
          rw [mul_assoc (L.e 4), mul_assoc (L.e 4), L.tr_mul_comm (L.e 4)]
          simp only [mul_assoc]
      _ = L.tr (star v' * a * L.cond 0 3 (r * u') * L.e 4) := by
          rw [L.e_mul_mul_e 0 4 (by omega) _ hr4]
          simp only [mul_assoc]
      _ = ((L.modulus : ℂ)⁻¹ ^ 2) * L.tr (a * (L.cond 0 3 (r * u') * star v')) := by
          rw [L.tr_mul_e (by omega) hmem, mul_assoc (star v'), L.tr_mul_comm (star v'), mul_assoc]
      _ = _ := by rw [tr_mul_eq_of_sub_mem hat hdec]; ring
  · exact ⟨0, fun a _ _ => by rw [ZeroMemClass.coe_zero, zero_mul, zero_mul, map_zero, zero_mul]⟩
  · rintro y z _ _ ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c + c', fun a ha hat => by
      rw [AddMemClass.coe_add, add_mul, add_mul, map_add, hc a ha hat, hc' a ha hat, add_mul]⟩
  · rintro s y _ ⟨c, hc⟩
    exact ⟨s * c, fun a ha hat => by
      rw [SetLike.val_smul, smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul, hc a ha hat,
        mul_assoc]⟩

/-- **The inner product of two rows.** For orthogonal branches `p`, `p'` below `P` whose row sums
are those of the columns, the rows of the pairing have inner product
`(λ ^ 8 / (tr ν) ^ 2 - λ ^ 5) tr p tr p' / tr P`. -/
theorem sum_conj_pairing_mul {ι : Type*} [Fintype ι] {r : ι → 𝔄} {P p p' : 𝔄}
    (hP : 1 - P ∈ L.basicIdeal 4) (hPm : P ∈ L.alg 0 4) (hPp : IsStarProjection P) (hP0 : P ≠ 0)
    (hPJ : ∀ t ∈ L.basicIdeal 4, P * t = 0)
    (hp : p ∈ L.alg 0 4) (hpp : IsStarProjection p) (hpJ : ∀ t ∈ L.basicIdeal 4, p * t = 0)
    (hp' : p' ∈ L.alg 0 4) (hpp' : p * p' = 0) (hPp' : P * p' = p')
    (hr : ∀ i, r i ∈ L.alg 1 5) (hrp : ∀ i, IsStarProjection (r i)) (hr0 : ∀ i, r i ≠ 0)
    (horth : ∀ i k, i ≠ k → r i * r k = 0) (hrJ : ∀ i, ∀ j ∈ L.dualIdeal 4, r i * j = 0)
    (hrc : ∀ i, ∀ x ∈ L.alg 1 5, ∃ c : ℂ, x * r i = c • r i)
    (hsum : 1 - ∑ i, r i ∈ L.dualIdeal 4)
    (hrow : ∑ i, pairing L p' (r i) = -(((L.modulus : ℂ)⁻¹ ^ 2) ^ 4 * L.tr p' / L.tr ν)) :
    ∑ i, (starRingEnd ℂ) (pairing L p (r i)) * pairing L p' (r i) / L.tr (r i) =
      (((L.modulus : ℂ)⁻¹ ^ 2) ^ 8 / L.tr ν ^ 2 - ((L.modulus : ℂ)⁻¹ ^ 2) ^ 5) *
        (L.tr p * L.tr p') / L.tr P := by
  classical
  have hPJ' : ∀ t ∈ L.basicIdeal 4, t * P = 0 := fun t ht => by
    have := congrArg star (hPJ _ (L.star_mem_basicIdeal ht))
    rwa [star_mul, star_star, hPp.isSelfAdjoint.star_eq, star_zero] at this
  obtain ⟨tν, htν, hν⟩ := L.exists_tr_eq_pos h.top.proj h.ne_zero
  obtain ⟨tP, htP, hPt⟩ := L.exists_tr_eq_pos hPp hP0
  have hν0 : L.tr ν ≠ 0 := by rw [hν]; exact Complex.ofReal_ne_zero.2 htν.ne'
  have hP0' : L.tr P ≠ 0 := by rw [hPt]; exact Complex.ofReal_ne_zero.2 htP.ne'
  have hlam := L.inv_modulus_sq_ne_zero
  set lam : ℂ := (L.modulus : ℂ)⁻¹ ^ 2 with hlamdef
  -- the images
  have hex : ∀ a ∈ L.alg 0 4, ∃ η ∈ L.alg 1 5, η * L.e 1 = a * word L := fun a ha => by
    obtain ⟨η, hη, he⟩ := L.exists_mem_mul_e_eq' (i := 0) (m := 4) (by omega)
      (mul_mem (L.mem_alg_zero_of_le (by omega) ha) (word_mem L))
    exact ⟨η, hη, he.trans (by rw [mul_assoc, word_mul_e_one])⟩
  have hiso : ∀ a ∈ L.alg 0 4, ∀ b ∈ L.alg 0 4, ∀ η ∈ L.alg 1 5, ∀ θ ∈ L.alg 1 5,
      η * L.e 1 = a * word L → θ * L.e 1 = b * word L →
      lam * L.tr (star η * θ) = lam ^ 4 * L.tr (star a * b) := by
    intro a ha b hb η hη θ hθ hηe hθe
    have hclick : ∀ (a : 𝔄), a ∈ L.alg 0 4 → ∀ η : 𝔄, η * L.e 1 = a * word L →
        click L 0 4 η = lam ^ 3 • a := fun a ha η he => by
      refine click_eq (i := 0) (by omega) ((L.alg 0 4).smul_mem ha _) ?_
      rw [smul_mul_assoc, Nat.zero_add, ← L.e_mul_asc 0 3, ← mul_assoc, he, mul_assoc, ← star_word,
        word_mul_star, mul_smul_comm]
    have key := tr_star_click_mul_click (L := L) (i := 0) (k := 4) (by omega) hη hθ
    have hl : star lam = lam := by
      rw [hlamdef, L.inv_modulus_sq_eq_ofReal, Complex.star_def, Complex.conj_ofReal]
    rw [hclick a ha η hηe, hclick b hb θ hθe, star_smul, star_pow, hl, smul_mul_smul_comm,
      map_smul, smul_eq_mul, ← hlamdef] at key
    refine mul_left_cancel₀ (pow_ne_zero 2 hlam) ?_
    linear_combination -key
  have hpair : ∀ (a : 𝔄), ∀ η ∈ L.alg 1 5, ∀ x ∈ L.alg 1 5, η * L.e 1 = a * word L →
      lam * L.tr (x * η) = L.tr (x * a * word L) := by
    intro a η hη x hx he
    rw [← L.tr_mul_e_one (by omega) (mul_mem hx hη), mul_assoc, he, mul_assoc]
  obtain ⟨ηp, hηp, ep⟩ := hex p hp
  obtain ⟨ηq, hηq, eq'⟩ := hex p' hp'
  obtain ⟨ηP, hηP, eP⟩ := hex P hPm
  set z : 𝔄 := L.tr P • ηp - L.tr p • ηP with hz
  have hzm : z ∈ L.alg 1 5 :=
    sub_mem ((L.alg 1 5).smul_mem hηp _) ((L.alg 1 5).smul_mem hηP _)
  -- `z` has no part in the ideal of the dual
  have hzJ : ∀ j ∈ L.dualIdeal 4, j ∈ L.alg 1 5 → L.tr (j * z) = 0 := by
    intro j hj hjm
    obtain ⟨c, hc⟩ := h.exists_tr_mul_word_eq hj
    have h1 := (hpair p ηp hηp j hjm ep).trans (hc p hp hpJ)
    have h2 := (hpair P ηP hηP j hjm eP).trans (hc P hPm hPJ)
    refine mul_left_cancel₀ hlam ?_
    rw [hz, mul_sub, mul_smul_comm, mul_smul_comm, map_sub, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    linear_combination L.tr P * h1 - L.tr p * h2
  set f : 𝔄 := ∑ i, r i with hf
  have hfm : f ∈ L.alg 1 5 := sum_mem fun i _ => hr i
  have hfp : IsStarProjection f := by
    refine ⟨?_, ?_⟩
    · change (∑ i, r i) * ∑ i, r i = ∑ i, r i
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i (fun k _ hk => horth i k hk.symm) (by simp),
        (hrp i).isIdempotentElem.eq]
    · change star (∑ i, r i) = ∑ i, r i
      rw [star_sum]
      exact Finset.sum_congr rfl fun i _ => (hrp i).isSelfAdjoint.star_eq
  have hzf : z * f = z := by
    obtain ⟨u, hu, huu⟩ := hsum
    have hcoe : (u : 𝔄) = 1 - f := huu
    have hu5 : (u : 𝔄) ∈ L.alg 1 5 := by rw [hcoe]; exact sub_mem (one_mem _) hfm
    let zs : L.dualCarrier := ⟨star z, ⟨5, star_mem hzm⟩⟩
    have hmem : (u * zs : L.dualCarrier) ∈ L.dual.basicIdeal 4 :=
      L.dual.mul_mem_basicIdeal' (z := zs) (star_mem hzm) hu
    have h0 := hzJ _ (L.coe_mem_dualIdeal_iff.2 hmem) (mul_mem hu5 (star_mem hzm))
    have hup : IsStarProjection (1 - f) := hfp.one_sub
    have h1 : L.tr (star (z * (1 - f)) * (z * (1 - f))) = 0 := by
      rw [star_mul, hup.isSelfAdjoint.star_eq, ← mul_assoc, L.tr_mul_comm, ← mul_assoc,
        ← mul_assoc, hup.isIdempotentElem.eq, ← hcoe]
      exact h0
    have h2 := L.eq_zero_of_tr_star_mul_self h1
    rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at h2
  choose c hc using fun i => hrc i z hzm
  have hci : ∀ i, lam * (c i * L.tr (r i)) =
      L.tr P * pairing L p (r i) + L.tr p * (lam ^ 4 * L.tr (r i) / L.tr ν) := by
    intro i
    have e1 : c i * L.tr (r i) = L.tr (r i * z) := by
      rw [L.tr_mul_comm, hc i, map_smul, smul_eq_mul]
    rw [e1, hz, mul_sub, mul_smul_comm, mul_smul_comm, map_sub, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, mul_sub, mul_left_comm lam, mul_left_comm lam (L.tr p),
      hpair p ηp hηp _ (hr i) ep, hpair P ηP hηP _ (hr i) eP]
    change L.tr P * pairing L p (r i) - L.tr p * pairing L P (r i) = _
    rw [h.pairing_of_one_sub_mem hP hPJ' (hr i) (hrp i) (hrJ i)]
    ring
  -- the inner product with the second row, in two ways
  have key : ∑ i, (starRingEnd ℂ) (c i) * pairing L p' (r i) =
      -(lam ^ 4 * (L.tr p * L.tr p')) := by
    have e1 : L.tr p = (starRingEnd ℂ) (L.tr p) := by
      rw [← L.tr_star, hpp.isSelfAdjoint.star_eq]
    have e2 : L.tr P = (starRingEnd ℂ) (L.tr P) := by
      rw [← L.tr_star, hPp.isSelfAdjoint.star_eq]
    have l1 : lam * L.tr (star z * ηq) = -(lam ^ 4 * (L.tr p * L.tr p')) := by
      rw [hz, star_sub, star_smul, star_smul, sub_mul, smul_mul_assoc, smul_mul_assoc, map_sub,
        map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_sub, mul_left_comm lam,
        mul_left_comm lam (star (L.tr p)), hiso p hp p' hp' _ hηp _ hηq ep eq',
        hiso P hPm p' hp' _ hηP _ hηq eP eq', hpp.isSelfAdjoint.star_eq,
        hPp.isSelfAdjoint.star_eq, hpp', hPp', map_zero, Complex.star_def, ← e1, ← e2]
      ring
    have hzs : star z = ∑ i, star (c i) • r i := by
      conv_lhs => rw [← hzf, hf, Finset.mul_sum, star_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hc i, star_smul, (hrp i).isSelfAdjoint.star_eq]
    rw [← l1, hzs, Finset.sum_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, Complex.star_def, mul_left_comm lam,
      hpair p' ηq hηq _ (hr i) eq']
    rfl
  have hterm : ∀ i, lam * ((starRingEnd ℂ) (c i) * pairing L p' (r i)) =
      L.tr P * ((starRingEnd ℂ) (pairing L p (r i)) * pairing L p' (r i) / L.tr (r i)) +
        lam ^ 4 * L.tr p / L.tr ν * pairing L p' (r i) := by
    intro i
    obtain ⟨t, ht, hti⟩ := L.exists_tr_eq_pos (hrp i) (hr0 i)
    obtain ⟨tp, -, hpt⟩ := L.exists_tr_eq_of_isStarProjection hpp
    have hc' := congrArg (starRingEnd ℂ) (hci i)
    simp only [map_mul, map_add, map_div₀, map_pow, hlamdef, map_inv₀, Complex.conj_ofReal, hti,
      hPt, hν, hpt] at hc'
    rw [hti, hPt, hν, hpt, hlamdef]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    field_simp at hc' ⊢
    linear_combination (pairing L p' (r i)) * hc'
  have hfinal := congrArg (lam * ·) key
  simp only [Finset.mul_sum] at hfinal
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hrow] at hfinal
  rw [eq_div_iff hP0']
  field_simp at hfinal ⊢
  linear_combination hfinal

end IsThreeChain

end SmallIndexSubfactors.GHJ
