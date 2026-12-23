import Canon.Lemmas.LowRank.Mixed

/-!
# Mixed prime modular data of rank five

Prime modular data with five labels, among them an invertible label other than the unit label
and a label that is not invertible, have the fusion rule of `SU(2)` at level four.

Some invertible label `g` other than the unit label has trivial charges.  The squares of the
Frobenius–Perron dimensions leave room for two or three invertible labels, and three are
excluded because the two other labels would have the same charges.  So the invertible labels
are the unit label and `g`, the charge with respect to `g` is a sign, and the labels of either
sign have the same sum of squares of Frobenius–Perron dimensions.  Of the three labels `a`,
`b`, `c` that are not invertible, one or two have charge `-1`.  If only `c` has, `g` exchanges
`a` and `b`, and the dimension of `a` is an integer that divides `1`.  If `b` and `c` have, `g`
fixes `a` and exchanges `b` and `c`, all labels are their own duals, and the dimension
equations give `a a = 1 + g + a`, `b b = c c = 1 + a`, `b c = g + a`, `a b = a c = b + c`.

* `ModularData.IsCongruenceData.fusionRuleEquiv_su2Rule_four_of_mixed`
-/

namespace ModularData

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- Five labels of which the unit label and `g` are invertible and the labels `a`, `b`, `c` are
not, where `g` has charge `1` with respect to itself. -/
private structure FiveLabels (N : I → I → I → ℕ) (dual : I → I) (one : I) (S : Matrix I I ℂ)
    (d : I → ℂ) (g a b c : I) : Prop where
  hg : IsInvertibleLabel N dual one g
  hg1 : g ≠ one
  hgg : charge S d g g = 1
  ha : ¬ IsInvertibleLabel N dual one a
  hb : ¬ IsInvertibleLabel N dual one b
  hc : ¬ IsInvertibleLabel N dual one c
  hab : a ≠ b
  hac : a ≠ c
  hbc : b ≠ c
  hall : ∀ i, i = one ∨ i = g ∨ i = a ∨ i = b ∨ i = c

namespace FiveLabels

variable {g a b c : I}

omit [Fintype I] [DecidableEq I] in
/-- The first two of the labels `a`, `b`, `c` may be exchanged. -/
private theorem swap (L : FiveLabels N dual one S d g a b c) :
    FiveLabels N dual one S d g b a c :=
  ⟨L.hg, L.hg1, L.hgg, L.hb, L.ha, L.hc, L.hab.symm, L.hbc, L.hac, fun i => by
    rcases L.hall i with h | h | h | h | h <;> simp [h]⟩

omit [Fintype I] [DecidableEq I] in
/-- The labels `a`, `b`, `c` may be permuted cyclically. -/
private theorem rotate (L : FiveLabels N dual one S d g a b c) :
    FiveLabels N dual one S d g b c a :=
  ⟨L.hg, L.hg1, L.hgg, L.hb, L.hc, L.ha, L.hbc, L.hab.symm, L.hac.symm, fun i => by
    rcases L.hall i with h | h | h | h | h <;> simp [h]⟩

variable (h : IsCongruenceData N dual one S d θ D γ)
include h

/-- A label that is not invertible is one of `a`, `b`, `c`. -/
private theorem eq_of_not_isInvertibleLabel (L : FiveLabels N dual one S d g a b c) {w : I}
    (hw : ¬ IsInvertibleLabel N dual one w) : w = a ∨ w = b ∨ w = c := by
  rcases L.hall w with h1 | h1 | h1
  · exact absurd (h1 ▸ h.isInvertibleLabel_one) hw
  · exact absurd (h1 ▸ L.hg) hw
  · exact h1

/-- The invertible labels are the unit label and `g`. -/
private theorem isInvertibleLabel_iff (L : FiveLabels N dual one S d g a b c) (w : I) :
    IsInvertibleLabel N dual one w ↔ w = one ∨ w = g := by
  constructor
  · intro hw
    rcases L.hall w with h1 | h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exact absurd (h1 ▸ hw) L.ha
    · exact absurd (h1 ▸ hw) L.hb
    · exact absurd (h1 ▸ hw) L.hc
  · rintro (h1 | h1)
    · exact h1 ▸ h.isInvertibleLabel_one
    · exact h1 ▸ L.hg

/-- The five labels are different. -/
private theorem injective (L : FiveLabels N dual one S d g a b c) :
    Function.Injective (![one, b, a, c, g] : Fin 5 → I) := by
  have ha' := (L.isInvertibleLabel_iff h a).not.mp L.ha
  have hb' := (L.isInvertibleLabel_iff h b).not.mp L.hb
  have hc' := (L.isInvertibleLabel_iff h c).not.mp L.hc
  push Not at ha' hb' hc'
  have hg1 := L.hg1
  have hab := L.hab
  have hac := L.hac
  have hbc := L.hbc
  clear L h
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- The product of `g` with itself is the unit label. -/
private theorem mulLabel_self (L : FiveLabels N dual one S d g a b c) : mulLabel N g g = one := by
  rcases (L.isInvertibleLabel_iff h _).mp (h.isInvertibleLabel_mulLabel L.hg L.hg) with h1 | h1
  · exact h1
  · have h2 := h.N_mulLabel L.hg g
    rw [h1, h.pre.hfrob g g g, L.hg g L.hg1] at h2
    exact absurd h2 zero_ne_one

/-- The label `g` is its own dual. -/
private theorem dual_eq (L : FiveLabels N dual one S d g a b c) : dual g = g := by
  have h1 := h.N_mulLabel L.hg g
  rw [L.mulLabel_self h, h.N_right_one] at h1
  by_contra hne
  rw [if_neg (Ne.symm hne)] at h1
  exact zero_ne_one h1

/-- Multiplying twice by `g` does nothing. -/
private theorem mulLabel_mulLabel (L : FiveLabels N dual one S d g a b c) (i : I) :
    mulLabel N g (mulLabel N g i) = i := by
  rw [← h.mulLabel_assoc L.hg L.hg, L.mulLabel_self h, h.mulLabel_one_left]

/-- The charge with respect to `g` is a sign. -/
private theorem charge_eq (L : FiveLabels N dual one S d g a b c) (i : I) :
    charge S d g i = 1 ∨ charge S d g i = -1 := by
  have h1 := h.charge_mulLabel L.hg g i
  rw [L.mulLabel_self h, h.charge_one_left] at h1
  have h2 : (charge S d g i - 1) * (charge S d g i + 1) = 0 := by linear_combination -h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact Or.inl (sub_eq_zero.mp h3)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h3)

/-- A label whose charge is not the product of the charges of `i` and `j` does not occur in the
product of `i` and `j`. -/
private theorem N_eq_zero (L : FiveLabels N dual one S d g a b c) {i j k : I}
    (hk : charge S d g k ≠ charge S d g i * charge S d g j) : N i j k = 0 := by
  by_contra hne
  exact hk (h.charge_eq_mul_of_N_ne_zero L.hg hne)

/-- The product with `g` has the same charge. -/
private theorem charge_mulLabel (L : FiveLabels N dual one S d g a b c) (i : I) :
    charge S d g (mulLabel N g i) = charge S d g i := by
  rw [h.charge_eq_mul_of_N_ne_zero L.hg (y := g) (z := i) (w := mulLabel N g i)
    (by rw [h.N_mulLabel L.hg]; exact one_ne_zero), L.hgg, one_mul]

/-- The dual label has the same charge. -/
private theorem charge_dual (L : FiveLabels N dual one S d g a b c) (i : I) :
    charge S d g (dual i) = charge S d g i := by
  have h1 := h.charge_eq_mul_of_N_ne_zero L.hg (y := i) (z := dual i) (w := one)
    (by rw [h.pre.hN1]; exact one_ne_zero)
  rw [h.charge_one_right] at h1
  rcases L.charge_eq h i with h2 | h2
  · rw [h2, one_mul] at h1
    rw [h2, ← h1]
  · rw [h2] at h1
    rw [h2]
    linear_combination h1

/-- The product with `g` of a label that is not invertible is not invertible. -/
private theorem not_isInvertibleLabel_mulLabel (L : FiveLabels N dual one S d g a b c) {i : I}
    (hi : ¬ IsInvertibleLabel N dual one i) : ¬ IsInvertibleLabel N dual one (mulLabel N g i) := by
  rw [h.isInvertibleLabel_iff_fpdim_eq_one, h.fpdim_mulLabel L.hg,
    ← h.isInvertibleLabel_iff_fpdim_eq_one]
  exact hi

omit h in
/-- The dual of a label that is not invertible is not invertible. -/
private theorem not_isInvertibleLabel_dual (h : IsCongruenceData N dual one S d θ D γ) {i : I}
    (hi : ¬ IsInvertibleLabel N dual one i) : ¬ IsInvertibleLabel N dual one (dual i) := by
  intro h1
  have h2 := h.isInvertibleLabel_dual h1
  rw [h.pre.hdual] at h2
  exact hi h2

/-- Labels that `g` sends to themselves or to their duals have the same charge. -/
private theorem charge_eq_of_fixed (L : FiveLabels N dual one S d g a b c) {i j : I}
    (hi : mulLabel N g i = i ∨ mulLabel N g i = dual i)
    (hj : mulLabel N g j = j ∨ mulLabel N g j = dual j) :
    charge S d g i = charge S d g j := by
  have key : ∀ k, mulLabel N g k = k ∨ mulLabel N g k = dual k →
      charge S d g k = (θ g)⁻¹ / d g := by
    intro k hk
    have h1 := h.N_mulLabel L.hg k
    rcases hk with h2 | h2
    · rw [h2] at h1
      exact h.charge_eq_of_N_self_ne_zero L.hg (by rw [h1]; exact one_ne_zero)
    · rw [h2] at h1
      exact h.charge_eq_of_N_dual_ne_zero L.hg (by rw [h1]; exact one_ne_zero)
  rw [key i hi, key j hj]

/-- The fusion rule is invariant under moving `g` from the first factor to the product. -/
private theorem N_mulLabel_left (L : FiveLabels N dual one S d g a b c) (i j u : I) :
    N (mulLabel N g i) j u = N i j (mulLabel N g u) := by
  have h1 := h.pre.hassoc g i j u
  have h2 : ∀ w, N g w u = N g u w := fun w => by
    have h3 := h.N_dual_left g w u
    rw [L.dual_eq h] at h3
    exact h3.symm
  simp only [h2] at h1
  simp only [h.N_eq_ite_of_isInvertibleLabel L.hg, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
    mul_zero, sum_ite_eq', mem_univ, if_true] at h1
  exact h1

/-- A sum over the labels. -/
private theorem sum_eq (L : FiveLabels N dual one S d g a b c) (F : I → ℝ) :
    ∑ i, F i = F one + F g + F a + F b + F c := by
  have h1 := (L.isInvertibleLabel_iff h a).not.mp L.ha
  have h2 := (L.isInvertibleLabel_iff h b).not.mp L.hb
  have h3 := (L.isInvertibleLabel_iff h c).not.mp L.hc
  push Not at h1 h2 h3
  have huniv : (univ : Finset I) = {one, g, a, b, c} :=
    (eq_univ_iff_forall.mpr fun i => by simpa using L.hall i).symm
  rw [huniv, sum_insert (by simp [L.hg1.symm, h1.1.symm, h2.1.symm, h3.1.symm]),
    sum_insert (by simp [h1.2.symm, h2.2.symm, h3.2.symm]),
    sum_insert (by simp [L.hab, L.hac]), sum_pair L.hbc]
  ring

/-- The product of two Frobenius–Perron dimensions, as a sum over the labels. -/
private theorem fpdim_mul_eq (L : FiveLabels N dual one S d g a b c) (i j : I) :
    h.fpdim i * h.fpdim j = N i j one + N i j g + N i j a * h.fpdim a + N i j b * h.fpdim b +
      N i j c * h.fpdim c := by
  rw [h.fpdim_mul, L.sum_eq h, h.fpdim_one, (h.isInvertibleLabel_iff_fpdim_eq_one g).mp L.hg,
    mul_one, mul_one]

/-- The squares of the Frobenius–Perron dimensions of the labels of charge `1` and of charge
`-1` have the same sum. -/
private theorem sum_fpdim_sq_mul_charge (L : FiveLabels N dual one S d g a b c) :
    2 + h.fpdim a ^ 2 * (charge S d g a).re + h.fpdim b ^ 2 * (charge S d g b).re +
      h.fpdim c ^ 2 * (charge S d g c).re = 0 := by
  classical
  have hcard : Nat.card h.Inv = 2 :=
    (Nat.subtype_card {one, g} fun i => by
      rw [L.isInvertibleLabel_iff h, mem_insert, mem_singleton]).trans (card_pair L.hg1.symm)
  have hiff : ∀ i, h.chargeHom i = 1 ↔ charge S d g i = 1 := fun i => by
    rw [h.chargeHom_eq_one_iff]
    constructor
    · exact fun h1 => h1 g L.hg
    · intro h1 k hk
      rcases (L.isInvertibleLabel_iff h k).mp hk with h2 | h2
      · rw [h2, h.charge_one_left]
      · rw [h2, h1]
  have h1 := h.card_mul_sum_fpdim_sq 1
  rw [hcard, sum_filter] at h1
  have h2 : ∀ i, (if h.chargeHom i = 1 then h.fpdim i ^ 2 else 0) =
      h.fpdim i ^ 2 * (1 + (charge S d g i).re) / 2 := fun i => by
    rcases L.charge_eq h i with h3 | h3
    · rw [if_pos ((hiff i).mpr h3), h3, Complex.one_re]
      ring
    · rw [if_neg fun h4 => by
        rw [(hiff i).mp h4] at h3
        norm_num at h3, h3, Complex.neg_re, Complex.one_re]
      ring
  simp only [h2] at h1
  rw [L.sum_eq h, L.sum_eq h, h.charge_one_right, L.hgg, h.fpdim_one,
    (h.isInvertibleLabel_iff_fpdim_eq_one g).mp L.hg] at h1
  simp only [Complex.one_re] at h1
  push_cast at h1
  linarith

/-- The labels `a` and `b` cannot both have charge `1` when `c` has charge `-1`: then `g` would
exchange `a` and `b` and fix `c`, the common Frobenius–Perron dimension of `a` and `b` would be
the multiplicity `m` of `a` in the square of `c`, and the product of `a` and its dual would
give `m * m = 1 + (p + p') * m`. -/
private theorem false_of_charge (L : FiveLabels N dual one S d g a b c)
    (ha1 : charge S d g a = 1) (hb1 : charge S d g b = 1) (hc1 : charge S d g c = -1) :
    False := by
  have hgc : mulLabel N g c = c := by
    have h1 := L.charge_mulLabel h c
    rw [hc1] at h1
    rcases L.eq_of_not_isInvertibleLabel h (L.not_isInvertibleLabel_mulLabel h L.hc) with
      h2 | h2 | h2
    · rw [h2, ha1] at h1
      norm_num at h1
    · rw [h2, hb1] at h1
      norm_num at h1
    · exact h2
  have hga : mulLabel N g a = b := by
    have h1 := L.charge_mulLabel h a
    rw [ha1] at h1
    rcases L.eq_of_not_isInvertibleLabel h (L.not_isInvertibleLabel_mulLabel h L.ha) with
      h2 | h2 | h2
    · have h3 := L.charge_eq_of_fixed h (Or.inl h2) (Or.inl hgc)
      rw [ha1, hc1] at h3
      norm_num at h3
    · exact h2
    · rw [h2, hc1] at h1
      norm_num at h1
  have hgb : mulLabel N g b = a := by rw [← hga, L.mulLabel_mulLabel h]
  have hfb : h.fpdim b = h.fpdim a := by rw [← hga, h.fpdim_mulLabel L.hg]
  have hdc : dual c = c := by
    have h1 := L.charge_dual h c
    rw [hc1] at h1
    rcases L.eq_of_not_isInvertibleLabel h (not_isInvertibleLabel_dual h L.hc) with h2 | h2 | h2
    · rw [h2, ha1] at h1
      norm_num at h1
    · rw [h2, hb1] at h1
      norm_num at h1
    · exact h2
  -- the square of `c`
  have hcc1 : N c c one = 1 := by rw [h.N_right_one, if_pos hdc.symm]
  have hccg : N c c g = 1 := by
    have h1 := h.N_mulLabel L.hg c
    rw [hgc] at h1
    rw [h.pre.hfrob c c g, hdc, h1]
  have hccb : N c c b = N c c a := by
    have h1 := L.N_mulLabel_left h c c b
    rwa [hgc, hgb] at h1
  have hccc : N c c c = 0 := L.N_eq_zero h (by rw [hc1]; norm_num)
  have h1 := L.fpdim_mul_eq h c c
  rw [hcc1, hccg, hccb, hccc, hfb] at h1
  have h2 := L.sum_fpdim_sq_mul_charge h
  rw [ha1, hb1, hc1, hfb] at h2
  simp only [Complex.one_re, Complex.neg_re] at h2
  push_cast at h1
  have hfa : 1 < h.fpdim a := lt_of_le_of_ne (h.one_le_fpdim a) fun e =>
    L.ha ((h.isInvertibleLabel_iff_fpdim_eq_one a).mpr e.symm)
  have h3 : h.fpdim a = (N c c a : ℝ) := by
    have h4 : h.fpdim a * h.fpdim a = h.fpdim a * (N c c a : ℝ) := by nlinarith
    exact mul_left_cancel₀ (ne_of_gt (h.fpdim_pos a)) h4
  -- the product of `a` and its dual
  have hw : ¬ IsInvertibleLabel N dual one (dual a) := not_isInvertibleLabel_dual h L.ha
  have hwc : charge S d g (dual a) = 1 := by rw [L.charge_dual h, ha1]
  have haw1 : N a (dual a) one = 1 := h.pre.hN1 a
  have hawg : N a (dual a) g = 0 := by
    rw [h.pre.hfrob a (dual a) g, h.pre.hdual, h.N_eq_ite_of_isInvertibleLabel L.hg, hga,
      if_neg L.hab]
  have hawc : N a (dual a) c = 0 := L.N_eq_zero h (by rw [hc1, ha1, hwc]; norm_num)
  have h4 := L.fpdim_mul_eq h a (dual a)
  rw [haw1, hawg, hawc, hfb, h.fpdim_dual, h3] at h4
  have h5 : N c c a * N c c a = 1 + (N a (dual a) a + N a (dual a) b) * N c c a := by
    have h6 : ((N c c a * N c c a : ℕ) : ℝ) =
        ((1 + (N a (dual a) a + N a (dual a) b) * N c c a : ℕ) : ℝ) := by
      push_cast at h4 ⊢
      linarith
    exact_mod_cast h6
  have h6 : N c c a ∣ 1 :=
    (Nat.dvd_add_left (Dvd.intro_left _ rfl)).mp (Dvd.intro _ h5)
  rw [Nat.dvd_one.mp h6, Nat.cast_one] at h3
  exact absurd h3 (ne_of_gt hfa)

/-- If `a` has charge `1` and `b`, `c` have charge `-1`, the fusion rule is that of `SU(2)` at
level four, with `b`, `a`, `c`, `g` in the places of the labels `1`, `2`, `3`, `4`. -/
private theorem fusionRuleEquiv_of_charge (L : FiveLabels N dual one S d g a b c)
    (hcard : Fintype.card I = 5) (ha1 : charge S d g a = 1) (hb1 : charge S d g b = -1)
    (hc1 : charge S d g c = -1) : FusionRuleEquiv N (su2Rule 4) := by
  have h11 : charge S d g one = 1 := h.charge_one_right g
  have hgg := L.hgg
  -- the action of `g`
  have hga : mulLabel N g a = a := by
    have h1 := L.charge_mulLabel h a
    rw [ha1] at h1
    rcases L.eq_of_not_isInvertibleLabel h (L.not_isInvertibleLabel_mulLabel h L.ha) with
      h2 | h2 | h2
    · exact h2
    · rw [h2, hb1] at h1
      norm_num at h1
    · rw [h2, hc1] at h1
      norm_num at h1
  have hgb : mulLabel N g b = c := by
    have h1 := L.charge_mulLabel h b
    rw [hb1] at h1
    rcases L.eq_of_not_isInvertibleLabel h (L.not_isInvertibleLabel_mulLabel h L.hb) with
      h2 | h2 | h2
    · rw [h2, ha1] at h1
      norm_num at h1
    · have h3 := L.charge_eq_of_fixed h (Or.inl h2) (Or.inl hga)
      rw [ha1, hb1] at h3
      norm_num at h3
    · exact h2
  have hgc : mulLabel N g c = b := by rw [← hgb, L.mulLabel_mulLabel h]
  have hfc : h.fpdim c = h.fpdim b := by rw [← hgb, h.fpdim_mulLabel L.hg]
  -- the duals
  have hda : dual a = a := by
    have h1 := L.charge_dual h a
    rw [ha1] at h1
    rcases L.eq_of_not_isInvertibleLabel h (not_isInvertibleLabel_dual h L.ha) with h2 | h2 | h2
    · exact h2
    · rw [h2, hb1] at h1
      norm_num at h1
    · rw [h2, hc1] at h1
      norm_num at h1
  have hdb : dual b = b := by
    have h1 := L.charge_dual h b
    rw [hb1] at h1
    rcases L.eq_of_not_isInvertibleLabel h (not_isInvertibleLabel_dual h L.hb) with h2 | h2 | h2
    · rw [h2, ha1] at h1
      norm_num at h1
    · exact h2
    · have h3 := L.charge_eq_of_fixed h (i := b) (j := a) (Or.inr (by rw [hgb, h2])) (Or.inl hga)
      rw [ha1, hb1] at h3
      norm_num at h3
  have hdc : dual c = c := by
    rcases L.eq_of_not_isInvertibleLabel h (not_isInvertibleLabel_dual h L.hc) with h2 | h2 | h2
    · have h1 := L.charge_dual h c
      rw [hc1, h2, ha1] at h1
      norm_num at h1
    · have h3 := congrArg dual h2
      rw [h.pre.hdual, hdb] at h3
      exact absurd h3.symm L.hbc
    · exact h2
  have hz : ∀ {i j k : I}, charge S d g k ≠ charge S d g i * charge S d g j → N i j k = 0 :=
    fun hk => L.N_eq_zero h hk
  -- the squares of `a` and `b`
  have haa1 : N a a one = 1 := by rw [h.N_right_one, if_pos hda.symm]
  have haag : N a a g = 1 := by
    have h1 := h.N_mulLabel L.hg a
    rw [hga] at h1
    rw [h.pre.hfrob a a g, hda, h1]
  have haab : N a a b = 0 := hz (by rw [hb1, ha1]; norm_num)
  have haac : N a a c = 0 := hz (by rw [hc1, ha1]; norm_num)
  have hbb1 : N b b one = 1 := by rw [h.N_right_one, if_pos hdb.symm]
  have hbbg : N b b g = 0 := by
    rw [h.pre.hfrob b b g, hdb, h.N_eq_ite_of_isInvertibleLabel L.hg, hgb, if_neg L.hbc]
  have hbbb : N b b b = 0 := hz (by rw [hb1]; norm_num)
  have hbbc : N b b c = 0 := hz (by rw [hc1, hb1]; norm_num)
  have e1 := L.fpdim_mul_eq h a a
  rw [haa1, haag, haab, haac] at e1
  have e2 := L.fpdim_mul_eq h b b
  rw [hbb1, hbbg, hbbb, hbbc] at e2
  have e3 := L.sum_fpdim_sq_mul_charge h
  rw [ha1, hb1, hc1, hfc] at e3
  simp only [Complex.one_re, Complex.neg_re] at e3
  push_cast at e1 e2
  have hfa : h.fpdim a = 2 * (N b b a : ℝ) := by
    have h1 : h.fpdim a * h.fpdim a = h.fpdim a * (2 * (N b b a : ℝ)) := by nlinarith
    exact mul_left_cancel₀ (ne_of_gt (h.fpdim_pos a)) h1
  have e4 : N b b a * (2 * N b b a) = 1 + N a a a * N b b a := by
    have h1 : ((N b b a * (2 * N b b a) : ℕ) : ℝ) = ((1 + N a a a * N b b a : ℕ) : ℝ) := by
      rw [hfa] at e1
      push_cast
      linarith
    exact_mod_cast h1
  have hbba : N b b a = 1 :=
    Nat.dvd_one.mp ((Nat.dvd_add_left (Dvd.intro_left _ rfl)).mp (Dvd.intro _ e4))
  have haaa : N a a a = 1 := by
    rw [hbba] at e4
    omega
  have hfa2 : h.fpdim a = 2 := by
    rw [hfa, hbba]
    norm_num
  have hfb3 : h.fpdim b * h.fpdim b = 3 := by
    rw [e2, hbba, hfa2]
    norm_num
  -- the square of `c` and the product of `b` and `c`
  have hcc1 : N c c one = 1 := by rw [h.N_right_one, if_pos hdc.symm]
  have hccg : N c c g = 0 := by
    rw [h.pre.hfrob c c g, hdc, h.N_eq_ite_of_isInvertibleLabel L.hg, hgc, if_neg L.hbc.symm]
  have hccb : N c c b = 0 := hz (by rw [hb1, hc1]; norm_num)
  have hccc : N c c c = 0 := hz (by rw [hc1]; norm_num)
  have hcca : N c c a = 1 := by
    have e5 := L.fpdim_mul_eq h c c
    rw [hcc1, hccg, hccb, hccc, hfc, hfa2, hfb3] at e5
    have h1 : ((N c c a : ℕ) : ℝ) = 1 := by
      push_cast at e5
      linarith
    exact_mod_cast h1
  have hbc1 : N b c one = 0 := by
    rw [h.N_right_one, if_neg (by rw [hdc]; exact L.hbc)]
  have hbcg : N b c g = 1 := by
    rw [h.pre.hfrob b c g, hdc, h.N_eq_ite_of_isInvertibleLabel L.hg, hgc, if_pos rfl]
  have hbcb : N b c b = 0 := hz (by rw [hb1, hc1]; norm_num)
  have hbcc : N b c c = 0 := hz (by rw [hc1, hb1]; norm_num)
  have hbca : N b c a = 1 := by
    have e5 := L.fpdim_mul_eq h b c
    rw [hbc1, hbcg, hbcb, hbcc, hfc, hfa2, hfb3] at e5
    have h1 : ((N b c a : ℕ) : ℝ) = 1 := by
      push_cast at e5
      linarith
    exact_mod_cast h1
  -- the products with `a`
  have hba1 : N b a one = 0 := hz (by rw [h11, hb1, ha1]; norm_num)
  have hbaa : N b a a = 0 := hz (by rw [ha1, hb1]; norm_num)
  have hbag : N b a g = 0 := hz (by rw [hgg, hb1, ha1]; norm_num)
  have hbab : N b a b = 1 := by
    have h1 := h.N_dual_left b b a
    rwa [hdb, hbba] at h1
  have hbac : N b a c = 1 := by
    have h1 := h.N_dual_left b c a
    rwa [hdb, hbca] at h1
  have hac1 : N a c one = 0 := hz (by rw [h11, ha1, hc1]; norm_num)
  have haca : N a c a = 0 := hz (by rw [ha1, hc1]; norm_num)
  have hacg : N a c g = 0 := hz (by rw [hgg, ha1, hc1]; norm_num)
  have hacb : N a c b = 1 := by
    have h1 := h.N_dual_left c b a
    rw [hdc, h.pre.hcomm c b a, hbca] at h1
    rw [h.pre.hcomm a c b, h1]
  have hacc : N a c c = 1 := by
    have h1 := h.N_dual_left c c a
    rw [hdc, hcca] at h1
    rw [h.pre.hcomm a c c, h1]
  -- the bijection with the labels `0`, …, `4` of `SU(2)` at level four
  have hinj := L.injective h
  have hbij : Function.Bijective (![one, b, a, c, g] : Fin 5 → I) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩
  have hrow0 : ∀ j k : Fin 5, N one (![one, b, a, c, g] j) (![one, b, a, c, g] k) =
      su2Rule 4 0 j k := by
    intro j k
    rw [h.N_one_left]
    simp only [hinj.eq_iff]
    revert j k
    decide
  have hact : ∀ j : Fin 5, mulLabel N g (![one, b, a, c, g] j) =
      ![one, b, a, c, g] (Fin.rev j) := by
    intro j
    fin_cases j
    · exact (h.mulLabel_comm L.hg h.isInvertibleLabel_one).trans (h.mulLabel_one_left g)
    · exact hgb
    · exact hga
    · exact hgc
    · exact L.mulLabel_self h
  have hrow4 : ∀ j k : Fin 5, N g (![one, b, a, c, g] j) (![one, b, a, c, g] k) =
      su2Rule 4 4 j k := by
    intro j k
    rw [h.N_eq_ite_of_isInvertibleLabel L.hg, hact]
    simp only [hinj.eq_iff]
    revert j k
    decide
  have hrows : ∀ k : Fin 5,
      N b b (![one, b, a, c, g] k) = su2Rule 4 1 1 k ∧
      N b a (![one, b, a, c, g] k) = su2Rule 4 1 2 k ∧
      N b c (![one, b, a, c, g] k) = su2Rule 4 1 3 k ∧
      N a a (![one, b, a, c, g] k) = su2Rule 4 2 2 k ∧
      N a c (![one, b, a, c, g] k) = su2Rule 4 2 3 k ∧
      N c c (![one, b, a, c, g] k) = su2Rule 4 3 3 k := by
    intro k
    fin_cases k <;>
      simp [hbb1, hbbb, hbba, hbbc, hbbg, hba1, hbab, hbaa, hbac, hbag, hbc1, hbcb, hbca, hbcc,
        hbcg, haa1, haab, haaa, haac, haag, hac1, hacb, haca, hacc, hacg, hcc1, hccb, hcca,
        hccc, hccg] <;> decide
  have hsymm : ∀ i j k : Fin 5, su2Rule 4 i j k = su2Rule 4 j i k := by decide
  have keyle : ∀ i j k : Fin 5, i ≤ j →
      N (![one, b, a, c, g] i) (![one, b, a, c, g] j) (![one, b, a, c, g] k) =
        su2Rule 4 i j k := by
    intro i j k hij
    by_cases hi : i = 0
    · subst hi
      exact hrow0 j k
    by_cases hj : j = 4
    · subst hj
      rw [h.pre.hcomm, hsymm]
      exact hrow4 i k
    obtain ⟨r11, r12, r13, r22, r23, r33⟩ := hrows k
    fin_cases i <;> fin_cases j <;>
      first
        | exact r11 | exact r12 | exact r13 | exact r22 | exact r23 | exact r33
        | exact absurd rfl hi | exact absurd rfl hj | exact absurd hij (by decide)
  have key : ∀ i j k : Fin 5,
      N (![one, b, a, c, g] i) (![one, b, a, c, g] j) (![one, b, a, c, g] k) =
        su2Rule 4 i j k := by
    intro i j k
    rcases le_total i j with hij | hij
    · exact keyle i j k hij
    · rw [h.pre.hcomm, hsymm]
      exact keyle j i k hij
  refine ⟨(Equiv.ofBijective _ hbij).symm, fun x y z => ?_⟩
  have h1 := key ((Equiv.ofBijective _ hbij).symm x) ((Equiv.ofBijective _ hbij).symm y)
    ((Equiv.ofBijective _ hbij).symm z)
  simpa only [Equiv.ofBijective_apply_symm_apply] using h1

end FiveLabels

namespace IsCongruenceData

/-- **Mixed prime modular data of rank five.**  Prime modular data with five labels, among them
an invertible label other than the unit label and a label that is not invertible, have the
fusion rule of `SU(2)` at level four. -/
theorem fusionRuleEquiv_su2Rule_four_of_mixed (h : IsCongruenceData N dual one S d θ D γ)
    (hp : IsPrimeData N one S) (hcard : Fintype.card I = 5) {g x : I}
    (hg : IsInvertibleLabel N dual one g) (hg1 : g ≠ one)
    (hx : ¬ IsInvertibleLabel N dual one x) : FusionRuleEquiv N (su2Rule 4) := by
  classical
  obtain ⟨g₀, hg₀, hg₀1, hc⟩ := h.exists_isInvertibleLabel_charge_eq_one hp hg hg1 hx
  have hc' : h.chargeHom g₀ = 1 := (h.chargeHom_eq_one_iff g₀).mpr hc
  have hcnt := h.natCard_inv_add_card
  have hle := h.natCard_inv_le_two_mul hg₀1 hc'
  have h2 := h.two_le_natCard_inv hg₀ hg₀1
  have ha3 : Nat.card h.Inv ≠ 3 := fun ha3 =>
    h.card_ne_two_of_prime_natCard (ha3 ▸ Nat.prime_three) hg₀ hg₀1 hc' (by omega)
  have ha : Nat.card h.Inv = 2 := by omega
  have hn : #{i | ¬ IsInvertibleLabel N dual one i} = 3 := by omega
  obtain ⟨a, b, c, hab, hac, hbc, hX⟩ := card_eq_three.mp hn
  have hmem : ∀ i, ¬ IsInvertibleLabel N dual one i ↔ i = a ∨ i = b ∨ i = c := fun i => by
    have h1 : i ∈ ({i | ¬ IsInvertibleLabel N dual one i} : Finset I) ↔
        i ∈ ({a, b, c} : Finset I) := by
      rw [hX]
    simpa using h1
  have hA : ∀ k, IsInvertibleLabel N dual one k → k = one ∨ k = g₀ := by
    intro k hk
    obtain ⟨y, -, huniq⟩ := (Nat.card_eq_two_iff' (1 : h.Inv)).mp ha
    let u : h.Inv := ⟨k, hk⟩
    let v : h.Inv := ⟨g₀, hg₀⟩
    by_cases hk1 : k = one
    · exact Or.inl hk1
    · have e1 : u = y := huniq u fun e => hk1 (congrArg Subtype.val e)
      have e2 : v = y := huniq v fun e => hg₀1 (congrArg Subtype.val e)
      exact Or.inr (congrArg Subtype.val (e1.trans e2.symm))
  have L : FiveLabels N dual one S d g₀ a b c :=
    ⟨hg₀, hg₀1, hc g₀ hg₀, (hmem a).mpr (Or.inl rfl), (hmem b).mpr (Or.inr (Or.inl rfl)),
      (hmem c).mpr (Or.inr (Or.inr rfl)), hab, hac, hbc, fun i => by
        by_cases hi : IsInvertibleLabel N dual one i
        · rcases hA i hi with e | e
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr ((hmem i).mp hi))⟩
  have hfa : 1 < h.fpdim a := lt_of_le_of_ne (h.one_le_fpdim a) fun e =>
    L.ha ((h.isInvertibleLabel_iff_fpdim_eq_one a).mpr e.symm)
  have hfb : 1 < h.fpdim b := lt_of_le_of_ne (h.one_le_fpdim b) fun e =>
    L.hb ((h.isInvertibleLabel_iff_fpdim_eq_one b).mpr e.symm)
  have hfc : 1 < h.fpdim c := lt_of_le_of_ne (h.one_le_fpdim c) fun e =>
    L.hc ((h.isInvertibleLabel_iff_fpdim_eq_one c).mpr e.symm)
  have hmass := L.sum_fpdim_sq_mul_charge h
  rcases L.charge_eq h a with ha1 | ha1 <;> rcases L.charge_eq h b with hb1 | hb1 <;>
    rcases L.charge_eq h c with hc1 | hc1
  · rw [ha1, hb1, hc1] at hmass
    simp only [Complex.one_re] at hmass
    nlinarith
  · exact (L.false_of_charge h ha1 hb1 hc1).elim
  · exact (L.swap.rotate.false_of_charge h ha1 hc1 hb1).elim
  · exact L.fusionRuleEquiv_of_charge h hcard ha1 hb1 hc1
  · exact (L.rotate.false_of_charge h hb1 hc1 ha1).elim
  · exact L.swap.fusionRuleEquiv_of_charge h hcard hb1 ha1 hc1
  · exact L.rotate.rotate.fusionRuleEquiv_of_charge h hcard hc1 ha1 hb1
  · rw [ha1, hb1, hc1] at hmass
    simp only [Complex.one_re, Complex.neg_re] at hmass
    nlinarith

end IsCongruenceData

end ModularData
