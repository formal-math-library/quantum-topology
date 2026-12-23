import Canon.Lemmas.LowRank.Invertible
import Canon.Lemmas.LowRank.PrimeData

/-!
# Prime modular data with invertible and non-invertible labels

Modular data are mixed when some label other than the unit label is invertible and some label is
not.  This file collects what the classification of the mixed prime data of low rank uses, for
prime modular data `h : IsCongruenceData N dual one S d θ D γ`:

* `IsCongruenceData.exists_isInvertibleLabel_charge_eq_one`: in mixed prime data some invertible
  label other than the unit label has charge `1` with respect to every invertible label;
* `IsCongruenceData.charge_eq_of_N_dual_ne_zero`: the charge of a label that an invertible label
  `g` sends to its dual, a variant of `IsCongruenceData.charge_eq_of_N_self_ne_zero`;
* `IsCongruenceData.natCard_inv_mul_sum_fpdim_sq`, `IsCongruenceData.sum_fpdim_sq_le`,
  `IsCongruenceData.natCard_inv_le_two_mul`: the sum of the squares of the Frobenius–Perron
  dimensions of the labels with trivial charges bounds the sum over any set of labels of equal
  charges, which bounds the number of invertible labels by twice the number of the others;
* `IsCongruenceData.chargeHom_eq_of_forall_eq_or_eq`: if all invertible labels have trivial
  charges and only two labels are not invertible, these two have the same charges;
* `IsCongruenceData.card_ne_two_of_prime_natCard`: with a prime number of invertible labels,
  one of them other than the unit label and with trivial charges, the number of labels that are
  not invertible is not `2`.
-/

namespace ModularData

open Finset

namespace IsCongruenceData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-! ### Primality -/

/-- In prime modular data with an invertible label other than the unit label and a label that
is not invertible, some invertible label other than the unit label has charge `1` with respect
to every invertible label. -/
theorem exists_isInvertibleLabel_charge_eq_one (h : IsCongruenceData N dual one S d θ D γ)
    (hp : IsPrimeData N one S) {g x : I} (hg : IsInvertibleLabel N dual one g) (hg1 : g ≠ one)
    (hx : ¬ IsInvertibleLabel N dual one x) :
    ∃ g, IsInvertibleLabel N dual one g ∧ g ≠ one ∧
      ∀ k, IsInvertibleLabel N dual one k → charge S d k g = 1 := by
  classical
  by_contra hne
  have hiso : ∀ g, IsInvertibleLabel N dual one g →
      (∀ g', IsInvertibleLabel N dual one g' → charge S d g' g = 1) → g = one := by
    intro g hg hc
    by_contra hg1
    exact hne ⟨g, hg, hg1, hc⟩
  have hmem : ∀ i, i ∈ univ.filter (IsInvertibleLabel N dual one) ↔
      IsInvertibleLabel N dual one i := fun i => by simp
  have hdet : IsUnit (Matrix.of fun a b : univ.filter (IsInvertibleLabel N dual one) =>
      S a b).det := by
    have h1 := h.isUnit_det_of_charge hiso
    rwa [← Matrix.det_submatrix_equiv_self (Equiv.subtypeEquivRight hmem)] at h1
  rcases hp _ ((hmem one).mpr h.isInvertibleLabel_one) (fun i j l hi hj hl => by
    rw [hmem] at hi hj ⊢
    rw [h.eq_mulLabel_of_N_ne_zero hi hl]
    exact h.isInvertibleLabel_mulLabel hi hj) hdet with h1 | h1
  · exact hg1 (h1 g ((hmem g).mpr hg))
  · exact hx ((hmem x).mp (h1 x))

/-! ### Charges -/

/-- If the dual of `y` occurs in the product of an invertible label `g` and `y`, the charge of
`y` with respect to `g` is the same as that of the labels that occur in their product with
`g`. -/
theorem charge_eq_of_N_dual_ne_zero (h : IsCongruenceData N dual one S d θ D γ) {g y : I}
    (hg : IsInvertibleLabel N dual one g) (hy : N g y (dual y) ≠ 0) :
    charge S d g y = (θ g)⁻¹ / d g := by
  have h1 := h.pre.hθ g y
  simp only [h.N_eq_ite_of_isInvertibleLabel hg, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at h1
  rw [← h.eq_mulLabel_of_N_ne_zero hg hy, h.pre.hθdual, h.pre.hddual] at h1
  have h2 : S g y = (θ g)⁻¹ * d y := by
    rw [eq_inv_mul_iff_mul_eq₀ (h.pre.hθ0 g)]
    exact mul_left_cancel₀ (h.pre.hθ0 y) (by linear_combination h1)
  have h3 := h.pre.hd g
  have h4 := h.pre.hd y
  rw [charge, h2]
  field_simp

/-- Two labels have the same charges exactly when they have the same charge with respect to
every invertible label. -/
theorem chargeHom_eq_iff (h : IsCongruenceData N dual one S d θ D γ) (i j : I) :
    h.chargeHom i = h.chargeHom j ↔
      ∀ k, IsInvertibleLabel N dual one k → charge S d k i = charge S d k j := by
  constructor
  · intro h1 k hk
    exact congrArg Units.val (DFunLike.congr_fun h1 (⟨k, hk⟩ : h.Inv))
  · intro h1
    ext a
    rw [coe_chargeHom, coe_chargeHom]
    exact h1 a.1 a.2

/-- A label has trivial charges exactly when its charge with respect to every invertible label
is `1`. -/
theorem chargeHom_eq_one_iff (h : IsCongruenceData N dual one S d θ D γ) (i : I) :
    h.chargeHom i = 1 ↔ ∀ k, IsInvertibleLabel N dual one k → charge S d k i = 1 := by
  rw [← h.chargeHom_one, h.chargeHom_eq_iff]
  simp only [h.charge_one_right]

/-- The charges of the product of an invertible label and a label. -/
theorem chargeHom_mulLabel (h : IsCongruenceData N dual one S d θ D γ) {g : I}
    (hg : IsInvertibleLabel N dual one g) (i : I) :
    h.chargeHom (mulLabel N g i) = h.chargeHom g * h.chargeHom i :=
  h.chargeHom_smul ⟨g, hg⟩ i

/-- If the number of invertible labels is prime and some invertible label other than the unit
label has trivial charges, all invertible labels have trivial charges. -/
theorem chargeHom_eq_one_of_prime_natCard (h : IsCongruenceData N dual one S d θ D γ)
    (hprime : (Nat.card h.Inv).Prime) {g : I} (hg : IsInvertibleLabel N dual one g)
    (hg1 : g ≠ one) (hc : h.chargeHom g = 1) {k : I} (hk : IsInvertibleLabel N dual one k) :
    h.chargeHom k = 1 := by
  let H : Subgroup h.Inv :=
    { carrier := {a | h.chargeHom a.1 = 1}
      mul_mem' := fun {a b} ha hb =>
        (h.chargeHom_mulLabel a.2 b.1).trans
          ((congrArg₂ (· * ·) ha hb).trans (mul_one (1 : h.Inv →* ℂˣ)))
      one_mem' := h.chargeHom_one
      inv_mem' := fun {a} ha =>
        (h.chargeHom_dual a.1).trans
          ((congrArg (·⁻¹) ha).trans (@inv_one (h.Inv →* ℂˣ) _)) }
  have : Fact (Nat.card h.Inv).Prime := ⟨hprime⟩
  let a : h.Inv := ⟨g, hg⟩
  let b : h.Inv := ⟨k, hk⟩
  have ha : a ∈ H := hc
  rcases H.eq_bot_or_eq_top_of_prime_card with h1 | h1
  · rw [h1, Subgroup.mem_bot] at ha
    exact absurd (congrArg Subtype.val ha) hg1
  · have hb : b ∈ H := h1 ▸ Subgroup.mem_top b
    exact hb

/-! ### Counting labels and Frobenius–Perron dimensions -/

/-- There are at least two invertible labels when some invertible label is not the unit
label. -/
theorem two_le_natCard_inv (h : IsCongruenceData N dual one S d θ D γ) {g : I}
    (hg : IsInvertibleLabel N dual one g) (hg1 : g ≠ one) : 2 ≤ Nat.card h.Inv := by
  have : Nontrivial h.Inv := ⟨⟨⟨g, hg⟩, 1, fun e => hg1 (congrArg Subtype.val e)⟩⟩
  exact Finite.one_lt_card_iff_nontrivial.mpr this

open Classical in
/-- The numbers of invertible and of non-invertible labels add up to the number of labels. -/
theorem natCard_inv_add_card (h : IsCongruenceData N dual one S d θ D γ) :
    Nat.card h.Inv + #{i | ¬ IsInvertibleLabel N dual one i} = Fintype.card I := by
  rw [← card_univ, ← card_filter_add_card_filter_not (s := univ) (IsInvertibleLabel N dual one)]
  congr 1
  exact Nat.subtype_card _ fun i => by simp

open Classical in
/-- The sum of the squares of the Frobenius–Perron dimensions over a set of labels with the
same charges is at most the sum over all labels with trivial charges. -/
theorem sum_fpdim_sq_le (h : IsCongruenceData N dual one S d θ D γ) (s : Finset I)
    (φ : h.Inv →* ℂˣ) (hs : ∀ i ∈ s, h.chargeHom i = φ) :
    ∑ i ∈ s, h.fpdim i ^ 2 ≤ ∑ i with h.chargeHom i = 1, h.fpdim i ^ 2 := by
  rw [← h.sum_fpdim_sq_chargeHom_eq φ 1]
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_filter.mpr ⟨mem_univ i, hs i hi⟩)
    fun i _ _ => sq_nonneg _

open Classical in
/-- The number of invertible labels times the sum of the squares of the Frobenius–Perron
dimensions of the labels with trivial charges is that number plus the sum over the labels that
are not invertible. -/
theorem natCard_inv_mul_sum_fpdim_sq (h : IsCongruenceData N dual one S d θ D γ) :
    (Nat.card h.Inv : ℝ) * ∑ i with h.chargeHom i = 1, h.fpdim i ^ 2 =
      Nat.card h.Inv + ∑ i with ¬ IsInvertibleLabel N dual one i, h.fpdim i ^ 2 := by
  have h1 : ∑ i with IsInvertibleLabel N dual one i, h.fpdim i ^ 2 = (Nat.card h.Inv : ℝ) := by
    rw [sum_congr rfl fun i hi => by
      rw [(h.isInvertibleLabel_iff_fpdim_eq_one i).mp (mem_filter.mp hi).2, one_pow],
      sum_const, nsmul_eq_mul, mul_one]
    congr 1
    exact (Nat.subtype_card _ fun i => by simp).symm
  rw [h.card_mul_sum_fpdim_sq 1,
    ← sum_filter_add_sum_filter_not univ (IsInvertibleLabel N dual one), h1]

open Classical in
/-- If an invertible label other than the unit label has trivial charges, the sum of the
squares of the Frobenius–Perron dimensions of the labels with trivial charges is at least
`2`. -/
theorem two_le_sum_fpdim_sq (h : IsCongruenceData N dual one S d θ D γ) {g : I}
    (hg1 : g ≠ one) (hc : h.chargeHom g = 1) :
    2 ≤ ∑ i with h.chargeHom i = 1, h.fpdim i ^ 2 := by
  have h1 := h.sum_fpdim_sq_le {one, g} 1 (by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact h.chargeHom_one
    · rw [mem_singleton.mp hi]
      exact hc)
  rw [sum_pair (Ne.symm hg1)] at h1
  nlinarith [h.one_le_fpdim one, h.one_le_fpdim g]

open Classical in
/-- If an invertible label other than the unit label has trivial charges, the number of
invertible labels is at most twice the number of labels that are not invertible. -/
theorem natCard_inv_le_two_mul (h : IsCongruenceData N dual one S d θ D γ) {g : I}
    (hg1 : g ≠ one) (hc : h.chargeHom g = 1) :
    Nat.card h.Inv ≤ 2 * #{i | ¬ IsInvertibleLabel N dual one i} := by
  have h1 := h.natCard_inv_mul_sum_fpdim_sq
  have h2 := h.two_le_sum_fpdim_sq hg1 hc
  have h3 : ∑ i with ¬ IsInvertibleLabel N dual one i, h.fpdim i ^ 2 ≤
      (#{i | ¬ IsInvertibleLabel N dual one i} : ℝ) *
        ∑ i with h.chargeHom i = 1, h.fpdim i ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i _ => ?_
    have h4 := h.sum_fpdim_sq_le {i} (h.chargeHom i) (by simp)
    rwa [sum_singleton] at h4
  by_contra hlt
  have h4 : ((2 * #{i | ¬ IsInvertibleLabel N dual one i} + 1 : ℕ) : ℝ) ≤ Nat.card h.Inv := by
    exact_mod_cast Nat.lt_of_not_le hlt
  push_cast at h4
  have h5 : (0 : ℝ) ≤ #{i | ¬ IsInvertibleLabel N dual one i} := Nat.cast_nonneg _
  nlinarith

/-! ### Two labels that are not invertible -/

/-- If all invertible labels have trivial charges and at most two labels are not invertible,
these two labels have the same charges. -/
theorem chargeHom_eq_of_forall_eq_or_eq (h : IsCongruenceData N dual one S d θ D γ)
    (hall : ∀ k, IsInvertibleLabel N dual one k → h.chargeHom k = 1) {x y : I}
    (hx : ¬ IsInvertibleLabel N dual one x) (hy : ¬ IsInvertibleLabel N dual one y)
    (hxy : ∀ i, ¬ IsInvertibleLabel N dual one i → i = x ∨ i = y) :
    h.chargeHom x = h.chargeHom y := by
  by_contra hne
  have hfix : ∀ k, IsInvertibleLabel N dual one k → N k x x ≠ 0 ∧ N k y y ≠ 0 := by
    intro k hk
    have key : ∀ z, ¬ IsInvertibleLabel N dual one z → ∀ w, h.chargeHom w ≠ h.chargeHom z →
        (mulLabel N k z = z ∨ mulLabel N k z = w) → N k z z ≠ 0 := by
      intro z hz w hw hzw
      have h1 : h.chargeHom (mulLabel N k z) = h.chargeHom z := by
        rw [h.chargeHom_mulLabel hk, hall k hk]
        exact one_mul (M := h.Inv →* ℂˣ) _
      have h2 : mulLabel N k z = z := by
        rcases hzw with h3 | h3
        · exact h3
        · rw [h3] at h1
          exact absurd h1 hw
      have h3 := h.N_mulLabel hk z
      rw [h2] at h3
      rw [h3]
      exact one_ne_zero
    have hninv : ∀ z, ¬ IsInvertibleLabel N dual one z →
        ¬ IsInvertibleLabel N dual one (mulLabel N k z) := by
      intro z hz
      rw [h.isInvertibleLabel_iff_fpdim_eq_one, h.fpdim_mulLabel hk,
        ← h.isInvertibleLabel_iff_fpdim_eq_one]
      exact hz
    exact ⟨key x hx y (Ne.symm hne) (hxy _ (hninv x hx)),
      key y hy x hne ((hxy _ (hninv y hy)).symm)⟩
  refine hne ((h.chargeHom_eq_iff x y).mpr fun k hk => ?_)
  rw [h.charge_eq_of_N_self_ne_zero hk (hfix k hk).1,
    h.charge_eq_of_N_self_ne_zero hk (hfix k hk).2]

open Classical in
/-- Modular data with a prime number of invertible labels, one of them other than the unit
label and with trivial charges, do not have exactly two labels that are not invertible: the
two would have the same charges, so that the squares of their Frobenius–Perron dimensions
would add up to at most `2`. -/
theorem card_ne_two_of_prime_natCard (h : IsCongruenceData N dual one S d θ D γ)
    (hprime : (Nat.card h.Inv).Prime) {g : I} (hg : IsInvertibleLabel N dual one g)
    (hg1 : g ≠ one) (hc : h.chargeHom g = 1) :
    #{i | ¬ IsInvertibleLabel N dual one i} ≠ 2 := by
  intro hn
  obtain ⟨y, z, hyz, hX⟩ := card_eq_two.mp hn
  have hmem : ∀ i, ¬ IsInvertibleLabel N dual one i ↔ i = y ∨ i = z := fun i => by
    have h1 : i ∈ ({i | ¬ IsInvertibleLabel N dual one i} : Finset I) ↔
        i ∈ ({y, z} : Finset I) := by
      rw [hX]
    simpa using h1
  have hy : ¬ IsInvertibleLabel N dual one y := (hmem y).mpr (Or.inl rfl)
  have hz : ¬ IsInvertibleLabel N dual one z := (hmem z).mpr (Or.inr rfl)
  have heq : h.chargeHom y = h.chargeHom z :=
    h.chargeHom_eq_of_forall_eq_or_eq
      (fun k hk => h.chargeHom_eq_one_of_prime_natCard hprime hg hg1 hc hk)
      hy hz fun i hi => (hmem i).mp hi
  have h1 := h.sum_fpdim_sq_le {y, z} (h.chargeHom z) (by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact heq
    · rw [mem_singleton.mp hi])
  have h2 := h.natCard_inv_mul_sum_fpdim_sq
  rw [hX, sum_pair hyz] at h2
  rw [sum_pair hyz] at h1
  have h3 := h.two_le_sum_fpdim_sq hg1 hc
  have h4 : (2 : ℝ) ≤ Nat.card h.Inv := by exact_mod_cast hprime.two_le
  have hfy : 1 < h.fpdim y := lt_of_le_of_ne (h.one_le_fpdim y) fun e =>
    hy ((h.isInvertibleLabel_iff_fpdim_eq_one y).mpr e.symm)
  have hfz : 1 < h.fpdim z := lt_of_le_of_ne (h.one_le_fpdim z) fun e =>
    hz ((h.isInvertibleLabel_iff_fpdim_eq_one z).mpr e.symm)
  nlinarith

end IsCongruenceData

end ModularData
