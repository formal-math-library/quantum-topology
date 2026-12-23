/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Norm.Basic

/-!
# Forms of degree `p` spanned by two families of products of linear forms

On the first homology modulo a prime `p` of a closed surface, with coordinates `x (inl i)`,
`x (inr i)` of the handles, two families of products of `p` linear forms come from
homomorphisms of the surface group to free groups: products of the forms `aᵢ + sᵢ bᵢ`, and
products of the two forms `aᵢ + bⱼ`, `bᵢ + aⱼ + k bⱼ` of two handles. Their span contains every
form of degree `p`, in particular a norm form of the field with `p ^ p` elements, which has no
zero but the origin when `2 g ≤ p`.

## Main result

* `Surface.FiniteOrderSimple.exists_form_ne_zero`.
-/

noncomputable section

namespace Surface.FiniteOrderSimple

variable {g p : ℕ}

/-- The coordinates of a class modulo `p`. -/
abbrev Coord (g p : ℕ) : Type := Fin g ⊕ Fin g → ZMod p

/-- The product of the forms `aᵢ + sᵢ bᵢ` along the word `w`. -/
def diagForm (s : Fin g → ZMod p) (w : Fin p → Fin g) (X : Coord g p) : ZMod p :=
  ∏ r, (X (Sum.inl (w r)) + s (w r) * X (Sum.inr (w r)))

/-- The product of the forms `aᵢ + bⱼ` and `bᵢ + aⱼ + k bⱼ` along the word `w`. -/
def pairForm (i j : Fin g) (k : ZMod p) (w : Fin p → Bool) (X : Coord g p) : ZMod p :=
  ∏ r, bif w r then X (Sum.inl i) + X (Sum.inr j)
    else X (Sum.inr i) + X (Sum.inl j) + k * X (Sum.inr j)

/-- The span of the two families. -/
def formSpan (g p : ℕ) : Submodule (ZMod p) (Coord g p → ZMod p) :=
  Submodule.span (ZMod p)
    ({F | ∃ s w, diagForm s w = F} ∪ {F | ∃ i j k w, i ≠ j ∧ pairForm i j k w = F})

/-- A diagonal product lies in the span. -/
theorem diagForm_mem (s : Fin g → ZMod p) (w : Fin p → Fin g) :
    diagForm s w ∈ formSpan g p :=
  Submodule.subset_span (Or.inl ⟨s, w, rfl⟩)

/-- A product of two handles lies in the span. -/
theorem pairForm_mem {i j : Fin g} (hij : i ≠ j) (k : ZMod p) (w : Fin p → Bool) :
    pairForm i j k w ∈ formSpan g p :=
  Submodule.subset_span (Or.inr ⟨i, j, k, w, hij, rfl⟩)

variable [Fact p.Prime]

/-- The weights that extract the coefficient of `s ^ k` from a polynomial in `s` of degree less
than `p`. -/
def extract (k : ℕ) (s : ZMod p) : ZMod p :=
  if k = 0 then (if s = 0 then 1 else 0) else -s ^ (p - 1 - k)

/-- A power sum over the prime field is `-1` at the exponent `p - 1` and vanishes below it and
at the exponents between it and its double. -/
theorem sum_pow_eq {e : ℕ} (he : e < 2 * (p - 1)) :
    ∑ s : ZMod p, s ^ e = if e = p - 1 then -1 else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  split_ifs with h
  · subst h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow (by omega), zero_add,
      Finset.sum_congr rfl fun s hs => ZMod.pow_card_sub_one_eq_one (Finset.ne_of_mem_erase hs)]
    simp [Nat.cast_sub (by omega : 1 ≤ p)]
  · rcases lt_or_gt_of_ne h with h | h
    · exact FiniteField.sum_pow_lt_card_sub_one _ _ (by simpa using h)
    · obtain ⟨e', rfl⟩ : ∃ e', e = e' + (p - 1) := ⟨e - (p - 1), by omega⟩
      have he' : 0 < e' := by omega
      rw [Finset.sum_congr rfl fun s _ => show s ^ (e' + (p - 1)) = s ^ e' by
        by_cases hs : s = 0
        · subst hs; rw [zero_pow (by omega), zero_pow (by omega)]
        · rw [pow_add, ZMod.pow_card_sub_one_eq_one hs, mul_one]]
      exact FiniteField.sum_pow_lt_card_sub_one _ _ (by simp; omega)

/-- The weights extract the coefficient. -/
theorem sum_extract {k d : ℕ} (hkd : k ≤ d) (hd : k = 0 ∨ d < p) (a b : ZMod p) :
    ∑ s : ZMod p, extract k s * (a + s * b) ^ d = (d.choose k : ZMod p) * a ^ (d - k) * b ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [extract]
  · have hd' : d < p := hd.resolve_left hk.ne'
    simp only [extract, if_neg hk.ne']
    simp_rw [add_comm a, add_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single k]
    · have : ∀ s : ZMod p, -s ^ (p - 1 - k) * ((s * b) ^ k * a ^ (d - k) * (d.choose k : ZMod p)) =
          -(s ^ (p - 1) * ((d.choose k : ZMod p) * a ^ (d - k) * b ^ k)) := fun s => by
        rw [← Nat.sub_add_cancel (show k ≤ p - 1 by omega), pow_add, Nat.add_sub_cancel]
        ring
      rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_neg_distrib, ← Finset.sum_mul,
        sum_pow_eq (by omega), if_pos rfl]
      ring
    · intro n hn hne
      rw [Finset.mem_range] at hn
      have : ∀ s : ZMod p, -s ^ (p - 1 - k) * ((s * b) ^ n * a ^ (d - n) * (d.choose n : ZMod p)) =
          -(s ^ (p - 1 - k + n) * (b ^ n * a ^ (d - n) * (d.choose n : ZMod p))) := fun s => by
        rw [pow_add]; ring
      rw [Finset.sum_congr rfl fun s _ => this s, Finset.sum_neg_distrib, ← Finset.sum_mul,
        sum_pow_eq (by omega), if_neg (by omega), zero_mul, neg_zero]
    · intro h
      simp only [Finset.mem_range] at h
      omega

/-- A binomial coefficient below `p` is not zero modulo `p`. -/
theorem choose_ne_zero {k d : ℕ} (hkd : k ≤ d) (hd : d < p) : (d.choose k : ZMod p) ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have h' : p ∣ d.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hkd, mul_assoc]
    exact h.mul_right _
  exact absurd ((Nat.Prime.dvd_factorial hp).1 h') (by omega)

/-- A monomial of degree `p` of degree less than `p` in every handle lies in the span. -/
theorem monomial_mem_of_lt (e : Fin g ⊕ Fin g → ℕ) (he : ∑ i, e i = p)
    (hlt : ∀ i : Fin g, e (Sum.inl i) + e (Sum.inr i) < p) :
    (fun X : Coord g p => ∏ i, X i ^ e i) ∈ formSpan g p := by
  classical
  set d : Fin g → ℕ := fun i => e (Sum.inl i) + e (Sum.inr i) with hd
  have hsum : ∑ i, d i = p := by
    rw [Finset.sum_add_distrib, ← Fintype.sum_sum_type]; exact he
  obtain ⟨σ⟩ : Nonempty (Fin p ≃ Σ i, Fin (d i)) :=
    ⟨(Fintype.equivFinOfCardEq (by simp [hsum])).symm⟩
  let w : Fin p → Fin g := fun r => (σ r).1
  have hw : ∀ (s : Fin g → ZMod p) (X : Coord g p),
      diagForm s w X = ∏ i, (X (Sum.inl i) + s i * X (Sum.inr i)) ^ d i := fun s X => by
    rw [diagForm, σ.prod_comp (fun q => X (Sum.inl q.1) + s q.1 * X (Sum.inr q.1)),
      Fintype.prod_sigma]
    simp
  have hcomb : (fun X : Coord g p => (∏ i, ((d i).choose (e (Sum.inr i)) : ZMod p)) •
      ∏ i, X i ^ e i) =
      ∑ s : Fin g → ZMod p, (∏ i, extract (e (Sum.inr i)) (s i)) • diagForm s w := by
    funext X
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hw, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (f := fun i s => extract (e (Sum.inr i)) s *
      (X (Sum.inl i) + s * X (Sum.inr i)) ^ d i), Fintype.prod_sum_type, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sum_extract (show e (Sum.inr i) ≤ d i by simp [hd]) (Or.inr (hlt i)), hd,
      Nat.add_sub_cancel, mul_assoc]
  have hne : (∏ i, ((d i).choose (e (Sum.inr i)) : ZMod p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => choose_ne_zero (by simp [hd]) (hlt i)
  refine ((formSpan g p).smul_mem_iff hne).1 ?_
  show (fun X : Coord g p => (∏ i, ((d i).choose (e (Sum.inr i)) : ZMod p)) •
    ∏ i, X i ^ e i) ∈ _
  rw [hcomb]
  exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (diagForm_mem s w)

/-- A monomial that mixes two handles lies in the span. -/
theorem mixed_mem {i j : Fin g} (hij : i ≠ j) {A B C D : ℕ} (h : A + B + C + D = p)
    (hi : 1 ≤ A + B) (hj : 1 ≤ C + D) :
    (fun X : Coord g p => X (Sum.inl i) ^ A * X (Sum.inr i) ^ B * X (Sum.inl j) ^ C *
      X (Sum.inr j) ^ D) ∈ formSpan g p := by
  classical
  let e : Fin g ⊕ Fin g → ℕ :=
    Pi.single (Sum.inl i) A + Pi.single (Sum.inr i) B + Pi.single (Sum.inl j) C +
      Pi.single (Sum.inr j) D
  have hmem := monomial_mem_of_lt (p := p) e
    (by simp [e, Finset.sum_add_distrib, h]) fun l => by
      by_cases hli : l = i
      · subst hli; simp [e, hij]; omega
      · by_cases hlj : l = j
        · subst hlj; simp [e, hij.symm]; omega
        · simp [e, hli, hlj]; omega
  have hpow : ∀ (X : Coord g p) (a : Fin g ⊕ Fin g) (n : ℕ),
      ∏ l, X l ^ (Pi.single a n : Fin g ⊕ Fin g → ℕ) l = X a ^ n := fun X a n => by
    rw [Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp
  convert hmem using 1
  funext X
  simp only [e, Pi.add_apply, pow_add, Finset.prod_mul_distrib, hpow]

/-- The product of powers of the two forms of two handles lies in the span. -/
theorem pairPow_mem {i j : Fin g} (hij : i ≠ j) (k : ZMod p) {α β : ℕ} (h : α + β = p) :
    (fun X : Coord g p => (X (Sum.inl i) + X (Sum.inr j)) ^ α *
      (X (Sum.inr i) + X (Sum.inl j) + k * X (Sum.inr j)) ^ β) ∈ formSpan g p := by
  classical
  subst h
  convert pairForm_mem hij k (fun r => decide (r.1 < α)) using 1
  funext X
  simp only [pairForm, Fin.prod_univ_add, Fin.val_castAdd, Fin.is_lt, decide_true,
    cond_true, Fin.val_natAdd, add_lt_iff_neg_left, not_lt_zero, decide_false, cond_false,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A monomial of one handle in which `b` occurs at least twice lies in the span. -/
theorem pure_mem_of_two_le (hg : 2 ≤ g) (j : Fin g) {e : ℕ} (he2 : 2 ≤ e) (hep : e ≤ p) :
    (fun X : Coord g p => X (Sum.inl j) ^ (p - e) * X (Sum.inr j) ^ e) ∈ formSpan g p := by
  classical
  obtain ⟨i, hij⟩ : ∃ i : Fin g, i ≠ j := by
    have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
    exact exists_ne j
  set α := e - 1 with hα
  set γ := p - e with hγ
  have hmem : (fun X : Coord g p => (X (Sum.inl i) + X (Sum.inr j)) ^ α *
      (((γ + 1).choose 1 : ℕ) * (X (Sum.inr i) + X (Sum.inl j)) ^ γ * X (Sum.inr j))) ∈
      formSpan g p := by
    have : (fun X : Coord g p => (X (Sum.inl i) + X (Sum.inr j)) ^ α *
        (((γ + 1).choose 1 : ℕ) * (X (Sum.inr i) + X (Sum.inl j)) ^ γ * X (Sum.inr j))) =
        ∑ k : ZMod p, extract 1 k • fun X : Coord g p => (X (Sum.inl i) + X (Sum.inr j)) ^ α *
          (X (Sum.inr i) + X (Sum.inl j) + k * X (Sum.inr j)) ^ (γ + 1) := by
      funext X
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (extract 1 _), ← Finset.mul_sum]
      rw [sum_extract (by omega) (Or.inr (by omega))]
      simp
    rw [this]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (pairPow_mem hij k (by omega))
  -- the only term of the expansion that does not mix the handles is the monomial sought
  let t : ℕ → ℕ → Coord g p → ZMod p := fun u v X =>
    ((α.choose u * γ.choose v : ℕ) : ZMod p) * (X (Sum.inl i) ^ u * X (Sum.inr i) ^ v *
      X (Sum.inl j) ^ (γ - v) * X (Sum.inr j) ^ (α - u + 1))
  have hexp : (fun X : Coord g p => (X (Sum.inl i) + X (Sum.inr j)) ^ α *
      (((γ + 1).choose 1 : ℕ) * (X (Sum.inr i) + X (Sum.inl j)) ^ γ * X (Sum.inr j))) =
      ((γ + 1 : ℕ) : ZMod p) •
        ∑ q ∈ Finset.range (α + 1) ×ˢ Finset.range (γ + 1), t q.1 q.2 := by
    funext X
    simp only [Pi.smul_apply, Finset.sum_apply, Finset.sum_product, Nat.choose_one_right,
      smul_eq_mul, add_pow, Finset.sum_mul, Finset.mul_sum, t]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by push_cast; ring
  rw [hexp] at hmem
  have hne : ((γ + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  rw [(formSpan g p).smul_mem_iff hne] at hmem
  have h00 : ((0 : ℕ), (0 : ℕ)) ∈ Finset.range (α + 1) ×ˢ Finset.range (γ + 1) := by simp
  rw [← Finset.add_sum_erase _ _ h00] at hmem
  have hrest : ∑ q ∈ (Finset.range (α + 1) ×ˢ Finset.range (γ + 1)).erase (0, 0), t q.1 q.2 ∈
      formSpan g p := by
    refine Submodule.sum_mem _ fun q hq => ?_
    simp only [Finset.mem_erase, Finset.mem_product, Finset.mem_range, ne_eq] at hq
    refine Submodule.smul_mem _ ((α.choose q.1 * γ.choose q.2 : ℕ) : ZMod p) ?_
    refine mixed_mem hij (by omega) ?_ (by omega)
    rcases q with ⟨u, v⟩
    simp only [Prod.mk.injEq] at hq ⊢
    omega
  have := (Submodule.add_mem_iff_left _ hrest).1 hmem
  convert this using 1
  funext X
  have hαe : α + 1 = e := by omega
  simp [t, hαe]

/-- Every monomial of one handle of degree `p` lies in the span. -/
theorem pure_mem (hg : 2 ≤ g) (hp : 3 ≤ p) (j : Fin g) {e : ℕ} (hep : e ≤ p) :
    (fun X : Coord g p => X (Sum.inl j) ^ (p - e) * X (Sum.inr j) ^ e) ∈ formSpan g p := by
  classical
  obtain ⟨i, hij⟩ : ∃ i : Fin g, i ≠ j := by
    have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
    exact exists_ne j
  match e with
  | e + 2 => exact pure_mem_of_two_le hg j (by omega) hep
  | 0 =>
    have h1 := pairPow_mem hij (0 : ZMod p) (zero_add p)
    have h2 := pure_mem_of_two_le hg i (le_trans (by norm_num) hp) (le_refl p)
    convert Submodule.sub_mem _ h1 h2 using 1
    funext X
    simp [add_pow_char]
  | 1 =>
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    have h1 := pairPow_mem hij (0 : ZMod (m + 1)) (Nat.add_comm 1 m)
    let t : ℕ → ℕ → Coord g (m + 1) → ZMod (m + 1) := fun u v X => (m.choose v : ZMod (m + 1)) *
      (X (Sum.inl i) ^ u * X (Sum.inr i) ^ v * X (Sum.inl j) ^ (m - v) * X (Sum.inr j) ^ (1 - u))
    have hexp : (fun X : Coord g (m + 1) => (X (Sum.inl i) + X (Sum.inr j)) ^ 1 *
        (X (Sum.inr i) + X (Sum.inl j) + 0 * X (Sum.inr j)) ^ m) =
        ∑ q ∈ Finset.range 2 ×ˢ Finset.range (m + 1), t q.1 q.2 := by
      funext X
      simp only [Finset.sum_apply, Finset.sum_product, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add, zero_mul, add_zero, pow_one, add_pow,
        add_mul, Finset.sum_add_distrib, t]
      simp [mul_add, Finset.mul_sum]
      ring_nf
    rw [hexp] at h1
    have hrest : ∑ q ∈ (Finset.range 2 ×ˢ Finset.range (m + 1)).erase (0, 0), t q.1 q.2 ∈
        formSpan g (m + 1) := by
      refine Submodule.sum_mem _ fun q hq => ?_
      simp only [Finset.mem_erase, Finset.mem_product, Finset.mem_range, ne_eq] at hq
      rcases q with ⟨u, v⟩
      simp only [Prod.mk.injEq] at hq
      refine Submodule.smul_mem _ (m.choose v : ZMod (m + 1)) ?_
      by_cases hc : u = 1 ∧ v = m
      · obtain ⟨hu, hv⟩ := hc
        have := pure_mem_of_two_le hg i (e := m) (p := m + 1) (by omega) (by omega)
        convert this using 1
        funext X
        simp [hu, hv]
      · exact mixed_mem hij (by omega) (by omega) (by omega)
    have h00 : ((0 : ℕ), (0 : ℕ)) ∈ Finset.range 2 ×ˢ Finset.range (m + 1) := by simp
    rw [← Finset.add_sum_erase _ _ h00] at h1
    convert (Submodule.add_mem_iff_left _ hrest).1 h1 using 1
    funext X
    simp [t]

/-- Every monomial of degree `p` lies in the span. -/
theorem monomial_mem (hg : 2 ≤ g) (hp : 3 ≤ p) (e : Fin g ⊕ Fin g → ℕ) (he : ∑ i, e i = p) :
    (fun X : Coord g p => ∏ i, X i ^ e i) ∈ formSpan g p := by
  classical
  by_cases h : ∀ i : Fin g, e (Sum.inl i) + e (Sum.inr i) < p
  · exact monomial_mem_of_lt e he h
  · push Not at h
    obtain ⟨j, hj⟩ := h
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at he
    have hzero : ∀ l, l ≠ j → e (Sum.inl l) = 0 ∧ e (Sum.inr l) = 0 := fun l hl => by
      have := Finset.sum_eq_zero_iff.1 (show (Finset.univ.erase j).sum
        (fun x => e (Sum.inl x) + e (Sum.inr x)) = 0 by omega) l (by simp [hl])
      omega
    have := pure_mem (g := g) hg hp j (e := e (Sum.inr j)) (by omega)
    convert this using 1
    funext X
    rw [Fintype.prod_sum_type, Finset.prod_eq_single j (fun l _ hl => by simp [(hzero l hl).1])
      (by simp), Finset.prod_eq_single j (fun l _ hl => by simp [(hzero l hl).2]) (by simp)]
    rw [show p - e (Sum.inr j) = e (Sum.inl j) by omega]

/-- **A form of degree `p` in the span without zeros but the origin.** -/
theorem exists_form_ne_zero (hg : 2 ≤ g) (hgp : 2 * g ≤ p) :
    ∃ F ∈ formSpan g p, ∀ X : Coord g p, X ≠ 0 → F X ≠ 0 := by
  classical
  have hp : 3 ≤ p := by omega
  let F := GaloisField p p
  have hfin : Module.finrank (ZMod p) F = p := GaloisField.finrank p (by omega)
  let bas := Module.finBasisOfFinrankEq (ZMod p) F hfin
  obtain ⟨ι⟩ : Nonempty (Fin g ⊕ Fin g ↪ Fin p) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  let A : Fin g ⊕ Fin g → Matrix (Fin p) (Fin p) (ZMod p) :=
    fun i => Algebra.leftMulMatrix bas (bas (ι i))
  refine ⟨fun X => (∑ i, X i • A i).det, ?_, fun X hX => ?_⟩
  · have hdet : (fun X : Coord g p => (∑ i, X i • A i).det) =
        ∑ σ : Equiv.Perm (Fin p), ∑ m : Fin p → Fin g ⊕ Fin g,
          (((Equiv.Perm.sign σ : ℤ) : ZMod p) * ∏ r, A (m r) (σ r) r) •
            fun X : Coord g p => ∏ i, X i ^ (Finset.univ.filter fun r => m r = i).card := by
      funext X
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.det_apply', Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.prod_mul_distrib]
      rw [← Finset.prod_fiberwise_of_maps_to' (g := m) (s := Finset.univ) (t := Finset.univ)
        (fun r _ => Finset.mem_univ _) (fun i => X i)]
      simp only [Finset.prod_const]
      ring
    rw [hdet]
    refine Submodule.sum_mem _ fun σ _ => Submodule.sum_mem _ fun m _ =>
      Submodule.smul_mem _ _ (monomial_mem hg hp _ ?_)
    exact (Finset.card_eq_sum_card_fiberwise (fun r _ => Finset.mem_univ (m r))).symm.trans
      (Finset.card_fin p)
  · let u : F := ∑ i, X i • bas (ι i)
    have hu : u ≠ 0 := fun hu => hX (funext fun i =>
      (Fintype.linearIndependent_iff.1 (bas.linearIndependent.comp ι ι.injective) X hu i))
    have hA : (∑ i, X i • A i) = Algebra.leftMulMatrix bas u := by simp [A, u]
    show (∑ i, X i • A i).det ≠ 0
    rw [hA, ← Algebra.norm_eq_matrix_det]
    exact Algebra.norm_ne_zero_iff.2 hu

end Surface.FiniteOrderSimple
