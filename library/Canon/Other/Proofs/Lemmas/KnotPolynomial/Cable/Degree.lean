import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesDegree
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Degrees of the partial sums in a cabling formula

The cabling formula writes the coloured Jones polynomials of a cable, colour by colour of one
parity, as partial sums of a fixed series of Laurent polynomials. If the degrees of the summands
eventually increase strictly, the degree of a partial sum is that of its last summand. If they
eventually decrease strictly, it is eventually constant, or it is always that of the next summand,
the series then cancelling in every degree. The extreme degrees of a quadratic series are read off
from this, with no assumption on its small terms.

## Main results

* `Canon.CableDegree.eventually_hasDegree_succ`, `Canon.CableDegree.eventually_hasDegree_or`
* `Canon.CableDegree.exists_branch`: the branches of the degree of a cable
-/

noncomputable section

namespace Canon.CableDegree

open LaurentPolynomial Filter Finset

/-- The Laurent polynomial is non-zero and `d` is its highest exponent. -/
def HasDegree (f : ℤ[T;T⁻¹]) (d : ℤ) : Prop := ∃ a, a ≠ 0 ∧ HasTopTerm f d a

/-- A non-zero Laurent polynomial has the degree `degree`. -/
theorem hasDegree_of_ne_zero {f : ℤ[T;T⁻¹]} (hf : f ≠ 0) : HasDegree f (f.degree.unbotD 0) :=
  exists_hasTopTerm_of_ne_zero hf

/-- The degree is unique. -/
theorem HasDegree.eq {f : ℤ[T;T⁻¹]} {d : ℤ} (h : HasDegree f d) :
    f ≠ 0 ∧ f.degree.unbotD 0 = d := by
  obtain ⟨a, ha, hf⟩ := h
  exact ⟨hf.ne_zero ha, by rw [hf.degree_eq ha, WithBot.unbotD_coe]⟩

/-- Adding terms of lower degree keeps the degree. -/
theorem HasDegree.add {f g : ℤ[T;T⁻¹]} {d : ℤ} (hf : HasDegree f d)
    (hg : ∀ e, d ≤ e → g.coeff e = 0) : HasDegree (f + g) d := by
  obtain ⟨a, ha, h⟩ := hf
  refine ⟨a + 0, by simpa using ha, h.add ⟨fun e he => hg e he.le, hg d le_rfl⟩⟩

/-- A sign does not change the degree. -/
theorem HasDegree.neg {f : ℤ[T;T⁻¹]} {d : ℤ} (hf : HasDegree f d) : HasDegree (-f) d := by
  obtain ⟨a, ha, h⟩ := hf
  exact ⟨-a, neg_ne_zero.2 ha, h.neg⟩

/-- Multiplying by a monomial shifts the degree. -/
theorem HasDegree.monomial_mul {f : ℤ[T;T⁻¹]} {d : ℤ} (hf : HasDegree f d) {u : ℤ} (hu : u ≠ 0)
    (e : ℤ) : HasDegree (C u * T e * f) (e + d) := by
  obtain ⟨a, ha, h⟩ := hf
  exact ⟨u * a, mul_ne_zero hu ha, (hasTopTerm_C_mul_T u e).mul h⟩

variable {S δ : ℕ → ℤ[T;T⁻¹]} {F : ℕ → ℤ} {N : ℕ}

/-- Partial sums of terms whose degrees increase strictly have the degree of the last term. -/
theorem eventually_hasDegree_succ (hS : ∀ t, S (t + 1) = S t + δ t)
    (hδ : ∀ t, N ≤ t → HasDegree (δ t) (F t)) (hF : ∀ t, N ≤ t → F t < F (t + 1)) :
    ∀ᶠ t in atTop, HasDegree (S (t + 1)) (F t) := by
  obtain ⟨d, hd⟩ : ∃ d : ℤ, ∀ e, d < e → (S N).coeff e = 0 := by
    by_cases h : S N = 0
    · exact ⟨0, fun e _ => by simp [h]⟩
    · obtain ⟨a, -, ha⟩ := hasDegree_of_ne_zero h
      exact ⟨_, ha.1⟩
  have hlow : ∀ k e, d < e → F (N + k) ≤ e → (S (N + k)).coeff e = 0 := by
    intro k
    induction k with
    | zero => exact fun e he _ => hd e he
    | succ k ih =>
      intro e he hk
      have := hF (N + k) (Nat.le_add_right _ _)
      obtain ⟨a, -, ha⟩ := hδ (N + k) (Nat.le_add_right _ _)
      rw [← add_assoc, hS, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        ih e he (by rw [← add_assoc] at hk; omega), ha.1 e (by rw [← add_assoc] at hk; omega),
        add_zero]
  have hgrow : ∀ k : ℕ, F N + k ≤ F (N + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hF (N + k) (Nat.le_add_right _ _)
      rw [← add_assoc]
      push_cast
      omega
  refine eventually_atTop.2 ⟨N + (d - F N + 1).toNat, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = N + k := ⟨t - N, by omega⟩
  have := hgrow k
  rw [hS, add_comm]
  exact (hδ _ (Nat.le_add_right _ _)).add fun e he => hlow k e (by omega) he

/-- Partial sums of terms whose degrees decrease strictly have either eventually one degree or
the degree of the next term. -/
theorem eventually_hasDegree_or (hS : ∀ t, S (t + 1) = S t + δ t)
    (hδ : ∀ t, N ≤ t → HasDegree (δ t) (F t)) (hF : ∀ t, N ≤ t → F (t + 1) < F t) :
    (∃ D, ∀ᶠ t in atTop, HasDegree (S t) D) ∨ ∀ᶠ t in atTop, HasDegree (S t) (F t) := by
  by_cases h : ∃ t, N ≤ t ∧ ∃ D, F t < D ∧ HasDegree (S t) D
  · obtain ⟨t₀, ht₀, D, hD, hS₀⟩ := h
    refine .inl ⟨D, eventually_atTop.2 ⟨t₀, fun t ht => ?_⟩⟩
    suffices ∀ k, F (t₀ + k) < D ∧ HasDegree (S (t₀ + k)) D by
      obtain ⟨k, rfl⟩ : ∃ k, t = t₀ + k := ⟨t - t₀, by omega⟩
      exact (this k).2
    intro k
    induction k with
    | zero => exact ⟨hD, hS₀⟩
    | succ k ih =>
      have := hF (t₀ + k) (by omega)
      obtain ⟨a, -, ha⟩ := hδ (t₀ + k) (by omega)
      exact ⟨by rw [← add_assoc]; omega,
        by rw [← add_assoc, hS]; exact ih.2.add fun e he => ha.1 e (by omega)⟩
  · push Not at h
    refine .inr (eventually_atTop.2 ⟨N, fun t ht => ?_⟩)
    have hlow : ∀ e, F t ≤ e → (S (t + 1)).coeff e = 0 := by
      intro e he
      by_cases h0 : S (t + 1) = 0
      · simp [h0]
      · obtain ⟨a, ha, hd⟩ := hasDegree_of_ne_zero h0
        have := hF t ht
        refine hd.1 e ?_
        by_contra hne
        exact h (t + 1) (by omega) _ (by omega) ⟨a, ha, hd⟩
    rw [show S t = -δ t + S (t + 1) by rw [hS]; abel]
    exact (hδ t ht).neg.add hlow

/-- A linear function with positive slope, or a positive constant, is eventually positive on the
naturals. -/
theorem eventually_linear_pos {a b : ℚ} (h : 0 < a ∨ a = 0 ∧ 0 < b) :
    ∀ᶠ t : ℕ in atTop, 0 < a * t + b := by
  rcases h with ha | ⟨rfl, hb⟩
  swap
  · exact Eventually.of_forall fun t => by simpa using hb
  obtain ⟨k, hk⟩ := exists_nat_gt (-b / a)
  rw [div_lt_iff₀ ha] at hk
  refine eventually_atTop.2 ⟨k, fun t ht => ?_⟩
  have : (k : ℚ) ≤ t := Nat.cast_le.2 ht
  nlinarith

/-- The summand with index `j` of the cabling formula with parameters `P` and `q`. -/
def cableTerm (P : ℤ) (q : ℕ) (G : ℤ → ℤ[T;T⁻¹]) (w : ℤ → ℤ) (j : ℤ) : ℤ[T;T⁻¹] :=
  C (w j) * T (P * j * (q * j + 2)) * G (q * j + 1)

/-- The sum in the cabling formula for colour `n`, over the indices `j ≡ n - 1` modulo two with
`|j| < n`. -/
def cableSum (P : ℤ) (q : ℕ) (G : ℤ → ℤ[T;T⁻¹]) (w : ℤ → ℤ) (n : ℕ) : ℤ[T;T⁻¹] :=
  ∑ i ∈ range n, cableTerm P q G w (2 * i - (n - 1))

variable {P : ℤ} {q : ℕ} {G : ℤ → ℤ[T;T⁻¹]} {w : ℤ → ℤ} {α β γ : ℕ → ℚ}

/-- Two more colours add the two new outermost indices. -/
theorem cableSum_add_two (P : ℤ) (q : ℕ) (G : ℤ → ℤ[T;T⁻¹]) (w : ℤ → ℤ) (n : ℕ) :
    cableSum P q G w (n + 2) = cableSum P q G w n +
      (cableTerm P q G w (n + 1) + cableTerm P q G w (-(n + 1))) := by
  rw [cableSum, sum_range_succ, sum_range_succ', cableSum]
  have e : ∀ i ∈ range n, cableTerm P q G w (2 * ((i + 1 : ℕ) : ℤ) - (((n + 2 : ℕ) : ℤ) - 1)) =
      cableTerm P q G w (2 * i - (n - 1)) := fun i _ => congrArg _ (by push_cast; ring)
  rw [sum_congr rfl e,
    show 2 * ((0 : ℕ) : ℤ) - (((n + 2 : ℕ) : ℤ) - 1) = -((n : ℤ) + 1) by push_cast; ring,
    show 2 * ((n + 1 : ℕ) : ℤ) - (((n + 2 : ℕ) : ℤ) - 1) = (n : ℤ) + 1 by push_cast; ring]
  abel

/-- Inverting the variable in a sum of the cabling formula changes the sign of the parameter. -/
theorem invert_cableSum (P : ℤ) (q : ℕ) (G : ℤ → ℤ[T;T⁻¹]) (w : ℤ → ℤ) (n : ℕ) :
    invert (cableSum P q G w n) = cableSum (-P) q (fun m => invert (G m)) w n := by
  simp [cableSum, cableTerm, map_sum]

/-- The values at colours of one parity of a sequence with period two. -/
theorem periodic_two_congr {f : ℕ → ℚ} (hf : Function.Periodic f 2) {m m' : ℕ}
    (h : m % 2 = m' % 2) : f m = f m' := by
  rw [← hf.map_mod_nat m, h, hf.map_mod_nat]

/-- The degree of a cable for colours `r + 2 t` is eventually one quadratic polynomial, of one of
two kinds. -/
theorem exists_branch_parity (hq : 2 ≤ q) (hw : ∀ j, w j ≠ 0) (hG : ∀ m, G (-m) = -G m)
    (hα : Function.Periodic α 2) (hβ : Function.Periodic β 2) (hγ : Function.Periodic γ 2)
    (hdeg : ∀ᶠ m : ℕ in atTop, G m ≠ 0 ∧
      (((G m).degree.unbotD 0 : ℤ) : ℚ) = α m * (m : ℚ) ^ 2 + β m * m + γ m)
    (hs : ∀ m, (P : ℚ) + q * α m ≠ 0 ∨ β m < 0) (r : ℕ) :
    ∃ A B C₀ : ℚ,
      ((A = -(P : ℚ) * q ∧ B = 0) ∨ ∃ m, A = (q : ℚ) ^ 2 * α m ∧
        B = q * β m - 2 * (q - 1) * |(P : ℚ) + q * α m|) ∧
      ∀ᶠ t : ℕ in atTop, ∃ d : ℤ,
        HasDegree (cableSum P q G w (r + 2 * t)) d ∧
        (d : ℚ) - (P : ℚ) * q * (((r + 2 * t : ℕ) : ℚ) ^ 2 - 1) =
          A * ((r + 2 * t : ℕ) : ℚ) ^ 2 + B * (r + 2 * t : ℕ) + C₀ := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 hdeg
  let δ : ℕ → ℤ[T;T⁻¹] := fun t => cableTerm P q G w ((r + 2 * t : ℕ) + 1) +
    cableTerm P q G w (-((r + 2 * t : ℕ) + 1))
  have hS : ∀ t, cableSum P q G w (r + 2 * (t + 1)) = cableSum P q G w (r + 2 * t) + δ t :=
    fun t => cableSum_add_two P q G w (r + 2 * t)
  let m₀ := q * (r + 1) + 1
  let s : ℚ := P + q * α m₀
  let b : ℚ := β m₀
  let i : ℕ → ℚ := fun t => r + 2 * t + 1
  let up : ℕ → ℚ := fun t => q * s * i t ^ 2 + (2 * s + q * b) * i t + (α m₀ + b + γ m₀)
  let down : ℕ → ℚ := fun t => q * s * i t ^ 2 + (-(2 * s) + q * b) * i t + (α m₀ - b + γ m₀)
  have hpair : ∀ t, M + 1 ≤ t → ∃ d d' : ℤ,
      HasDegree (cableTerm P q G w ((r + 2 * t : ℕ) + 1)) d ∧ (d : ℚ) = up t ∧
      HasDegree (cableTerm P q G w (-((r + 2 * t : ℕ) + 1))) d' ∧ (d' : ℚ) = down t := by
    intro t ht
    obtain ⟨k, hk⟩ : ∃ k, q * (r + 2 * t + 1) = k + 1 :=
      ⟨q * (r + 2 * t + 1) - 1, by
        have : 2 * 1 ≤ q * (r + 2 * t + 1) := Nat.mul_le_mul hq (by omega)
        omega⟩
    have hkM : M ≤ k := by
      have : 2 * (r + 2 * t + 1) ≤ q * (r + 2 * t + 1) := Nat.mul_le_mul_right _ hq
      omega
    have hpar : q * (r + 2 * t + 1) % 2 = q * (r + 1) % 2 := by
      rw [show q * (r + 2 * t + 1) = q * (r + 1) + 2 * (q * t) by ring, Nat.add_mul_mod_self_left]
    have hk₁ : (k + 2) % 2 = m₀ % 2 := by simp only [m₀]; omega
    have hk₂ : k % 2 = m₀ % 2 := by simp only [m₀]; omega
    obtain ⟨h₁, e₁⟩ := hM (k + 2) (by omega)
    obtain ⟨h₂, e₂⟩ := hM k hkM
    rw [periodic_two_congr hα hk₁, periodic_two_congr hβ hk₁, periodic_two_congr hγ hk₁] at e₁
    rw [periodic_two_congr hα hk₂, periodic_two_congr hβ hk₂, periodic_two_congr hγ hk₂] at e₂
    have hkZ : (q : ℤ) * ((r + 2 * t : ℕ) + 1) = k + 1 := by exact_mod_cast hk
    have hkQ : (q : ℚ) * i t = k + 1 := by simp only [i]; exact_mod_cast hk
    have t₁ : cableTerm P q G w ((r + 2 * t : ℕ) + 1) =
        C (w ((r + 2 * t : ℕ) + 1)) * T (P * ((r + 2 * t : ℕ) + 1) * ((k : ℤ) + 3)) *
          G ((k + 2 : ℕ) : ℤ) := by
      rw [cableTerm, hkZ]
      push_cast
      ring_nf
    have t₂ : cableTerm P q G w (-((r + 2 * t : ℕ) + 1)) =
        -(C (w (-((r + 2 * t : ℕ) + 1))) * T (P * ((r + 2 * t : ℕ) + 1) * ((k : ℤ) - 1)) *
          G (k : ℤ)) := by
      rw [cableTerm, show (q : ℤ) * -((r + 2 * t : ℕ) + 1) + 1 = -(k : ℤ) by
          linear_combination -hkZ, hG, mul_neg]
      congr 4
      linear_combination (P * ((r + 2 * t : ℕ) + 1)) * hkZ
    refine ⟨_, _, t₁ ▸ (hasDegree_of_ne_zero h₁).monomial_mul (hw _) _, ?_,
      t₂ ▸ ((hasDegree_of_ne_zero h₂).monomial_mul (hw _) _).neg, ?_⟩
    · have hk' : (k : ℚ) = q * i t - 1 := by linarith
      push_cast at e₁ ⊢
      rw [e₁, hk']
      simp only [up, s, b, i]
      ring
    · have hk' : (k : ℚ) = q * i t - 1 := by linarith
      push_cast at e₂ ⊢
      rw [e₂, hk']
      simp only [down, s, b, i]
      ring
  have hq₀ : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  rcases (show (s < 0 ∨ s = 0 ∧ b < 0) ∨ 0 < s by
    rcases lt_trichotomy s 0 with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨h, (hs m₀).resolve_left (not_not.2 h)⟩)
    · exact .inr h) with hneg | hpos
  · have hneg' : s ≤ 0 := hneg.elim le_of_lt fun h => h.1.le
    let c₁ : ℚ := -(8 * q * s)
    let c₀ : ℚ := -(4 * q * s * (r + 2) + 2 * (-(2 * s) + q * b))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (((eventually_linear_pos
      (show 0 < c₁ ∨ c₁ = 0 ∧ 0 < c₀ by
        rcases hneg with h | ⟨h, h'⟩
        · exact .inl (by simp only [c₁]; nlinarith)
        · exact .inr ⟨by simp [c₁, h], by simp only [c₀, h]; nlinarith⟩)).and
      (eventually_linear_pos
      (show 0 < -(8 * s) ∨ -(8 * s) = 0 ∧ 0 < -(4 * s * (r + 1) + 2 * b) by
        rcases hneg with h | ⟨h, h'⟩
        · exact .inl (by linarith)
        · exact .inr ⟨by simp [h], by simp only [h]; linarith⟩))).and
        (eventually_ge_atTop (M + 1)))
    choose d d' hd hdu hd' hdd using hpair
    let F : ℕ → ℤ := fun t => if h : M + 1 ≤ t then d' t h else 0
    have hFQ : ∀ t, N ≤ t → HasDegree (δ t) (F t) ∧ (F t : ℚ) = down t := by
      intro t ht
      have h := (hN t ht).2
      have hlt : d t h < d' t h := by
        rw [← @Int.cast_lt ℚ, hdu, hdd]
        have := (hN t ht).1.2
        simp only [up, down, i]
        nlinarith
      obtain ⟨a, -, ha⟩ := hd t h
      simp only [F, dif_pos h]
      refine ⟨?_, hdd t h⟩
      rw [show δ t = cableTerm P q G w (-((r + 2 * t : ℕ) + 1)) +
        cableTerm P q G w ((r + 2 * t : ℕ) + 1) from add_comm _ _]
      exact (hd' t h).add fun e he => ha.1 e (by omega)
    have hdec : ∀ t, N ≤ t → F (t + 1) < F t := by
      intro t ht
      rw [← @Int.cast_lt ℚ, (hFQ t ht).2, (hFQ (t + 1) (by omega)).2]
      have := (hN t ht).1.1
      simp only [c₁, c₀] at this
      simp only [down, i]
      push_cast
      nlinarith
    rcases eventually_hasDegree_or (S := fun t => cableSum P q G w (r + 2 * t)) hS (fun t ht =>
        (hFQ t ht).1) hdec with ⟨D, hD⟩ | hD
    · refine ⟨-(P : ℚ) * q, 0, (P : ℚ) * q + D, .inl ⟨rfl, rfl⟩, hD.mono fun t ht => ⟨D, ht, ?_⟩⟩
      ring
    · refine ⟨(q : ℚ) ^ 2 * α m₀, q * b - 2 * (q - 1) * |s|,
        P * q + q * s + (-(2 * s) + q * b) + (α m₀ - b + γ m₀), .inr ⟨m₀, rfl, rfl⟩,
        (hD.and (eventually_ge_atTop N)).mono fun t ht => ⟨F t, ht.1, ?_⟩⟩
      rw [(hFQ t ht.2).2, abs_of_nonpos hneg']
      simp only [down, i, s]
      push_cast
      ring
  · have hpos' : 0 < s := hpos
    obtain ⟨N, hN⟩ := eventually_atTop.1 (((eventually_linear_pos
      (b := 4 * q * s * (r + 2) + 2 * (2 * s + q * b))
      (.inl (show (0 : ℚ) < 8 * q * s by positivity))).and (eventually_linear_pos
      (b := 4 * s * (r + 1) + 2 * b) (.inl (show (0 : ℚ) < 8 * s by positivity)))).and
        (eventually_ge_atTop (M + 1)))
    choose d d' hd hdu hd' hdd using hpair
    let F : ℕ → ℤ := fun t => if h : M + 1 ≤ t then d t h else 0
    have hFQ : ∀ t, N ≤ t → HasDegree (δ t) (F t) ∧ (F t : ℚ) = up t := by
      intro t ht
      have h := (hN t ht).2
      have hlt : d' t h < d t h := by
        rw [← @Int.cast_lt ℚ, hdu, hdd]
        have := (hN t ht).1.2
        simp only [up, down, i]
        nlinarith
      obtain ⟨a, -, ha⟩ := hd' t h
      simp only [F, dif_pos h]
      exact ⟨(hd t h).add fun e he => ha.1 e (by omega), hdu t h⟩
    have hinc : ∀ t, N ≤ t → F t < F (t + 1) := by
      intro t ht
      rw [← @Int.cast_lt ℚ, (hFQ t ht).2, (hFQ (t + 1) (by omega)).2]
      have := (hN t ht).1.1
      simp only [up, i]
      push_cast
      nlinarith
    obtain ⟨N', hN'⟩ := eventually_atTop.1 (eventually_hasDegree_succ (S := fun t =>
        cableSum P q G w (r + 2 * t)) hS
      (fun t ht => (hFQ t ht).1) hinc)
    refine ⟨(q : ℚ) ^ 2 * α m₀, q * b - 2 * (q - 1) * |s|,
      P * q + q * s - (2 * s + q * b) + (α m₀ + b + γ m₀), .inr ⟨m₀, rfl, rfl⟩,
      eventually_atTop.2 ⟨max N N' + 1, fun t ht => ?_⟩⟩
    obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    refine ⟨F t, hN' t (by omega), ?_⟩
    rw [(hFQ t (by omega)).2, abs_of_pos hpos']
    simp only [up, i, s]
    push_cast
    ring

/-- The degree of a sequence given by the cabling formula is eventually a quasi-polynomial of
period two, each branch being of one of two kinds. -/
theorem exists_branch (hq : 2 ≤ q) (hw : ∀ j, w j ≠ 0) (hG : ∀ m, G (-m) = -G m)
    (hα : Function.Periodic α 2) (hβ : Function.Periodic β 2) (hγ : Function.Periodic γ 2)
    (hdeg : ∀ᶠ m : ℕ in atTop, G m ≠ 0 ∧
      (((G m).degree.unbotD 0 : ℤ) : ℚ) = α m * (m : ℚ) ^ 2 + β m * m + γ m)
    (hs : ∀ m, (P : ℚ) + q * α m ≠ 0 ∨ β m < 0) {H : ℕ → ℤ[T;T⁻¹]} {u : ℕ → ℤ}
    (hu : ∀ n, u n ≠ 0)
    (hH : ∀ᶠ n in atTop, H n =
      C (u n) * T (-(P * q * ((n : ℤ) ^ 2 - 1))) * cableSum P q G w n) :
    ∃ A B C₀ : ℕ → ℚ,
      Function.Periodic A 2 ∧ Function.Periodic B 2 ∧ Function.Periodic C₀ 2 ∧
      (∀ n, (A n = -(P : ℚ) * q ∧ B n = 0) ∨ ∃ m, A n = (q : ℚ) ^ 2 * α m ∧
        B n = q * β m - 2 * (q - 1) * |(P : ℚ) + q * α m|) ∧
      ∀ᶠ n : ℕ in atTop, H n ≠ 0 ∧
        (((H n).degree.unbotD 0 : ℤ) : ℚ) = A n * (n : ℚ) ^ 2 + B n * n + C₀ n := by
  choose A B C₀ hk ht using fun r => exists_branch_parity hq hw hG hα hβ hγ hdeg hs r
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (ht 0)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (ht 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hH
  have hper : ∀ f : ℕ → ℚ, Function.Periodic (fun n => f (n % 2)) 2 := fun f n => by simp
  refine ⟨fun n => A (n % 2), fun n => B (n % 2), fun n => C₀ (n % 2), hper A, hper B, hper C₀,
    fun n => hk _, eventually_atTop.2 ⟨max N (2 * max N₀ N₁ + 1), fun n hn => ?_⟩⟩
  obtain ⟨d, hd, he⟩ : ∃ d : ℤ, HasDegree (cableSum P q G w n) d ∧
      (d : ℚ) - (P : ℚ) * q * ((n : ℚ) ^ 2 - 1) =
        A (n % 2) * (n : ℚ) ^ 2 + B (n % 2) * n + C₀ (n % 2) := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h]
    · obtain ⟨k, rfl⟩ : ∃ k, n = 0 + 2 * k := ⟨n / 2, by omega⟩
      exact hN₀ k (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 1 + 2 * k := ⟨n / 2, by omega⟩
      exact hN₁ k (by omega)
  have hH' := hd.monomial_mul (hu n) (-(P * q * ((n : ℤ) ^ 2 - 1)))
  rw [← hN n (by omega)] at hH'
  refine ⟨hH'.eq.1, ?_⟩
  rw [hH'.eq.2, ← he]
  push_cast
  ring

end Canon.CableDegree
