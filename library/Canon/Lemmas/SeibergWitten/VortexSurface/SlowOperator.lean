/-
Operators with slow directions: perturbations, and solutions of quadratic equations.
-/
import Mathlib.Analysis.Seminorm

/-!
# Operators with slow directions

A linear operator `L` between vector spaces may have values that it takes only on large vectors. We
measure such slow values by a seminorm `s`, and all values by a seminorm `b`. If the estimates of
`IsSlowlyOnto` hold, then nearby operators satisfy such estimates as well, and quadratic equations
`L V + Q V V + e = 0` with a small vector `e` have approximate solutions, provided that one of two
factors is fast where the product is slow. The seminorm `p` bounds products, and `q` is the same for
the fast part of a vector.

For the linearised Seiberg-Witten equations near vortices along a surface `w ^ 8` is the inverse of
the width of the vortices, and `z` is a small power of it.

## Main definition

* `SeibergWitten.IsSlowlyOnto`: the estimates.

## Main results

* `SeibergWitten.IsSlowlyOnto.add`: operators nearby.
* `SeibergWitten.IsSlowlyOnto.exists_seq`: a sequence of approximate solutions that converges.
-/

noncomputable section

namespace SeibergWitten

variable {T T' : Type*} [AddCommGroup T] [Module ℝ T] [AddCommGroup T'] [Module ℝ T']

/-- The linear map `L` has dense image for the seminorm `b`, with estimates up to the factor `z`:
slow values, which are measured by `s`, are taken on vectors of the same size for the seminorm `a`,
and all others on vectors that are smaller by the factor `w ^ 2`. The seminorms `p` and `q` bound a
vector and its fast part in products. -/
structure IsSlowlyOnto (a : Seminorm ℝ T) (b s : Seminorm ℝ T') (p q : Seminorm ℝ T) (z w : ℝ)
    (L : T →ₗ[ℝ] T') : Prop where
  exists_le (F : T') {ε : ℝ} (hε : 0 < ε) :
    ∃ x, a x ≤ z * (s F + b F / w ^ 2) + ε ∧ b (L x - F) ≤ ε
  sq_le (x : T) : p x ^ 2 ≤ z * (w ^ 8 * a x * (a x + b (L x)) + b (L x) ^ 2)
  fast_le (x : T) : q x ≤ z * (a x + b (L x))

variable {a p q : Seminorm ℝ T} {b s : Seminorm ℝ T'} {z w C : ℝ} {L P : T →ₗ[ℝ] T'}

/-- Solutions with a right side whose slow part is small. -/
theorem IsSlowlyOnto.exists_le_of_le (h : IsSlowlyOnto a b s p q z w L) (hz : 1 ≤ z) (hw : z ≤ w)
    {F : T'} {μ : ℝ} (hμ : 0 < μ) (hF : s F + b F / w ^ 2 ≤ μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, a x ≤ 2 * z * μ ∧ b (L x - F) ≤ ε ∧ b (L x) ≤ 2 * w ^ 2 * μ ∧ p x ≤ 4 * z * w ^ 5 * μ ∧
      q x ≤ 4 * z * w ^ 2 * μ := by
  have hw1 : 1 ≤ w := hz.trans hw
  have hw2 : (1 : ℝ) ≤ w ^ 2 := one_le_pow₀ hw1
  obtain ⟨x, h1, h2⟩ := h.exists_le F (lt_min hε hμ)
  have h3 : a x ≤ 2 * z * μ := by
    have h4 : z * (s F + b F / w ^ 2) ≤ z * μ := by gcongr
    have h5 : min ε μ ≤ z * μ := (min_le_right _ _).trans (le_mul_of_one_le_left hμ.le hz)
    linarith
  have h4 : b F ≤ w ^ 2 * μ := by
    have h5 : b F / w ^ 2 ≤ μ := by linarith [apply_nonneg s F]
    rwa [div_le_iff₀' (by positivity)] at h5
  have h5 : b (L x) ≤ 2 * w ^ 2 * μ := by
    have h6 : b (L x) ≤ b (L x - F) + b F := by
      simpa using map_add_le_add b (L x - F) F
    have h7 : min ε μ ≤ w ^ 2 * μ := (min_le_right _ _).trans (le_mul_of_one_le_left hμ.le hw2)
    linarith
  have hzw : z ≤ w ^ 2 := hw.trans (le_self_pow₀ hw1 two_ne_zero)
  have h6 : a x + b (L x) ≤ 4 * w ^ 2 * μ := by
    have h7 : 2 * z * μ ≤ 2 * w ^ 2 * μ := by gcongr
    linarith
  refine ⟨x, h3, h2.trans (min_le_left _ _), h5, ?_, ?_⟩
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc p x ^ 2 ≤ z * (w ^ 8 * a x * (a x + b (L x)) + b (L x) ^ 2) := h.sq_le x
      _ ≤ z * (w ^ 8 * (2 * z * μ) * (4 * w ^ 2 * μ) + (2 * w ^ 2 * μ) ^ 2) := by gcongr
      _ = 8 * z ^ 2 * w ^ 10 * μ ^ 2 + 4 * (z * 1) * (w ^ 4 * 1) * μ ^ 2 := by ring
      _ ≤ 8 * z ^ 2 * w ^ 10 * μ ^ 2 + 4 * (z * z) * (w ^ 4 * w ^ 6) * μ ^ 2 := by
        gcongr
        exact one_le_pow₀ hw1
      _ ≤ (4 * z * w ^ 5 * μ) ^ 2 := by nlinarith [sq_nonneg (z * w ^ 5 * μ)]
  · calc q x ≤ z * (a x + b (L x)) := h.fast_le x
      _ ≤ z * (4 * w ^ 2 * μ) := by gcongr
      _ = 4 * z * w ^ 2 * μ := by ring

/-- The estimates for the exponent four persist under small changes of the operator. -/
private theorem sq_le_of_sq_le {C z w X A A' p : ℝ} (hC : 1 ≤ C) (hz : 100 * C ≤ z)
    (hw : z ^ 8 ≤ w) (hX : 0 ≤ X) (hA : 0 ≤ A) (hA0 : 0 ≤ A')
    (hA' : A' ≤ A + C * z / w ^ 4 * p) (h : p ^ 2 ≤ z * (w ^ 8 * X * (X + A') + A' ^ 2)) :
    p ^ 2 ≤ z ^ 6 * (w ^ 8 * X * (X + A) + A ^ 2) := by
  have hz1 : 1 ≤ z := by linarith
  have hw1 : 1 ≤ w := (one_le_pow₀ hz1).trans hw
  have hC2 : 8 * C ^ 2 ≤ z ^ 2 := by
    linarith [pow_le_pow_left₀ (by positivity) hz 2, sq_nonneg C, mul_pow 100 C 2]
  set K := C * z / w ^ 4 with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 : K * w ^ 4 = C * z := div_mul_cancel₀ _ (by positivity)
  have h2 : 8 * z * K ^ 2 ≤ 1 := by
    rw [hK, div_pow, mul_div_assoc', div_le_one (by positivity)]
    calc 8 * z * (C * z) ^ 2 = 8 * C ^ 2 * z ^ 3 := by ring
      _ ≤ z ^ 2 * z ^ 3 := by gcongr
      _ ≤ z ^ 8 := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hz1 (by norm_num)
      _ ≤ (w ^ 4) ^ 2 := hw.trans (by rw [← pow_mul]; exact le_self_pow₀ hw1 (by norm_num))
  have h3 : p ^ 2 ≤ z * (w ^ 8 * X * (X + (A + K * p)) + (A + K * p) ^ 2) := h.trans (by gcongr)
  have h4 : z * (w ^ 8 * X * (K * p)) ≤ C ^ 2 * z ^ 4 * (w ^ 8 * X ^ 2) + p ^ 2 / 4 := by
    have h5 : z * (w ^ 8 * X * (K * p)) = C * z ^ 2 * w ^ 4 * X * p := by
      linear_combination z * w ^ 4 * X * p * h1
    have h6 : 0 ≤ C ^ 2 * z ^ 4 * (w ^ 8 * X ^ 2) + p ^ 2 / 4 - C * z ^ 2 * w ^ 4 * X * p :=
      (sq_nonneg (C * z ^ 2 * w ^ 4 * X - p / 2)).trans_eq (by ring)
    linarith
  have h5 : z * (A + K * p) ^ 2 ≤ 2 * z * A ^ 2 + p ^ 2 / 4 := by
    have h6 : 0 ≤ 2 * z * A ^ 2 + 2 * z * K ^ 2 * p ^ 2 - z * (A + K * p) ^ 2 :=
      (mul_nonneg (zero_le_one.trans hz1) (sq_nonneg (A - K * p))).trans_eq (by ring)
    linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg p)]
  have h6 : p ^ 2 ≤ 2 * z * (w ^ 8 * X * (X + A)) + 2 * C ^ 2 * z ^ 4 * (w ^ 8 * X ^ 2) +
      4 * z * A ^ 2 := by
    have h7 : p ^ 2 ≤ z * (w ^ 8 * X * (X + A)) + z * (w ^ 8 * X * (K * p)) +
      z * (A + K * p) ^ 2 := h3.trans_eq (by ring)
    linarith
  have h7 : 4 * z ≤ z ^ 6 / 2 := by
    have h8 : z * z ≤ z ^ 6 := (pow_two z).symm.trans_le (pow_le_pow_right₀ hz1 (by norm_num))
    have h9 : 8 * z ≤ z * z := by gcongr; linarith
    linarith
  have h8 : 2 * C ^ 2 * z ^ 4 ≤ z ^ 6 / 2 := by
    have h9 : 4 * C ^ 2 * z ^ 4 ≤ z ^ 2 * z ^ 4 := by gcongr; linarith [sq_nonneg C]
    linarith [pow_add z 2 4]
  have h9 : w ^ 8 * X ^ 2 ≤ w ^ 8 * X * (X + A) := by
    have h10 : 0 ≤ w ^ 8 * X * A := by positivity
    linarith
  calc p ^ 2 ≤ 2 * z * (w ^ 8 * X * (X + A)) + 2 * C ^ 2 * z ^ 4 * (w ^ 8 * X ^ 2) +
      4 * z * A ^ 2 := h6
    _ ≤ z ^ 6 / 2 * (w ^ 8 * X * (X + A)) + z ^ 6 / 2 * (w ^ 8 * X * (X + A)) +
      z ^ 6 * A ^ 2 := by gcongr <;> linarith
    _ = _ := by ring

/-- **Operators nearby** are onto as well. -/
theorem IsSlowlyOnto.add (h : IsSlowlyOnto a b s p q z w L) (hC : 1 ≤ C) (hz : 100 * C ≤ z)
    (hw : z ^ 8 ≤ w) (hs : ∀ x, s x ≤ C * b x) (hP : ∀ x, b (P x) ≤ C * z / w ^ 4 * p x)
    (hP' : ∀ x, s (P x) ≤ C * z * (q x / w ^ 4 + p x / w ^ 8)) :
    IsSlowlyOnto a b s p q (z ^ 8) w (L + P) := by
  have hz1 : 1 ≤ z := by linarith
  have hzw : z ≤ w := (le_self_pow₀ hz1 (by norm_num)).trans hw
  have hw1 : 1 ≤ w := hz1.trans hzw
  have h0 (x : T) : b (L x) ≤ b ((L + P) x) + C * z / w ^ 4 * p x := by
    have h1 : b (L x) ≤ b ((L + P) x) + b (P x) := by
      simpa using map_sub_le_add b ((L + P) x) (P x)
    exact h1.trans (by gcongr; exact hP x)
  have h1 (x : T) := sq_le_of_sq_le hC hz hw (apply_nonneg a x) (apply_nonneg b _)
    (apply_nonneg b _) (h0 x) (h.sq_le x)
  refine ⟨fun F ε hε => ?_, fun x => (h1 x).trans ?_, fun x => ?_⟩
  · have h2 (n : ℕ) : ∀ (F : T') (μ : ℝ), 0 < μ → s F + b F / w ^ 2 ≤ μ →
        ∃ x, a x ≤ 4 * z * μ ∧ s ((L + P) x - F) + b ((L + P) x - F) / w ^ 2 ≤ μ / 2 ^ n := by
      induction n with
      | zero => exact fun F μ hμ hF => ⟨0, by simp; positivity, by simpa using hF⟩
      | succ n ih =>
        intro F μ hμ hF
        obtain ⟨x, hx1, hx2, -, hx3, hx4⟩ := h.exists_le_of_le hz1 hzw hμ hF
          (ε := μ / (8 * C)) (by positivity)
        have h3 : s (F - (L + P) x) + b (F - (L + P) x) / w ^ 2 ≤ μ / 2 := by
          have h4 : F - (L + P) x = -((L x - F) + P x) := by
            rw [LinearMap.add_apply]
            abel
          have h5 : b (P x) / w ^ 2 ≤ 4 * C * z ^ 2 * μ / w := by
            calc b (P x) / w ^ 2 ≤ C * z / w ^ 4 * (4 * z * w ^ 5 * μ) / w ^ 2 := by
                  gcongr
                  exact (hP x).trans (by gcongr)
              _ = 4 * C * z ^ 2 * μ / w := by field_simp
          have h6 : s (P x) ≤ 8 * C * z ^ 2 * μ / w := by
            calc s (P x) ≤ C * z * (4 * z * w ^ 2 * μ / w ^ 4 + 4 * z * w ^ 5 * μ / w ^ 8) :=
                  (hP' x).trans (by gcongr)
              _ = 4 * C * z ^ 2 * μ / w * (1 / w + 1 / w ^ 2) := by field_simp
              _ ≤ 4 * C * z ^ 2 * μ / w * (1 + 1) := by
                  gcongr
                  · exact div_le_one_of_le₀ hw1 (by positivity)
                  · exact div_le_one_of_le₀ (one_le_pow₀ hw1) (by positivity)
              _ = 8 * C * z ^ 2 * μ / w := by ring
          have h7 : 48 * C * z ^ 2 * μ / w ≤ μ := by
            rw [div_le_iff₀ (by positivity), mul_comm μ]
            gcongr
            calc 48 * C * z ^ 2 ≤ z * z ^ 2 := by gcongr; linarith
              _ = z ^ 3 := by ring
              _ ≤ w := (pow_le_pow_right₀ hz1 (by norm_num)).trans hw
          have h8 : s (L x - F) ≤ μ / 8 := (hs _).trans
            ((mul_le_mul_of_nonneg_left hx2 (by positivity)).trans_eq (by field_simp))
          have h9 : b (L x - F) / w ^ 2 ≤ μ / 8 :=
            (div_le_self (apply_nonneg _ _) (one_le_pow₀ hw1)).trans (hx2.trans (by
              gcongr
              linarith))
          have h10 : b (L x - F + P x) / w ^ 2 ≤ b (L x - F) / w ^ 2 + b (P x) / w ^ 2 := by
            rw [← add_div]
            gcongr
            exact map_add_le_add b _ _
          rw [h4, map_neg_eq_map, map_neg_eq_map]
          have h11 := map_add_le_add s (L x - F) (P x)
          have h12 : 48 * C * z ^ 2 * μ / w = 48 * (C * z ^ 2 * μ / w) := by ring
          have h13 : 8 * C * z ^ 2 * μ / w = 8 * (C * z ^ 2 * μ / w) := by ring
          have h14 : 4 * C * z ^ 2 * μ / w = 4 * (C * z ^ 2 * μ / w) := by ring
          linarith
        obtain ⟨y, hy1, hy2⟩ := ih (F - (L + P) x) (μ / 2) (by positivity) h3
        have h4 : (L + P) (x + y) - F = (L + P) y - (F - (L + P) x) := by
          rw [map_add]
          abel
        refine ⟨x + y, (map_add_le_add a x y).trans (by linarith), ?_⟩
        rw [h4]
        exact hy2.trans_eq (by rw [pow_succ', div_div])
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
      (w ^ 2 * (s F + b F / w ^ 2 + ε / (4 * z)) / ε) one_lt_two
    obtain ⟨x, hx1, hx2⟩ := h2 n F (s F + b F / w ^ 2 + ε / (4 * z)) (by positivity)
      (le_add_of_nonneg_right (by positivity))
    refine ⟨x, hx1.trans ?_, ?_⟩
    · have h3 : 4 * z ≤ z ^ 8 := by
        nlinarith [pow_le_pow_right₀ hz1 (by norm_num : 2 ≤ 8)]
      have h4 : 4 * z * (ε / (4 * z)) = ε := by field_simp
      rw [mul_add, h4]
      gcongr
    · rw [div_lt_iff₀ hε] at hn
      have h3 := hx2.trans' (le_add_of_nonneg_left (apply_nonneg s _))
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ (w ^ 2)] at h3
      exact le_of_mul_le_mul_right ((h3.trans hn.le).trans_eq (mul_comm _ _)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz1 (by norm_num)) (by positivity)
  · have h2 : 0 ≤ b ((L + P) x) := apply_nonneg _ _
    have h3 : p x ≤ z ^ 3 * w ^ 4 * (a x + b ((L + P) x)) := by
      refine abs_le_of_sq_le_sq' ((h1 x).trans ?_) (by positivity) |>.2
      calc z ^ 6 * (w ^ 8 * a x * (a x + b ((L + P) x)) + b ((L + P) x) ^ 2)
          ≤ z ^ 6 * (w ^ 8 * a x * (a x + b ((L + P) x)) +
            w ^ 8 * (b ((L + P) x) * (a x + b ((L + P) x)))) := by
              gcongr
              nlinarith [one_le_pow₀ hw1 (n := 8), mul_nonneg h2 (apply_nonneg a x),
                mul_nonneg h2 h2]
        _ = (z ^ 3 * w ^ 4 * (a x + b ((L + P) x))) ^ 2 := by ring
    calc q x ≤ z * (a x + b (L x)) := h.fast_le x
      _ ≤ z * (a x + (b ((L + P) x) + C * z / w ^ 4 *
          (z ^ 3 * w ^ 4 * (a x + b ((L + P) x))))) := by
        gcongr
        exact (h0 x).trans (by gcongr)
      _ = (z + C * z ^ 5) * (a x + b ((L + P) x)) := by
        field_simp
        ring
      _ ≤ z ^ 8 * (a x + b ((L + P) x)) := by
        gcongr
        calc z + C * z ^ 5 ≤ z ^ 6 / 2 + z / 2 * z ^ 5 := by
              gcongr
              · nlinarith [pow_le_pow_right₀ hz1 (by norm_num : 2 ≤ 6)]
              · linarith
          _ = z ^ 6 := by ring
          _ ≤ z ^ 8 := pow_le_pow_right₀ hz1 (by norm_num)

/-- One step towards a solution of a quadratic equation. -/
private theorem exists_step (h : IsSlowlyOnto a b s p q z w L) {Q : T →ₗ[ℝ] T →ₗ[ℝ] T'} (hC : 1 ≤ C)
    (hz : 1000 * C ≤ z) (hw : z ^ 16 ≤ w) (hs : ∀ x, s x ≤ C * b x)
    (hQ : ∀ x y, b (Q x y) ≤ C * (p x * p y))
    (hQ' : ∀ x y, s (Q x y) ≤ C * (p x * q y + q x * p y)) {V : T} {e e' : T'} {μ : ℝ} (hμ : 0 < μ)
    (hμ' : μ ≤ z ^ 9 / w ^ 10) (hp : p V ≤ 2 * z ^ 4 / w ^ 4) (hq : q V ≤ z ^ 11 / w ^ 8)
    (he : 16 * C * b (e' - e) ≤ μ)
    (hV : s (L V + Q V V + e) + b (L V + Q V V + e) / w ^ 2 ≤ μ) :
    ∃ x, a x ≤ 2 * z * μ ∧ b (L x) ≤ 2 * w ^ 2 * μ ∧ p x ≤ 4 * z * w ^ 5 * μ ∧
      q x ≤ 4 * z * w ^ 2 * μ ∧ s (L (V + x) + Q (V + x) (V + x) + e') +
        b (L (V + x) + Q (V + x) (V + x) + e') / w ^ 2 ≤ μ / 2 := by
  have hz1 : 1 ≤ z := by linarith
  have hzw : z ≤ w := (le_self_pow₀ hz1 (by norm_num)).trans hw
  have hw1 : 1 ≤ w := hz1.trans hzw
  have hm (x : T') : s x + b x / w ^ 2 ≤ 2 * C * b x := by
    have h1 : b x / w ^ 2 ≤ C * b x := (div_le_self (apply_nonneg _ _) (one_le_pow₀ hw1)).trans
      (le_mul_of_one_le_left (apply_nonneg _ _) hC)
    linarith [hs x]
  obtain ⟨x, h1, h2, h3, h4, h5⟩ := h.exists_le_of_le hz1 hzw hμ (F := -(L V + Q V V + e))
    (by rwa [map_neg_eq_map, map_neg_eq_map]) (ε := μ / (16 * C)) (by positivity)
  refine ⟨x, h1, h3, h4, h5, ?_⟩
  have h6 : L (V + x) + Q (V + x) (V + x) + e' =
      (e' - e) + (L x - -(L V + Q V V + e)) + (Q V x + Q x V + Q x x) := by
    simp only [map_add, LinearMap.add_apply]
    abel
  have h4' : p x ≤ 4 * z * w ^ 5 * (z ^ 9 / w ^ 10) := h4.trans (by gcongr)
  have hzC : 1000 * C * z ^ 12 ≤ w := by
    calc 1000 * C * z ^ 12 ≤ z * z ^ 12 := by gcongr
      _ ≤ z ^ 16 := (pow_succ' z 12).symm.trans_le (pow_le_pow_right₀ hz1 (by norm_num))
      _ ≤ w := hw
  have h7 : s (Q V x + Q x V + Q x x) ≤ μ / 8 := by
    have h8 : p V * q x ≤ 8 * (z ^ 12 * μ / w ^ 2) := by
      calc p V * q x ≤ 2 * z ^ 4 / w ^ 4 * (4 * z * w ^ 2 * μ) := by gcongr
        _ = 8 * (z ^ 5 * μ / w ^ 2) := by
          field_simp
          ring
        _ ≤ 8 * (z ^ 12 * μ / w ^ 2) := by
          gcongr
          norm_num
    have h9 : q V * p x ≤ 4 * (z ^ 12 * μ / w ^ 2) := by
      calc q V * p x ≤ z ^ 11 / w ^ 8 * (4 * z * w ^ 5 * μ) := by gcongr
        _ = 4 * (z ^ 12 * μ / w ^ 3) := by field_simp
        _ ≤ 4 * (z ^ 12 * μ / w ^ 2) := by
          gcongr
          norm_num
    have h10 : p x * q x ≤ 16 * (z ^ 12 * μ / w ^ 2) := by
      calc p x * q x ≤ 4 * z * w ^ 5 * (z ^ 9 / w ^ 10) * (4 * z * w ^ 2 * μ) := by gcongr
        _ = 16 * (z ^ 11 * μ / w ^ 3) := by
          field_simp
          ring
        _ ≤ 16 * (z ^ 12 * μ / w ^ 2) := by
          gcongr <;> norm_num
    have h11 : 448 * C * (z ^ 12 * μ / w ^ 2) ≤ μ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      calc 448 * C * (z ^ 12 * μ) ≤ 1000 * C * z ^ 12 * μ := by
            rw [← mul_assoc]
            gcongr
            norm_num
        _ ≤ w ^ 2 * μ := by
            gcongr
            exact hzC.trans (le_self_pow₀ hw1 two_ne_zero)
        _ = μ * w ^ 2 := mul_comm _ _
    have h12 : s (Q V x + Q x V + Q x x) ≤ 2 * C * (p V * q x + q V * p x + p x * q x) := by
      linarith [map_add_le_add s (Q V x + Q x V) (Q x x), map_add_le_add s (Q V x) (Q x V), hQ' V x,
        hQ' x V, hQ' x x]
    have h13 : 2 * C * (p V * q x + q V * p x + p x * q x) ≤
        2 * C * (28 * (z ^ 12 * μ / w ^ 2)) := by
      gcongr
      linarith
    linarith
  have h8 : b (Q V x + Q x V + Q x x) / w ^ 2 ≤ μ / 8 := by
    have h9 : p V * p x / w ^ 2 ≤ 8 * (z ^ 12 * μ / w) := by
      calc p V * p x / w ^ 2 ≤ 2 * z ^ 4 / w ^ 4 * (4 * z * w ^ 5 * μ) / w ^ 2 := by gcongr
        _ = 8 * (z ^ 5 * μ / w) := by
          field_simp
          ring
        _ ≤ 8 * (z ^ 12 * μ / w) := by
          gcongr
          norm_num
    have h10 : p x * p x / w ^ 2 ≤ 16 * (z ^ 12 * μ / w) := by
      calc p x * p x / w ^ 2 ≤ 4 * z * w ^ 5 * (z ^ 9 / w ^ 10) * (4 * z * w ^ 5 * μ) / w ^ 2 := by
            gcongr
        _ = 16 * (z ^ 11 * μ / w ^ 2) := by
          field_simp
          ring
        _ ≤ 16 * (z ^ 12 * μ / w) := by
          gcongr
          · norm_num
          · exact le_self_pow₀ hw1 two_ne_zero
    have h11 : 256 * C * (z ^ 12 * μ / w) ≤ μ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      calc 256 * C * (z ^ 12 * μ) ≤ 1000 * C * z ^ 12 * μ := by
            rw [← mul_assoc]
            gcongr
            norm_num
        _ ≤ w * μ := by gcongr
        _ = μ * w := mul_comm _ _
    have h12 : b (Q V x + Q x V + Q x x) / w ^ 2 ≤
        C * (2 * (p V * p x / w ^ 2) + p x * p x / w ^ 2) := by
      calc b (Q V x + Q x V + Q x x) / w ^ 2 ≤ C * (2 * (p V * p x) + p x * p x) / w ^ 2 := by
            gcongr
            linarith [map_add_le_add b (Q V x + Q x V) (Q x x), map_add_le_add b (Q V x) (Q x V),
              hQ V x, hQ x V, hQ x x, mul_comm (p x) (p V)]
        _ = _ := by ring
    have h13 : C * (2 * (p V * p x / w ^ 2) + p x * p x / w ^ 2) ≤ C * (32 * (z ^ 12 * μ / w)) := by
      gcongr
      linarith
    linarith
  have h9 (x y : T') : s (x + y) + b (x + y) / w ^ 2 ≤ s x + b x / w ^ 2 + (s y + b y / w ^ 2) := by
    have h10 : b (x + y) / w ^ 2 ≤ b x / w ^ 2 + b y / w ^ 2 := by
      rw [← add_div]
      gcongr
      exact map_add_le_add b _ _
    linarith [map_add_le_add s x y]
  have h10 : 2 * C * b (L x - -(L V + Q V V + e)) ≤ μ / 8 :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by field_simp; norm_num)
  rw [h6]
  linarith [h9 (e' - e + (L x - -(L V + Q V V + e))) (Q V x + Q x V + Q x x),
    h9 (e' - e) (L x - -(L V + Q V V + e)), hm (e' - e), hm (L x - -(L V + Q V V + e))]

/-- The first approximation to a solution of a quadratic equation. -/
private theorem exists_start (h : IsSlowlyOnto a b s p q z w L) {Q : T →ₗ[ℝ] T →ₗ[ℝ] T'}
    (hC : 1 ≤ C) (hz : 1000 * C ≤ z) (hw : z ^ 16 ≤ w) (hs : ∀ x, s x ≤ C * b x)
    (hQ : ∀ x y, b (Q x y) ≤ C * (p x * p y))
    (hQ' : ∀ x y, s (Q x y) ≤ C * (p x * q y + q x * p y)) {e : T'} (he : b e ≤ 2 * z / w ^ 8) :
    ∃ V, a V ≤ z ^ 3 / w ^ 8 ∧ p V ≤ z ^ 4 / w ^ 4 ∧ q V ≤ z ^ 5 / w ^ 8 ∧
      s (L V + Q V V + e) + b (L V + Q V V + e) / w ^ 2 ≤ z ^ 9 / w ^ 10 := by
  have hz3 : 1000 ≤ z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hzw : z ≤ w := (le_self_pow₀ hz1 (by norm_num)).trans hw
  have hw1 : 1 ≤ w := hz1.trans hzw
  have hm (x : T') : s x + b x / w ^ 2 ≤ 2 * C * b x := by
    have h1 : b x / w ^ 2 ≤ C * b x := (div_le_self (apply_nonneg _ _) (one_le_pow₀ hw1)).trans
      (le_mul_of_one_le_left (apply_nonneg _ _) hC)
    linarith [hs x]
  obtain ⟨V, h1, h2⟩ := h.exists_le (-e) (ε := z ^ 7 / w ^ 10) (by positivity)
  rw [map_neg_eq_map, map_neg_eq_map] at h1
  have h3 : z ^ 7 / w ^ 10 ≤ z / w ^ 8 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc z ^ 7 * w ^ 8 = z * z ^ 6 * w ^ 8 := by ring
      _ ≤ z * w ^ 2 * w ^ 8 := by
        gcongr
        exact (pow_le_pow_right₀ hz1 (by norm_num)).trans (hw.trans (le_self_pow₀ hw1 two_ne_zero))
      _ = z * w ^ 10 := by ring
  have h4 : a V ≤ z ^ 3 / w ^ 8 := by
    calc a V ≤ z * (2 * C * (2 * z / w ^ 8)) + z / w ^ 8 :=
          h1.trans (by gcongr; exact (hm e).trans (by gcongr))
      _ = (4 * C * z ^ 2 + 1 * z) / w ^ 8 := by ring
      _ ≤ (z / 2 * z ^ 2 + z ^ 2 / 2 * z) / w ^ 8 := by
        gcongr
        · linarith
        · linarith [one_le_pow₀ hz1 (n := 2), le_self_pow₀ hz1 two_ne_zero]
      _ = z ^ 3 / w ^ 8 := by ring
  have h5 : b (L V) ≤ z ^ 2 / w ^ 8 := by
    have h6 : b (L V) ≤ b (L V - -e) + b e := by simpa using map_sub_le_add b (L V - -e) e
    calc b (L V) ≤ z / w ^ 8 + 2 * z / w ^ 8 := h6.trans (add_le_add (h2.trans h3) he)
      _ = 3 * z / w ^ 8 := by ring
      _ ≤ z * z / w ^ 8 := by
        gcongr
        linarith
      _ = z ^ 2 / w ^ 8 := by ring
  have h6 : a V + b (L V) ≤ 2 * z ^ 3 / w ^ 8 := by
    have h7 : z ^ 2 / w ^ 8 ≤ z ^ 3 / w ^ 8 := by
      gcongr
      norm_num
    linarith [show 2 * z ^ 3 / w ^ 8 = z ^ 3 / w ^ 8 + z ^ 3 / w ^ 8 by ring]
  have h7 : p V ≤ z ^ 4 / w ^ 4 := by
    refine abs_le_of_sq_le_sq' ((h.sq_le V).trans ?_) (by positivity) |>.2
    calc z * (w ^ 8 * a V * (a V + b (L V)) + b (L V) ^ 2)
        ≤ z * (w ^ 8 * (z ^ 3 / w ^ 8) * (2 * z ^ 3 / w ^ 8) + (z ^ 2 / w ^ 8) ^ 2) := by gcongr
      _ = (2 * z ^ 7 + z ^ 5 / w ^ 8) / w ^ 8 := by
        field_simp
      _ ≤ (2 * z ^ 7 + z ^ 7) / w ^ 8 := by
        gcongr
        exact (div_le_self (by positivity) (one_le_pow₀ hw1)).trans
          (pow_le_pow_right₀ hz1 (by norm_num))
      _ = 3 * z ^ 7 / w ^ 8 := by ring
      _ ≤ z * z ^ 7 / w ^ 8 := by
        gcongr
        linarith
      _ = (z ^ 4 / w ^ 4) ^ 2 := by ring
  have h8 : q V ≤ z ^ 5 / w ^ 8 := by
    calc q V ≤ z * (2 * z ^ 3 / w ^ 8) := (h.fast_le V).trans (by gcongr)
      _ = 2 * z ^ 4 / w ^ 8 := by ring
      _ ≤ z * z ^ 4 / w ^ 8 := by
        gcongr
        linarith
      _ = z ^ 5 / w ^ 8 := by ring
  refine ⟨V, h4, h7, h8, ?_⟩
  have h9 : s (L V - -e) + b (L V - -e) / w ^ 2 ≤ z ^ 9 / w ^ 10 / 2 := by
    calc s (L V - -e) + b (L V - -e) / w ^ 2 ≤ 2 * C * (z ^ 7 / w ^ 10) :=
          (hm _).trans (by gcongr)
      _ = 2 * C * z ^ 7 / w ^ 10 := by ring
      _ ≤ z / 2 * z ^ 8 / w ^ 10 := by
        gcongr
        · linarith
        · norm_num
      _ = z ^ 9 / w ^ 10 / 2 := by ring
  have h10 : s (Q V V) ≤ z ^ 9 / w ^ 10 / 4 := by
    calc s (Q V V) ≤ C * (z ^ 4 / w ^ 4 * (z ^ 5 / w ^ 8) + z ^ 5 / w ^ 8 * (z ^ 4 / w ^ 4)) :=
          (hQ' V V).trans (by gcongr)
      _ = 2 * C / w ^ 2 * (z ^ 9 / w ^ 10) := by
        field_simp
        ring
      _ ≤ 1 / 4 * (z ^ 9 / w ^ 10) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith [le_self_pow₀ hw1 two_ne_zero]
      _ = z ^ 9 / w ^ 10 / 4 := by ring
  have h11 : b (Q V V) / w ^ 2 ≤ z ^ 9 / w ^ 10 / 4 := by
    calc b (Q V V) / w ^ 2 ≤ C * (z ^ 4 / w ^ 4 * (z ^ 4 / w ^ 4)) / w ^ 2 := by
          gcongr
          exact (hQ V V).trans (by gcongr)
      _ = C * z ^ 8 / w ^ 10 := by field_simp
      _ ≤ z / 4 * z ^ 8 / w ^ 10 := by
        gcongr
        linarith
      _ = z ^ 9 / w ^ 10 / 4 := by ring
  have h12 : L V + Q V V + e = L V - -e + Q V V := by abel
  have h13 : b (L V - -e + Q V V) / w ^ 2 ≤ b (L V - -e) / w ^ 2 + b (Q V V) / w ^ 2 := by
    rw [← add_div]
    gcongr
    exact map_add_le_add b _ _
  rw [h12]
  linarith [map_add_le_add s (L V - -e) (Q V V)]

/-- **Solutions of quadratic equations** whose linear part has slow directions, as limits. -/
theorem IsSlowlyOnto.exists_seq (h : IsSlowlyOnto a b s p q z w L) (Q : T →ₗ[ℝ] T →ₗ[ℝ] T')
    (hC : 1 ≤ C) (hz : 1000 * C ≤ z) (hw : z ^ 16 ≤ w) (hs : ∀ x, s x ≤ C * b x)
    (hQ : ∀ x y, b (Q x y) ≤ C * (p x * p y))
    (hQ' : ∀ x y, s (Q x y) ≤ C * (p x * q y + q x * p y)) {e : ℕ → T'}
    (he : b (e 0) ≤ 2 * z / w ^ 8) (he' : ∀ k, b (e (k + 1) - e k) ≤ 1 / (w ^ 16 * 2 ^ k)) :
    ∃ V : ℕ → T, ∀ k, (a (V k) ≤ z ^ 4 / w ^ 8 ∧ p (V k) ≤ 2 * z ^ 4 / w ^ 4 ∧
      q (V k) ≤ z ^ 11 / w ^ 8) ∧ a (V (k + 1) - V k) ≤ 1 / 2 ^ k ∧
        b (L (V (k + 1) - V k)) ≤ 1 / 2 ^ k ∧ b (L (V k) + Q (V k) (V k) + e k) ≤ 1 / 2 ^ k := by
  have hz3 : 1000 ≤ z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hzw : z ≤ w := (le_self_pow₀ hz1 (by norm_num)).trans hw
  have hw1 : 1 ≤ w := hz1.trans hzw
  set μ : ℕ → ℝ := fun k => z ^ 9 / w ^ 10 / 2 ^ k
  have hμ (k : ℕ) : 0 < μ k := by positivity
  have hμ0 : μ 0 = z ^ 9 / w ^ 10 := by simp [μ]
  have hμ' (k : ℕ) : μ k ≤ z ^ 9 / w ^ 10 := div_le_self (by positivity) (one_le_pow₀ one_le_two)
  have hμs (k : ℕ) : μ (k + 1) = μ k / 2 := by
    simp only [μ]
    rw [pow_succ 2 k, div_div (_ / _)]
  have hμ1 (k : ℕ) : 2 * w ^ 2 * μ k ≤ 1 / 2 ^ k := by
    calc 2 * w ^ 2 * μ k = 2 * z ^ 9 / w ^ 8 / 2 ^ k := by
          simp only [μ]
          field_simp
      _ ≤ 1 / 2 ^ k := by
        gcongr
        rw [div_le_one (by positivity)]
        calc 2 * z ^ 9 ≤ z * z ^ 9 := by gcongr; linarith
          _ = z ^ 10 := by ring
          _ ≤ w ^ 8 := (pow_le_pow_right₀ hz1 (by norm_num)).trans
            (hw.trans (le_self_pow₀ hw1 (by norm_num)))
  set I : ℕ → T → Prop := fun k V => a V ≤ z ^ 3 / w ^ 8 + 4 * z * (μ 0 - μ k) ∧
    p V ≤ z ^ 4 / w ^ 4 + 8 * z * w ^ 5 * (μ 0 - μ k) ∧
      q V ≤ z ^ 5 / w ^ 8 + 8 * z * w ^ 2 * (μ 0 - μ k) ∧
        s (L V + Q V V + e k) + b (L V + Q V V + e k) / w ^ 2 ≤ μ k with hI
  have h1 (k : ℕ) (V : T) (hV : I k V) : a V ≤ z ^ 4 / w ^ 8 ∧ p V ≤ 2 * z ^ 4 / w ^ 4 ∧
      q V ≤ z ^ 11 / w ^ 8 := by
    have h2 : μ 0 - μ k ≤ z ^ 9 / w ^ 10 := by linarith [hμ k]
    have h3 {c : ℝ} (hc : c ≤ z) : c * z ^ 10 ≤ w := by
      calc c * z ^ 10 ≤ z * z ^ 10 := by gcongr
        _ = z ^ 11 := by ring
        _ ≤ w := (pow_le_pow_right₀ hz1 (by norm_num)).trans hw
    refine ⟨hV.1.trans ?_, hV.2.1.trans ?_, hV.2.2.1.trans ?_⟩
    · calc z ^ 3 / w ^ 8 + 4 * z * (μ 0 - μ k) ≤ z ^ 3 / w ^ 8 + 4 * z * (z ^ 9 / w ^ 10) := by
            gcongr
        _ = (z ^ 3 + 4 * z ^ 10 / w ^ 2) / w ^ 8 := by field_simp
        _ ≤ z ^ 4 / w ^ 8 := by
          have h4 : 4 * z ^ 10 / w ^ 2 ≤ 1 := div_le_one_of_le₀
            ((h3 (by linarith)).trans (le_self_pow₀ hw1 two_ne_zero)) (by positivity)
          gcongr
          linarith [one_le_pow₀ hz1 (n := 3), show z ^ 4 = z * z ^ 3 by ring,
            mul_le_mul_of_nonneg_right hz3 (pow_nonneg (zero_le_one.trans hz1) 3)]
    · calc z ^ 4 / w ^ 4 + 8 * z * w ^ 5 * (μ 0 - μ k) ≤
          z ^ 4 / w ^ 4 + 8 * z * w ^ 5 * (z ^ 9 / w ^ 10) := by gcongr
        _ = (z ^ 4 + 8 * z ^ 10 / w) / w ^ 4 := by field_simp
        _ ≤ 2 * z ^ 4 / w ^ 4 := by
          have h4 : 8 * z ^ 10 / w ≤ 1 := div_le_one_of_le₀ (h3 (by linarith)) (by positivity)
          gcongr
          linarith [one_le_pow₀ hz1 (n := 4)]
    · calc z ^ 5 / w ^ 8 + 8 * z * w ^ 2 * (μ 0 - μ k) ≤
          z ^ 5 / w ^ 8 + 8 * z * w ^ 2 * (z ^ 9 / w ^ 10) := by gcongr
        _ = (z ^ 5 + 8 * z ^ 10) / w ^ 8 := by field_simp
        _ ≤ z ^ 11 / w ^ 8 := by
          gcongr
          have h4 : 0 ≤ z ^ 10 := by positivity
          linarith [pow_le_pow_right₀ hz1 (by norm_num : 5 ≤ 10), show z ^ 11 = z * z ^ 10 by ring,
            mul_le_mul_of_nonneg_right hz3 h4]
  have h2 (k : ℕ) (V : T) (hV : I k V) : ∃ V', I (k + 1) V' ∧ a (V' - V) ≤ 1 / 2 ^ k ∧
      b (L (V' - V)) ≤ 1 / 2 ^ k := by
    have he1 : 16 * C * b (e (k + 1) - e k) ≤ μ k := by
      calc 16 * C * b (e (k + 1) - e k) ≤ z * (1 / (w ^ 16 * 2 ^ k)) :=
            mul_le_mul (by linarith) (he' k) (apply_nonneg _ _) (by positivity)
        _ = z / w ^ 16 / 2 ^ k := by field_simp
        _ ≤ z ^ 9 / w ^ 10 / 2 ^ k := by
          gcongr
          · exact le_self_pow₀ hz1 (by norm_num)
          · norm_num
    obtain ⟨x, h3, h4, h5, h6, h7⟩ := exists_step h hC hz hw hs hQ hQ' (hμ k) (hμ' k)
      (h1 k V hV).2.1 (h1 k V hV).2.2 he1 hV.2.2.2
    refine ⟨V + x, ⟨?_, ?_, ?_, by rwa [hμs]⟩, ?_, ?_⟩
    · rw [hμs]
      linarith [map_add_le_add a V x, hV.1]
    · rw [hμs]
      linarith [map_add_le_add p V x, hV.2.1]
    · rw [hμs]
      linarith [map_add_le_add q V x, hV.2.2.1]
    · rw [add_sub_cancel_left]
      refine h3.trans ((hμ1 k).trans' ?_)
      have := hμ k
      gcongr
      exact hzw.trans (le_self_pow₀ hw1 two_ne_zero)
    · rw [add_sub_cancel_left]
      exact h4.trans (hμ1 k)
  obtain ⟨V₀, h3, h4, h5, h6⟩ := exists_start h hC hz hw hs hQ hQ' he
  choose! f hf using h2
  set V : ℕ → T := fun k => Nat.rec V₀ f k
  have hV (k : ℕ) : I k (V k) := by
    induction k with
    | zero =>
      have h7 : I 0 V₀ := ⟨by simpa using h3, by simpa using h4, by simpa using h5, h6.trans hμ0.ge⟩
      exact h7
    | succ k ih => exact (hf k _ ih).1
  refine ⟨V, fun k => ⟨h1 k _ (hV k), (hf k _ (hV k)).2.1, (hf k _ (hV k)).2.2, ?_⟩⟩
  have h7 : b (L (V k) + Q (V k) (V k) + e k) / w ^ 2 ≤ μ k :=
    (le_add_of_nonneg_left (apply_nonneg s _)).trans (hV k).2.2.2
  rw [div_le_iff₀ (by positivity)] at h7
  linarith [hμ1 k, hμ k, mul_pos (pow_pos (zero_lt_one.trans_le hw1) 2) (hμ k)]

end SeibergWitten
