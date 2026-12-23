import Canon.Bordism.Higher.Stable
import Canon.Lemmas.Tangle.Higher.Squash
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Moving coordinates to higher ones

The move `x ↦ (1 - t) x + t (w, φ x)`, which shifts the coordinates of a finitely supported
sequence up by `q` places, applying an increasing function `φ`, and puts `w` in the first `q`
places, is injective for every `t` in `[0, 1]`, whatever `w` is: the top coordinates determine
the lower ones.  The same argument shows that its derivative is injective.  All the moves that
compare framed tangles with framed bordisms are moves of this kind.

## Main definitions and results

* `HigherTangle.Bridge.mix`, `HigherTangle.Bridge.mixFin`: the move on sequences and on vectors.
* `HigherTangle.Bridge.eq_of_mix_eq`: it is injective.
* `HigherTangle.Bridge.mixFin_fderiv_apply`, `HigherTangle.Bridge.mixFin_fderiv_eq_zero`: its
  derivative, which is injective.
-/

open scoped ContDiff

namespace HigherTangle.Bridge

open HigherBord

/-- The move `(1 - t) x + t (w_0, …, w_(q-1), φ x_0, φ x_1, …)` of a sequence. -/
def mix (q : ℕ) (t : ℝ) (w : ℕ → ℝ) (φ : ℝ → ℝ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun i => (1 - t) * x i + t * (if i < q then w i else φ (x (i - q)))

/-- At time zero nothing moves. -/
theorem mix_zero (q : ℕ) (w : ℕ → ℝ) (φ : ℝ → ℝ) (x : ℕ → ℝ) : mix q 0 w φ x = x := by
  funext i
  simp [mix]

/-- At time one the sequence is shifted. -/
theorem mix_one (q : ℕ) (w : ℕ → ℝ) (φ : ℝ → ℝ) (x : ℕ → ℝ) :
    mix q 1 w φ x = fun i => if i < q then w i else φ (x (i - q)) := by
  funext i
  simp [mix]

/-- The equations of a shift by `q` with increasing functions determine the coordinates below a
bound beyond which they agree. -/
theorem eq_of_shift_eq {q r : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {φ : ℕ → ℝ → ℝ}
    (hφ : ∀ i, StrictMono (φ i)) {x x' : ℕ → ℝ} (hr : ∀ i, r ≤ i → x i = x' i)
    (h : ∀ i, (1 - t) * x (q + i) + t * φ i (x i) = (1 - t) * x' (q + i) + t * φ i (x' i)) :
    x = x' := by
  suffices ∀ n i, r ≤ i + n → x i = x' i from funext fun i => this r i (by omega)
  intro n
  induction n with
  | zero => exact fun i hi => hr i hi
  | succ n ih =>
    intro i hi
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq
      have hi' := h i
      rw [Nat.zero_add] at hi'
      rcases lt_trichotomy (x i) (x' i) with hlt | heq | hgt
      · nlinarith [mul_lt_mul_of_pos_left (hφ i hlt) ht0, mul_le_mul_of_nonneg_left hlt.le
          (sub_nonneg.2 ht1)]
      · exact heq
      · nlinarith [mul_lt_mul_of_pos_left (hφ i hgt) ht0, mul_le_mul_of_nonneg_left hgt.le
          (sub_nonneg.2 ht1)]
    · have hi' := h i
      rw [ih (q + i) (by omega)] at hi'
      exact (hφ i).injective (mul_left_cancel₀ ht0.ne' (add_left_cancel hi'))

/-- **The move is injective**, whatever the first coordinates of the target are. -/
theorem eq_of_mix_eq {q r : ℕ} {t : ℝ} (ht : t ∈ Set.Icc 0 1) {φ : ℝ → ℝ} (hφ : StrictMono φ)
    {w w' x x' : ℕ → ℝ} (hr : ∀ i, r ≤ i → x i = x' i)
    (h : mix q t w φ x = mix q t w' φ x') : x = x' := by
  rcases ht.1.eq_or_lt with h0 | h0
  · simpa [← h0, mix_zero] using h
  · refine eq_of_shift_eq (q := q) h0 ht.2 (fun _ => hφ) hr fun i => ?_
    simpa [mix] using congrFun h (q + i)

/-- The move of a vector of `ℝ^r` into `ℝ^B`. -/
def mixFin (q : ℕ) (t : ℝ) (w : ℕ → ℝ) (φ : ℝ → ℝ) (r B : ℕ) (x : Fin r → ℝ) : Fin B → ℝ :=
  fun i => mix q t w φ (extendZero r x) i

/-- Beyond the vector the padded sequence vanishes. -/
theorem extendZero_of_le {r : ℕ} (x : Fin r → ℝ) {i : ℕ} (hi : r ≤ i) : extendZero r x i = 0 :=
  dif_neg hi.not_gt

/-- The padded sequence at an index below the length. -/
theorem extendZero_val {r : ℕ} (x : Fin r → ℝ) (i : Fin r) : extendZero r x i = x i :=
  dif_pos i.2

/-- In a space of large enough dimension the move of a vector is the move of its sequence. -/
theorem extendZero_mixFin {q r B : ℕ} (hB : q + r ≤ B) (t : ℝ) (w : ℕ → ℝ) {φ : ℝ → ℝ}
    (hφ0 : φ 0 = 0) (x : Fin r → ℝ) :
    extendZero B (mixFin q t w φ r B x) = mix q t w φ (extendZero r x) := by
  funext i
  by_cases hi : i < B
  · exact dif_pos hi
  · rw [extendZero_of_le _ (not_lt.1 hi)]
    simp [mix, extendZero_of_le x (show r ≤ i by omega), extendZero_of_le x
      (show r ≤ i - q by omega), hφ0, show ¬ i < q by omega]

/-- The move of vectors is injective. -/
theorem eq_of_mixFin_eq {q r B : ℕ} (hB : q + r ≤ B) {t : ℝ} (ht : t ∈ Set.Icc 0 1) {φ : ℝ → ℝ}
    (hφ : StrictMono φ) (hφ0 : φ 0 = 0) {w w' : ℕ → ℝ} {x x' : Fin r → ℝ}
    (h : mixFin q t w φ r B x = mixFin q t w' φ r B x') : x = x' := by
  refine extendZero_injective r (eq_of_mix_eq (q := q) (r := r) (w := w) (w' := w') ht hφ
    (fun i hi => by rw [extendZero_of_le x hi, extendZero_of_le x' hi]) ?_)
  rw [← extendZero_mixFin hB t w hφ0, ← extendZero_mixFin hB t w' hφ0, h]

variable {a B k l q : ℕ} {τ : (Fin (l + 1) → ℝ) → ℝ} {ν : (Fin (l + 1) → ℝ) → ℕ → ℝ}
  {φ : ℝ → ℝ}

/-- The move, with time and new coordinates depending on the parameter, is smooth. -/
theorem contDiff_mixFin (hτ : ContDiff ℝ ∞ τ) (hν : ∀ i, ContDiff ℝ ∞ fun v => ν v i)
    (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ fun e : Ambient a k l => mixFin q (τ e.2.2) (ν e.2.2) φ a B e.1 := by
  refine contDiff_pi.2 fun i => ?_
  have hx : ∀ j : ℕ, ContDiff ℝ ∞ fun e : Ambient a k l => extendZero a e.1 j := fun j => by
    by_cases hj : j < a
    · simpa [extendZero, hj, Function.comp_def] using!
        (contDiff_apply ℝ ℝ (⟨j, hj⟩ : Fin a)).comp contDiff_fst
    · simpa [extendZero, hj] using contDiff_const (c := (0 : ℝ))
  have hs : ContDiff ℝ ∞ fun e : Ambient a k l => e.2.2 := contDiff_snd.comp contDiff_snd
  refine ((contDiff_const.sub (hτ.comp hs)).mul (hx _)).add ((hτ.comp hs).mul ?_)
  by_cases hi : (i : ℕ) < q
  · simpa [hi, Function.comp_def] using! (hν i).comp hs
  · simpa [hi, Function.comp_def] using! hφ.comp (hx _)

/-- The derivative of the move along a vector that keeps the parameter. -/
theorem mixFin_fderiv_apply (hτ : ContDiff ℝ ∞ τ) (hν : ∀ i, ContDiff ℝ ∞ fun v => ν v i)
    (hφ : ContDiff ℝ ∞ φ) (e : Ambient a k l) (u : Fin a → ℝ) (v : Fin k → ℝ) (i : Fin B) :
    fderiv ℝ (fun e : Ambient a k l => mixFin q (τ e.2.2) (ν e.2.2) φ a B e.1) e (u, v, 0) i =
      (1 - τ e.2.2) * extendZero a u i + τ e.2.2 *
        (if (i : ℕ) < q then 0
          else deriv φ (extendZero a e.1 (i - q)) * extendZero a u (i - q)) := by
  have hd := (((contDiff_mixFin (a := a) (B := B) (k := k) (q := q) hτ hν hφ).differentiable
    (by simp) e).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (hasDerivAt_line e ((u, v, 0) : Ambient a k l)) (by simp))
  have hx : ∀ j : ℕ, HasDerivAt (fun s : ℝ => extendZero a (e.1 + s • u) j)
      (extendZero a u j) 0 := fun j => by
    by_cases hj : j < a
    · simpa [extendZero, hj] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (u ⟨j, hj⟩)).const_add (e.1 ⟨j, hj⟩)
    · simpa [extendZero, hj] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hc : HasDerivAt (fun s : ℝ => mixFin q (τ e.2.2) (ν e.2.2) φ a B (e.1 + s • u) i)
      ((1 - τ e.2.2) * extendZero a u i + τ e.2.2 *
        (if (i : ℕ) < q then 0
          else deriv φ (extendZero a e.1 (i - q)) * extendZero a u (i - q))) 0 := by
    refine ((hx _).const_mul _).add (HasDerivAt.const_mul _ ?_)
    by_cases hi : (i : ℕ) < q
    · simpa [hi] using hasDerivAt_const (0 : ℝ) (ν e.2.2 i)
    · simpa [hi, Function.comp_def] using
        (hφ.differentiable (by simp) _).hasDerivAt.comp_of_eq (0 : ℝ) (hx (i - q)) (by simp)
  have hd' := hasDerivAt_pi.1 hd i
  refine hd'.unique (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  simp

/-- The derivative of the move is injective in the moved coordinates. -/
theorem mixFin_fderiv_eq_zero (hB : q + a ≤ B) (hτ : ContDiff ℝ ∞ τ)
    (hν : ∀ i, ContDiff ℝ ∞ fun v => ν v i) (hφ : ContDiff ℝ ∞ φ) (hφd : ∀ z, 0 < deriv φ z)
    (e : Ambient a k l) (ht : τ e.2.2 ∈ Set.Icc 0 1) (u : Fin a → ℝ)
    (h : fderiv ℝ (fun e : Ambient a k l => mixFin q (τ e.2.2) (ν e.2.2) φ a B e.1) e
      (u, 0, 0) = 0) : u = 0 := by
  have hi : ∀ i : ℕ, (1 - τ e.2.2) * extendZero a u i + τ e.2.2 * (if i < q then 0
      else deriv φ (extendZero a e.1 (i - q)) * extendZero a u (i - q)) = 0 := fun i => by
    by_cases hi : i < B
    · exact (mixFin_fderiv_apply hτ hν hφ e u 0 ⟨i, hi⟩).symm.trans (congrFun h ⟨i, hi⟩)
    · simp [extendZero_of_le u (show a ≤ i by omega), extendZero_of_le u
        (show a ≤ i - q by omega)]
  rcases ht.1.eq_or_lt with h0 | h0
  · funext j
    simpa [← h0, extendZero_val] using hi j
  · refine extendZero_injective a (eq_of_shift_eq (q := q) (r := a) h0 ht.2
      (φ := fun i z => deriv φ (extendZero a e.1 i) * z)
      (fun i z z' hzz' => mul_lt_mul_of_pos_left hzz' (hφd _))
      (fun i hi' => by rw [extendZero_of_le u hi', extendZero_of_le _ hi']) fun i => ?_)
    simpa [extendZero] using hi (q + i)

/-- The derivative of the squashing is positive. -/
theorem deriv_squash_pos (u : ℝ) : 0 < deriv squash u := by
  have hs : 0 < √(1 + u ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h : HasDerivAt squash
      ((1 * √(1 + u ^ 2) - u * (((2 : ℕ) * u ^ (2 - 1) * 1) / (2 * √(1 + u ^ 2)))) /
        √(1 + u ^ 2) ^ 2) u :=
    (hasDerivAt_id u).div ((((hasDerivAt_id u).pow 2).const_add 1).sqrt
      (show (1 : ℝ) + id u ^ 2 ≠ 0 by simp only [id_eq]; positivity)) hs.ne'
  rw [h.deriv]
  refine div_pos ?_ (by positivity)
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  push_cast
  nlinarith

/-- The squashing is increasing. -/
theorem strictMono_squash : StrictMono squash :=
  strictMono_of_deriv_pos deriv_squash_pos

/-- Squashing twice is increasing. -/
theorem strictMono_squash_squash : StrictMono (squash ∘ squash) :=
  strictMono_squash.comp strictMono_squash

/-- The derivative of squashing twice is positive. -/
theorem deriv_squash_squash_pos (u : ℝ) : 0 < deriv (squash ∘ squash) u := by
  have h : ∀ v, DifferentiableAt ℝ squash v := fun v => contDiff_squash.differentiable (by simp) v
  rw [deriv_comp u (h _) (h u)]
  exact mul_pos (deriv_squash_pos _) (deriv_squash_pos _)

/-- Squashing twice fixes the origin. -/
theorem squash_squash_zero : (squash ∘ squash) 0 = 0 := by
  simp [squash]

end HigherTangle.Bridge
