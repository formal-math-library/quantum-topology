import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.DoubleTwist.Equation
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.EndTraces

/-!
# The relation of a double twist knot in closed form

The traces at the ends of `[0, k, -l]` are two nested sequences of half twists. At even places
such a sequence is two plus a constant times the square of a Chebyshev combination, so for even `k`
or even `l` the relation polynomial less two is a linear form times the square of one root.

## Main results

* `Canon.CharacterVariety.DoubleTwist.endTraces_sub_two_of_even`
* `Canon.CharacterVariety.DoubleTwist.endTraces_sub_two_of_even_right`
-/

noncomputable section

open Polynomial
open Polynomial.Chebyshev (S)
open Canon.UnorientedVirtualTangleDiagram

namespace Canon.CharacterVariety.DoubleTwist

variable {R : Type*} [CommRing R]

/-- The first trace after `j` half twists. -/
def twistSequence (c s : R) (x : R × R) (j : ℤ) : R := ((twistTraces c s ^ j) x).1

theorem twistSequence_zero (c s : R) (x : R × R) : twistSequence c s x 0 = x.1 := by
  simp [twistSequence]

theorem snd_twistTraces_zpow (c s : R) (x : R × R) (j : ℤ) :
    ((twistTraces c s ^ j) x).2 = twistSequence c s x (j + 1) := by
  rw [twistSequence, add_comm j 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  rfl

theorem twistSequence_one (c s : R) (x : R × R) : twistSequence c s x 1 = x.2 := by
  simpa using (snd_twistTraces_zpow c s x 0).symm

theorem twistSequence_succ (c s : R) (x : R × R) (j : ℤ) :
    twistSequence c s x (j + 1) = 2 * c - s * twistSequence c s x j -
      twistSequence c s x (j - 1) := by
  rw [← snd_twistTraces_zpow c s x j,
    show (twistTraces c s ^ j) x = twistTraces c s ((twistTraces c s ^ (j - 1)) x) by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]]
  show 2 * c - s * _ - _ = _
  rw [snd_twistTraces_zpow, sub_add_cancel]
  rfl

theorem twistSequence_two (c s : R) (x : R × R) :
    twistSequence c s x 2 = 2 * c - s * x.2 - x.1 := by
  have h := twistSequence_succ c s x 1
  rwa [show (1 : ℤ) + 1 = 2 from rfl, sub_self, twistSequence_zero, twistSequence_one] at h

/-- The even places of a sequence of half twists that start as two plus a multiple of squares. -/
theorem eq_two_add_mul_sq {c q E : R} {w P : ℤ → R}
    (hw : ∀ j, w (j + 1) = 2 * c - q * w j - w (j - 1))
    (hP : ∀ a, P (a + 1) = q * P a - P (a - 1))
    (h0 : w 0 = 2 + E * P 0 ^ 2) (h1 : w 2 = 2 + E * P 1 ^ 2)
    (hJ : E * (P 1 ^ 2 - q * P 1 * P 0 + P 0 ^ 2) = (q - 2) * (q + 2 - c)) (a : ℤ) :
    w (2 * a) = 2 + E * P a ^ 2 := by
  have hstep : ∀ j, w (j + 2) = (q ^ 2 - 2) * w j - w (j - 2) + 2 * c * (2 - q) := fun j => by
    have e1 := hw (j + 1)
    have e2 := hw j
    have e3 := hw (j - 1)
    rw [show j + 1 + 1 = j + 2 by ring, add_sub_cancel_right] at e1
    rw [sub_add_cancel, show j - 1 - 1 = j - 2 by ring] at e3
    linear_combination e1 - q * e2 + e3
  suffices h : ∀ a, w (2 * a) = 2 + E * P a ^ 2 ∧ w (2 * (a + 1)) = 2 + E * P (a + 1) ^ 2 ∧
      E * (P (a + 1) ^ 2 - q * P (a + 1) * P a + P a ^ 2) = (q - 2) * (q + 2 - c) from (h a).1
  intro a
  induction a using Int.induction_on with
  | zero => simpa using ⟨h0, h1, hJ⟩
  | succ i ih =>
    obtain ⟨ha, hb, hc⟩ := ih
    have e := hstep (2 * ((i : ℤ) + 1))
    rw [show 2 * ((i : ℤ) + 1) - 2 = 2 * i by ring,
      show 2 * ((i : ℤ) + 1) + 2 = 2 * ((i : ℤ) + 1 + 1) by ring, ha, hb] at e
    have eP := hP ((i : ℤ) + 1)
    rw [add_sub_cancel_right] at eP
    refine ⟨hb, ?_, ?_⟩
    · rw [eP, e]
      linear_combination -2 * hc
    · rw [eP]
      linear_combination hc
  | pred i ih =>
    obtain ⟨ha, hb, hc⟩ := ih
    have e := hstep (2 * -(i : ℤ))
    rw [show 2 * -(i : ℤ) - 2 = 2 * (-(i : ℤ) - 1) by ring,
      show 2 * -(i : ℤ) + 2 = 2 * (-(i : ℤ) + 1) by ring, ha, hb] at e
    have eP := hP (-(i : ℤ))
    have eP' : P (-(i : ℤ) - 1) = q * P (-(i : ℤ)) - P (-(i : ℤ) + 1) := by linear_combination eP
    rw [sub_add_cancel]
    refine ⟨?_, ha, ?_⟩
    · rw [eP']
      linear_combination e - 2 * hc
    · rw [eP']
      linear_combination hc

/-- The values of `S` satisfy the recursion. -/
theorem eval_S_add_one (x : R) (a : ℤ) :
    (S R (a + 1)).eval x = x * (S R a).eval x - (S R (a - 1)).eval x := by
  simp [Chebyshev.S_add_one]

/-- The recursion, with a shift. -/
theorem eval_S_shift (x : R) (a j : ℤ) :
    (S R (a + 1 - j)).eval x = x * (S R (a - j)).eval x - (S R (a - 1 - j)).eval x := by
  rw [add_sub_right_comm, sub_right_comm a 1, eval_S_add_one]

/-- The invariant of the sequence `S`. -/
theorem eval_S_sq (x : R) (a : ℤ) :
    (S R a).eval x ^ 2 + (S R (a - 1)).eval x ^ 2 -
      x * (S R a).eval x * (S R (a - 1)).eval x = 1 := by
  have h := congrArg (eval x) (Chebyshev.S_sq_add_S_sq R (a - 1))
  rw [sub_add_cancel] at h
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one] at h
  linear_combination h

/-- The factor of a band: `S (l / 2 - 1)` for even `l` and the difference of the two parts of the
ratio for odd `l`. -/
def bandFactor (l : ℤ) (s : R) : R :=
  if Even l then (S R (l / 2 - 1)).eval s else (twistBottom R l).eval s - (twistTop R l).eval s

/-- The trace of the loop around the second band. -/
def bandTrace (l : ℤ) (s D : R) : R :=
  2 + D * (bandFactor l s * ((twistTop R l).eval s - (twistBottom R l).eval s))

theorem bandFactor_two_mul (i : ℤ) (s : R) : bandFactor (2 * i) s = (S R (i - 1)).eval s := by
  simp [bandFactor]

theorem bandFactor_two_mul_add_one (i : ℤ) (s : R) :
    bandFactor (2 * i + 1) s = (S R (i - 1)).eval s - (S R i).eval s := by
  rw [bandFactor, if_neg (Int.not_even_two_mul_add_one i), (twistTop_two_mul_add_one R i).1,
    (twistTop_two_mul_add_one R i).2]

theorem bandTrace_two_mul (i : ℤ) (s D : R) :
    bandTrace (2 * i) s D = 2 + D * ((S R (i - 1)).eval s *
      ((S R i).eval s - 2 * (S R (i - 1)).eval s + (S R (i - 2)).eval s)) := by
  rw [bandTrace, bandFactor_two_mul, (twistTop_two_mul R i).1, (twistTop_two_mul R i).2, eval_sub,
    eval_sub]
  ring

theorem bandTrace_two_mul_add_one (i : ℤ) (s D : R) :
    bandTrace (2 * i + 1) s D =
      2 - D * ((S R i).eval s - (S R (i - 1)).eval s) ^ 2 := by
  rw [bandTrace, bandFactor_two_mul_add_one, (twistTop_two_mul_add_one R i).1,
    (twistTop_two_mul_add_one R i).2]
  ring

/-- The root of the relation of `J(k, l)` at the square `c` of the trace of a meridian and the
trace `y` of the product of the pair. -/
def root (k l : ℤ) (c y : R) : R :=
  if Even k then
    (twistBottom R k).eval (bandTrace l (c - y) (2 - y)) -
      (2 - y) * bandFactor l (c - y) * (twistBottom R l).eval (c - y) *
        (S R (k / 2 - 1)).eval (bandTrace l (c - y) (2 - y))
  else (twistBottom R l).eval (c - y) * (twistTop R k).eval (bandTrace l (c - y) (2 - y)) -
    (twistTop R l).eval (c - y) * (twistBottom R k).eval (bandTrace l (c - y) (2 - y))

theorem twistSequence_eq_bandTrace (c y : R) (l : ℤ) :
    twistSequence c (c - y) (2, y) l = bandTrace l (c - y) (2 - y) := by
  have hrec := twistSequence_succ c (c - y) (2, y)
  rcases Int.even_or_odd' l with ⟨i, rfl | rfl⟩
  · rw [eq_two_add_mul_sq (P := fun a => (S R (a - 1)).eval (c - y))
      (E := (c - y - 2) * (2 - y)) hrec
      (fun a => by rw [add_sub_cancel_right, ← eval_S_add_one, sub_add_cancel]) ?_ ?_ ?_ i]
    · rw [bandTrace_two_mul]
      simp [Chebyshev.S_eq (R := R) i]
      ring
    · simp [twistSequence_zero]
    · rw [twistSequence_two]
      simp
      ring
    · simp
      ring
  · rw [eq_two_add_mul_sq (w := fun j => twistSequence c (c - y) (2, y) (j + 1))
      (P := fun a => (S R a).eval (c - y) - (S R (a - 1)).eval (c - y)) (E := -(2 - y))
      (fun j => by
        show twistSequence c (c - y) (2, y) (j + 1 + 1) = _
        rw [hrec, show j + 1 - 1 = j - 1 + 1 by ring])
      (fun a => by linear_combination eval_S_add_one (c - y) a - eval_S_shift (c - y) a 1)
      ?_ ?_ ?_ i]
    · rw [bandTrace_two_mul_add_one]
      ring
    · simp [twistSequence_one]
    · show twistSequence c (c - y) (2, y) (2 + 1) = _
      rw [hrec, show (2 : ℤ) - 1 = 1 from rfl, twistSequence_two, twistSequence_one]
      simp
      ring
    · simp
      ring

/-- The trace of the relation is a sequence of half twists around a loop of the second band. -/
theorem endTraces_eq_twistSequence (c y : R) (k l : ℤ) :
    (endTraces c y true [0, k, -l]).1 = twistSequence c (twistSequence c (c - y) (2, y) l)
      (c - y, twistSequence c (c - y) (2, y) (l - 1)) k := by
  have h : 2 * c - (c - y) * twistSequence c (c - y) (2, y) l -
      twistSequence c (c - y) (2, y) (l + 1) = twistSequence c (c - y) (2, y) (l - 1) := by
    rw [twistSequence_succ]; ring
  simp only [endTraces, addBandTraces, turnTraces, neg_neg, neg_zero, snd_twistTraces_zpow]
  simp only [twistSequence] at h ⊢
  rw [h]

/-- For even `k` the relation less two is `c - y - 2` times the square of the root. -/
theorem endTraces_sub_two_of_even {k : ℤ} (hk : Even k) (l : ℤ) (c y : R) :
    (endTraces c y true [0, k, -l]).1 - 2 = (c - y - 2) * root k l c y ^ 2 := by
  obtain ⟨D, rfl⟩ : ∃ D, y = 2 - D := ⟨2 - y, by ring⟩
  obtain ⟨s, rfl⟩ : ∃ s, c = s + (2 - D) := ⟨c - (2 - D), by ring⟩
  obtain ⟨a, rfl⟩ := hk.two_dvd
  rw [endTraces_eq_twistSequence, twistSequence_eq_bandTrace, twistSequence_eq_bandTrace, root,
    if_pos hk]
  simp only [add_sub_cancel_right, sub_sub_cancel]
  set q := bandTrace l s D with hq
  set ε := D * bandFactor l s * (twistBottom R l).eval s with hε
  have hP : ∀ b : ℤ,
      (1 - ε) * (S R (b + 1 - 1)).eval q - (S R (b + 1 - 2)).eval q =
        q * ((1 - ε) * (S R (b - 1)).eval q - (S R (b - 2)).eval q) -
          ((1 - ε) * (S R (b - 1 - 1)).eval q - (S R (b - 1 - 2)).eval q) := fun b => by
    linear_combination (1 - ε) * eval_S_shift q b 1 - eval_S_shift q b 2
  have h2 : twistSequence (s + (2 - D)) q (s, bandTrace (l - 1) s D) 2 =
      2 + (s - 2) * (1 - ε) ^ 2 ∧
      (s - 2) * ((1 - ε) ^ 2 - q * (1 - ε) + 1) = (q - 2) * (q + 2 - (s + (2 - D))) := by
    rw [twistSequence_two, hε, hq]
    rcases Int.even_or_odd' l with ⟨i, rfl | rfl⟩
    · have e1 := eval_S_add_one s (i - 1)
      have e2 := eval_S_sq s (i - 1)
      rw [sub_add_cancel, show i - 1 - 1 = i - 2 by ring] at e1
      rw [show i - 1 - 1 = i - 2 by ring] at e2
      rw [show 2 * i - 1 = 2 * (i - 1) + 1 by ring, bandTrace_two_mul, bandTrace_two_mul_add_one,
        bandFactor_two_mul, (twistTop_two_mul R i).2, eval_sub, e1,
        show i - 1 - 1 = i - 2 by ring]
      constructor
      · linear_combination 2 * D * e2
      · linear_combination D ^ 2 * (s - 2) * (S R (i - 1)).eval s ^ 2 * e2
    · have e1 : (S R (i - 2)).eval s = s * (S R (i - 1)).eval s - (S R i).eval s := by
        have := eval_S_add_one s (i - 1)
        rw [sub_add_cancel, show i - 1 - 1 = i - 2 by ring] at this
        linear_combination this
      have e2 := eval_S_sq s i
      rw [add_sub_cancel_right, bandTrace_two_mul, bandTrace_two_mul_add_one,
        bandFactor_two_mul_add_one, (twistTop_two_mul_add_one R i).2, e1]
      constructor
      · linear_combination 2 * D * e2
      · linear_combination
          -D ^ 2 * ((S R i).eval s - (S R (i - 1)).eval s) ^ 2 * e2
  have key := eq_two_add_mul_sq (c := s + (2 - D)) (E := s - 2)
    (P := fun b => (1 - ε) * (S R (b - 1)).eval q - (S R (b - 2)).eval q)
    (twistSequence_succ (s + (2 - D)) q (s, bandTrace (l - 1) s D)) hP
    (by simp [twistSequence_zero]) (by simpa using h2.1) (by simpa using h2.2) a
  rw [key, (twistTop_two_mul R a).2, eval_sub, show 2 * a / 2 = a by omega]
  ring

/-- For even `l` and odd `k` the relation less two is `y - 2` times the square of the root. -/
theorem endTraces_sub_two_of_even_right {k l : ℤ} (hk : Odd k) (hl : Even l) (c y : R) :
    (endTraces c y true [0, k, -l]).1 - 2 = (y - 2) * root k l c y ^ 2 := by
  obtain ⟨D, rfl⟩ : ∃ D, y = 2 - D := ⟨2 - y, by ring⟩
  obtain ⟨s, rfl⟩ : ∃ s, c = s + (2 - D) := ⟨c - (2 - D), by ring⟩
  obtain ⟨i, rfl⟩ := hl.two_dvd
  obtain ⟨a, rfl⟩ := hk
  rw [endTraces_eq_twistSequence, twistSequence_eq_bandTrace, twistSequence_eq_bandTrace, root,
    if_neg (Int.not_even_two_mul_add_one a), show 2 * i - 1 = 2 * (i - 1) + 1 by ring,
    bandTrace_two_mul_add_one, (twistTop_two_mul_add_one R a).1, (twistTop_two_mul_add_one R a).2,
    (twistTop_two_mul R i).1, (twistTop_two_mul R i).2, eval_sub, eval_sub,
    show i - 1 - 1 = i - 2 by ring]
  simp only [add_sub_cancel_right, sub_sub_cancel]
  set q := bandTrace (2 * i) s D with hq
  set T := (S R i).eval s - (S R (i - 1)).eval s with hT
  set B := (S R (i - 1)).eval s - (S R (i - 2)).eval s with hB
  have e1 := eval_S_add_one s (i - 1)
  have e2 := eval_S_sq s (i - 1)
  rw [sub_add_cancel, show i - 1 - 1 = i - 2 by ring] at e1
  rw [show i - 1 - 1 = i - 2 by ring] at e2
  have hw := twistSequence_succ (s + (2 - D)) q (s, 2 - D * B ^ 2)
  have h0 : twistSequence (s + (2 - D)) q (s, 2 - D * B ^ 2) (-1) = 2 + -D * T ^ 2 := by
    have h := hw 0
    rw [zero_add, zero_sub, twistSequence_one, twistSequence_zero] at h
    rw [hq, bandTrace_two_mul] at h ⊢
    rw [hT, e1] at *
    rw [hB] at h ⊢
    linear_combination h + 2 * D * e2
  have hJ : -D * (B ^ 2 - q * B * T + T ^ 2) = (q - 2) * (q + 2 - (s + (2 - D))) := by
    rw [hB, hT, hq, bandTrace_two_mul, e1]
    linear_combination D ^ 2 * (s - 2) * (S R (i - 1)).eval s ^ 2 * e2
  have key := eq_two_add_mul_sq (c := s + (2 - D)) (q := q) (E := -D)
    (w := fun j => twistSequence (s + (2 - D)) q (s, 2 - D * B ^ 2) (j - 1))
    (P := fun b => B * (S R (b - 1)).eval q - T * (S R (b - 2)).eval q)
    (fun j => by
      show twistSequence _ _ _ (j + 1 - 1) = _
      rw [show j + 1 - 1 = j - 1 + 1 by ring, hw])
    (fun b => by linear_combination B * eval_S_shift q b 1 - T * eval_S_shift q b 2)
    (by simpa using h0) (by simp [twistSequence_one]; ring) (by simpa using hJ) (a + 1)
  rw [show 2 * a + 1 = 2 * (a + 1) - 1 by ring, key, show a + 1 - 2 = a - 1 by ring]
  simp

end Canon.CharacterVariety.DoubleTwist

end
