import Canon.Other.Proofs.Lemmas.LinearAlgebra.BandedFamily.Comp
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Words and polynomials in banded operators

A word in banded operators is banded within the sum of their radii, and so is a product of binomials
`U ^ N - A ^ (e * N)` in a banded operator `U`. Away from the edge these act as the word and as the
polynomial in the maps by which the letters act, and their denominators do not vanish where those
of the letters do not within that reach.

## Main definitions

* `Canon.BandedFamily.wordFamily`: the product of a list of banded operators;
* `Canon.BandedFamily.binomialFamily`: the product of the binomials in a banded operator.

## Main results

* `Canon.BandedFamily.ActsAt.wordFamily`, `Canon.BandedFamily.ActsAt.binomialFamily`
-/

noncomputable section

open MvPolynomial Finset

namespace Canon.BandedFamily

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {K : Type*} [Field K] [Algebra ℂ K]

/-- The product of a list of banded operators, the last one acting first. -/
def wordFamily : List (BandedFamily ι κ) → BandedFamily ι κ
  | [] => 1
  | T :: w => T * wordFamily w

/-- The sum of the radii of the letters of a word. -/
def wordRadius (w : List (BandedFamily ι κ)) : ℕ := (w.map radius).sum

/-- The radius of a word is at most the sum of the radii of its letters. -/
lemma radius_wordFamily_le (w : List (BandedFamily ι κ)) :
    (wordFamily w).radius ≤ wordRadius w := by
  induction w with
  | nil => simp [wordFamily, wordRadius, show (1 : BandedFamily ι κ) = scalar 0 from rfl]
  | cons T w ih => exact (radius_mul_le _ _).trans (Nat.add_le_add_left ih _)

/-- A point within `m` of a translate by a shift of a word is within `m` and the radius of the
word of the point. -/
lemma abs_sub_le_add_wordRadius {w : List (BandedFamily ι κ)} {s : ι → ℤ}
    (hs : s ∈ (wordFamily w).shifts) {m : ℕ} {σ τ : ι → ℤ} (i : ι)
    (h : |τ i - (σ + s) i| ≤ m) : |τ i - σ i| ≤ m + wordRadius w := by
  have hs' := (abs_le_radius _ hs i).trans (Nat.cast_le.2 (radius_wordFamily_le w))
  calc |τ i - σ i| = |(τ i - (σ + s) i) + s i| := by simp [sub_add_eq_sub_sub]
    _ ≤ |τ i - (σ + s) i| + |s i| := abs_add_le _ _
    _ ≤ _ := add_le_add h hs'

/-- The denominator of a word does not vanish where those of the letters do not within reach. -/
lemma aeval_den_wordFamily_ne_zero {A : K} (hA : A ≠ 0) (w : List (BandedFamily ι κ))
    {σ : ι → ℤ} (h : ∀ T ∈ w, ∀ τ : ι → ℤ, (∀ i, |τ i - σ i| ≤ wordRadius w) →
      aeval (point A τ) T.den ≠ 0) :
    aeval (point A σ) (wordFamily w).den ≠ 0 := by
  induction w generalizing σ with
  | nil => exact aeval_den_scalar_ne_zero 0 hA σ
  | cons T w ih =>
    have hle : wordRadius w ≤ wordRadius (T :: w) := by simp [wordRadius]
    refine aeval_den_mul_ne_zero hA (ih fun T' hT' τ hτ => ?_) fun s hs => ?_
    · exact h T' (List.mem_cons_of_mem _ hT') τ fun i => (hτ i).trans (Nat.cast_le.2 hle)
    · exact h T List.mem_cons_self _ fun i =>
        (abs_sub_le_add_wordRadius hs i (m := 0) (by simp)).trans (by simpa using hle)

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {e : (ι → ℤ) → κ → W} {A : ℂ}

/-- A word acts as the product of the maps where each letter acts within reach. -/
lemma ActsAt.wordFamily (hA : A ≠ 0) (w : List (BandedFamily ι κ × Module.End ℂ W))
    {σ : ι → ℤ} (h : ∀ p ∈ w, ∀ τ : ι → ℤ,
      (∀ i, |τ i - σ i| ≤ wordRadius (w.map Prod.fst)) → p.1.ActsAt e p.2 A τ) :
    (BandedFamily.wordFamily (w.map Prod.fst)).ActsAt e (w.map Prod.snd).prod A σ := by
  induction w generalizing σ with
  | nil => exact actsAt_one e hA σ
  | cons p w ih =>
    have hle : wordRadius (w.map Prod.fst) ≤ wordRadius ((p :: w).map Prod.fst) := by
      simp [wordRadius]
    refine ActsAt.mul hA (ih fun q hq τ hτ => ?_) fun s hs => ?_
    · exact h q (List.mem_cons_of_mem _ hq) τ fun i => (hτ i).trans (Nat.cast_le.2 hle)
    · exact h p List.mem_cons_self _ fun i =>
        (abs_sub_le_add_wordRadius hs i (m := 0) (by simp)).trans (by simpa using hle)

/-- The product over `es` of `U ^ N - A ^ (e * N)` as a banded operator. -/
def binomialFamily (U : BandedFamily ι κ) (N : ℕ) (es : List ℤ) : BandedFamily ι κ :=
  wordFamily (es.map fun e => U ^ N - scalar (e * N))

/-- The reach of the product of binomials. -/
lemma wordRadius_binomial_le (U : BandedFamily ι κ) (N : ℕ) (es : List ℤ) :
    wordRadius (es.map fun e => U ^ N - scalar (e * N)) ≤ es.length * (N * U.radius) := by
  induction es with
  | nil => simp [wordRadius]
  | cons e es ih =>
    simp only [List.map_cons, wordRadius, List.sum_cons, List.length_cons, Nat.succ_mul] at ih ⊢
    have h1 : (U ^ N - scalar (e * N)).radius ≤ N * U.radius :=
      (radius_sub_le _ _).trans (max_le (radius_pow_le U N) (by simp))
    omega

/-- A point within the reach of the binomials and then of a power is within that of one more. -/
lemma abs_sub_le_of_binomial {U : BandedFamily ι κ} {N : ℕ} {es : List ℤ} {σ τ υ : ι → ℤ} (i : ι)
    (hυ : |υ i - τ i| ≤ N * U.radius)
    (hτ : |τ i - σ i| ≤ wordRadius (es.map fun e => U ^ N - scalar (e * N))) :
    |υ i - σ i| ≤ (es.length + 1 : ℕ) * (N * U.radius) := by
  calc |υ i - σ i| ≤ |υ i - τ i| + |τ i - σ i| := abs_sub_le _ _ _
    _ ≤ (N * U.radius : ℕ) + (es.length * (N * U.radius) : ℕ) := add_le_add (by exact_mod_cast hυ)
        (hτ.trans (Nat.cast_le.2 (wordRadius_binomial_le U N es)))
    _ = _ := by push_cast; ring

/-- The denominator of the binomials does not vanish where that of `U` does not within reach. -/
lemma aeval_den_binomialFamily_ne_zero {A : K} (hA : A ≠ 0) (U : BandedFamily ι κ) (N : ℕ)
    (es : List ℤ) {σ : ι → ℤ}
    (h : ∀ τ : ι → ℤ, (∀ i, |τ i - σ i| ≤ (es.length + 1 : ℕ) * (N * U.radius)) →
      aeval (point A τ) U.den ≠ 0) :
    aeval (point A σ) (binomialFamily U N es).den ≠ 0 := by
  refine aeval_den_wordFamily_ne_zero hA _ fun T hT τ hτ => ?_
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hT
  exact aeval_den_sub_ne_zero
    (aeval_den_pow_ne_zero hA N fun υ hυ => h υ fun i => abs_sub_le_of_binomial i (hυ i) (hτ i))
    (aeval_den_scalar_ne_zero _ hA τ)

/-- The product of binomials acts as the polynomial in the map by which `U` acts within reach. -/
lemma ActsAt.binomialFamily (hA : A ≠ 0) {U : BandedFamily ι κ} {f : Module.End ℂ W} (N : ℕ)
    (es : List ℤ) {σ : ι → ℤ}
    (h : ∀ τ : ι → ℤ, (∀ i, |τ i - σ i| ≤ (es.length + 1 : ℕ) * (N * U.radius)) →
      U.ActsAt e f A τ) :
    (BandedFamily.binomialFamily U N es).ActsAt e (Polynomial.aeval f
      (es.map fun x : ℤ => Polynomial.X ^ N - Polynomial.C (A ^ (x * (N : ℤ)))).prod) A σ := by
  have hw := ActsAt.wordFamily (e := e) hA
    (es.map fun x => (U ^ N - scalar (x * N), f ^ N - A ^ (x * N) • (1 : Module.End ℂ W)))
    (σ := σ) fun p hp τ hτ => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
      refine (ActsAt.pow hA N fun υ hυ => h υ fun i => abs_sub_le_of_binomial i (hυ i) ?_).sub
        (actsAt_scalar e hA _ τ)
      simpa [List.map_map, Function.comp_def] using hτ i
  rw [List.map_map, List.map_map] at hw
  rw [map_list_prod, List.map_map]
  refine Eq.mp ?_ hw
  simp [BandedFamily.binomialFamily, Function.comp_def, Algebra.algebraMap_eq_smul_one]

end Canon.BandedFamily

end
