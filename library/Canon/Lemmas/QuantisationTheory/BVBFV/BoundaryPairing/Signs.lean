/-
The sign of the pairing against the signs of the parameters of the two functionals.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogForms
import Canon.Lemmas.QuantisationTheory.BVBFV.PairingMirror
import Canon.FieldTheoryResults.BVBFV.BoundaryPairing

/-!
# The sign of the pairing

For fields of given representations and forms of complementary degrees `D` and `E`, the sign of
Wick's rule times the signs of the parameters of the two functionals is the same for all
divisions of `E` over the points.

## Main definitions

* `QuantisationTheory.BVBFV.letterKind`: the kinds of fields of one letter.

## Main results

* `QuantisationTheory.BVBFV.pairingSign_mul_parameterSigns`
* `QuantisationTheory.BVBFV.exists_pairingSign_eq`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open _root_.BVBFV _root_.FieldTheoryResults.BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n k D E : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type}

/-- The kinds of fields of one letter. -/
abbrev letterKind (b : Fin k → Bool) (i : Fin k → ι) : Fin k → WordKind ι := fun a =>
  (b a, ⟨[i a], List.cons_ne_nil _ _⟩)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] in
/-- A sum over ordered pairs taken from either entry. -/
theorem sum_lt_comm {R : Type*} [AddCommMonoid R] (f : Fin k → Fin k → R) :
    ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a' < a), f a a' =
      ∑ a', ∑ a ∈ Finset.univ.filter (fun a => a' < a), f a a' :=
  Finset.sum_comm' fun a a' => by simp

/-- The representation part of the parity of a field of one letter, modulo two. -/
def letterParity (n : ℕ) (inA : Bool) : ZMod 2 :=
  if inA then 1 else (n : ZMod 2) + 1

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] in
/-- The parity of a parameter of a field of one letter, modulo two. -/
theorem cast_compositeDegree (inA : Bool) (q : ℕ) :
    ((compositeDegree n inA 1 - (q : ℤ) : ℤ) : ZMod 2) = letterParity n inA + (q : ZMod 2) := by
  cases inA <;> simp [compositeDegree, letterParity, CharTwo.sub_eq_add]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] in
/-- The parity in the sign of Wick's rule, modulo two. -/
theorem cast_pairingParity (inA : Bool) (q : Fin (n + 1)) :
    ((pairingParity n inA q : ℤ) : ZMod 2) = letterParity n inA + ((q : ℕ) : ZMod 2) := by
  cases inA <;> simp [pairingParity, letterParity]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] in
/-- The parities of conjugate fields agree. -/
theorem letterParity_not (inA : Bool) : letterParity n (!inA) = letterParity n inA + (n : ZMod 2) := by
  cases inA <;> simp [letterParity] <;> generalize (n : ZMod 2) = x <;> revert x <;> decide

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] in
/-- The four signs together, modulo two: `x` are the parities of the representations, `y` the
degrees, `u` marks the fields `𝔸`, `d` and `e` are the total degrees. -/
theorem sum_pairingParity_eq (x y u : Fin k → ZMod 2) (m d e : ZMod 2) (he : ∑ a, y a = e) :
    (∑ a, ((x a + y a) * (1 + y a) + m * u a)) +
          (∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), (x a + y a) * (x a' + y a')) +
          (∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), (m + y a) * y a') +
        (∑ a, (x a + y a) * (d + e + d + ∑ a' ∈ Finset.univ.filter (fun a' => a' < a), y a')) +
      (∑ a, (x a + y a) * (d + e + e + ∑ a' ∈ Finset.univ.filter (fun a' => a' < a), (m + y a'))) =
    (∑ a, x a) + m * (∑ a, u a) + (d + e) * ((∑ a, x a) + e) +
      (∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), (x a * x a' + m * x a')) +
      (∑ a, x a) * e := by
  have hle : ∀ f : Fin k → ZMod 2, ∀ c : ZMod 2,
      ∑ a, (x a + y a) * (c + ∑ a' ∈ Finset.univ.filter (fun a' => a' < a), f a') =
        ((∑ a, x a) + e) * c +
          ∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), (x a' + y a') * f a := fun f c => by
    simp only [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, he]
    simp only [Finset.mul_sum]
    rw [sum_lt_comm fun a a' => (x a + y a) * f a']
  have hdiag : ∀ a b c : ZMod 2, (a + b) * (1 + b) + c = a + a * b + c := by decide
  have hpair : ∀ a b a' b' c : ZMod 2, (a + b) * (a' + b') + (c + b) * b' + (a' + b') * b +
      (a' + b') * (c + b) = a * a' + c * a' + (a * b' + a' * b) := by decide
  have hcoef : ∀ a b s : ZMod 2, s * (a + b + a) + s * (a + b + b) = (a + b) * s := by decide
  have hmul := sum_mul_sum_eq x y
  rw [hle, hle]
  have hu : ∑ a, m * u a = m * ∑ a, u a := (Finset.mul_sum _ _ _).symm
  simp only [hdiag, Finset.sum_add_distrib]
  have hsum := Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => Finset.sum_congr rfl
    (fun a' (_ : a' ∈ Finset.univ.filter (fun a' => a < a')) =>
      hpair (x a) (y a) (x a') (y a') m))
  simp only [Finset.sum_add_distrib] at hsum hmul ⊢
  rw [he] at hmul
  linear_combination hsum + hcoef d e ((∑ a, x a) + e) - hmul + hu

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] in
/-- **The sign of Wick's rule times those of the parameters**: its exponent `s` modulo two. -/
theorem pairingSign_mul_parameterSigns (b : Fin k → Bool) (i : Fin k → ι)
    (γ : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (δ : (Fin k → N) → PowerVector n k [⋀^Fin E]→L[ℝ] ℝ) {s : ℤ}
    (hs : (s : ZMod 2) = (∑ a, letterParity n (b a)) +
      (n : ZMod 2) * (∑ a, if b a then 1 else 0) +
      ((D : ZMod 2) + (E : ZMod 2)) * ((∑ a, letterParity n (b a)) + (E : ZMod 2)) +
      (∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'),
        (letterParity n (b a) * letterParity n (b a') + (n : ZMod 2) * letterParity n (b a'))) +
      (∑ a, letterParity n (b a)) * (E : ZMod 2))
    (q : Fin k → Fin (n + 1)) (hqE : ∑ a, (q a : ℕ) = E) (hDE : D + E = k * n) :
    pairingSign n b q *
        (((formTerm γ).parameterExponent (letterKind b i) (fun a => (q a : ℕ))).negOnePow : ℤˣ) *
      (((formTerm δ).parameterExponent (letterKind (fun a => !b a) i)
        (fun a => ((q a).rev : ℕ))).negOnePow : ℤˣ) = ((s.negOnePow : ℤˣ) : ℤ) := by
  classical
  set x : Fin k → ZMod 2 := fun a => letterParity n (b a) with hx
  simp only [pairingSign, interleavingSign]
  simp only [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  congr 2
  rw [Int.negOnePow_eq_iff, ← ZMod.intCast_eq_zero_iff_even, Int.cast_sub, sub_eq_zero, hs]
  have hrev : ∀ a, (((q a).rev : ℕ) : ZMod 2) = (n : ZMod 2) + ((q a : ℕ) : ZMod 2) := fun a => by
    rw [show (((q a).rev : ℕ)) = n - (q a : ℕ) by simp [Fin.val_rev],
      Nat.cast_sub (Nat.lt_succ_iff.1 (q a).isLt), CharTwo.sub_eq_add]
  have hF : ∀ a, ((compositeDegree n (b a) 1 : ℤ) : ZMod 2) = x a := fun a => by
    simpa [hx] using cast_compositeDegree (n := n) (b a) 0
  have hG : ∀ a, ((compositeDegree n (!b a) 1 : ℤ) : ZMod 2) = x a + (n : ZMod 2) := fun a => by
    rw [hx, ← letterParity_not]
    simpa using cast_compositeDegree (n := n) (!b a) 0
  have hkn : ((k * n : ℕ) : ZMod 2) = (D : ZMod 2) + (E : ZMod 2) := by
    rw [← hDE, Nat.cast_add]
  have hG' : ∀ a, x a + (n : ZMod 2) + ((n : ZMod 2) + ((q a : ℕ) : ZMod 2)) =
      x a + ((q a : ℕ) : ZMod 2) := fun a => by
    linear_combination CharTwo.add_self_eq_zero (n : ZMod 2)
  simp only [CornerTerm.parameterExponent, List.length_singleton]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_sub, apply_ite (Int.cast :
    ℤ → ZMod 2), Int.cast_one, Int.cast_zero, cast_pairingParity, Int.cast_natCast,
    Nat.cast_add, Nat.cast_sum, hkn, hF, hG, hrev, CharTwo.sub_eq_add, hG']
  rw [← sum_pairingParity_eq x (fun a => ((q a : ℕ) : ZMod 2)) (fun a => if b a then 1 else 0)
    (n : ZMod 2) (D : ZMod 2) (E : ZMod 2) (by rw [← hqE, Nat.cast_sum])]
  simp only [hx, mul_ite, mul_one, mul_zero]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] in
/-- **The sign of Wick's rule times those of the parameters** is the same for all degrees of the
fields with the same total. -/
theorem exists_pairingSign_eq (b : Fin k → Bool) (i : Fin k → ι)
    (γ : (Fin k → N) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (δ : (Fin k → N) → PowerVector n k [⋀^Fin E]→L[ℝ] ℝ) :
    ∃ s : ℂ, ∀ q : Fin k → Fin (n + 1), ∑ a, (q a : ℕ) = E → D + E = k * n →
      pairingSign n b q *
          (((formTerm γ).parameterExponent (letterKind b i) (fun a => (q a : ℕ))).negOnePow :
            ℤˣ) *
        (((formTerm δ).parameterExponent (letterKind (fun a => !b a) i)
          (fun a => ((q a).rev : ℕ))).negOnePow : ℤˣ) = s :=
  ⟨_, pairingSign_mul_parameterSigns b i γ δ
    ((Int.cast_natCast _).trans (ZMod.natCast_zmod_val _))⟩

end QuantisationTheory.BVBFV

end
