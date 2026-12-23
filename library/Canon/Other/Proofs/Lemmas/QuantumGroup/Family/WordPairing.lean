import Canon.Other.Proofs.Lemmas.QuantumGroup.HalfAlgebra.Pairing
import Canon.Other.Proofs.Lemmas.QuantumGroup.Triangular.Model
import Canon.Other.Proofs.QuantumGroup.QuantumInteger
import Mathlib.Data.List.Perm.Basic

/-!
# The pairing of words and series with the values of the canonical element

The pairing of the half on monomials is a sum of powers of the parameter, so it makes sense over
every commutative ring and commutes with ring homomorphisms. A word-indexed series is canonical
when it is inverse to this pairing up to the scalar `∏ (q_i - q_i⁻¹) q ^ ((β, β) / 2 - ∑ d_i β_i)`
of each degree `β`; over a field this says that it represents the quasi-R-matrix, and the
condition is kept by ring homomorphisms.

## Main definitions

* `Canon.CartanDatum.wordPairing`: the pairing of two words.
* `Canon.CartanDatum.IsCanonicalSeries`: a series inverse to the pairing.
-/

noncomputable section

open Finsupp

namespace Canon

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I}

/-- The degree of a word counts its letters. -/
lemma wordDegree_apply_eq_count [DecidableEq I] (a : List I) (i : I) :
    Pos.wordDegree a i = a.count i := by
  induction a with
  | nil => simp
  | cons j a ih =>
    rw [Pos.wordDegree_cons, Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply]
    simp [beq_iff_eq, add_comm]

/-- Words have the same degree exactly when they are permutations of each other. -/
lemma wordDegree_eq_iff_perm {a b : List I} :
    Pos.wordDegree a = Pos.wordDegree b ↔ a.Perm b := by
  classical
  refine ⟨fun h => List.perm_iff_count.2 fun i => ?_, fun h => Finsupp.ext fun i => ?_⟩
  · exact Nat.cast_injective (R := ℤ)
      (by rw [← wordDegree_apply_eq_count, ← wordDegree_apply_eq_count, h])
  · rw [wordDegree_apply_eq_count, wordDegree_apply_eq_count, List.perm_iff_count.1 h]

namespace CartanDatum

variable (D) {S : Type*} [CommRing S] (q : Sˣ)

open scoped Classical in
/-- The pairing of two words, by the derivation rule of the first letter. -/
def wordPairing : List I → List I → S
  | [], b => if b = [] then 1 else 0
  | i :: a, b => ∑ p : Fin b.length, if b[p] = i then
      ((q ^ D.form (single i 1) (Pos.wordDegree (b.take p)) : Sˣ) : S) *
        wordPairing a (b.eraseIdx p) else 0

/-- The exponent `(β, β) / 2 - ∑ d_i β_i` of the scalar of degree `β`. -/
def seriesExponent (β : I →₀ ℤ) : ℤ :=
  (D.form β β - 2 * β.sum fun i n => (D.d i : ℤ) * n) / 2

/-- The scalar of the series at a word. -/
def wordScalar (a : List I) : S :=
  (a.map fun i => ((q ^ D.d i : Sˣ) : S) - (((q ^ D.d i)⁻¹ : Sˣ) : S)).prod *
    ((q ^ D.seriesExponent (Pos.wordDegree a) : Sˣ) : S)

/-- `θ` has value `1` at the empty word, pairs words of equal degree, and in each degree is the
inverse of the pairing times the scalar of the degree. -/
structure IsCanonicalSeries (θ : List I → List I →₀ S) : Prop where
  nil : θ [] = Finsupp.single [] 1
  perm : ∀ a, ∀ b ∈ (θ a).support, a.Perm b
  sum_pairing : ∀ x y : List I, x.Perm y → open Classical in
    ∑ a ∈ x.permutations.toFinset, (θ a).sum (fun b r =>
      r * D.wordPairing q x a.reverse * D.wordPairing q b y) =
    D.wordScalar q x * D.wordPairing q x y

variable {D} {q}

/-- The pairing of a power of one generator with itself. -/
lemma wordPairing_replicate (i : I) (n : ℕ) :
    D.wordPairing q (List.replicate n i) (List.replicate n i) =
      (((q ^ D.d i) ^ (n * (n - 1) / 2) : Sˣ) : S) * qFactorial (q ^ D.d i) n := by
  induction n with
  | zero => simp [wordPairing, qFactorial]
  | succ n ih =>
    classical
    have hsum : ∑ j ∈ Finset.range (n + 1), ((q ^ ((D.d i : ℤ) * (2 * j)) : Sˣ) : S) =
        (((q ^ D.d i) ^ n : Sˣ) : S) * qNat (q ^ D.d i) (n + 1) := by
      rw [qNat, Finset.mul_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      rw [← Units.val_mul, ← pow_mul, ← zpow_natCast q (D.d i), ← zpow_natCast q (D.d i * n),
        ← zpow_mul, ← zpow_add]
      congr 2
      push_cast [show j ≤ n by omega]
      ring
    rw [List.replicate_succ, wordPairing]
    simp only [← List.replicate_succ, Fin.getElem_fin, List.getElem_replicate, if_true]
    rw [Fin.sum_univ_eq_sum_range (fun p => ((q ^ D.form (single i 1)
        (Pos.wordDegree ((List.replicate (n + 1) i).take p)) : Sˣ) : S) *
        D.wordPairing q (List.replicate n i) ((List.replicate (n + 1) i).eraseIdx p)),
      List.length_replicate]
    have hterm : ∀ p ∈ Finset.range (n + 1), ((q ^ D.form (single i 1)
        (Pos.wordDegree ((List.replicate (n + 1) i).take p)) : Sˣ) : S) *
        D.wordPairing q (List.replicate n i) ((List.replicate (n + 1) i).eraseIdx p) =
        ((q ^ ((D.d i : ℤ) * (2 * p)) : Sˣ) : S) *
          D.wordPairing q (List.replicate n i) (List.replicate n i) := fun p hp => by
      have := Finset.mem_range.1 hp
      have hdeg : ∀ m : ℕ, Pos.wordDegree (List.replicate m i) = single i (m : ℤ) := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [List.replicate_succ, Pos.wordDegree_cons, ih, Nat.cast_succ,
            add_comm (m : ℤ), single_add]
      rw [List.take_replicate, List.eraseIdx_replicate, if_pos this, Nat.min_eq_left this.le,
        hdeg, Nat.add_sub_cancel]
      congr 3
      simp [CartanDatum.dot_self]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum, ih,
      show (n + 1) * (n + 1 - 1) / 2 = n + n * (n - 1) / 2 by
        rcases n with _ | n
        · rfl
        · simp only [Nat.add_sub_cancel]
          rw [show (n + 1 + 1) * (n + 1) = (n + 1) * n + (n + 1) * 2 by ring,
            Nat.add_mul_div_right _ _ two_pos, add_comm],
      pow_add, Units.val_mul]
    simp only [qFactorial, Finset.prod_range_succ, qInt_natCast]
    ring

variable {T : Type*} [CommRing T] (φ : S →+* T)

/-- Ring maps respect the pairing of words. -/
lemma map_wordPairing : ∀ a b : List I,
    φ (D.wordPairing q a b) = D.wordPairing (Units.map (φ : S →* T) q) a b
  | [], b => by simp only [wordPairing]; split_ifs <;> simp
  | i :: a, b => by
    simp only [wordPairing, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [map_mul, map_wordPairing a, ← map_zpow, Units.coe_map]; rfl
    · exact map_zero _

/-- Ring maps respect the scalar of a word. -/
lemma map_wordScalar (a : List I) :
    φ (D.wordScalar q a) = D.wordScalar (Units.map (φ : S →* T) q) a := by
  simp only [wordScalar, map_mul, map_list_prod, List.map_map, Function.comp_def, map_sub]
  simp [← map_zpow, ← map_pow, ← map_inv, Units.coe_map]

/-- The image of a canonical series is canonical at the image of the parameter. -/
theorem IsCanonicalSeries.map {θ : List I → List I →₀ S} (h : D.IsCanonicalSeries q θ) :
    D.IsCanonicalSeries (Units.map (φ : S →* T) q)
      fun a => (θ a).mapRange φ (map_zero φ) where
  nil := by simp [h.nil]
  perm a b hb := h.perm a b (Finsupp.support_mapRange hb)
  sum_pairing x y hxy := by
    have e := congrArg φ (h.sum_pairing x y hxy)
    simp only [map_sum, map_mul, map_wordScalar, map_wordPairing] at e
    rw [← e]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_finsuppSum, Finsupp.sum_mapRange_index fun b => by simp]
    simp only [map_mul, map_wordPairing]

end CartanDatum

end Canon

namespace Canon.RootDatum.TriangularModel.Pos

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

open scoped Classical in
/-- The derivative of a monomial deletes the letter at each of its places. -/
lemma leftDeriv_word (i : I) : ∀ b : List I,
    leftDeriv D q i (b.map (theta D q)).prod = ∑ p : Fin b.length, if b[p] = i then
      ((q ^ D.form (single i 1) (wordDegree (b.take p)) : kˣ) : k) •
        ((b.eraseIdx p).map (theta D q)).prod else 0
  | [] => by simp
  | l :: b => by
    simp only [List.map_cons, List.prod_cons, leftDeriv_mul, leftDeriv_theta, leftDeriv_word i b,
      List.length_cons, Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · by_cases h : l = i <;> simp [h]
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, List.take_succ_cons,
        List.eraseIdx_cons_succ, wordDegree_cons, map_add, twist_theta]
      split_ifs
      · simp [smul_smul, zpow_add, mul_comm]
      · simp

/-- On monomials the pairing is the pairing of words. -/
theorem pairing_word : ∀ a b : List I,
    pairing D q (a.map (theta D q)).prod (b.map (theta D q)).prod = D.wordPairing q a b
  | [], [] => by simp [CartanDatum.wordPairing, pairing_one_left]
  | [], l :: b => by simp [CartanDatum.wordPairing, pairing_one_left]
  | i :: a, b => by
    rw [List.map_cons, List.prod_cons, pairing_theta_mul, leftDeriv_word, map_sum,
      CartanDatum.wordPairing]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [map_smul, pairing_word a, smul_eq_mul]
    · exact map_zero _

/-- The anti-automorphism reverses monomials. -/
lemma rev_word (a : List I) :
    rev D q (a.map (theta D q)).prod = (a.reverse.map (theta D q)).prod := by
  induction a with
  | nil => simp
  | cons i a ih => simp [ih]

end Canon.RootDatum.TriangularModel.Pos

end
