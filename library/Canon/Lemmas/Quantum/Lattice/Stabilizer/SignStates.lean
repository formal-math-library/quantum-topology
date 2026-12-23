/-
States with given signs at commuting Pauli words.
-/
import Canon.Lemmas.Quantum.Lattice.LimitStateExistence
import Canon.Lemmas.Quantum.Lattice.Stabilizer.PauliWords
import Canon.Lemmas.Quantum.Lattice.TracialState
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# States with given signs at commuting Pauli words

A stabilizer family is a family of self-adjoint Pauli words that commute. If their exponents are
linearly independent, every choice of signs is taken by a state. A state with given signs at the
words vanishes at the words that do not commute with all of them. If only the products of the family
commute with all of it, the signs determine the state.

## Main definitions

* `Quantum.Lattice.IsStabilizerFamily s`: the words `s` are self-adjoint and commute.
* `Quantum.Lattice.IsSignState ι s σ φ`: `φ` is a state with the values `σ` at the words `s`.

## Main results

* `Quantum.Lattice.IsStabilizerFamily.exists_isSignState`: existence.
* `Quantum.Lattice.IsSignState.apply_mul_word`, `exists_apply_mul_word`: the stabilizers act on the
  state as their signs, and their products as numbers.
* `Quantum.Lattice.IsSignState.ext`: uniqueness.
-/

open scoped ComplexOrder
open CStarAlgebra (IsState)

namespace Quantum.Lattice

variable {A : Type*} [CStarAlgebra A]

/-- Half of one plus a self-adjoint involution times a sign is a star projection. -/
theorem isStarProjection_sign {S : A} (hs : star S = S) (h2 : S * S = 1) {c : ℝ} (hc : c * c = 1) :
    IsStarProjection ((1 / 2 : ℂ) • (1 + (c : ℂ) • S)) := by
  have hc' : (c : ℂ) * c = 1 := by exact_mod_cast hc
  refine ⟨?_, by simp [IsSelfAdjoint, star_smul, star_add, hs]⟩
  rw [IsIdempotentElem, smul_mul_smul_comm, mul_add, add_mul, add_mul, one_mul, mul_one,
    smul_mul_smul_comm, h2, hc', one_mul, one_smul]
  module

/-- A state with a sign at a self-adjoint involution treats it as this number. -/
theorem apply_mul_of_sign {φ : A →ₗ[ℂ] ℂ} (hφ : IsState φ) {S : A} (hs : star S = S)
    (h2 : S * S = 1) {c : ℝ} (hc : c * c = 1) (h : φ S = c) (x : A) :
    φ (S * x) = c * φ x ∧ φ (x * S) = c * φ x := by
  have hc' : (c : ℂ) * c = 1 := by exact_mod_cast hc
  have h1 : φ ((1 / 2 : ℂ) • (1 + (c : ℂ) • S)) = 1 := by
    rw [map_smul, map_add, map_smul, hφ.apply_one, h, smul_eq_mul, smul_eq_mul, hc']
    norm_num
  obtain ⟨ha, hb⟩ := hφ.apply_compress (isStarProjection_sign hs h2 hc) h1 x
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, map_smul, map_add,
    smul_eq_mul] at ha hb
  exact ⟨by linear_combination 2 * (c : ℂ) * ha - φ (S * x) * hc',
    by linear_combination 2 * (c : ℂ) * hb - φ (x * S) * hc'⟩

variable {V : Type*} {I : Type*}

/-- A word that is not the identity anticommutes with some word. -/
theorem exists_wordPairing_eq_one {p : V →₀ ZMod 2 × ZMod 2} (hp : p ≠ 0) :
    ∃ q, wordPairing p q = 1 := by
  classical
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 hp
  have key : ∀ s : ZMod 2 × ZMod 2,
      wordPairing p (Finsupp.single x s) = (p x).2 * s.1 + s.2 * (p x).1 := fun s => by
    rw [wordPairing, wordSign, wordSign, Finsupp.sum_single_index (by simp)]
    congr 1
    rw [Finsupp.sum, Finset.sum_eq_single x (fun y _ hy => by
      rw [Finsupp.single_eq_of_ne (by simpa using hy)]; simp) fun h => by
        rw [Finsupp.notMem_support_iff.1 h]; simp]
    simp
  rcases bit_eq_zero_or_one (p x).1 with h1 | h1
  · rcases bit_eq_zero_or_one (p x).2 with h2 | h2
    · exact absurd (Prod.ext h1 h2) hx
    · exact ⟨Finsupp.single x (1, 0), by rw [key, h2]; simp⟩
  · exact ⟨Finsupp.single x (0, 1), by rw [key, h1]; simp⟩

/-- Words without a common site commute. -/
theorem wordPairing_eq_zero_of_disjoint {p q : V →₀ ZMod 2 × ZMod 2}
    (h : ∀ x, q x ≠ 0 → p x = 0) : wordPairing p q = 0 := by
  have h1 : ∀ x, p x = 0 ∨ q x = 0 := fun x => (em (q x = 0)).symm.imp_left (h x)
  rw [wordPairing, wordSign, wordSign, Finsupp.sum, Finsupp.sum, Finset.sum_eq_zero fun x _ => ?_,
    Finset.sum_eq_zero fun x _ => ?_, add_zero] <;> rcases h1 x with h | h <;> simp [h]

/-- When every site is in finitely many words, every word violates finitely many of them. -/
theorem finite_wordPairing_ne_zero {s : I → V →₀ ZMod 2 × ZMod 2}
    (hloc : ∀ x, {i | s i x ≠ 0}.Finite)
    (q : V →₀ ZMod 2 × ZMod 2) : {i | wordPairing (s i) q ≠ 0}.Finite := by
  refine (q.support.finite_toSet.biUnion fun x _ => hloc x).subset fun i hi => ?_
  by_contra h
  simp only [Set.mem_iUnion, Finset.mem_coe, Finsupp.mem_support_iff, exists_prop, not_exists,
    not_and, Set.mem_ofPred_eq, not_not] at h
  exact hi (wordPairing_eq_zero_of_disjoint h)

/-- A stabilizer family: self-adjoint Pauli words that commute. -/
structure IsStabilizerFamily (s : I → V →₀ ZMod 2 × ZMod 2) : Prop where
  wordSign_self : ∀ i, wordSign (s i) (s i) = 0
  wordPairing_eq_zero : ∀ i j, wordPairing (s i) (s j) = 0

/-- Products of stabilizers commute with all of them. -/
theorem IsStabilizerFamily.wordPairing_eq_zero_of_mem_span {s : I → V →₀ ZMod 2 × ZMod 2}
    (hs : IsStabilizerFamily s) {q : V →₀ ZMod 2 × ZMod 2}
    (hq : q ∈ Submodule.span (ZMod 2) (Set.range s)) (i : I) : wordPairing (s i) q = 0 := by
  rw [wordPairing_comm, ← wordPairingMap_apply]
  refine (Submodule.span_le (p := LinearMap.ker (wordPairingMap (s i)))).2 ?_ hq
  rintro _ ⟨j, rfl⟩
  exact hs.wordPairing_eq_zero j i

variable [DecidableEq V]

/-- The functional `φ` is a state with the values `σ` at the words of the family `s`. -/
structure IsSignState (ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A)
    (s : I → V →₀ ZMod 2 × ZMod 2) (σ : I → ℝ) (φ : A →ₗ[ℂ] ℂ) : Prop where
  isState : IsState φ
  apply_word : ∀ i, φ (pauliWord ι (s i)) = σ i

variable {ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A} {s : I → V →₀ ZMod 2 × ZMod 2}
  {σ : I → ℝ}

namespace IsStabilizerFamily

/-- The words of a stabilizer family are self-adjoint. -/
theorem star_pauliWord (hs : IsStabilizerFamily s) (i : I) :
    star (pauliWord ι (s i)) = pauliWord ι (s i) := by
  rw [IsQuasiLocalAlgebra.star_pauliWord, hs.wordSign_self, bitSign_zero, one_smul]

/-- They are involutions. -/
theorem pauliWord_mul_self (hs : IsStabilizerFamily s) (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (i : I) : pauliWord ι (s i) * pauliWord ι (s i) = 1 := by
  have h := hι.star_pauliWord_mul_self (s i)
  rwa [hs.star_pauliWord] at h

/-- They commute. -/
theorem commute (hs : IsStabilizerFamily s) (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (i j : I) :
    Commute (pauliWord ι (s i)) (pauliWord ι (s j)) := by
  rw [commute_iff_eq, hι.pauliWord_comm, hs.wordPairing_eq_zero, bitSign_zero, one_smul]

/-- **States with given signs.** On independent commuting words every choice of signs is taken by a
state. -/
theorem exists_isSignState [Countable V] (hs : IsStabilizerFamily s)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (hind : LinearIndependent (ZMod 2) s)
    (hσ : ∀ i, σ i * σ i = 1) : ∃ φ, IsSignState ι s σ φ := by
  classical
  obtain ⟨τ, ⟨hτ, htr⟩, -⟩ := hι.existsUnique_tracial
  set S : I → A := fun i => pauliWord ι (s i) with hS
  -- the trace vanishes at every word but the identity
  have hword : ∀ p : V →₀ ZMod 2 × ZMod 2, p ≠ 0 → τ (pauliWord ι p) = 0 := fun p hp => by
    obtain ⟨q, hq⟩ := exists_wordPairing_eq_one hp
    have h1 := htr (star (pauliWord ι q)) (pauliWord ι p * pauliWord ι q)
    rw [mul_assoc, hι.pauliWord_mul_star_self, mul_one, hι.pauliWord_comm, hq, bitSign_one,
      mul_smul_comm, ← mul_assoc, hι.star_pauliWord_mul_self, one_mul, map_smul, smul_eq_mul] at h1
    linear_combination -(1 / 2 : ℂ) * h1
  have hF : ∀ F : Finset I, ∃ P : A, IsStarProjection P ∧ (∀ i ∈ F, S i * P = (σ i : ℂ) • P) ∧
      (∀ j, Commute (S j) P) ∧ τ P ≠ 0 ∧
        ∀ q ∉ Submodule.span (ZMod 2) (s '' F), τ (P * pauliWord ι q) = 0 := fun F => by
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨1, .one A, by simp, fun j => Commute.one_right _, by
        rw [hτ.apply_one]; exact one_ne_zero, fun q hq => ?_⟩
      rw [one_mul]
      exact hword q fun h => hq (h ▸ zero_mem _)
    | insert j F hj ih =>
      obtain ⟨P, hP, hfix, hcomm, hP0, hPq⟩ := ih
      have hσj : (σ j : ℂ) * σ j = 1 := by exact_mod_cast hσ j
      have hle : Submodule.span (ZMod 2) (s '' F) ≤
          Submodule.span (ZMod 2) (s '' (insert j F : Finset I)) :=
        Submodule.span_mono (Set.image_mono (by simp))
      have hmem : s j ∈ Submodule.span (ZMod 2) (s '' (insert j F : Finset I)) :=
        Submodule.subset_span ⟨j, by simp, rfl⟩
      have hcR : ∀ i, Commute (S i) ((1 / 2 : ℂ) • (1 + (σ j : ℂ) • S j)) := fun i =>
        ((Commute.one_right _).add_right ((hs.commute hι i j).smul_right _)).smul_right _
      have hcP : Commute P ((1 / 2 : ℂ) • (1 + (σ j : ℂ) • S j)) :=
        ((Commute.one_right _).add_right ((hcomm j).symm.smul_right _)).smul_right _
      refine ⟨P * ((1 / 2 : ℂ) • (1 + (σ j : ℂ) • S j)),
        hP.mul (isStarProjection_sign (hs.star_pauliWord j) (hs.pauliWord_mul_self hι j) (hσ j))
          hcP, fun i hi => ?_, fun i => (hcomm i).mul_right (hcR i), ?_, fun q hq => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · have h1 : S i * (1 + (σ i : ℂ) • S i) = (σ i : ℂ) • (1 + (σ i : ℂ) • S i) := by
            rw [mul_add, mul_one, mul_smul_comm, hs.pauliWord_mul_self hι, smul_add, smul_smul, hσj,
              one_smul, add_comm]
          rw [← mul_assoc, (hcomm i).eq, mul_assoc, mul_smul_comm (1 / 2 : ℂ), h1, smul_comm,
            mul_smul_comm]
        · rw [← mul_assoc, hfix i hi, smul_mul_assoc]
      · rw [mul_smul_comm, map_smul, mul_add, mul_one, map_add, mul_smul_comm, map_smul,
          hPq _ (hind.notMem_span_image (by simpa using hj))]
        simpa using hP0
      · have h1 : s j + q ∉ Submodule.span (ZMod 2) (s '' F) := fun h =>
          hq ((Submodule.add_mem_iff_right _ hmem).1 (hle h))
        rw [mul_assoc, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, hι.pauliWord_mul,
          mul_smul_comm, mul_add, mul_smul_comm, mul_smul_comm, map_smul, map_add, map_smul,
          map_smul, hPq _ h1, hPq q fun h => hq (hle h)]
        simp
  have hne := CStarAlgebra.isCompact_states (A := A).inter_iInter_nonempty
    (fun i => {φ | φ (S i) = (σ i : ℂ)})
    (fun i => isClosed_eq (WeakDual.eval_continuous _) continuous_const) fun F => by
      obtain ⟨P, hP, hfix, -, hP0, -⟩ := hF F
      obtain ⟨η, hη, h1⟩ := exists_isState_apply_eq_one hP fun h => hP0 (by rw [h, map_zero])
      refine ⟨StrongDual.toWeakDual (η.mkContinuous 1 fun a => by simpa using hη.norm_apply_le a),
        hη, Set.mem_iInter₂.2 fun i hi => ?_⟩
      show η (S i) = σ i
      rw [← (hη.apply_compress hP h1 (S i)).2, hfix i hi, map_smul, h1, smul_eq_mul, mul_one]
  obtain ⟨φ, hφ, h⟩ := hne
  exact ⟨(WeakDual.toStrongDual φ).toLinearMap, hφ, fun i => Set.mem_iInter.1 h i⟩

end IsStabilizerFamily

namespace IsSignState

variable {φ : A →ₗ[ℂ] ℂ}

/-- The stabilizers act on the state as their signs. -/
theorem apply_mul_word (h : IsSignState ι s σ φ) (hs : IsStabilizerFamily s)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (hσ : ∀ i, σ i * σ i = 1) (i : I) (x : A) :
    φ (pauliWord ι (s i) * x) = σ i * φ x ∧ φ (x * pauliWord ι (s i)) = σ i * φ x :=
  apply_mul_of_sign h.isState (hs.star_pauliWord i) (hs.pauliWord_mul_self hι i) (hσ i)
    (h.apply_word i) x

/-- The state vanishes at the elements that anticommute with a stabilizer. -/
theorem apply_eq_zero (h : IsSignState ι s σ φ) (hs : IsStabilizerFamily s)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (hσ : ∀ i, σ i * σ i = 1) {i : I} {x : A}
    (hx : pauliWord ι (s i) * x = -(x * pauliWord ι (s i))) : φ x = 0 := by
  have hσi : (σ i : ℂ) * σ i = 1 := by exact_mod_cast hσ i
  obtain ⟨h1, h2⟩ := h.apply_mul_word hs hι hσ i x
  rw [hx, map_neg, h2] at h1
  linear_combination -(1 / 2 : ℂ) * σ i * h1 - φ x * hσi

/-- The products of stabilizers act on the states with given signs as numbers of modulus one. -/
theorem exists_apply_mul_word (hs : IsStabilizerFamily s)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (hσ : ∀ i, σ i * σ i = 1)
    {q : V →₀ ZMod 2 × ZMod 2} (hq : q ∈ Submodule.span (ZMod 2) (Set.range s)) :
    ∃ c : ℂ, ∀ φ : A →ₗ[ℂ] ℂ, IsSignState ι s σ φ → ∀ x, φ (x * pauliWord ι q) = c * φ x := by
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i, rfl⟩ := hq
    exact ⟨σ i, fun φ h x => (h.apply_mul_word hs hι hσ i x).2⟩
  | zero => exact ⟨1, fun φ _ x => by rw [IsQuasiLocalAlgebra.pauliWord_zero, mul_one, one_mul]⟩
  | add p q _ _ hp hq =>
    obtain ⟨c, hc⟩ := hp
    obtain ⟨c', hc'⟩ := hq
    refine ⟨bitSign (wordSign p q) * (c' * c), fun φ h x => ?_⟩
    have h1 : pauliWord ι (p + q) =
        bitSign (wordSign p q) • (pauliWord ι p * pauliWord ι q) := by
      rw [hι.pauliWord_mul, smul_smul, bitSign_mul_self, one_smul]
    rw [h1, mul_smul_comm, map_smul, ← mul_assoc, hc' φ h, hc φ h, smul_eq_mul]
    ring
  | smul a q _ hq =>
    rcases bit_eq_zero_or_one a with rfl | rfl
    · exact ⟨1, fun φ _ x => by
        rw [zero_smul, IsQuasiLocalAlgebra.pauliWord_zero, mul_one, one_mul]⟩
    · simpa using hq

/-- **Uniqueness.** When only the products of the stabilizers commute with all of them, the signs
determine the state. -/
theorem ext (h : IsSignState ι s σ φ) (hs : IsStabilizerFamily s)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (hσ : ∀ i, σ i * σ i = 1)
    (hmax : ∀ q, (∀ i, wordPairing (s i) q = 0) → q ∈ Submodule.span (ZMod 2) (Set.range s))
    {φ' : A →ₗ[ℂ] ℂ} (h' : IsSignState ι s σ φ') : φ = φ' := by
  have key : ∀ q, φ (pauliWord ι q) = φ' (pauliWord ι q) := fun q => by
    by_cases hq : ∀ i, wordPairing (s i) q = 0
    · obtain ⟨c, hc⟩ := exists_apply_mul_word (ι := ι) hs hι hσ (hmax q hq)
      rw [← one_mul (pauliWord ι q), hc φ h, hc φ' h', h.isState.apply_one, h'.isState.apply_one]
    · push Not at hq
      obtain ⟨i, hi⟩ := hq
      have hx : pauliWord ι (s i) * pauliWord ι q = -(pauliWord ι q * pauliWord ι (s i)) := by
        rw [hι.pauliWord_comm, (bit_eq_zero_or_one _).resolve_left hi, bitSign_one, neg_smul,
          one_smul]
      rw [h.apply_eq_zero hs hι hσ hx, h'.apply_eq_zero hs hι hσ hx]
  refine DFunLike.coe_injective (Continuous.ext_on hι.dense
    (IsVacuum.continuous_of_isState h.isState) (IsVacuum.continuous_of_isState h'.isState)
    fun x hx => ?_)
  obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 hx
  refine Submodule.span_induction (p := fun x _ => φ x = φ' x) ?_ (by simp)
    (fun x y _ _ hx hy => by rw [map_add, map_add, hx, hy])
    (fun c x _ hx => by rw [map_smul, map_smul, hx]) (hι.mem_span_pauliWord a)
  rintro _ ⟨q, rfl⟩
  exact key q

end IsSignState

end Quantum.Lattice
