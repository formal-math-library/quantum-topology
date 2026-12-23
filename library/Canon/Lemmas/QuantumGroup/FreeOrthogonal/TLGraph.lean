import Canon.Lemmas.QuantumGroup.FreeOrthogonal.TLPair
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The Temperley–Lieb pairs form the graph of a bijection

For equal parameters an operator has exactly one partner.  The proof bends the inputs to outputs
one at a time and then uses that an expression without free ends is a scalar independent of the
cup datum.  We also read off from the normal form how Temperley–Lieb operators act between vectors
killed by all contractions.
-/

namespace FreeOrth

open Matrix CupData
open scoped ComplexOrder

variable {n n' k l : ℕ} {ι ι' : Type*}

/-- A family of vectors in the `k`-th tensor power killed by all contractions of two neighbours. -/
def Killed (D : CupData n) {k : ℕ} (W : Matrix (Fin k → Fin n) ι ℂ) : Prop :=
  ∀ (p : ℕ) (h : p + 2 = k) (i : Fin (p + 1)), (castM rfl h (D.cupAt i))ᴴ * W = 0

/-- With at most one tensor factor everything is killed. -/
theorem Killed.of_lt_two {D : CupData n} (W : Matrix (Fin k → Fin n) ι ℂ) (h : k < 2) :
    Killed D W := by
  intro p hp i
  omega

/-- Being killed, when the number of factors is written as `p + 2`. -/
theorem killed_add_two_iff {D : CupData n} {p : ℕ} (W : Matrix (Fin (p + 2) → Fin n) ι ℂ) :
    Killed D W ↔ ∀ i : Fin (p + 1), (D.cupAt i)ᴴ * W = 0 := by
  refine ⟨fun h i => by simpa using h p rfl i, fun h q hq i => ?_⟩
  obtain rfl : q = p := by omega
  simpa using h i

/-- A chain of insertions either is trivial or kills a killed family. -/
theorem UpChain.eq_one_or_killed {D : CupData n} {j : ℕ} {u u' : TMat n j k}
    (h : UpChain D D j u u') {W : Matrix (Fin k → Fin n) ι ℂ} (hW : Killed D W) :
    (∃ e : j = k, u = castM rfl e (1 : TMat n j j)) ∨ (j ≠ k ∧ uᴴ * W = 0) := by
  cases h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | step i hu =>
    refine Or.inr ⟨by have := hu.le; omega, ?_⟩
    rw [conjTranspose_mul, Matrix.mul_assoc, (killed_add_two_iff W).1 hW i, Matrix.mul_zero]

/-- A Temperley–Lieb endomorphism acts by a scalar between killed families. -/
theorem TL.exists_scalar {D : CupData n} {x : TMat n k k} (hx : x ∈ TL D k k) :
    ∃ z : ℂ, ∀ (V : Matrix (Fin k → Fin n) ι ℂ) (W : Matrix (Fin k → Fin n) ι' ℂ),
      Killed D V → Killed D W → Wᴴ * x * V = z • (Wᴴ * V) := by
  have h := TLPair.mem_NF rfl (show TLPair D D x x from hx)
  suffices H : ∀ a ∈ NF D D k k, ∃ z : ℂ,
      ∀ (V : Matrix (Fin k → Fin n) ι ℂ) (W : Matrix (Fin k → Fin n) ι' ℂ),
        Killed D V → Killed D W → Wᴴ * a.1 * V = z • (Wᴴ * V) from H (x, x) h
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j, z, u, u', v, v', hu, hv, e, -⟩ := ha
    refine ⟨if j = k then z else 0, fun V W hV hW => ?_⟩
    rcases hv.eq_one_or_killed hV with ⟨rfl, rfl⟩ | ⟨hj, hv0⟩
    · rcases hu.eq_one_or_killed hW with ⟨_, rfl⟩ | ⟨hj, _⟩
      · simp [e, Matrix.mul_smul, Matrix.smul_mul]
      · exact absurd rfl hj
    · rw [e, if_neg hj]
      simp [Matrix.mul_assoc, hv0]
  | zero => exact ⟨0, fun V W _ _ => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨z, hz⟩ := ha; obtain ⟨w, hw⟩ := hb
    exact ⟨z + w, fun V W hV hW => by
      simp [Matrix.mul_add, Matrix.add_mul, hz V W hV hW, hw V W hV hW, add_smul]⟩
  | smul r a _ ha =>
    obtain ⟨z, hz⟩ := ha
    exact ⟨r * z, fun V W hV hW => by
      simp [Matrix.mul_smul, Matrix.smul_mul, hz V W hV hW, smul_smul]⟩

/-- A Temperley–Lieb operator between different numbers of factors vanishes between killed
families. -/
theorem TL.eq_zero_of_ne {D : CupData n} {x : TMat n k l} (hx : x ∈ TL D k l) (hkl : k ≠ l)
    {V : Matrix (Fin k → Fin n) ι ℂ} {W : Matrix (Fin l → Fin n) ι' ℂ}
    (hV : Killed D V) (hW : Killed D W) : Wᴴ * x * V = 0 := by
  have h := TLPair.mem_NF rfl (show TLPair D D x x from hx)
  suffices H : ∀ a ∈ NF D D k l, Wᴴ * a.1 * V = 0 from H (x, x) h
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j, z, u, u', v, v', hu, hv, e, -⟩ := ha
    rw [e]
    rcases hv.eq_one_or_killed hV with ⟨rfl, rfl⟩ | ⟨_, hv0⟩
    · rcases hu.eq_one_or_killed hW with ⟨e', _⟩ | ⟨_, hu0⟩
      · exact absurd e' hkl
      · have : Wᴴ * u = 0 := by
          rw [← conjTranspose_conjTranspose u, ← conjTranspose_mul, hu0, conjTranspose_zero]
        simp [Matrix.mul_smul, this]
    · simp [Matrix.mul_assoc, hv0]
  | zero => simp
  | add a b _ _ ha hb => simp [Matrix.mul_add, Matrix.add_mul, ha, hb]
  | smul r a _ ha => simp [Matrix.mul_smul, Matrix.smul_mul, ha]

namespace CupData

variable (D : CupData n)

/-- Bending the last input of an operator to a last output. -/
def bend (y : TMat n (k + 1) l) : TMat n k (l + 1) :=
  tens y (1 : TMat n 1 1) * tens (1 : TMat n k k) D.cupVec

/-- Bending the last output of an operator to a last input. -/
def unbend (z : TMat n k (l + 1)) : TMat n (k + 1) l :=
  tens (1 : TMat n l l) D.cupVecᴴ * tens z (1 : TMat n 1 1)

/-- Bending back recovers the operator up to the nonzero scalar `beta`. -/
theorem unbend_bend (y : TMat n (k + 1) l) : D.unbend (D.bend y) = (D.beta : ℂ) • y := by
  have h₁ : tens (tens y (1 : TMat n 1 1)) (1 : TMat n 1 1) = tens y (1 : TMat n 2 2) := by
    rw [tens_assoc, tens_one]; rfl
  have h₂ : tens (1 : TMat n (k + 1) (k + 1)) D.cupVecᴴ =
      (D.cupAt (⟨k + 1, by omega⟩ : Fin (k + 2)))ᴴ := by
    have h := D.one_tens_cupAt (m := k + 1) (0 : Fin 1)
    rw [D.cupAt_zero, castM_rfl] at h
    rw [← conjTranspose_one, ← tens_conjTranspose, h]
    rfl
  have h₃ : tens (tens (1 : TMat n k k) D.cupVec) (1 : TMat n 1 1) =
      D.cupAt (⟨k, by omega⟩ : Fin (k + 2)) := by
    have h := D.one_tens_cupAt (m := k) (0 : Fin 1)
    rw [D.cupAt_zero, castM_rfl] at h
    rw [h]
    exact D.cupAt_tens_one (m := 1) (⟨k, by omega⟩ : Fin (k + 1))
  have h₄ : tens (1 : TMat n l l) D.cupVecᴴ * tens y (1 : TMat n 2 2) =
      y * tens (1 : TMat n (k + 1) (k + 1)) D.cupVecᴴ := by
    conv_rhs => rw [← tens_one_zero y]
    rw [tens_mul, tens_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  unfold unbend bend
  have h₀ : tens (tens y (1 : TMat n 1 1) * tens (1 : TMat n k k) D.cupVec) (1 : TMat n 1 1) =
      tens (tens y (1 : TMat n 1 1)) (1 : TMat n 1 1) *
        tens (tens (1 : TMat n k k) D.cupVec) (1 : TMat n 1 1) := by
    rw [tens_mul, Matrix.one_mul]
  rw [h₀, ← Matrix.mul_assoc, h₁, h₄, Matrix.mul_assoc, h₂, h₃]
  have h₅ := D.capAt_cupAt_left (⟨k + 1, by omega⟩ : Fin (k + 2)) (⟨k, by omega⟩ : Fin (k + 2))
    rfl (1 : TMat n (k + 1) (k + 1))
  rw [Matrix.mul_one] at h₅
  rw [h₅, Matrix.mul_smul, Matrix.mul_one]

end CupData

variable {D : CupData n} {D' : CupData n'}

namespace TLPair

/-- Bending a pair. -/
theorem bend {x : TMat n (k + 1) l} {y : TMat n' (k + 1) l} (h : TLPair D D' x y) :
    TLPair D D' (D.bend x) (D'.bend y) :=
  (h.tensor (.one 1)).comp ((TLPair.one k).tensor .cup)

/-- An operator paired with zero vanishes. -/
theorem eq_zero_of_zero (hβ : D.beta = D'.beta) :
    ∀ {k l : ℕ} {y : TMat n' k l}, TLPair D D' 0 y → y = 0 := by
  intro k
  induction k with
  | zero =>
    intro l y h
    obtain ⟨z, hz, hz'⟩ := (h.adjoint.comp h).eq_scalar hβ
    have hz0 : z = 0 := by
      have := congrFun (congrFun hz default) default
      simpa using this.symm
    rw [hz0, zero_smul] at hz'
    exact Matrix.conjTranspose_mul_self_eq_zero.mp hz'
  | succ k ih =>
    intro l y h
    have hb : D'.bend y = 0 := ih (by simpa [CupData.bend] using h.bend)
    have := D'.unbend_bend y
    rw [hb, CupData.unbend, tens_zero_left, Matrix.mul_zero] at this
    exact (smul_eq_zero.mp this.symm).resolve_left (by exact_mod_cast D'.beta_ne)

/-- For equal parameters an operator has at most one partner. -/
theorem unique (hβ : D.beta = D'.beta) {x : TMat n k l} {y y' : TMat n' k l}
    (h : TLPair D D' x y) (h' : TLPair D D' x y') : y = y' := by
  refine sub_eq_zero.mp (eq_zero_of_zero hβ ?_)
  have := h.add (h'.smul (-1))
  rw [neg_smul, one_smul, add_neg_cancel, neg_smul, one_smul, ← sub_eq_add_neg] at this
  exact this

end TLPair

end FreeOrth
