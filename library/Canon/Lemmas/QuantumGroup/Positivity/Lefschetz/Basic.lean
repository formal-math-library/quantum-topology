/-
Basic lemmas on Lefschetz algebras: degrees, perfect pairing, open cones.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Lefschetz algebras: basic lemmas

* `HodgeRiemann.LefschetzAlgebra.eq_zero_of_deg_mul_eq_zero`: the pairing of complementary degrees
  is perfect.
* `HodgeRiemann.LefschetzAlgebra.eq_zero_of_mul_gr_one`: below the top degree no nonzero class is
  annihilated by all classes of degree `1`.
-/

namespace HodgeRiemann

open Module

variable {A : Type*} [CommRing A] [Algebra ℝ A]

namespace LefschetzAlgebra

variable (L : LefschetzAlgebra A)

/-- The unit has degree `0`. -/
theorem one_mem : (1 : A) ∈ L.gr 0 :=
  have := L.graded
  SetLike.one_mem_graded L.gr

/-- Degrees add. -/
theorem mul_mem {m n : ℕ} {a b : A} (ha : a ∈ L.gr m) (hb : b ∈ L.gr n) :
    a * b ∈ L.gr (m + n) :=
  have := L.graded
  SetLike.mul_mem_graded ha hb

/-- A product of a list of classes of degree `1` has as degree the length of the list. -/
theorem list_prod_mem {l : List A} (h : ∀ a ∈ l, a ∈ L.gr 1) : l.prod ∈ L.gr l.length := by
  induction l with
  | nil => simpa using L.one_mem
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, Nat.add_comm]
    exact L.mul_mem (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- A product of `j` classes of degree `1` has degree `j`. -/
theorem prod_mem {j : ℕ} {l : Fin j → A} (h : ∀ t, l t ∈ L.gr 1) : ∏ t, l t ∈ L.gr j := by
  rw [← List.prod_ofFn]
  simpa using L.list_prod_mem (l := List.ofFn l) (by simpa [List.forall_mem_ofFn_iff] using h)

/-- Products outside the top degree have degree zero. -/
theorem deg_mul_eq_zero {m n : ℕ} {a b : A} (ha : a ∈ L.gr m) (hb : b ∈ L.gr n)
    (h : m + n ≠ L.dim) : L.deg (a * b) = 0 :=
  L.deg_eq_zero _ h _ (L.mul_mem ha hb)

/-- The pairing of complementary degrees is perfect. -/
theorem eq_zero_of_deg_mul_eq_zero {n m : ℕ} {z : A} (hz : z ∈ L.gr n) (hnm : n + m = L.dim)
    (h : ∀ y ∈ L.gr m, L.deg (z * y) = 0) : z = 0 := by
  have := L.graded
  refine L.perfect z fun y => ?_
  induction y using DirectSum.Decomposition.inductionOn L.gr with
  | zero => rw [mul_zero, map_zero]
  | @homogeneous k y =>
    by_cases hk : k = m
    · subst hk
      exact h _ y.2
    · exact L.deg_mul_eq_zero hz y.2 (by omega)
  | add y y' hy hy' => rw [mul_add, map_add, hy, hy', add_zero]

/-- Above the top degree everything vanishes. -/
theorem eq_zero_of_dim_lt {n : ℕ} {z : A} (hz : z ∈ L.gr n) (hn : L.dim < n) : z = 0 := by
  have := L.graded
  refine L.perfect z fun y => ?_
  induction y using DirectSum.Decomposition.inductionOn L.gr with
  | zero => rw [mul_zero, map_zero]
  | @homogeneous k y => exact L.deg_mul_eq_zero hz y.2 (by omega)
  | add y y' hy hy' => rw [mul_add, map_add, hy, hy', add_zero]

/-- Below the top degree no nonzero class is annihilated by all classes of degree `1`. -/
theorem eq_zero_of_mul_gr_one {n : ℕ} {z : A} (hz : z ∈ L.gr n) (hn : n < L.dim)
    (h : ∀ v ∈ L.gr 1, z * v = 0) : z = 0 := by
  refine L.perfect z fun y => ?_
  have hy : y ∈ Algebra.adjoin ℝ (L.gr 1 : Set A) := L.generated.symm ▸ Algebra.mem_top
  have key : ∃ r : ℝ, z * y = r • z := by
    induction hy using Algebra.adjoin_induction with
    | mem v hv => exact ⟨0, by rw [h v hv, zero_smul]⟩
    | algebraMap r => exact ⟨r, by rw [Algebra.smul_def, mul_comm]⟩
    | add a b _ _ ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨s, hs⟩ := hb
      exact ⟨r + s, by rw [mul_add, hr, hs, add_smul]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨r, hr⟩ := ha
      obtain ⟨s, hs⟩ := hb
      exact ⟨r * s, by rw [← mul_assoc, hr, smul_mul_assoc, hs, smul_smul]⟩
  obtain ⟨r, hr⟩ := key
  rw [hr, map_smul, L.deg_eq_zero n hn.ne z hz, smul_zero]

end LefschetzAlgebra

namespace IsOpenCone

variable {L : LefschetzAlgebra A} {K : Set A}

/-- A class annihilated by an open cone is annihilated by every class of degree `1`. -/
theorem mul_eq_zero (hK : IsOpenCone L K) {z : A} (h : ∀ l ∈ K, z * l = 0) :
    ∀ v ∈ L.gr 1, z * v = 0 := by
  intro v hv
  obtain ⟨l, hl⟩ := hK.nonempty
  obtain ⟨ε, hε, hεK⟩ := hK.exists_add_mem l hl v hv
  have h₁ := h _ (hεK (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith))
  rw [mul_add, h l hl, zero_add, mul_smul_comm] at h₁
  exact (smul_eq_zero.1 h₁).resolve_left (half_pos hε).ne'

end IsOpenCone

end HodgeRiemann
