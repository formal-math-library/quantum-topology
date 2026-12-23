import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-!
# Matrices on some qubits of a register

The states of a register of `n` qubits have the basis of bit strings `x : Fin n → Bool`. For a
matrix `g` on the bit strings of `k` qubits, `Quantum.Register.place g n p h` is the matrix
`Id_p ⊗ g ⊗ Id_q` on the bit strings of `n = p + k + q` qubits; it has the same definition as
`Quantum.placeGate` in `Canon/Quantum/Circuit.lean`, and is restated here so that the lemmas
on it do not depend on that file.

Placing is a continuous homomorphism of rings (`place_one`, `place_mul`, `place_add`,
`continuous_place`, `placeHom`) compatible with adjoints and complex scalars; placing a placed
matrix is placing (`place_place`); diagonal matrices are placed as diagonal matrices
(`place_diagonal`), and a diagonal matrix that depends only on the other qubits commutes with
the placed matrices (`diagonal_mul_place`).
-/

namespace Quantum.Register

open Matrix

/-- The bit string that agrees with `u` on the qubits `p, …, p + k - 1` and with `x` elsewhere. -/
def splice {k n : ℕ} (p : ℕ) (x : Fin n → Bool) (u : Fin k → Bool) : Fin n → Bool :=
  fun i => if hi : p ≤ (i : ℕ) ∧ (i : ℕ) < p + k then u ⟨(i : ℕ) - p, by omega⟩ else x i

/-- The restriction of a bit string to the qubits `p, …, p + k - 1`. -/
def window {k n p : ℕ} (h : p + k ≤ n) (x : Fin n → Bool) : Fin k → Bool :=
  fun j => x ⟨p + j, by omega⟩

/-- The matrix `Id_p ⊗ g ⊗ Id_q` on `n = p + k + q` qubits, for a matrix `g` on `k` qubits: its
entry at the bit strings `(x, y)` is the entry of `g` at the restrictions of `x` and `y` to the
qubits `p, …, p + k - 1` when `x` and `y` agree on all the other qubits, and `0` otherwise. -/
def place {k : ℕ} (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (n p : ℕ) (h : p + k ≤ n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y =>
    if ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i then
      g (fun j => x ⟨p + j, by omega⟩) (fun j => y ⟨p + j, by omega⟩)
    else 0

theorem place_apply {k n p : ℕ} (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (h : p + k ≤ n)
    (x y : Fin n → Bool) :
    place g n p h x y =
      if ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i then
        g (window h x) (window h y) else 0 :=
  rfl

theorem window_splice {k n p : ℕ} (h : p + k ≤ n) (x : Fin n → Bool) (u : Fin k → Bool) :
    window h (splice p x u) = u := by
  funext j
  have hj := j.isLt
  simp only [window, splice]
  rw [dif_pos (by simp)]
  congr 1
  ext
  simp

theorem splice_window {k n p : ℕ} (h : p + k ≤ n) (x y : Fin n → Bool)
    (hxy : ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i) :
    splice p x (window h y) = y := by
  funext i
  simp only [splice, window]
  split_ifs with hi
  · congr 1
    ext
    simp
    omega
  · exact hxy i (by omega)

theorem splice_agree {k n p : ℕ} (x : Fin n → Bool) (u : Fin k → Bool) (i : Fin n)
    (hi : (i : ℕ) < p ∨ p + k ≤ (i : ℕ)) : splice p x u i = x i := by
  simp only [splice]
  rw [dif_neg (by omega)]

/-- A sum over the bit strings that agree with `x` outside the qubits `p, …, p + k - 1` is a sum
over the bit strings on these `k` qubits. -/
theorem sum_agree {M : Type*} [AddCommMonoid M] {k n p : ℕ} (h : p + k ≤ n) (x : Fin n → Bool)
    (F : (Fin n → Bool) → M) :
    (∑ y : Fin n → Bool,
      if ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i then F y else 0) =
      ∑ u : Fin k → Bool, F (splice p x u) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun y _ => window h y) (fun u _ => splice p x u) ?_ ?_ ?_ ?_ ?_
  · intro y _
    exact Finset.mem_univ _
  · intro u _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    exact (splice_agree x u i hi).symm
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact splice_window h x y hy
  · intro u _
    exact window_splice h x u
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [splice_window h x y hy]

/-- Placing the identity gives the identity. -/
theorem place_one {k n p : ℕ} (h : p + k ≤ n) :
    place (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) n p h = 1 := by
  ext x y
  rw [place_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    split_ifs with h1 h2
    · exfalso
      apply hxy
      funext i
      by_cases hi : (i : ℕ) < p ∨ p + k ≤ (i : ℕ)
      · exact h1 i hi
      · have := congrFun h2 ⟨(i : ℕ) - p, by omega⟩
        simp only [window] at this
        have e : (⟨p + ((i : ℕ) - p), by omega⟩ : Fin n) = i := by
          ext
          simp
          omega
        rwa [e] at this
    · rfl
    · rfl

/-- `Id_p ⊗ (g g') ⊗ Id_q = (Id_p ⊗ g ⊗ Id_q) (Id_p ⊗ g' ⊗ Id_q)`. -/
theorem place_mul {k n p : ℕ} (g g' : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (h : p + k ≤ n) : place (g * g') n p h = place g n p h * place g' n p h := by
  ext x z
  rw [Matrix.mul_apply]
  simp only [place_apply]
  have key : ∀ y : Fin n → Bool,
      ((if ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i then
          g (window h x) (window h y) else 0) *
        if ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → y i = z i then
          g' (window h y) (window h z) else 0) =
      if ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i then
        (if ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = z i then
          g (window h x) (window h y) * g' (window h y) (window h z) else 0) else 0 := by
    intro y
    by_cases h1 : ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i
    · rw [if_pos h1, if_pos h1]
      have : (∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → y i = z i) ↔
          ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = z i :=
        ⟨fun h2 i hi => (h1 i hi).trans (h2 i hi), fun h2 i hi => (h1 i hi).symm.trans (h2 i hi)⟩
      by_cases h2 : ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = z i
      · rw [if_pos (this.2 h2), if_pos h2]
      · rw [if_neg (fun h3 => h2 (this.1 h3)), if_neg h2, mul_zero]
    · rw [if_neg h1, if_neg h1, zero_mul]
  rw [Finset.sum_congr rfl fun y _ => key y, sum_agree h x]
  simp only [window_splice]
  split_ifs with h2
  · rw [Matrix.mul_apply]
  · simp

/-- Placing commutes with the conjugate transpose. -/
theorem place_conjTranspose {k n p : ℕ} (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (h : p + k ≤ n) : (place g n p h)ᴴ = place gᴴ n p h := by
  ext x y
  rw [Matrix.conjTranspose_apply, place_apply, place_apply, Matrix.conjTranspose_apply]
  have : (∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → y i = x i) ↔
      ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i :=
    ⟨fun h2 i hi => (h2 i hi).symm, fun h2 i hi => (h2 i hi).symm⟩
  by_cases h2 : ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i
  · rw [if_pos (this.2 h2), if_pos h2]
  · rw [if_neg (fun h3 => h2 (this.1 h3)), if_neg h2, star_zero]

/-- A matrix on all the qubits of the register is placed as itself. -/
theorem place_full {k : ℕ} (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (h : 0 + k ≤ k) :
    place g k 0 h = g := by
  ext x y
  rw [place_apply, if_pos]
  · congr 1 <;> funext j <;> simp [window]
  · intro i hi
    have := i.isLt
    omega

/-- A scalar multiple is placed as the scalar multiple. -/
theorem place_smul {k n p : ℕ} (z : ℂ) (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (h : p + k ≤ n) : place (z • g) n p h = z • place g n p h := by
  ext x y
  simp only [place_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- A sum is placed as the sum. -/
theorem place_add {k n p : ℕ} (g g' : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (h : p + k ≤ n) : place (g + g') n p h = place g n p h + place g' n p h := by
  ext x y
  simp only [place_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- The zero matrix is placed as zero. -/
theorem place_zero {k n p : ℕ} (h : p + k ≤ n) :
    place (0 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) n p h = 0 := by
  ext x y
  simp [place_apply]

/-- Placing is continuous. -/
theorem continuous_place {k n p : ℕ} (h : p + k ≤ n) :
    Continuous fun g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ => place g n p h := by
  refine continuous_matrix fun x y => ?_
  simp only [place_apply]
  split_ifs
  · exact continuous_apply_apply _ _
  · exact continuous_const

/-- Placing as a homomorphism of rings. -/
def placeHom {k : ℕ} (n p : ℕ) (h : p + k ≤ n) :
    Matrix (Fin k → Bool) (Fin k → Bool) ℂ →+* Matrix (Fin n → Bool) (Fin n → Bool) ℂ where
  toFun g := place g n p h
  map_one' := place_one h
  map_mul' g g' := place_mul g g' h
  map_zero' := place_zero h
  map_add' g g' := place_add g g' h

/-- A difference is placed as the difference. -/
theorem place_sub {k n p : ℕ} (g g' : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (h : p + k ≤ n) : place (g - g') n p h = place g n p h - place g' n p h :=
  map_sub (placeHom n p h) g g'

/-- Two bit strings that agree outside the qubits `p, …, p + k - 1` and on them are equal. -/
theorem eq_of_agree_of_window {k n p : ℕ} (h : p + k ≤ n) {x y : Fin n → Bool}
    (h1 : ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i)
    (h2 : window h x = window h y) : x = y := by
  rw [← splice_window h x x (fun _ _ => rfl), h2, splice_window h x y h1]

/-- A diagonal matrix is placed as a diagonal matrix. -/
theorem place_diagonal {k n p : ℕ} (h : p + k ≤ n) (f : (Fin k → Bool) → ℂ) :
    place (diagonal f) n p h = diagonal fun x => f (window h x) := by
  ext x y
  rw [place_apply, diagonal_apply, diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    split_ifs with h1 h2
    · exact absurd (eq_of_agree_of_window h h1 h2) hxy
    · rfl
    · rfl

/-- A diagonal matrix whose entries depend only on the qubits outside `p, …, p + k - 1` commutes
with the matrices placed on these qubits. -/
theorem diagonal_mul_place {k n p : ℕ} (h : p + k ≤ n) (d : (Fin n → Bool) → ℂ)
    (hd : ∀ x y : Fin n → Bool,
      (∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i) → d x = d y)
    (Y : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    diagonal d * place Y n p h = place Y n p h * diagonal d := by
  ext x y
  rw [diagonal_mul, mul_diagonal, place_apply]
  split_ifs with h1
  · rw [hd x y h1, mul_comm]
  · simp

/-- The bit string `splice p j a` is the one that agrees with `j` outside the qubits
`p, …, p + k - 1` and with `a` on them. -/
theorem splice_eq_iff {k n p : ℕ} (h : p + k ≤ n) (j x : Fin n → Bool) (a : Fin k → Bool) :
    splice p j a = x ↔
      (∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = j i) ∧ window h x = a := by
  constructor
  · rintro rfl
    exact ⟨fun i hi => splice_agree j a i hi, window_splice h j a⟩
  · rintro ⟨h1, rfl⟩
    exact splice_window h j x (fun i hi => (h1 i hi).symm)

/-- Placing a placed matrix: `Id_q ⊗ (Id_p ⊗ g ⊗ Id) ⊗ Id = Id_{q + p} ⊗ g ⊗ Id`. -/
theorem place_place {k m n p q : ℕ} (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (h : p + k ≤ m)
    (h' : q + m ≤ n) :
    place (place g m p h) n q h' = place g n (q + p) (by omega) := by
  ext x y
  simp only [place_apply]
  by_cases h1 : ∀ i : Fin n, (i : ℕ) < q + p ∨ q + p + k ≤ (i : ℕ) → x i = y i
  · rw [if_pos h1, if_pos (fun i hi => h1 i (by omega)), if_pos]
    · congr 1 <;> funext j <;> simp only [window] <;> congr 1 <;> ext <;> simp <;> omega
    · intro i hi
      simp only [window]
      exact h1 _ (by simp; omega)
  · rw [if_neg h1]
    split_ifs with h2 h3
    · exfalso
      apply h1
      intro i hi
      by_cases hi2 : (i : ℕ) < q ∨ q + m ≤ (i : ℕ)
      · exact h2 i hi2
      · have := h3 ⟨(i : ℕ) - q, by omega⟩ (by simp; omega)
        simp only [window] at this
        have e : (⟨q + ((i : ℕ) - q), by omega⟩ : Fin n) = i := by
          ext
          simp
          omega
        rwa [e] at this
    · rfl
    · rfl

end Quantum.Register
