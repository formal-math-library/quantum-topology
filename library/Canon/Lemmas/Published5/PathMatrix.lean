import Canon.Published5.PathMatrix
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Calculations with matrices between paths
-/

open scoped Kronecker Matrix

namespace Published5

variable {V W W' X : Type}

/-- Trivial edges after a path. -/
def prolongRefl (P : V → Type) (w : V) : Prolong P (fun v w => PLift (v = w)) w ≃ P w where
  toFun p := p.2.2.down ▸ p.2.1
  invFun p := ⟨w, p, ⟨rfl⟩⟩
  left_inv := fun ⟨_, _, ⟨rfl⟩⟩ => rfl
  right_inv _ := rfl

/-- A trivial edge before an edge. -/
def reflProlong (E : V → W → Type) (v : V) (w : W) : Prolong (fun u => PLift (v = u)) E w ≃
    E v w where
  toFun p := p.2.1.down ▸ p.2.2
  invFun e := ⟨v, ⟨rfl⟩, e⟩
  left_inv := fun ⟨_, ⟨rfl⟩, _⟩ => rfl
  right_inv _ := rfl

theorem conjTranspose_one_submatrix_mul {I I' J : Type} [Fintype I] [Fintype I'] [DecidableEq I]
    [DecidableEq J] (e : I' ≃ I) (f : J ≃ I) :
    ((1 : Matrix I I ℂ).submatrix e f)ᴴ * (1 : Matrix I I ℂ).submatrix e f = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.submatrix_one_equiv]

theorem one_submatrix_mul_conjTranspose {I I' J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq I'] (e : I' ≃ I) (f : J ≃ I) :
    (1 : Matrix I I ℂ).submatrix e f * ((1 : Matrix I I ℂ).submatrix e f)ᴴ = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.submatrix_one_equiv]

theorem conjTranspose_mul_submatrix {I I' J J' : Type} [Fintype I] [Fintype I'] [Fintype J]
    [DecidableEq J] [DecidableEq J'] {A : Matrix I J ℂ} {B : Matrix J J' ℂ} (hA : Aᴴ * A = 1)
    (hB : Bᴴ * B = 1) (e : I' ≃ I) :
    ((A * B).submatrix e id)ᴴ * (A * B).submatrix e id = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul, hB, Matrix.submatrix_id_id]

theorem submatrix_mul_conjTranspose {I I' J J' : Type} [Fintype J] [Fintype J'] [DecidableEq I]
    [DecidableEq I'] [DecidableEq J] {A : Matrix I J ℂ} {B : Matrix J J' ℂ} (hA : A * Aᴴ = 1)
    (hB : B * Bᴴ = 1) (e : I' ≃ I) :
    (A * B).submatrix e id * ((A * B).submatrix e id)ᴴ = 1 := by
  rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB, Matrix.one_mul, hA,
    Matrix.submatrix_one_equiv]

theorem conjTranspose_transpose_submatrix_mul {I I' J J' : Type} [Fintype I] [Fintype I']
    [Fintype J] [DecidableEq J] [DecidableEq J'] {A : Matrix J I ℂ} (hA : A * Aᴴ = 1) (e : I' ≃ I)
    (f : J' ≃ J) : (Aᵀ.submatrix e f)ᴴ * Aᵀ.submatrix e f = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul, hA,
    Matrix.transpose_one, Matrix.submatrix_one_equiv]

theorem transpose_submatrix_mul_conjTranspose {I I' J J' : Type} [Fintype J] [Fintype J']
    [DecidableEq I] [DecidableEq I'] {A : Matrix J I ℂ} (hA : Aᴴ * A = 1) (e : I' ≃ I)
    (f : J' ≃ J) : Aᵀ.submatrix e f * (Aᵀ.submatrix e f)ᴴ = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← Matrix.transpose_mul, hA,
    Matrix.transpose_one, Matrix.submatrix_one_equiv]

section Amplify

variable {P Q R : V → Type} [DecidableEq V] {E : V → W → Type} [∀ v w, DecidableEq (E v w)]

theorem amplify_apply (x : ∀ v, Matrix (P v) (Q v) ℂ) (w : W) (v : V) (p : P v) (q : Q v)
    (e f : E v w) : amplify E x w ⟨v, p, e⟩ ⟨v, q, f⟩ = if e = f then x v p q else 0 := by
  refine (Matrix.blockDiagonal'_apply_eq _ _ _ _).trans ?_
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]

theorem amplify_apply_of_ne (x : ∀ v, Matrix (P v) (Q v) ℂ) (w : W) {v v' : V} (h : v ≠ v')
    (p : P v × E v w) (q : Q v' × E v' w) : amplify E x w ⟨v, p⟩ ⟨v', q⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne _ _ _ h

theorem amplify_conjTranspose (x : ∀ v, Matrix (P v) (Q v) ℂ) (w : W) :
    (amplify E x w)ᴴ = amplify E (fun v => (x v)ᴴ) w := by
  rw [amplify, Matrix.blockDiagonal'_conjTranspose]
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rfl

theorem amplify_one [∀ v, DecidableEq (P v)] (w : W) :
    amplify E (fun v => (1 : Matrix (P v) (P v) ℂ)) w = 1 := by
  simp only [amplify, Matrix.one_kronecker_one]
  exact Matrix.blockDiagonal'_one

theorem amplify_add (x y : ∀ v, Matrix (P v) (Q v) ℂ) (w : W) :
    amplify E (x + y) w = amplify E x w + amplify E y w := by
  simp only [amplify, Pi.add_apply, Matrix.add_kronecker]
  exact Matrix.blockDiagonal'_add _ _

theorem amplify_smul (c : ℂ) (x : ∀ v, Matrix (P v) (Q v) ℂ) (w : W) :
    amplify E (c • x) w = c • amplify E x w := by
  simp only [amplify, Pi.smul_apply, Matrix.smul_kronecker]
  exact Matrix.blockDiagonal'_smul c fun v => x v ⊗ₖ (1 : Matrix (E v w) (E v w) ℂ)

theorem amplify_zero (w : W) : amplify E (0 : ∀ v, Matrix (P v) (Q v) ℂ) w = 0 := by
  rw [← zero_smul ℂ (0 : ∀ v, Matrix (P v) (Q v) ℂ), amplify_smul, zero_smul]

theorem amplify_sum {ι : Type*} (s : Finset ι) (x : ι → ∀ v, Matrix (P v) (Q v) ℂ) (w : W) :
    amplify E (∑ j ∈ s, x j) w = ∑ j ∈ s, amplify E (x j) w :=
  map_sum (AddMonoidHom.mk' (amplify E · w) fun x y => amplify_add x y w) x s

variable [Fintype V] [∀ v w, Fintype (E v w)]

theorem amplify_mul [∀ v, Fintype (Q v)] (x : ∀ v, Matrix (P v) (Q v) ℂ)
    (y : ∀ v, Matrix (Q v) (R v) ℂ) (w : W) :
    amplify E (fun v => x v * y v) w = amplify E x w * amplify E y w := by
  rw [amplify, amplify, amplify, ← Matrix.blockDiagonal'_mul]
  simp only [← Matrix.mul_kronecker_mul, one_mul]

theorem amplify_mul_apply [∀ v, Fintype (Q v)] {Y : Type*} (x : ∀ v, Matrix (P v) (Q v) ℂ) (w : W)
    (y : Matrix (Prolong Q E w) Y ℂ) (v : V) (p : P v) (e : E v w) (j : Y) :
    (amplify E x w * y) ⟨v, p, e⟩ j = ∑ q, x v p q * y ⟨v, q, e⟩ j := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single v, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun q _ => ?_
    simp only [amplify_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · exact fun v' _ h => Finset.sum_eq_zero fun q _ => by
      rw [amplify_apply_of_ne x w h.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ v) h

theorem mul_amplify_apply [∀ v, Fintype (P v)] {Y : Type*} (x : ∀ v, Matrix (P v) (Q v) ℂ) (w : W)
    (y : Matrix Y (Prolong P E w) ℂ) (i : Y) (v : V) (q : Q v) (e : E v w) :
    (y * amplify E x w) i ⟨v, q, e⟩ = ∑ p, y i ⟨v, p, e⟩ * x v p q := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single v, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [amplify_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · exact fun v' _ h => Finset.sum_eq_zero fun q _ => by
      rw [amplify_apply_of_ne x w h, mul_zero]
  · exact fun h => absurd (Finset.mem_univ v) h

theorem conjTranspose_amplify_mul_amplify [∀ v, Fintype (P v)] [∀ v, DecidableEq (Q v)]
    {x : ∀ v, Matrix (P v) (Q v) ℂ} (h : ∀ v, (x v)ᴴ * x v = 1) (w : W) :
    (amplify E x w)ᴴ * amplify E x w = 1 := by
  rw [amplify_conjTranspose, ← amplify_mul]
  simp only [h]
  exact amplify_one w

theorem amplify_mul_conjTranspose_amplify [∀ v, Fintype (Q v)] [∀ v, DecidableEq (P v)]
    {x : ∀ v, Matrix (P v) (Q v) ℂ} (h : ∀ v, x v * (x v)ᴴ = 1) (w : W) :
    amplify E x w * (amplify E x w)ᴴ = 1 := by
  rw [amplify_conjTranspose, ← amplify_mul]
  simp only [h]
  exact amplify_one w

theorem matrix_trace_amplify [∀ v, Fintype (P v)] (x : ∀ v, Matrix (P v) (P v) ℂ) (w : W) :
    (amplify E x w).trace = ∑ v, (x v).trace * Fintype.card (E v w) := by
  rw [amplify, Matrix.trace_blockDiagonal']
  simp only [Matrix.trace_kronecker, Matrix.trace_one]

end Amplify

section Whisker

variable {P : V → Type} [DecidableEq V] [∀ v, DecidableEq (P v)] {E F G : V → W → Type}

theorem whisker_apply (c : ∀ v w, Matrix (E v w) (F v w) ℂ) (w : W) (v : V) (p q : P v)
    (e : E v w) (f : F v w) : whisker P c w ⟨v, p, e⟩ ⟨v, q, f⟩ = if p = q then c v w e f
    else 0 := by
  refine (Matrix.blockDiagonal'_apply_eq _ _ _ _).trans ?_
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]

theorem whisker_apply_of_ne (c : ∀ v w, Matrix (E v w) (F v w) ℂ) (w : W) {v v' : V} (h : v ≠ v')
    (p : P v × E v w) (q : P v' × F v' w) : whisker P c w ⟨v, p⟩ ⟨v', q⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne _ _ _ h

theorem whisker_conjTranspose (c : ∀ v w, Matrix (E v w) (F v w) ℂ) (w : W) :
    (whisker P c w)ᴴ = whisker P (fun v w => (c v w)ᴴ) w := by
  rw [whisker, Matrix.blockDiagonal'_conjTranspose]
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rfl

theorem whisker_one [∀ v w, DecidableEq (E v w)] (w : W) :
    whisker P (fun v w => (1 : Matrix (E v w) (E v w) ℂ)) w = 1 := by
  simp only [whisker, Matrix.one_kronecker_one]
  exact Matrix.blockDiagonal'_one

variable [Fintype V] [∀ v, Fintype (P v)]

theorem whisker_mul [∀ v w, Fintype (F v w)] (c : ∀ v w, Matrix (E v w) (F v w) ℂ)
    (d : ∀ v w, Matrix (F v w) (G v w) ℂ) (w : W) :
    whisker P (fun v w => c v w * d v w) w = whisker P c w * whisker P d w := by
  rw [whisker, whisker, whisker, ← Matrix.blockDiagonal'_mul]
  simp only [← Matrix.mul_kronecker_mul, one_mul]

theorem amplify_mul_whisker {Q : V → Type} [∀ v, Fintype (Q v)] [∀ v, DecidableEq (Q v)]
    [∀ v w, DecidableEq (E v w)] [∀ v w, DecidableEq (F v w)] [∀ v w, Fintype (E v w)]
    [∀ v w, Fintype (F v w)] (x : ∀ v, Matrix (P v) (Q v) ℂ)
    (c : ∀ v w, Matrix (E v w) (F v w) ℂ) (w : W) :
    amplify E x w * whisker Q c w = whisker P c w * amplify F x w := by
  rw [whisker, whisker, amplify, amplify, ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_mul]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

end Whisker

theorem amplify_amplify {P Q : V → Type} {E : V → W → Type} {F : W → X → Type} [DecidableEq V]
    [DecidableEq W] [∀ v w, DecidableEq (E v w)] [∀ w x, DecidableEq (F w x)]
    (y : ∀ v, Matrix (P v) (Q v) ℂ) (x : X) :
    amplify F (amplify E y) x =
      (amplify (fun v => Prolong (E v) F) y x).submatrix prolongAssoc prolongAssoc := by
  ext ⟨w, ⟨v, p, e⟩, f⟩ ⟨w', ⟨v', q, e'⟩, f'⟩
  show _ = amplify (fun v => Prolong (E v) F) y x ⟨v, p, w, e, f⟩ ⟨v', q, w', e', f'⟩
  by_cases hv : v = v'
  · subst hv
    rw [amplify_apply]
    by_cases hw : w = w'
    · subst hw
      rw [amplify_apply, amplify_apply]
      by_cases he : e = e'
      · by_cases hf : f = f' <;> simp [he, hf]
      · simp [he]
    · rw [amplify_apply_of_ne _ _ hw, if_neg fun h => hw (congrArg Sigma.fst h)]
  · rw [amplify_apply_of_ne y x hv]
    by_cases hw : w = w'
    · subst hw
      rw [amplify_apply, amplify_apply_of_ne _ _ hv, ite_self]
    · exact amplify_apply_of_ne _ _ hw _ _

section Exchange

variable {P : V → Type} [DecidableEq V] [∀ v, DecidableEq (P v)] {E : V → W → Type}
  {F : W → X → Type} {E' : V → W' → Type} {F' : W' → X → Type}
  {c : ∀ v x, Matrix (Prolong (E v) F x) (Prolong (E' v) F' x) ℂ}

theorem exchange_apply (x : X) (v : V) (p q : P v) {w : W} (e : E v w) (f : F w x) {w' : W'}
    (e' : E' v w') (f' : F' w' x) : exchange P c x ⟨w, ⟨v, p, e⟩, f⟩ ⟨w', ⟨v, q, e'⟩, f'⟩ =
      if p = q then c v x ⟨w, e, f⟩ ⟨w', e', f'⟩ else 0 :=
  whisker_apply c x v p q _ _

theorem exchange_apply_of_ne (x : X) {v v' : V} (h : v ≠ v') (p : P v) (q : P v') {w : W}
    (e : E v w) (f : F w x) {w' : W'} (e' : E' v' w') (f' : F' w' x) :
    exchange P c x ⟨w, ⟨v, p, e⟩, f⟩ ⟨w', ⟨v', q, e'⟩, f'⟩ = 0 :=
  whisker_apply_of_ne c x h _ _

theorem exchange_conjTranspose (x : X) :
    (exchange P c x)ᴴ = exchange P (fun v x => (c v x)ᴴ) x := by
  rw [exchange, exchange, Matrix.conjTranspose_submatrix, whisker_conjTranspose]

variable [Fintype V] [∀ v, Fintype (P v)]

theorem conjTranspose_exchange_mul_exchange [Fintype W] [∀ v w, Fintype (E v w)]
    [∀ w x, Fintype (F w x)] [DecidableEq W'] [∀ v w, DecidableEq (E' v w)]
    [∀ w x, DecidableEq (F' w x)] (h : ∀ v x, (c v x)ᴴ * c v x = 1) (x : X) :
    (exchange P c x)ᴴ * exchange P c x = 1 := by
  rw [exchange, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    whisker_conjTranspose, ← whisker_mul]
  simp only [h]
  rw [whisker_one, Matrix.submatrix_one_equiv]

theorem exchange_mul_conjTranspose_exchange [Fintype W'] [∀ v w, Fintype (E' v w)]
    [∀ w x, Fintype (F' w x)] [DecidableEq W] [∀ v w, DecidableEq (E v w)]
    [∀ w x, DecidableEq (F w x)] (h : ∀ v x, c v x * (c v x)ᴴ = 1) (x : X) :
    exchange P c x * (exchange P c x)ᴴ = 1 := by
  rw [exchange, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    whisker_conjTranspose, ← whisker_mul]
  simp only [h]
  rw [whisker_one, Matrix.submatrix_one_equiv]

/-- Matrices between the initial parts of paths commute with an exchange of the last two edges. -/
theorem amplify_amplify_mul_exchange {Q : V → Type} [∀ v, DecidableEq (Q v)] [∀ v, Fintype (Q v)]
    [Fintype W] [∀ v w, Fintype (E v w)] [∀ w x, Fintype (F w x)] [DecidableEq W]
    [∀ v w, DecidableEq (E v w)] [∀ w x, DecidableEq (F w x)] [Fintype W']
    [∀ v w, Fintype (E' v w)] [∀ w x, Fintype (F' w x)] [DecidableEq W']
    [∀ v w, DecidableEq (E' v w)] [∀ w x, DecidableEq (F' w x)] (y : ∀ v, Matrix (P v) (Q v) ℂ)
    (x : X) : amplify F (amplify E y) x * exchange Q c x =
      exchange P c x * amplify F' (amplify E' y) x := by
  rw [exchange, exchange, amplify_amplify, amplify_amplify, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, amplify_mul_whisker]

end Exchange

end Published5
