import Canon.Hopf.Quasitriangular
import Mathlib.Algebra.CharP.Two
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.NoncommRing

/-!
# Monodromy identities for a Heisenberg pair of systems

Let `A`, `B`, `C`, `X`, `Y`, `Z` be elements of vanishing square in an algebra of characteristic
`2` with `A`, `B`, `Z` central, `[X, Y] = Z`, `[C, X] = B` and `[C, Y] = A`.  For the two-tensor
`R = (1 + A ⊗ X + B ⊗ Y + AB ⊗ YX) (1 + C ⊗ Z)` and `w = A B Z` this file computes the products
of `w` with the monodromy of `R` under a trace, and the Drinfeld element.

## Main results

* `StatementNotions.DGGPR.IsHeisenbergSystem.lid_rTensor_snd`: against a trace `φ` on the first
  leg, `(1 ⊗ w) R₂₁ R` is `φ(1) w`.
* `StatementNotions.DGGPR.IsHeisenbergSystem.lid_rTensor_fst`: against the integral on the first
  leg, `(w ⊗ 1) R₂₁ R` is `w`.
* `StatementNotions.DGGPR.IsHeisenbergSystem.drinfeldElement_facts`: `S u = u` and, for central
  `u`, `u u = 1 + w`.
-/

open TensorProduct

namespace StatementNotions.DGGPR

/-- The relations of the generators of the double of the truncated Heisenberg group. -/
structure IsHeisenbergSystem {D : Type*} [Ring D] (A B C X Y Z : D) : Prop where
  /-- `A` is central. -/
  A_comm : ∀ p, A * p = p * A
  /-- `B` is central. -/
  B_comm : ∀ p, B * p = p * B
  /-- `Z` is central. -/
  Z_comm : ∀ p, Z * p = p * Z
  /-- `A` squares to zero. -/
  A_sq : A * A = 0
  /-- `B` squares to zero. -/
  B_sq : B * B = 0
  /-- `Z` squares to zero. -/
  Z_sq : Z * Z = 0
  /-- `X` squares to zero. -/
  X_sq : X * X = 0
  /-- `Y` squares to zero. -/
  Y_sq : Y * Y = 0
  /-- The commutator of `X` and `Y`. -/
  X_Y : X * Y + Y * X = Z
  /-- The commutator of `C` and `X`. -/
  C_X : C * X + X * C = B
  /-- The commutator of `C` and `Y`. -/
  C_Y : C * Y + Y * C = A

namespace IsHeisenbergSystem

variable {k D : Type*} [Field k] [Ring D] [Algebra k D] {A B C X Y Z : D}

/-- The first factor `1 + A ⊗ X + B ⊗ Y + AB ⊗ YX` of the R-matrix. -/
def rFirst (k : Type*) {D : Type*} [Field k] [Ring D] [Algebra k D] (A B X Y : D) : D ⊗[k] D :=
  (1 : D) ⊗ₜ (1 : D) + A ⊗ₜ X + B ⊗ₜ Y + (A * B) ⊗ₜ (Y * X)

/-- The second factor `1 + C ⊗ Z` of the R-matrix. -/
def rSecond (k : Type*) {D : Type*} [Field k] [Ring D] [Algebra k D] (C Z : D) : D ⊗[k] D :=
  (1 : D) ⊗ₜ (1 : D) + C ⊗ₜ Z

/-- The flip is multiplicative. -/
theorem comm_mul (s t : D ⊗[k] D) :
    TensorProduct.comm k D D (s * t) = TensorProduct.comm k D D s * TensorProduct.comm k D D t :=
  map_mul (Algebra.TensorProduct.comm k D D) s t

/-- A product of a central element with a tensor on either leg is central. -/
theorem tmul_comm {u v : D} (hu : ∀ p, u * p = p * u) (hv : ∀ p, v * p = p * v) (s : D ⊗[k] D) :
    (u ⊗ₜ[k] v) * s = s * (u ⊗ₜ v) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hu, hv]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]

/-- In characteristic two, twice anything is zero. -/
theorem add_self (k : Type*) {D : Type*} [Field k] [Ring D] [Algebra k D] [CharP k 2] (p : D) :
    p + p = 0 := by
  rw [← two_smul k p, CharTwo.two_eq_zero, zero_smul]

/-- A trace kills a commutator multiplied by an element commuting with its first entry. -/
theorem trace_commutator [CharP k 2] {φ : D →ₗ[k] k} (hφ : ∀ p q, φ (p * q) = φ (q * p))
    {P Q K : D} (hK : ∀ p, K * p = p * K) : φ ((P * Q + Q * P) * K) = 0 := by
  rw [add_mul, map_add, mul_assoc P, hφ P, mul_assoc Q K, hK P, ← mul_assoc Q]
  exact CharTwo.add_self_eq_zero _

variable (h : IsHeisenbergSystem A B C X Y Z)
include h

/-- The product `A B Z` is central. -/
theorem w_comm (p : D) : A * B * Z * p = p * (A * B * Z) := by
  rw [mul_assoc, h.Z_comm, ← mul_assoc, mul_assoc A, h.B_comm, ← mul_assoc A, h.A_comm]
  noncomm_ring

/-- `w A`, `w B` and `w Z` vanish. -/
theorem w_kills : A * B * Z * A = 0 ∧ A * B * Z * B = 0 ∧ A * B * Z * Z = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.A_comm, ← mul_assoc, ← mul_assoc, h.A_sq, zero_mul, zero_mul]
  · rw [mul_assoc A, h.B_comm Z, mul_assoc A, mul_assoc Z, h.B_sq, mul_zero, mul_zero]
  · rw [mul_assoc, h.Z_sq, mul_zero]

/-- `(1 ⊗ w) R₂₁ R`. -/
theorem snd_mul_monodromy :
    ((1 : D) ⊗ₜ[k] (A * B * Z)) *
        (TensorProduct.comm k D D (rFirst k A B X Y * rSecond k C Z) *
          (rFirst k A B X Y * rSecond k C Z)) =
      ((1 : D) ⊗ₜ[k] (A * B * Z) + Z ⊗ₜ (A * B * Z * C)) * rFirst k A B X Y := by
  obtain ⟨hA, hB, hZ⟩ := h.w_kills
  set W : D ⊗[k] D := (1 : D) ⊗ₜ[k] (A * B * Z) with hW
  have hWc : ∀ s, W * s = s * W := tmul_comm (fun p => by rw [one_mul, mul_one]) h.w_comm
  have h1 : W * TensorProduct.comm k D D (rFirst k A B X Y) = W := by
    simp [rFirst, hW, mul_add, ← mul_assoc, hA, hB]
  have h2 : W * (C ⊗ₜ[k] Z) = 0 := by simp [hW, hZ]
  rw [comm_mul, mul_assoc (TensorProduct.comm k D D (rFirst k A B X Y)), ← mul_assoc, h1]
  rw [← mul_assoc, ← mul_assoc]
  have h3 : ∀ s, W * s * rSecond k C Z = W * s := fun s => by
    rw [hWc, mul_assoc]
    simp [rSecond, mul_add, h2, ← Algebra.TensorProduct.one_def]
  have h4 : W * TensorProduct.comm k D D (rSecond k C Z) = W + Z ⊗ₜ (A * B * Z * C) := by
    simp [rSecond, hW, mul_add]
  rw [mul_assoc W, h3, ← mul_assoc, h4]

/-- `(w ⊗ 1) R₂₁ R`. -/
theorem fst_mul_monodromy :
    ((A * B * Z) ⊗ₜ[k] (1 : D)) *
        (TensorProduct.comm k D D (rFirst k A B X Y * rSecond k C Z) *
          (rFirst k A B X Y * rSecond k C Z)) =
      TensorProduct.comm k D D (rFirst k A B X Y) *
        ((A * B * Z) ⊗ₜ[k] (1 : D) + (A * B * Z * C) ⊗ₜ Z) := by
  obtain ⟨hA, hB, hZ⟩ := h.w_kills
  set W : D ⊗[k] D := (A * B * Z) ⊗ₜ[k] (1 : D) with hW
  have hWc : ∀ s, W * s = s * W := tmul_comm h.w_comm (fun p => by rw [one_mul, mul_one])
  have h1 : W * rFirst k A B X Y = W := by simp [rFirst, hW, mul_add, ← mul_assoc, hA, hB]
  have h2 : W * TensorProduct.comm k D D (rSecond k C Z) = W := by
    simp [rSecond, hW, mul_add, hZ]
  have h4 : W * rSecond k C Z = W + (A * B * Z * C) ⊗ₜ Z := by simp [rSecond, hW, mul_add]
  rw [comm_mul, ← mul_assoc, ← mul_assoc W, hWc, mul_assoc (TensorProduct.comm k D D _) W, h2,
    ← mul_assoc, mul_assoc (TensorProduct.comm k D D _) W, h1, mul_assoc, h4]

variable [CharP k 2]

/-- Against a trace on the first leg, `(1 ⊗ w) R₂₁ R` gives `φ(1) w`. -/
theorem lid_rTensor_snd (φ : D →ₗ[k] k) (hφ : ∀ p q, φ (p * q) = φ (q * p)) :
    TensorProduct.lid k D (φ.rTensor D (((1 : D) ⊗ₜ[k] (A * B * Z)) *
        (TensorProduct.comm k D D (rFirst k A B X Y * rSecond k C Z) *
          (rFirst k A B X Y * rSecond k C Z)))) = φ 1 • (A * B * Z) := by
  have hab : ∀ p, A * B * p = p * (A * B) := fun p => by
    rw [mul_assoc, h.B_comm, ← mul_assoc, h.A_comm, mul_assoc]
  have hone : ∀ p : D, (1 : D) * p = p * 1 := fun p => by rw [one_mul, mul_one]
  have kA : ∀ K : D, (∀ p, K * p = p * K) → φ (A * K) = 0 := fun K hK =>
    h.C_Y ▸ trace_commutator hφ hK
  have kB : ∀ K : D, (∀ p, K * p = p * K) → φ (B * K) = 0 := fun K hK =>
    h.C_X ▸ trace_commutator hφ hK
  have kZ : ∀ K : D, (∀ p, K * p = p * K) → φ (Z * K) = 0 := fun K hK =>
    h.X_Y ▸ trace_commutator hφ hK
  have z1 : φ A = 0 := by simpa using kA 1 hone
  have z2 : φ B = 0 := by simpa using kB 1 hone
  have z3 : φ Z = 0 := by simpa using kZ 1 hone
  have z4 : φ (A * B) = 0 := kA B h.B_comm
  have z5 : φ (Z * A) = 0 := kZ A h.A_comm
  have z6 : φ (Z * B) = 0 := kZ B h.B_comm
  have z7 : φ (Z * (A * B)) = 0 := kZ _ hab
  rw [h.snd_mul_monodromy]
  simp [rFirst, add_mul, mul_add, z1, z2, z3, z4, z5, z6, z7]

omit [CharP k 2] in
/-- Against a form with the values of the integral on the first leg, `(w ⊗ 1) R₂₁ R` gives
`w`. -/
theorem lid_rTensor_fst (φ : D →ₗ[k] k)
    (h₀ : ∀ P ∈ ({1, X, Y, Y * X} : Set D), φ (A * B * Z * P) = 0)
    (h₁ : φ (A * B * Z * C) = 0) (hX : φ (A * B * Z * X * C) = 0)
    (hY : φ (A * B * Z * Y * C) = 0) (hYX : φ (A * B * Z * (Y * X) * C) = 1) :
    TensorProduct.lid k D (φ.rTensor D (((A * B * Z) ⊗ₜ[k] (1 : D)) *
        (TensorProduct.comm k D D (rFirst k A B X Y * rSecond k C Z) *
          (rFirst k A B X Y * rSecond k C Z)))) = A * B * Z := by
  have e0 : φ (A * B * Z) = 0 := by simpa using h₀ 1 (by simp)
  have eX : φ (X * (A * B * Z)) = 0 := by simpa [h.w_comm] using h₀ X (by simp)
  have eY : φ (Y * (A * B * Z)) = 0 := by simpa [h.w_comm] using h₀ Y (by simp)
  have eYX : φ (Y * X * (A * B * Z)) = 0 := by simpa [h.w_comm] using h₀ (Y * X) (by simp)
  have fX : φ (X * (A * B * Z * C)) = 0 := by rwa [← mul_assoc, ← h.w_comm]
  have fY : φ (Y * (A * B * Z * C)) = 0 := by rwa [← mul_assoc, ← h.w_comm]
  have fYX : φ (Y * X * (A * B * Z * C)) = 1 := by rwa [← mul_assoc, ← h.w_comm]
  rw [h.fst_mul_monodromy]
  simp [rFirst, add_mul, mul_add, e0, eX, eY, eYX, h₁, fX, fY, fYX]

end IsHeisenbergSystem

namespace IsHeisenbergSystem

variable {k D : Type*} [Field k] [CharP k 2] [Ring D] [HopfAlgebra k D] {A B C X Y Z : D}

/-- The Drinfeld element of `R` is fixed by the antipode once it is central, and then its square
is `1 + w`. -/
theorem drinfeldElement_facts (h : IsHeisenbergSystem A B C X Y Z)
    (sA : HopfAlgebra.antipode k A = A) (sB : HopfAlgebra.antipode k B = B)
    (sC : HopfAlgebra.antipode k C = C + A * B) (sX : HopfAlgebra.antipode k X = X)
    (sY : HopfAlgebra.antipode k Y = Y) (sZ : HopfAlgebra.antipode k Z = Z)
    {R : D ⊗[k] D} (hR : R = rFirst k A B X Y * rSecond k C Z)
    (hu : ∀ p, Hopf.drinfeldElement k R * p = p * Hopf.drinfeldElement k R) :
    HopfAlgebra.antipode k (Hopf.drinfeldElement k R) = Hopf.drinfeldElement k R ∧
      Hopf.drinfeldElement k R * Hopf.drinfeldElement k R = 1 + A * B * Z := by
  obtain ⟨hA, hB, hZ⟩ := h.w_kills
  have two : ∀ p : D, p + p = 0 := add_self k
  set u₀ : D := 1 + A * X + B * Y + A * B * (X * Y) with hu₀
  set e : D := 1 + Z * C with he
  have hab : ∀ p, A * B * p = p * (A * B) := fun p => by
    rw [mul_assoc, h.B_comm, ← mul_assoc, h.A_comm, mul_assoc]
  have mA : ∀ p q : D, p * (A * q) = A * (p * q) := fun p q => by
    rw [← mul_assoc, ← h.A_comm, mul_assoc]
  have mB : ∀ p q : D, p * (B * q) = B * (p * q) := fun p q => by
    rw [← mul_assoc, ← h.B_comm, mul_assoc]
  have mAB : ∀ p q : D, p * (A * B * q) = A * B * (p * q) := fun p q => by
    rw [← mul_assoc, ← hab, mul_assoc]
  have hfac : Hopf.drinfeldElement k R = u₀ * e := by
    have hz : ∀ (Q : D), (∀ p, Q * p = p * Q) → ∀ P, Z * P * (Q * C) = Q * P * (Z * C) := by
      intro Q hQ P
      rw [h.Z_comm P, mul_assoc P Z, ← mul_assoc Z Q, ← hQ Z, mul_assoc Q Z, ← mul_assoc P Q,
        ← hQ P]
    rw [hR, hu₀, he]
    simp [Hopf.drinfeldElement, rFirst, rSecond, add_mul, mul_add,
      HopfAlgebra.antipode_mul_antidistrib, sX, sY, sZ, hz A h.A_comm, hz B h.B_comm,
      hz (A * B) hab]
    rw [← h.A_comm X, ← h.B_comm Y, ← hab (X * Y)]
  have he2 : e * e = 1 := by
    have hzc : Z * C * (Z * C) = 0 := by
      rw [mul_assoc Z C, ← mul_assoc C Z, ← h.Z_comm C, mul_assoc Z C C, ← mul_assoc Z Z, h.Z_sq,
        zero_mul]
    rw [he, add_mul, one_mul, mul_add, mul_one, hzc, add_zero, add_assoc, two, add_zero]
  have hcomm : e * u₀ = u₀ * e := by
    have h1 : e * u₀ * e = u₀ := by
      rw [mul_assoc, ← hfac, ← hu, hfac, mul_assoc, he2, mul_one]
    conv_rhs => rw [← h1, mul_assoc, he2, mul_one]
  refine ⟨?_, ?_⟩
  · rw [hfac, HopfAlgebra.antipode_mul_antidistrib, ← hcomm]
    have h1 : HopfAlgebra.antipode k u₀ = u₀ + A * B * Z := by
      have hXY : A * B * (Y * X) = A * B * (X * Y) + A * B * Z := by
        rw [← mul_add]
        congr 1
        rw [← h.X_Y, ← add_assoc, two, zero_add]
      rw [hu₀]
      simp only [map_add, HopfAlgebra.antipode_one, HopfAlgebra.antipode_mul_antidistrib, sA, sB,
        sX, sY]
      rw [← h.A_comm X, ← h.B_comm Y, h.B_comm A, ← hab (Y * X), hXY]
      abel
    have h2 : HopfAlgebra.antipode k e = e + A * B * Z := by
      rw [he, map_add, HopfAlgebra.antipode_one, HopfAlgebra.antipode_mul_antidistrib, sC, sZ,
        add_mul, ← h.Z_comm C, add_assoc]
    have h3 : A * B * Z * u₀ = A * B * Z := by
      simp [hu₀, mul_add, ← mul_assoc, hA, hB]
    have h4 : e * (A * B * Z) = A * B * Z := by
      rw [← h.w_comm, he, mul_add, mul_one, ← mul_assoc, hZ, zero_mul, add_zero]
    rw [h1, h2, add_mul, mul_add e u₀, mul_add (A * B * Z) u₀, h3, h4]
    have h5 : A * B * Z * (A * B * Z) = 0 := by
      rw [← mul_assoc, ← mul_assoc, hA, zero_mul, zero_mul]
    rw [h5, add_zero, add_assoc, two, add_zero]
  · rw [hfac, mul_assoc, ← mul_assoc e, hcomm, mul_assoc u₀ e e, he2, mul_one]
    have hsq : ∀ p : D, A * (A * p) = 0 ∧ B * (B * p) = 0 := fun p =>
      ⟨by rw [← mul_assoc, h.A_sq, zero_mul], by rw [← mul_assoc, h.B_sq, zero_mul]⟩
    have hBA : ∀ p : D, B * (A * p) = A * (B * p) := fun p => mA B p
    simp only [hu₀, mul_add, add_mul, one_mul, mul_one, mul_assoc, mA X, mA Y, mB X, mB Y,
      hBA, (hsq _).1, (hsq _).2, h.X_sq, h.Y_sq, mul_zero, add_zero]
    rw [← h.X_Y]
    simp only [mul_add]
    abel_nf
    rw [show (3 : ℤ) = 2 + 1 by rfl]
    simp only [add_zsmul, one_zsmul, two_zsmul, two, zero_add]

end IsHeisenbergSystem

end StatementNotions.DGGPR
