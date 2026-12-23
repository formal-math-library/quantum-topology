/-
The vector representation of Lusztig's quantum group of GL_n and its dual at any parameter.
-/
import Canon.QuantumGroup.GlVector
import Canon.Lemmas.QuantumGroup.GlFrobenius.Levi
import Canon.Lemmas.QuantumGroup.RestrictedMatrixRep
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionCoeff
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.RMatrix
import Canon.QuantumGroup.GlDatum

/-!
# The vector representation of `U_q^L(gl_n)` and its dual

The vector representation has integral matrices, so it exists at every unit of a commutative ring.

* `QuantumGroup.QuiverFrobenius.vectorRep`, `dualVectorRep`: the two representations, the second
  being the dual by the inverse antipode, with their values on the generators.
* `QuantumGroup.QuiverFrobenius.isExchangePair_vectorRep`: the invariance of the pairing and the
  copairing, and the R-matrix as an intertwiner of the tensor square of the vector representation
  with its opposite.
-/

noncomputable section

open Matrix
open scoped Kronecker TensorProduct

namespace QuantumGroup.QuiverFrobenius

open ReductiveDatum

variable {n : ℕ}

/-- The first of the two basis vectors moved by the `p`-th simple root. -/
def lowIdx (p : Fin (n - 1)) : Fin n := ⟨p, by have := p.isLt; omega⟩

/-- The second of the two basis vectors moved by the `p`-th simple root. -/
def highIdx (p : Fin (n - 1)) : Fin n := ⟨p + 1, by have := p.isLt; omega⟩

@[simp]
theorem lowIdx_ne_highIdx (p : Fin (n - 1)) : lowIdx p ≠ highIdx p := by
  simp [lowIdx, highIdx, Fin.ext_iff]

@[simp]
theorem highIdx_ne_lowIdx (p : Fin (n - 1)) : highIdx p ≠ lowIdx p := (lowIdx_ne_highIdx p).symm

variable (n) in
/-- The coweights of `GL_n` as exponent vectors. -/
def glExponents : SubdatumHom (gl n).latticeDatum (glLattice n) where
  index := Function.Embedding.refl _
  lattice :=
    { toFun := fun μ a => μ (Pi.single a 1)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  d_eq _ := rfl
  cartan_eq _ _ := rfl
  root_eq p := by
    rw [latticeDatum_root, show (gl n).cartan.d p = 1 from rfl, Nat.cast_one, one_smul]
    funext a
    show (gl n).coroot p (Pi.single a 1) =
      (Pi.single (lowIdx p) 1 - Pi.single (highIdx p) 1 : Fin n → ℤ) a
    simp [gl, lowIdx, highIdx, Pi.single_apply, eq_comm]
  pairing_eq p μ := by
    rw [latticeDatum_pairing]
    simp [gl, glLattice]

section Matrices

variable (R : Type*) [CommRing R] {S : Type*} [CommRing S] (f : R →+* S)

/-- The matrix of `E_p^(m)` on the vector representation. -/
def eMat (p : Fin (n - 1)) : ℕ → Matrix (Fin n) (Fin n) R
  | 0 => 1
  | 1 => single (lowIdx p) (highIdx p) 1
  | _ + 2 => 0

/-- The matrix of `F_p^(m)` on the vector representation. -/
def fMat (p : Fin (n - 1)) : ℕ → Matrix (Fin n) (Fin n) R
  | 0 => 1
  | 1 => single (highIdx p) (lowIdx p) 1
  | _ + 2 => 0

variable {R}

/-- The matrix of `K_μ` on the vector representation. -/
def kMat (u : Rˣ) (μ : (Fin n → ℤ) →+ ℤ) : Matrix (Fin n) (Fin n) R :=
  diagonal fun a => ((u ^ μ (Pi.single a 1) : Rˣ) : R)

theorem map_eMat (p : Fin (n - 1)) (m : ℕ) : (eMat R p m).map f = eMat S p m := by
  match m with
  | 0 => exact Matrix.map_one f (map_zero f) (map_one f)
  | 1 => simp [eMat, Matrix.map_single]
  | m + 2 => exact Matrix.map_zero f (map_zero f)

theorem map_fMat (p : Fin (n - 1)) (m : ℕ) : (fMat R p m).map f = fMat S p m := by
  match m with
  | 0 => exact Matrix.map_one f (map_zero f) (map_one f)
  | 1 => simp [fMat, Matrix.map_single]
  | m + 2 => exact Matrix.map_zero f (map_zero f)

theorem map_kMat (u : Rˣ) (μ : (Fin n → ℤ) →+ ℤ) :
    (kMat u μ).map f = kMat (Units.map (f : R →* S) u) μ := by
  rw [kMat, kMat, diagonal_map (map_zero f)]
  refine congrArg diagonal (funext fun a => ?_)
  show f _ = _
  rw [← map_zpow]
  rfl

theorem dividedPowerB_eMat (v : Rˣ) (p : Fin (n - 1)) (m : ℕ) :
    dividedPowerB v (eMat R p 1) m = eMat R p m := by
  match m with
  | 0 => rw [dividedPower_zero]; rfl
  | 1 => rw [dividedPower_one]
  | m + 2 => simp [dividedPowerB, pow_add, pow_two, eMat]

theorem dividedPowerB_fMat (v : Rˣ) (p : Fin (n - 1)) (m : ℕ) :
    dividedPowerB v (fMat R p 1) m = fMat R p m := by
  match m with
  | 0 => rw [dividedPower_zero]; rfl
  | 1 => rw [dividedPower_one]
  | m + 2 => simp [dividedPowerB, pow_add, pow_two, fMat]

end Matrices

theorem genericParameter_sq_ne_one : (genericParameter ℚ) ^ 2 ≠ 1 :=
  genericParameter_pow_ne_one ℚ two_ne_zero

variable (n) in
/-- The vector representation of the generic quantum group of `GL_n` in matrices. -/
def genericVectorRep : Uq (RatFunc ℚ) (genericParameter ℚ) (gl n).latticeDatum →ₐ[RatFunc ℚ]
    Matrix (Fin n) (Fin n) (RatFunc ℚ) :=
  (Matrix.toLinAlgEquiv'.symm.toAlgHom.comp
    (glVectorRep (genericParameter ℚ) n genericParameter_sq_ne_one)).comp
      (Uq.mapSubdatum (glExponents n) (genericParameter ℚ))

theorem genericVectorRep_E (p : Fin (n - 1)) (m : ℕ) :
    genericVectorRep n (dividedPowerB (genericParameter ℚ ^ (gl n).cartan.d p)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) (gl n).latticeDatum p) m) =
      (eMat (laurentSubalgebra ℤ ℚ) p m).map
        (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [map_dividedPower, map_eMat, ← dividedPowerB_eMat (genericParameter ℚ ^ (gl n).cartan.d p)]
  congr 1
  simp [genericVectorRep, glVectorRep, eMat, lowIdx, highIdx, glExponents]

theorem genericVectorRep_F (p : Fin (n - 1)) (m : ℕ) :
    genericVectorRep n (dividedPowerB (genericParameter ℚ ^ (gl n).cartan.d p)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (gl n).latticeDatum p) m) =
      (fMat (laurentSubalgebra ℤ ℚ) p m).map
        (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [map_dividedPower, map_fMat, ← dividedPowerB_fMat (genericParameter ℚ ^ (gl n).cartan.d p)]
  congr 1
  simp [genericVectorRep, glVectorRep, fMat, lowIdx, highIdx, glExponents]

theorem genericVectorRep_K (μ : (Fin n → ℤ) →+ ℤ) :
    genericVectorRep n (Uq.K (RatFunc ℚ) (genericParameter ℚ) (gl n).latticeDatum μ) =
      (kMat (laurentUnit ℤ ℚ) μ).map (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ)) := by
  rw [map_kMat, map_laurentUnit]
  simp [genericVectorRep, glVectorRep, kMat, glExponents]

variable (q : ℂˣ)

variable (n) in
/-- The vector representation of Lusztig's quantum group of `GL_n` at the unit `q`. -/
def vectorRep : RestrictedUq (gl n).latticeDatum ℂ q →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  RestrictedUq.matrixRep _ (genericVectorRep n)
    (fun p m => mem_integralMatrices.mpr ⟨_, (genericVectorRep_E p m).symm⟩)
    (fun p m => mem_integralMatrices.mpr ⟨_, (genericVectorRep_F p m).symm⟩)
    (fun μ => mem_integralMatrices.mpr ⟨_, (genericVectorRep_K μ).symm⟩) ℂ q

theorem vectorRep_E (p : Fin (n - 1)) (m : ℕ) :
    vectorRep n q (RestrictedUq.E (gl n).latticeDatum ℂ q p m) = eMat ℂ p m := by
  let := specializationAlgebra ℂ q
  refine (RestrictedUq.matrixRep_one_tmul _ (genericVectorRep n) _ _ _ ℂ q
    ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨p, m, rfl⟩))⟩ _ (genericVectorRep_E p m)).trans ?_
  exact map_eMat _ p m

theorem vectorRep_F (p : Fin (n - 1)) (m : ℕ) :
    vectorRep n q (RestrictedUq.F (gl n).latticeDatum ℂ q p m) = fMat ℂ p m := by
  let := specializationAlgebra ℂ q
  refine (RestrictedUq.matrixRep_one_tmul _ (genericVectorRep n) _ _ _ ℂ q
    ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨p, m, rfl⟩))⟩ _ (genericVectorRep_F p m)).trans ?_
  exact map_fMat _ p m

theorem vectorRep_K (μ : (Fin n → ℤ) →+ ℤ) :
    vectorRep n q (RestrictedUq.K (gl n).latticeDatum ℂ q μ) = kMat q μ := by
  let := specializationAlgebra ℂ q
  refine (RestrictedUq.matrixRep_one_tmul _ (genericVectorRep n) _ _ _ ℂ q
    ⟨_, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩ _ (genericVectorRep_K μ)).trans ?_
  rw [map_kMat]
  congr 1
  exact RestrictedUq.map_parameterUnit ℂ q

/-- Induction along the generators `K_μ`, `E_p^(m)`, `F_p^(m)`. -/
theorem gl_induction {P : RestrictedUq (gl n).latticeDatum ℂ q → Prop}
    (halg : ∀ c, P (algebraMap ℂ _ c)) (hK : ∀ μ, P (RestrictedUq.K _ ℂ q μ))
    (hE : ∀ p m, P (RestrictedUq.E _ ℂ q p m)) (hF : ∀ p m, P (RestrictedUq.F _ ℂ q p m))
    (hadd : ∀ g h, P g → P h → P (g + h)) (hmul : ∀ g h, P g → P h → P (g * h))
    (h : RestrictedUq (gl n).latticeDatum ℂ q) : P h := by
  have hh : h ∈ Algebra.adjoin ℂ
      (Set.range (fun p : Fin (n - 1) × ℕ => RestrictedUq.E (gl n).latticeDatum ℂ q p.1 p.2) ∪
        Set.range (fun p : Fin (n - 1) × ℕ => RestrictedUq.F (gl n).latticeDatum ℂ q p.1 p.2) ∪
        Set.range (RestrictedUq.K (gl n).latticeDatum ℂ q)) := by
    rw [RestrictedUq.adjoin_generators]; trivial
  induction hh using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨⟨p, m⟩, rfl⟩ | ⟨⟨p, m⟩, rfl⟩) | ⟨μ, rfl⟩
    exacts [hE p m, hF p m, hK μ]
  | algebraMap c => exact halg c
  | add x y _ _ hx hy => exact hadd x y hx hy
  | mul x y _ _ hx hy => exact hmul x y hx hy

theorem cartan_d_gl (p : Fin (n - 1)) : (gl n).cartan.d p = 1 := rfl

theorem latticeDatum_gl_root (p : Fin (n - 1)) :
    (gl n).latticeDatum.root p = (gl n).coroot p := by
  simp [gl, glCartan, CartanDatum.typeA, CartanDatum.ofSymm]

theorem coroot_single (p : Fin (n - 1)) (a : Fin n) :
    (gl n).coroot p (Pi.single a 1) =
      (if a = lowIdx p then 1 else 0) - if a = highIdx p then 1 else 0 := by
  simp [gl, lowIdx, highIdx, Pi.single_apply]
  grind

section Kron

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  (ρ : RestrictedUq (gl n).latticeDatum ℂ q →ₐ[ℂ] Matrix a a ℂ)
  (σ : RestrictedUq (gl n).latticeDatum ℂ q →ₐ[ℂ] Matrix b b ℂ)

theorem kronRep_K (μ : (Fin n → ℤ) →+ ℤ) :
    kronRep ρ σ (RestrictedUq.K _ ℂ q μ) =
      ρ (RestrictedUq.K _ ℂ q μ) ⊗ₖ σ (RestrictedUq.K _ ℂ q μ) := by
  rw [kronRep_of_comul ρ σ (Finset.univ : Finset Unit) (fun _ => RestrictedUq.K _ ℂ q μ)
    (fun _ => RestrictedUq.K _ ℂ q μ) (by simp)]
  simp

/-- The terms of the coproduct of `E_p^(m)` in two representations that kill the second and higher
divided powers. -/
theorem kronRep_E (p : Fin (n - 1)) (hρ : ∀ m, ρ (RestrictedUq.E _ ℂ q p (m + 2)) = 0)
    (hσ : ∀ m, σ (RestrictedUq.E _ ℂ q p (m + 2)) = 0) :
    ∀ m, kronRep ρ σ (RestrictedUq.E _ ℂ q p m) =
      match m with
      | 0 => 1
      | 1 => ρ (RestrictedUq.E _ ℂ q p 1) ⊗ₖ σ (RestrictedUq.K _ ℂ q ((gl n).coroot p)) +
          1 ⊗ₖ σ (RestrictedUq.E _ ℂ q p 1)
      | 2 => (↑q⁻¹ : ℂ) • (ρ (RestrictedUq.E _ ℂ q p 1) ⊗ₖ
          (σ (RestrictedUq.K _ ℂ q ((gl n).coroot p)) * σ (RestrictedUq.E _ ℂ q p 1)))
      | _ + 3 => 0 := by
  intro m
  match m with
  | 0 => simp [RestrictedUq.E_zero]
  | 1 =>
    rw [kronRep_of_comul ρ σ _ _ _ ((RestrictedUq.comul_E _ ℂ q p 1).trans
      (Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _))]
    simp [Finset.sum_range_succ, cartan_d_gl, RestrictedUq.E_zero, add_comm]
  | 2 =>
    rw [kronRep_of_comul ρ σ _ _ _ ((RestrictedUq.comul_E _ ℂ q p 2).trans
      (Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _))]
    simp [Finset.sum_range_succ, cartan_d_gl, hρ 0, hσ 0, smul_kronecker]
  | j + 3 =>
    rw [kronRep_of_comul ρ σ _ _ _ ((RestrictedUq.comul_E _ ℂ q p (j + 3)).trans
      (Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _))]
    refine Finset.sum_eq_zero fun s hs => ?_
    match s with
    | 0 => simp [hσ (j + 1)]
    | 1 => simp [show j + 3 - 1 = j + 2 from rfl, hσ j]
    | s + 2 => simp [hρ s]

/-- The terms of the coproduct of `F_p^(m)` in two representations that kill the second and higher
divided powers. -/
theorem kronRep_F (p : Fin (n - 1)) (hρ : ∀ m, ρ (RestrictedUq.F _ ℂ q p (m + 2)) = 0)
    (hσ : ∀ m, σ (RestrictedUq.F _ ℂ q p (m + 2)) = 0) :
    ∀ m, kronRep ρ σ (RestrictedUq.F _ ℂ q p m) =
      match m with
      | 0 => 1
      | 1 => ρ (RestrictedUq.F _ ℂ q p 1) ⊗ₖ 1 +
          ρ (RestrictedUq.K _ ℂ q (-(gl n).coroot p)) ⊗ₖ σ (RestrictedUq.F _ ℂ q p 1)
      | 2 => (q : ℂ) • ((ρ (RestrictedUq.F _ ℂ q p 1) *
          ρ (RestrictedUq.K _ ℂ q (-(gl n).coroot p))) ⊗ₖ σ (RestrictedUq.F _ ℂ q p 1))
      | _ + 3 => 0 := by
  intro m
  match m with
  | 0 => simp [RestrictedUq.F_zero]
  | 1 =>
    rw [kronRep_of_comul ρ σ _ _ _ ((RestrictedUq.comul_F _ ℂ q p 1).trans
      (Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _))]
    simp [Finset.sum_range_succ, cartan_d_gl, RestrictedUq.F_zero, add_comm]
  | 2 =>
    rw [kronRep_of_comul ρ σ _ _ _ ((RestrictedUq.comul_F _ ℂ q p 2).trans
      (Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _))]
    simp [Finset.sum_range_succ, cartan_d_gl, hρ 0, hσ 0, smul_kronecker]
  | j + 3 =>
    rw [kronRep_of_comul ρ σ _ _ _ ((RestrictedUq.comul_F _ ℂ q p (j + 3)).trans
      (Finset.sum_congr rfl fun s _ => TensorProduct.smul_tmul' _ _ _))]
    refine Finset.sum_eq_zero fun s hs => ?_
    match s with
    | 0 => simp [hσ (j + 1)]
    | 1 => simp [show j + 3 - 1 = j + 2 from rfl, hσ j]
    | s + 2 => simp [hρ s]

end Kron

/-- The squares of the weights by which the inverse antipode differs from the antipode. -/
def dualScale (n : ℕ) : Fin n → ℂˣ := fun a => q ^ (-(2 * (a : ℤ)))

variable (n) in
/-- The dual of the vector representation by the inverse antipode. -/
def dualVectorRep : RestrictedUq (gl n).latticeDatum ℂ q →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun h => diagonal (fun a => (dualScale q n a : ℂ)) *
        (vectorRep n q (HopfAlgebra.antipode ℂ h))ᵀ *
          diagonal fun a => (((dualScale q n a)⁻¹ : ℂˣ) : ℂ)
      map_add' := fun g h => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c h => by simp }
    (by simp [diagonal_mul_diagonal])
    (fun g h => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, HopfAlgebra.antipode_mul_antidistrib, map_mul,
        transpose_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (diagonal fun a => (((dualScale q n a)⁻¹ : ℂˣ) : ℂ)), diagonal_mul_diagonal]
      simp)

theorem dualVectorRep_apply (h : RestrictedUq (gl n).latticeDatum ℂ q) (i j : Fin n) :
    dualVectorRep n q h i j = dualScale q n i *
      vectorRep n q (HopfAlgebra.antipode ℂ h) j i * ((dualScale q n j)⁻¹ : ℂˣ) := by
  simp [dualVectorRep, mul_diagonal, diagonal_mul]

theorem dualVectorRep_K (μ : (Fin n → ℤ) →+ ℤ) :
    dualVectorRep n q (RestrictedUq.K _ ℂ q μ) = kMat q (-μ) := by
  ext i j
  rw [dualVectorRep_apply, RestrictedUq.antipode_K, vectorRep_K]
  rcases eq_or_ne i j with rfl | h
  · simp only [kMat, diagonal_apply_eq, ← Units.val_mul]
    rw [mul_comm (dualScale q n i), mul_assoc, mul_inv_cancel, mul_one]
  · simp [kMat, h, h.symm]

theorem dualScale_high (p : Fin (n - 1)) :
    dualScale q n (highIdx p) = q⁻¹ * q⁻¹ * dualScale q n (lowIdx p) := by
  simp only [dualScale, highIdx, lowIdx, ← zpow_neg_one, ← zpow_add]
  congr 1
  push_cast
  omega

theorem dualVectorRep_E (p : Fin (n - 1)) (m : ℕ) :
    dualVectorRep n q (RestrictedUq.E _ ℂ q p m) =
      match m with
      | 0 => 1
      | 1 => single (highIdx p) (lowIdx p) (-(↑q⁻¹ : ℂ))
      | _ + 2 => 0 := by
  match m with
  | 0 => simp [RestrictedUq.E_zero]
  | 1 =>
    ext i j
    rw [dualVectorRep_apply, RestrictedUq.antipode_E_one, map_neg, map_mul, vectorRep_E,
      latticeDatum_gl_root, vectorRep_K]
    simp only [eMat, kMat, Matrix.neg_apply, mul_diagonal, single_apply]
    by_cases hi : highIdx p = i
    · by_cases hj : lowIdx p = j
      · subst hi hj
        simp only [and_self, if_true, one_mul, AddMonoidHom.neg_apply, coroot_single,
          dualScale_high, highIdx_ne_lowIdx, if_false]
        simp [Units.val_inv_eq_inv_val]
        field_simp
      · simp [hj]
    · simp [hi]
  | m + 2 =>
    ext i j
    rw [dualVectorRep_apply, RestrictedUq.antipode_E, map_smul, map_mul, vectorRep_E]
    simp [eMat]

theorem dualVectorRep_F (p : Fin (n - 1)) (m : ℕ) :
    dualVectorRep n q (RestrictedUq.F _ ℂ q p m) =
      match m with
      | 0 => 1
      | 1 => single (lowIdx p) (highIdx p) (-(q : ℂ))
      | _ + 2 => 0 := by
  match m with
  | 0 => simp [RestrictedUq.F_zero]
  | 1 =>
    ext i j
    rw [dualVectorRep_apply, RestrictedUq.antipode_F_one, map_neg, map_mul, vectorRep_F,
      latticeDatum_gl_root, vectorRep_K]
    simp only [fMat, kMat, Matrix.neg_apply, diagonal_mul, single_apply]
    by_cases hi : lowIdx p = i
    · by_cases hj : highIdx p = j
      · subst hi hj
        simp only [and_self, if_true, mul_one, coroot_single,
          dualScale_high, highIdx_ne_lowIdx, if_false]
        simp [Units.val_inv_eq_inv_val]
        field_simp
      · simp [hj]
    · simp [hi]
  | m + 2 =>
    ext i j
    rw [dualVectorRep_apply, RestrictedUq.antipode_F, map_smul, map_mul, vectorRep_F]
    simp [fMat]

theorem kMat_coroot (p : Fin (n - 1)) :
    kMat q ((gl n).coroot p) = diagonal fun a =>
      if a = lowIdx p then (q : ℂ) else if a = highIdx p then (q : ℂ)⁻¹ else 1 := by
  refine congrArg diagonal (funext fun a => ?_)
  rw [coroot_single]
  split_ifs with h₁ h₂ <;> first | exact absurd (h₁.symm.trans h₂) (lowIdx_ne_highIdx p) | simp

theorem kMat_neg_coroot (p : Fin (n - 1)) :
    kMat q (-(gl n).coroot p) = diagonal fun a =>
      if a = lowIdx p then (q : ℂ)⁻¹ else if a = highIdx p then (q : ℂ) else 1 := by
  refine congrArg diagonal (funext fun a => ?_)
  rw [AddMonoidHom.neg_apply, coroot_single]
  split_ifs with h₁ h₂ <;> first | exact absurd (h₁.symm.trans h₂) (lowIdx_ne_highIdx p) | simp

theorem val_highIdx (p : Fin (n - 1)) : (highIdx p : ℕ) = (lowIdx p : ℕ) + 1 := rfl

theorem vectorRep_E_two (p : Fin (n - 1)) (m : ℕ) :
    vectorRep n q (RestrictedUq.E _ ℂ q p (m + 2)) = 0 := vectorRep_E q p (m + 2)

theorem vectorRep_F_two (p : Fin (n - 1)) (m : ℕ) :
    vectorRep n q (RestrictedUq.F _ ℂ q p (m + 2)) = 0 := vectorRep_F q p (m + 2)

theorem dualVectorRep_E_two (p : Fin (n - 1)) (m : ℕ) :
    dualVectorRep n q (RestrictedUq.E _ ℂ q p (m + 2)) = 0 := dualVectorRep_E q p (m + 2)

theorem dualVectorRep_F_two (p : Fin (n - 1)) (m : ℕ) :
    dualVectorRep n q (RestrictedUq.F _ ℂ q p (m + 2)) = 0 := dualVectorRep_F q p (m + 2)

/-- The invariant vector `∑ v_l ⊗ φ_l` as a function. -/
def pairVec (n : ℕ) : Fin n × Fin n → ℂ := fun x => if x.1 = x.2 then 1 else 0

theorem pairVec_vecMul (h : RestrictedUq (gl n).latticeDatum ℂ q) :
    pairVec n ᵥ* kronRep (vectorRep n q) (dualVectorRep n q) h =
      Coalgebra.counit (R := ℂ) h • pairVec n := by
  revert h
  refine gl_induction q (fun c => ?_) (fun μ => ?_) (fun p m => ?_) (fun p m => ?_)
    (fun g g' hg hg' => ?_) (fun g g' hg hg' => ?_)
  · funext x; simp [Algebra.algebraMap_eq_smul_one, vecMul_smul]
  · funext x
    obtain ⟨i, j⟩ := x
    simp [kronRep_K, vectorRep_K, dualVectorRep_K, kMat, vecMul, dotProduct,
      Fintype.sum_prod_type, pairVec, kroneckerMap_apply, diagonal_apply, ite_mul]
    split_ifs with hij <;> simp [hij, zpow_ne_zero]
  · rw [kronRep_E q _ _ p (vectorRep_E_two q p) (dualVectorRep_E_two q p)]
    match m with
    | 0 => funext x; simp [RestrictedUq.E_zero]
    | 1 =>
      funext x
      obtain ⟨i, j⟩ := x
      simp [vectorRep_E, dualVectorRep_E, dualVectorRep_K, eMat, kMat_neg_coroot, vecMul, dotProduct,
        Fintype.sum_prod_type, pairVec, kroneckerMap_apply, diagonal_apply, single_apply,
        Matrix.one_apply, RestrictedUq.counit_E, mul_add, Finset.sum_add_distrib,
        ite_and]
      grind [lowIdx_ne_highIdx, Units.ne_zero]
    | 2 =>
      funext x
      obtain ⟨i, j⟩ := x
      simp [vectorRep_E, dualVectorRep_E, dualVectorRep_K, eMat, kMat_neg_coroot, vecMul, dotProduct,
        Fintype.sum_prod_type, pairVec, kroneckerMap_apply, diagonal_mul, single_apply,
        RestrictedUq.counit_E, ite_and]
    | m + 3 => funext x; simp [RestrictedUq.counit_E]
  · rw [kronRep_F q _ _ p (vectorRep_F_two q p) (dualVectorRep_F_two q p)]
    match m with
    | 0 => funext x; simp [RestrictedUq.F_zero]
    | 1 =>
      funext x
      obtain ⟨i, j⟩ := x
      simp [vectorRep_F, vectorRep_K, dualVectorRep_F, fMat, kMat_neg_coroot, vecMul, dotProduct,
        Fintype.sum_prod_type, pairVec, kroneckerMap_apply, diagonal_apply, single_apply,
        Matrix.one_apply, RestrictedUq.counit_F, mul_add, Finset.sum_add_distrib,
        ite_and]
      grind [lowIdx_ne_highIdx, Units.ne_zero]
    | 2 =>
      funext x
      obtain ⟨i, j⟩ := x
      simp [vectorRep_F, vectorRep_K, dualVectorRep_F, fMat, kMat_neg_coroot, vecMul, dotProduct,
        Fintype.sum_prod_type, pairVec, kroneckerMap_apply, mul_diagonal, single_apply,
        RestrictedUq.counit_F, ite_and]
    | m + 3 => funext x; simp [RestrictedUq.counit_F]
  · rw [map_add, vecMul_add, hg, hg', map_add, add_smul]
  · rw [map_mul, ← vecMul_vecMul, hg, smul_vecMul, hg', smul_smul, Bialgebra.counit_mul]

theorem kronRep_mulVec_pairVec (h : RestrictedUq (gl n).latticeDatum ℂ q) :
    kronRep (dualVectorRep n q) (vectorRep n q) h *ᵥ pairVec n =
      Coalgebra.counit (R := ℂ) h • pairVec n := by
  revert h
  refine gl_induction q (fun c => ?_) (fun μ => ?_) (fun p m => ?_) (fun p m => ?_)
    (fun g g' hg hg' => ?_) (fun g g' hg hg' => ?_)
  · funext x; simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
  · funext x
    obtain ⟨i, j⟩ := x
    simp [kronRep_K, vectorRep_K, dualVectorRep_K, kMat, mulVec, dotProduct,
      Fintype.sum_prod_type, pairVec, kroneckerMap_apply, diagonal_apply, ite_mul]
    split_ifs with hij <;> simp [hij, zpow_ne_zero]
  · rw [kronRep_E q _ _ p (dualVectorRep_E_two q p) (vectorRep_E_two q p)]
    match m with
    | 0 => funext x; simp [RestrictedUq.E_zero]
    | 1 =>
      funext x
      obtain ⟨i, j⟩ := x
      simp [vectorRep_E, vectorRep_K, dualVectorRep_E, eMat, kMat_coroot, mulVec, dotProduct,
        Fintype.sum_prod_type, pairVec, kroneckerMap_apply, diagonal_apply, single_apply,
        Matrix.one_apply, RestrictedUq.counit_E, Finset.sum_add_distrib,
        ite_and]
      grind [lowIdx_ne_highIdx, Units.ne_zero]
    | 2 =>
      funext x
      obtain ⟨i, j⟩ := x
      simp [vectorRep_E, vectorRep_K, dualVectorRep_E, eMat, kMat_coroot, mulVec, dotProduct,
        Fintype.sum_prod_type, pairVec, kroneckerMap_apply, diagonal_mul, single_apply,
        RestrictedUq.counit_E, ite_and]
    | m + 3 => funext x; simp [RestrictedUq.counit_E]
  · rw [kronRep_F q _ _ p (dualVectorRep_F_two q p) (vectorRep_F_two q p)]
    match m with
    | 0 => funext x; simp [RestrictedUq.F_zero]
    | 1 =>
      funext x
      obtain ⟨i, j⟩ := x
      simp [vectorRep_F, dualVectorRep_F, dualVectorRep_K, fMat, kMat_coroot, mulVec, dotProduct,
        Fintype.sum_prod_type, pairVec, kroneckerMap_apply, diagonal_apply, single_apply,
        Matrix.one_apply, RestrictedUq.counit_F, Finset.sum_add_distrib,
        ite_and]
      grind [lowIdx_ne_highIdx, Units.ne_zero]
    | 2 =>
      funext x
      obtain ⟨i, j⟩ := x
      simp [vectorRep_F, dualVectorRep_F, dualVectorRep_K, fMat, kMat_coroot, mulVec, dotProduct,
        Fintype.sum_prod_type, pairVec, kroneckerMap_apply, mul_diagonal, single_apply,
        RestrictedUq.counit_F, ite_and]
    | m + 3 => funext x; simp [RestrictedUq.counit_F]
  · rw [map_add, add_mulVec, hg, hg', map_add, add_smul]
  · rw [map_mul, ← mulVec_mulVec, hg', mulVec_smul, hg, smul_smul, Bialgebra.counit_mul, mul_comm]

/-- The entries of the intertwining condition. -/
theorem glRMatrix_intertwines_of_entries (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (hM : ∀ i j a b, glRDiag q i j * M (b, a) (j, i) + glROff q i j * M (b, a) (i, j) =
      glRDiag q a b * M (a, b) (i, j) + glROff q b a * M (b, a) (i, j)) :
    glRMatrix q n * (M.submatrix Prod.swap Prod.swap)ᵀ = Mᵀ * glRMatrix q n := by
  ext ⟨i, j⟩ ⟨a, b⟩
  simp only [Matrix.mul_apply, glRMatrix_apply_eq, transpose_apply, submatrix_apply, add_mul,
    mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero, Prod.swap_prod_mk,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have e : ∀ z : Fin n × Fin n, ((a, b) = Prod.swap z) = (z = (b, a)) := fun z => by
    rcases z with ⟨c, d⟩
    simp [eq_comm, and_comm]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hM i j a b]
  ring

/-- The R-matrix intertwines the tensor square of the vector representation with its opposite. -/
theorem glRMatrix_intertwines (h : RestrictedUq (gl n).latticeDatum ℂ q) :
    glRMatrix q n * ((kronRep (vectorRep n q) (vectorRep n q) h).submatrix Prod.swap Prod.swap)ᵀ =
      (kronRep (vectorRep n q) (vectorRep n q) h)ᵀ * glRMatrix q n := by
  revert h
  refine gl_induction q (fun c => ?_) (fun μ => ?_) (fun p m => ?_) (fun p m => ?_)
    (fun g g' hg hg' => ?_) (fun g g' hg hg' => ?_)
  · simp [Algebra.algebraMap_eq_smul_one, ← Equiv.coe_prodComm, Matrix.submatrix_smul]
  · refine glRMatrix_intertwines_of_entries q _ fun i j a b => ?_
    simp only [kronRep_K, vectorRep_K, kMat, kroneckerMap_apply, diagonal_apply, glRDiag, glROff]
    grind
  · rw [kronRep_E q _ _ p (vectorRep_E_two q p) (vectorRep_E_two q p)]
    match m with
    | 0 => simp [← Equiv.coe_prodComm]
    | 1 =>
      refine glRMatrix_intertwines_of_entries q _ fun i j a b => ?_
      simp only [vectorRep_E, vectorRep_K, eMat, kMat_coroot, kroneckerMap_apply, diagonal_apply,
        single_apply, Matrix.one_apply, Matrix.add_apply, glRDiag, glROff,
        Units.val_inv_eq_inv_val]
      grind [lowIdx_ne_highIdx, val_highIdx, Units.ne_zero, Fin.lt_def]
    | 2 =>
      refine glRMatrix_intertwines_of_entries q _ fun i j a b => ?_
      simp only [vectorRep_E, vectorRep_K, eMat, kMat_coroot, kroneckerMap_apply, diagonal_mul,
        single_apply, Matrix.smul_apply, smul_eq_mul, glRDiag, glROff, Units.val_inv_eq_inv_val]
      grind [lowIdx_ne_highIdx, val_highIdx, Units.ne_zero, Fin.lt_def]
    | m + 3 => simp
  · rw [kronRep_F q _ _ p (vectorRep_F_two q p) (vectorRep_F_two q p)]
    match m with
    | 0 => simp [← Equiv.coe_prodComm]
    | 1 =>
      refine glRMatrix_intertwines_of_entries q _ fun i j a b => ?_
      simp only [vectorRep_F, vectorRep_K, fMat, kMat_neg_coroot, kroneckerMap_apply,
        diagonal_apply, single_apply, Matrix.one_apply, Matrix.add_apply, glRDiag, glROff,
        Units.val_inv_eq_inv_val]
      grind [lowIdx_ne_highIdx, val_highIdx, Units.ne_zero, Fin.lt_def]
    | 2 =>
      refine glRMatrix_intertwines_of_entries q _ fun i j a b => ?_
      simp only [vectorRep_F, vectorRep_K, fMat, kMat_neg_coroot, kroneckerMap_apply,
        mul_diagonal, single_apply, Matrix.smul_apply, smul_eq_mul, glRDiag, glROff,
        Units.val_inv_eq_inv_val]
      grind [lowIdx_ne_highIdx, val_highIdx, Units.ne_zero, Fin.lt_def]
    | m + 3 => simp
  · rw [map_add, ← Equiv.coe_prodComm, submatrix_add, Pi.add_apply, Pi.add_apply,
      transpose_add, Matrix.mul_add, Equiv.coe_prodComm, hg, hg', transpose_add, Matrix.add_mul]
  · rw [map_mul, ← Equiv.coe_prodComm, ← submatrix_mul_equiv _ _ _ (Equiv.prodComm (Fin n) (Fin n)) _,
      transpose_mul, ← mul_assoc]
    rw [Equiv.coe_prodComm, hg', mul_assoc, hg, ← mul_assoc, ← transpose_mul]

/-- Representations `ρ` and `σ` of a bialgebra on `ℂⁿ` and its dual that keep the pairing, the
copairing and the R-matrix. -/
structure IsExchangePair {H : Type*} [Ring H] [Bialgebra ℂ H]
    (ρ σ : H →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) : Prop where
  pairing : ∀ h, pairVec n ᵥ* kronRep ρ σ h = Coalgebra.counit (R := ℂ) h • pairVec n
  copairing : ∀ h, kronRep σ ρ h *ᵥ pairVec n = Coalgebra.counit (R := ℂ) h • pairVec n
  intertwines : ∀ h, glRMatrix q n * ((kronRep ρ ρ h).submatrix Prod.swap Prod.swap)ᵀ =
    (kronRep ρ ρ h)ᵀ * glRMatrix q n

theorem isExchangePair_vectorRep : IsExchangePair q (vectorRep n q) (dualVectorRep n q) :=
  ⟨pairVec_vecMul q, kronRep_mulVec_pairVec q, glRMatrix_intertwines q⟩

end QuantumGroup.QuiverFrobenius

end
