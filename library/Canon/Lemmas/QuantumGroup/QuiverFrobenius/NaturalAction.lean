/-
The natural action of gl_d on the classical coordinate rings of a quiver.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.DerivationAction
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebra
import Canon.QuantumGroup.QuantumQuiver.Action
import Canon.QuantumGroup.QuantumQuiver.Framed
import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# The natural action on `O(M_fr(Q, d))` and `O(M_fr(Q, d)°)`

The matrices at the vertices act on the coordinate functions by derivations: `A` sends the
matrix `G` of an arrow `r → c` to `A_rᵀ G - G A_cᵀ`.

* `QuantumGroup.QuiverFrobenius.naturalAction`, `isNaturalAction_naturalAction`: the natural
  action on the polynomial ring.
* `QuantumGroup.QuiverFrobenius.exists_naturalAction_framed`: compatible natural actions on the
  polynomial ring and on its localisation.
-/

noncomputable section

universe u v

namespace QuantumGroup.QuiverFrobenius

open SourceTargetQuiver ReductiveDatum Matrix MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

section Vector

variable (N : ℕ)

/-- The index `p` of a simple root as a coordinate. -/
abbrev lowIndex (p : Fin (N - 1)) : Fin N := ⟨p, by have := p.isLt; omega⟩

/-- The index `p + 1` of a simple root as a coordinate. -/
abbrev highIndex (p : Fin (N - 1)) : Fin N := ⟨p + 1, by have := p.isLt; omega⟩

/-- A coweight as a diagonal matrix. -/
def coweightMatrix : ((Fin N → ℤ) →+ ℤ) →+ Matrix (Fin N) (Fin N) ℂ where
  toFun μ := Matrix.diagonal fun i => (μ (Pi.single i 1) : ℂ)
  map_zero' := by simp
  map_add' μ ν := by simp [Matrix.diagonal_add]

theorem root_sub (μ : (Fin N → ℤ) →+ ℤ) (p : Fin (N - 1)) :
    (μ ((gl N).root p) : ℂ) =
      (μ (Pi.single (lowIndex N p) 1) : ℂ) - μ (Pi.single (highIndex N p) 1) := by
  simp [gl]

theorem serreExp_gl {i j : Fin (N - 1)} (hij : i ≠ j) :
    (gl N).cartan.serreExp i j = 2 ∨
      ((gl N).cartan.serreExp i j = 1 ∧ (i : ℕ) + 1 ≠ j ∧ (j : ℕ) + 1 ≠ i) := by
  have h : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  simp only [CartanDatum.serreExp, gl, glCartan, CartanDatum.typeA, CartanDatum.ofSymm,
    CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

/-- A Serre bracket of products that vanish. -/
theorem lie_lie_eq_zero {A : Type*} [Ring A] {a b : A} (h₁ : a * a = 0) (h₂ : a * b * a = 0) :
    ⁅a, ⁅a, b⁆⁆ = 0 := by
  simp only [Ring.lie_def, mul_sub, sub_mul, ← mul_assoc, h₁, h₂]
  rw [mul_assoc b a a, h₁]
  simp

/-- The generators of one kind satisfy the Serre relations. -/
theorem serre_single {i j : Fin (N - 1)} (hij : i ≠ j) :
    (LieAlgebra.ad ℂ _ (Matrix.single (lowIndex N i) (highIndex N i) (1 : ℂ)) ^
        (gl N).cartan.serreExp i j) (Matrix.single (lowIndex N j) (highIndex N j) 1) = 0 ∧
      (LieAlgebra.ad ℂ _ (Matrix.single (highIndex N i) (lowIndex N i) (1 : ℂ)) ^
        (gl N).cartan.serreExp i j) (Matrix.single (highIndex N j) (lowIndex N j) 1) = 0 := by
  have h : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  rcases serreExp_gl N hij with e | ⟨e, h₁, h₂⟩
  · simp only [e, pow_two, Module.End.mul_apply, LieAlgebra.ad_apply]
    constructor <;>
      refine lie_lie_eq_zero (by simp [Matrix.single_mul_single_of_ne, Fin.ext_iff]) ?_
    · by_cases hc : (i : ℕ) + 1 = j
      · have hc' : (j : ℕ) + 1 ≠ i := by omega
        simp [Matrix.single_mul_single_of_ne, Fin.ext_iff, hc', mul_assoc]
      · simp [Matrix.single_mul_single_of_ne, Fin.ext_iff, hc]
    · by_cases hc : (i : ℕ) = j + 1
      · have hc' : (j : ℕ) ≠ i + 1 := by omega
        simp [Matrix.single_mul_single_of_ne, Fin.ext_iff, hc', mul_assoc]
      · simp [Matrix.single_mul_single_of_ne, Fin.ext_iff, hc]
  · simp only [e, pow_one, LieAlgebra.ad_apply]
    simp [Ring.lie_def, Matrix.single_mul_single_of_ne, Fin.ext_iff, h₁, h₂, Ne.symm h₁,
      Ne.symm h₂]

/-- **The vector representation of `gl_N`** on matrices. -/
def lieVectorRep : (gl N).lieAlgebra ℂ →ₗ⁅ℂ⁆ Matrix (Fin N) (Fin N) ℂ :=
  lieAlgebra.lift (gl N) (coweightMatrix N)
    (fun p => Matrix.single (lowIndex N p) (highIndex N p) 1)
    (fun p => Matrix.single (highIndex N p) (lowIndex N p) 1)
    (fun μ ν => by simp [coweightMatrix, Ring.lie_def, Matrix.diagonal_mul_diagonal, mul_comm])
    (fun μ p => by
      ext a b
      simp [coweightMatrix, Ring.lie_def, root_sub, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.single_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; simp
      · simp)
    (fun μ p => by
      ext a b
      simp [coweightMatrix, Ring.lie_def, root_sub, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.single_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h; simp
      · simp)
    (fun p => by
      simp only [Ring.lie_def, Matrix.single_mul_single_same, one_mul]
      ext a b
      simp [coweightMatrix, gl, Matrix.single_apply, Matrix.diagonal, Pi.single_apply, eq_comm]
      split_ifs <;> simp_all [Fin.ext_iff])
    (fun p p' hp => by
      have h : (p : ℕ) ≠ p' := fun h => hp (Fin.ext h)
      simp [Ring.lie_def, Matrix.single_mul_single_of_ne, Fin.ext_iff, h, Ne.symm h])
    (fun _ _ hij => (serre_single N hij).1) fun _ _ hij => (serre_single N hij).2

theorem lieVectorRep_h (μ : (Fin N → ℤ) →+ ℤ) :
    lieVectorRep N (lieAlgebra.h (gl N) ℂ μ) = coweightMatrix N μ :=
  lieAlgebra.lift_h ..

theorem lieVectorRep_e (p : Fin (N - 1)) :
    lieVectorRep N (lieAlgebra.e (gl N) ℂ p) = Matrix.single (lowIndex N p) (highIndex N p) 1 :=
  lieAlgebra.lift_e ..

theorem lieVectorRep_f (p : Fin (N - 1)) :
    lieVectorRep N (lieAlgebra.f (gl N) ℂ p) = Matrix.single (highIndex N p) (lowIndex N p) 1 :=
  lieAlgebra.lift_f ..

end Vector

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ}

/-- The matrix at the vertex `r` of a matrix at the vertex `w`. -/
def vertexMatrix (w r : Q.I₀) :
    Matrix (Fin (d w)) (Fin (d w)) ℂ →ₗ⁅ℂ⁆ Matrix (Fin (d r)) (Fin (d r)) ℂ :=
  if h : r = w then
    h ▸ (LieHom.id : Matrix (Fin (d r)) (Fin (d r)) ℂ →ₗ⁅ℂ⁆ _)
  else 0

theorem vertexMatrix_self (w : Q.I₀) (M : Matrix (Fin (d w)) (Fin (d w)) ℂ) :
    vertexMatrix w w M = M := by
  simp [vertexMatrix]

theorem vertexMatrix_of_ne {w r : Q.I₀} (h : r ≠ w) (M : Matrix (Fin (d w)) (Fin (d w)) ℂ) :
    vertexMatrix w r M = 0 := by
  simp [vertexMatrix, h]

/-- The entries of the matrix of a doubled arrow as polynomials. -/
def coordMatrix (x : Q.I₁ ⊕ Q.I₁) :
    Matrix (Fin (d (Q.doubledSource x))) (Fin (d (Q.doubledTarget x)))
      (MvPolynomial (Q.Entry d) ℂ) :=
  Matrix.of fun i j => X ⟨x, (i, j)⟩

/-- A matrix of constant polynomials. -/
abbrev constMatrix (σ : Type*) {l m : Type*} (M : Matrix l m ℂ) :
    Matrix l m (MvPolynomial σ ℂ) :=
  M.map C

/-- The change of basis of a rectangular matrix of polynomials by two square matrices. -/
def bracketWith {σ l m : Type*} [Fintype l] [Fintype m] (S : Matrix l l ℂ) (T : Matrix m m ℂ)
    (Y : Matrix l m (MvPolynomial σ ℂ)) : Matrix l m (MvPolynomial σ ℂ) :=
  HSub.hSub (α := Matrix l m (MvPolynomial σ ℂ)) (β := Matrix l m (MvPolynomial σ ℂ))
    (constMatrix σ Sᵀ * Y) (Y * constMatrix σ Tᵀ)

theorem bracketWith_apply {σ l m : Type*} [Fintype l] [Fintype m] (S : Matrix l l ℂ)
    (T : Matrix m m ℂ) (Y : Matrix l m (MvPolynomial σ ℂ)) (i : l) (j : m) :
    bracketWith S T Y i j = (constMatrix σ Sᵀ * Y) i j - (Y * constMatrix σ Tᵀ) i j :=
  rfl

/-- The derivation of a family of matrices at the vertices. -/
def familyDerivation (A : ∀ r : Q.I₀, Matrix (Fin (d r)) (Fin (d r)) ℂ) :
    Derivation ℂ (MvPolynomial (Q.Entry d) ℂ) (MvPolynomial (Q.Entry d) ℂ) :=
  mkDerivation ℂ fun e =>
    bracketWith (A (Q.doubledSource e.1)) (A (Q.doubledTarget e.1)) (coordMatrix e.1) e.2.1 e.2.2

theorem map_familyDerivation (A : ∀ r : Q.I₀, Matrix (Fin (d r)) (Fin (d r)) ℂ)
    (x : Q.I₁ ⊕ Q.I₁) :
    (coordMatrix x).map (familyDerivation A) =
      bracketWith (A (Q.doubledSource x)) (A (Q.doubledTarget x)) (coordMatrix x) := by
  refine Matrix.ext fun i j => ?_
  exact mkDerivation_X _ _ (⟨x, (i, j)⟩ : Q.Entry d)

theorem derivation_map_const_mul {σ l m n : Type*} [Fintype m]
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)) (M : Matrix l m ℂ)
    (Y : Matrix m n (MvPolynomial σ ℂ)) :
    (constMatrix σ M * Y).map D = constMatrix σ M * Y.map D := by
  ext i j
  simp [constMatrix, Matrix.mul_apply]

theorem derivation_map_mul_const {σ l m n : Type*} [Fintype m]
    (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)) (M : Matrix m n ℂ)
    (Y : Matrix l m (MvPolynomial σ ℂ)) :
    (Y * constMatrix σ M).map D = Y.map D * constMatrix σ M := by
  ext i j
  simp [constMatrix, Matrix.mul_apply, mul_comm]

theorem map_derivation_comp (A B : ∀ r : Q.I₀, Matrix (Fin (d r)) (Fin (d r)) ℂ)
    (x : Q.I₁ ⊕ Q.I₁) :
    ((coordMatrix x).map (familyDerivation B)).map (familyDerivation A) =
      bracketWith (B (Q.doubledSource x)) (B (Q.doubledTarget x))
        (bracketWith (A (Q.doubledSource x)) (A (Q.doubledTarget x)) (coordMatrix x)) := by
  rw [map_familyDerivation, bracketWith, Matrix.map_sub _ (map_sub _), derivation_map_const_mul,
    derivation_map_mul_const, map_familyDerivation]
  rfl

/-- Matrices at the vertices act by derivations. -/
def familyDerivationHom :
    (∀ r : Q.I₀, Matrix (Fin (d r)) (Fin (d r)) ℂ) →ₗ⁅ℂ⁆
      Derivation ℂ (MvPolynomial (Q.Entry d) ℂ) (MvPolynomial (Q.Entry d) ℂ) where
  toFun := familyDerivation
  map_add' A B := derivation_ext fun ⟨x, (i, j)⟩ => by
    have key : (coordMatrix x).map (familyDerivation (A + B)) =
        (coordMatrix x).map (familyDerivation A) + (coordMatrix x).map (familyDerivation B) := by
      simp only [map_familyDerivation, bracketWith, Pi.add_apply, Matrix.transpose_add, constMatrix,
        Matrix.map_add _ (map_add C), Matrix.add_mul, Matrix.mul_add]
      abel
    exact congrFun (congrFun key i) j
  map_smul' c A := derivation_ext fun ⟨x, (i, j)⟩ => by
    have key : (coordMatrix x).map (familyDerivation (c • A)) =
        c • (coordMatrix x).map (familyDerivation A) := by
      have hc : ∀ {n : Type} (M : Matrix n n ℂ),
          constMatrix (Q.Entry d) (c • M) = c • constMatrix (Q.Entry d) M := fun M =>
        Matrix.map_smul C c (fun a => by simp [MvPolynomial.smul_eq_C_mul]) M
      simp only [map_familyDerivation, bracketWith, Pi.smul_apply, Matrix.transpose_smul, hc,
        Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    exact congrFun (congrFun key i) j
  map_lie' {A B} := derivation_ext fun ⟨x, (i, j)⟩ => by
    have key : (coordMatrix x).map (familyDerivation ⁅A, B⁆) =
        ((coordMatrix x).map (familyDerivation B)).map (familyDerivation A) -
          ((coordMatrix x).map (familyDerivation A)).map (familyDerivation B) := by
      rw [map_derivation_comp, map_derivation_comp, map_familyDerivation]
      simp only [bracketWith, constMatrix, Ring.lie_def, Pi.sub_apply, Pi.mul_apply,
        Matrix.transpose_sub, Matrix.transpose_mul,
        Matrix.map_sub _ (map_sub C), Matrix.map_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc]
      abel
    exact (congrFun (congrFun key i) j).trans
      (Derivation.commutator_apply (D1 := familyDerivation A) (D2 := familyDerivation B)
        (X ⟨x, (i, j)⟩)).symm

/-- The family that is one matrix at one vertex and zero elsewhere. -/
def actingFamily (w : Q.I₀) :
    Matrix (Fin (d w)) (Fin (d w)) ℂ →ₗ⁅ℂ⁆ ∀ r : Q.I₀, Matrix (Fin (d r)) (Fin (d r)) ℂ where
  toFun M r := vertexMatrix w r M
  map_add' M M' := funext fun r => map_add (vertexMatrix w r) M M'
  map_smul' c M := funext fun r => map_smul (vertexMatrix w r) c M
  map_lie' {M M'} := funext fun r => (vertexMatrix w r).map_lie M M'

/-- The natural derivations at a vertex. -/
def naturalDerivation (w : Q.I₀) :
    (gl (d w)).lieAlgebra ℂ →ₗ⁅ℂ⁆
      Derivation ℂ (MvPolynomial (Q.Entry d) ℂ) (MvPolynomial (Q.Entry d) ℂ) :=
  familyDerivationHom.comp ((actingFamily w).comp (lieVectorRep (d w)))

theorem lie_naturalDerivation {v w : Q.I₀} (h : v ≠ w) (x : (gl (d v)).lieAlgebra ℂ)
    (y : (gl (d w)).lieAlgebra ℂ) :
    ⁅naturalDerivation v x, naturalDerivation w y⁆ = 0 := by
  have e : ⁅actingFamily v (lieVectorRep (d v) x), actingFamily w (lieVectorRep (d w) y)⁆ =
      (0 : ∀ r : Q.I₀, Matrix (Fin (d r)) (Fin (d r)) ℂ) := by
    funext r
    rcases eq_or_ne r v with rfl | hr
    · simp [actingFamily, Ring.lie_def, vertexMatrix_of_ne h]
    · simp [actingFamily, Ring.lie_def, vertexMatrix_of_ne hr]
  exact ((LieHom.map_lie familyDerivationHom _ _).symm.trans
    ((congrArg familyDerivationHom e).trans (map_zero familyDerivationHom)))

theorem commute_derivationAct {A : Type*} [CommRing A] [Algebra ℂ A] {v w : Q.I₀}
    (φ : (gl (d v)).lieAlgebra ℂ →ₗ⁅ℂ⁆ Derivation ℂ A A)
    (ψ : (gl (d w)).lieAlgebra ℂ →ₗ⁅ℂ⁆ Derivation ℂ A A) (h : ∀ x y, ⁅φ x, ψ y⁆ = 0)
    (a : (gl (d v)).envelopingAlgebra ℂ) (b : (gl (d w)).envelopingAlgebra ℂ) :
    Commute (derivationAct _ φ a) (derivationAct _ ψ b) := by
  induction a using envelopingAlgebra_induction (gl (d v)) with
  | hr r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left _ _
  | hmul a a' ha ha' => rw [map_mul]; exact ha.mul_left ha'
  | hadd a a' ha ha' => rw [map_add]; exact ha.add_left ha'
  | hι x =>
    induction b using envelopingAlgebra_induction (gl (d w)) with
    | hr r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
    | hmul b b' hb hb' => rw [map_mul]; exact hb.mul_right hb'
    | hadd b b' hb hb' => rw [map_add]; exact hb.add_right hb'
    | hι y =>
      refine LinearMap.ext fun c => ?_
      simp only [Module.End.mul_apply, derivationAct_ι]
      have e := DFunLike.congr_fun (h x y) c
      rw [Derivation.commutator_apply] at e
      exact sub_eq_zero.1 e

theorem single_transpose_mul_apply {n m : ℕ} {σ : Type*} (a b : Fin n)
    (Y : Matrix (Fin n) (Fin m) (MvPolynomial σ ℂ)) (i : Fin n) (j : Fin m) :
    (constMatrix σ (Matrix.single a b (1 : ℂ))ᵀ * Y) i j = if i = b then Y a j else 0 := by
  by_cases h : i = b
  · simp [constMatrix, Matrix.mul_apply, Matrix.single_apply, h, eq_comm]
  · simp [constMatrix, Matrix.mul_apply, Matrix.single_apply, h, Ne.symm h]

theorem mul_single_transpose_apply {n m : ℕ} {σ : Type*} (a b : Fin n)
    (Y : Matrix (Fin m) (Fin n) (MvPolynomial σ ℂ)) (i : Fin m) (j : Fin n) :
    (Y * constMatrix σ (Matrix.single a b (1 : ℂ))ᵀ) i j = if j = a then Y i b else 0 := by
  by_cases h : j = a
  · simp [constMatrix, Matrix.mul_apply, Matrix.single_apply, h, eq_comm]
  · simp [constMatrix, Matrix.mul_apply, Matrix.single_apply, h, Ne.symm h]

theorem vertexWeight_self (w : Q.I₀) (μ : (Fin (d w) → ℤ) →+ ℤ) (i : Fin (d w)) :
    vertexWeight w w μ i = μ (Pi.single i 1) := by
  simp [vertexWeight]

theorem naturalDerivation_coord (w : Q.I₀) (x : Q.I₁ ⊕ Q.I₁) (X' : (gl (d w)).lieAlgebra ℂ)
    (i : Fin (d (Q.doubledSource x))) (j : Fin (d (Q.doubledTarget x))) :
    naturalDerivation w X' (coordMatrix x i j) =
      (constMatrix (Q.Entry d) (vertexMatrix w (Q.doubledSource x) (lieVectorRep (d w) X'))ᵀ *
          coordMatrix x : Matrix (Fin (d (Q.doubledSource x))) (Fin (d (Q.doubledTarget x)))
            (MvPolynomial (Q.Entry d) ℂ)) i j -
        (coordMatrix x * constMatrix (Q.Entry d)
          (vertexMatrix w (Q.doubledTarget x) (lieVectorRep (d w) X'))ᵀ :
            Matrix (Fin (d (Q.doubledSource x))) (Fin (d (Q.doubledTarget x)))
              (MvPolynomial (Q.Entry d) ℂ)) i j :=
  (congrFun (congrFun (map_familyDerivation _ x) i) j).trans (bracketWith_apply _ _ _ _ _)

theorem row_e {σ : Type*} (w r : Q.I₀) {m : ℕ} (i : Fin (d r)) (j : Fin m)
    (Y : Matrix (Fin (d r)) (Fin m) (MvPolynomial σ ℂ)) (p : Fin (d w - 1)) :
    (constMatrix σ (vertexMatrix w r (lieVectorRep (d w) (lieAlgebra.e (gl (d w)) ℂ p)))ᵀ * Y) i j =
      if h : r = w ∧ (i : ℕ) = p + 1 then Y ⟨p, by have := i.isLt; omega⟩ j else 0 := by
  rcases eq_or_ne r w with rfl | hr
  · rw [vertexMatrix_self, lieVectorRep_e, single_transpose_mul_apply]
    simp [Fin.ext_iff]
    split_ifs <;> rfl
  · simp [vertexMatrix_of_ne hr, hr]

theorem col_e {σ : Type*} (w r : Q.I₀) {m : ℕ} (i : Fin m) (j : Fin (d r))
    (Y : Matrix (Fin m) (Fin (d r)) (MvPolynomial σ ℂ)) (p : Fin (d w - 1)) :
    (Y * constMatrix σ (vertexMatrix w r (lieVectorRep (d w) (lieAlgebra.e (gl (d w)) ℂ p)))ᵀ) i j =
      if h : r = w ∧ (j : ℕ) = p then Y i ⟨p + 1, by have := p.isLt; rw [h.1]; omega⟩ else 0 := by
  rcases eq_or_ne r w with rfl | hr
  · rw [vertexMatrix_self, lieVectorRep_e, mul_single_transpose_apply]
    simp [Fin.ext_iff]
    split_ifs <;> rfl
  · simp [vertexMatrix_of_ne hr, hr]

theorem row_f {σ : Type*} (w r : Q.I₀) {m : ℕ} (i : Fin (d r)) (j : Fin m)
    (Y : Matrix (Fin (d r)) (Fin m) (MvPolynomial σ ℂ)) (p : Fin (d w - 1)) :
    (constMatrix σ (vertexMatrix w r (lieVectorRep (d w) (lieAlgebra.f (gl (d w)) ℂ p)))ᵀ * Y) i j =
      if h : r = w ∧ (i : ℕ) = p then Y ⟨p + 1, by have := p.isLt; rw [h.1]; omega⟩ j else 0 := by
  rcases eq_or_ne r w with rfl | hr
  · rw [vertexMatrix_self, lieVectorRep_f, single_transpose_mul_apply]
    simp [Fin.ext_iff]
    split_ifs <;> rfl
  · simp [vertexMatrix_of_ne hr, hr]

theorem col_f {σ : Type*} (w r : Q.I₀) {m : ℕ} (i : Fin m) (j : Fin (d r))
    (Y : Matrix (Fin m) (Fin (d r)) (MvPolynomial σ ℂ)) (p : Fin (d w - 1)) :
    (Y * constMatrix σ (vertexMatrix w r (lieVectorRep (d w) (lieAlgebra.f (gl (d w)) ℂ p)))ᵀ) i j =
      if h : r = w ∧ (j : ℕ) = p + 1 then Y i ⟨p, by have := j.isLt; omega⟩ else 0 := by
  rcases eq_or_ne r w with rfl | hr
  · rw [vertexMatrix_self, lieVectorRep_f, mul_single_transpose_apply]
    simp [Fin.ext_iff]
    split_ifs <;> rfl
  · simp [vertexMatrix_of_ne hr, hr]

theorem naturalDerivation_h (w : Q.I₀) (x : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource x)))
    (j : Fin (d (Q.doubledTarget x))) (μ : (Fin (d w) → ℤ) →+ ℤ) :
    naturalDerivation w (lieAlgebra.h (gl (d w)) ℂ μ) (coordMatrix x i j) =
      ((vertexWeight w (Q.doubledSource x) μ i - vertexWeight w (Q.doubledTarget x) μ j : ℤ) :
        ℂ) • coordMatrix x i j := by
  rw [naturalDerivation_coord]
  have key : ∀ {r} (i : Fin (d r)) (Y : Fin (d r) → MvPolynomial (Q.Entry d) ℂ),
      ∑ k, C (vertexMatrix w r (lieVectorRep (d w) (lieAlgebra.h (gl (d w)) ℂ μ)) k i) * Y k =
        C ((vertexWeight w r μ i : ℤ) : ℂ) * Y i := by
    intro r i Y
    rcases eq_or_ne r w with rfl | hr
    · rw [Fintype.sum_eq_single i fun k hk => ?_]
      · simp [vertexMatrix_self, lieVectorRep_h, coweightMatrix, vertexWeight_self]
      · simp [vertexMatrix_self, lieVectorRep_h, coweightMatrix, hk]
    · simp [vertexMatrix_of_ne hr, vertexWeight, hr]
  have key' : ∀ {r} (j : Fin (d r)) (Y : Fin (d r) → MvPolynomial (Q.Entry d) ℂ),
      ∑ k, Y k * C (vertexMatrix w r (lieVectorRep (d w) (lieAlgebra.h (gl (d w)) ℂ μ)) j k) =
        C ((vertexWeight w r μ j : ℤ) : ℂ) * Y j := by
    intro r j Y
    rcases eq_or_ne r w with rfl | hr
    · rw [Fintype.sum_eq_single j fun k hk => ?_]
      · simp [vertexMatrix_self, lieVectorRep_h, coweightMatrix, vertexWeight_self, mul_comm]
      · simp [vertexMatrix_self, lieVectorRep_h, coweightMatrix, Ne.symm hk]
    · simp [vertexMatrix_of_ne hr, vertexWeight, hr]
  simp only [constMatrix, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, key, key',
    MvPolynomial.smul_eq_C_mul, Int.cast_sub, map_sub, sub_mul]

theorem naturalDerivation_e (w : Q.I₀) (x : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource x)))
    (j : Fin (d (Q.doubledTarget x))) (p : Fin (d w - 1)) :
    naturalDerivation w (lieAlgebra.e (gl (d w)) ℂ p) (coordMatrix x i j) =
      (if h : Q.doubledSource x = w ∧ (i : ℕ) = p + 1 then
        coordMatrix x ⟨p, by have := i.isLt; omega⟩ j
      else 0) -
      if h : Q.doubledTarget x = w ∧ (j : ℕ) = p then
        coordMatrix x i ⟨p + 1, by have := p.isLt; rw [h.1]; omega⟩
      else 0 := by
  rw [naturalDerivation_coord, row_e, col_e]

theorem naturalDerivation_f (w : Q.I₀) (x : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource x)))
    (j : Fin (d (Q.doubledTarget x))) (p : Fin (d w - 1)) :
    naturalDerivation w (lieAlgebra.f (gl (d w)) ℂ p) (coordMatrix x i j) =
      (if h : Q.doubledSource x = w ∧ (i : ℕ) = p then
        coordMatrix x ⟨p + 1, by have := p.isLt; rw [h.1]; omega⟩ j
      else 0) -
      if h : Q.doubledTarget x = w ∧ (j : ℕ) = p + 1 then
        coordMatrix x i ⟨p, by have := j.isLt; omega⟩
      else 0 := by
  rw [naturalDerivation_coord, row_f, col_f]

/-- The natural module algebra on the polynomial ring. -/
def naturalAction : GlModuleAlgebra d (QuiverCoordinateRing ℂ Q d) where
  atVertex w := derivationModuleAlgebra (A := MvPolynomial (Q.Entry d) ℂ) _ (naturalDerivation w)
  commute _ _ h := commute_derivationAct (A := MvPolynomial (Q.Entry d) ℂ) _ _
    (lie_naturalDerivation h)

theorem isNaturalAction_naturalAction :
    IsNaturalAction (QuiverCoordinateRing.gen ℂ Q d) (naturalAction (Q := Q) (d := d)) :=
  ⟨fun w x i j μ => (derivationAct_ι (A := MvPolynomial (Q.Entry d) ℂ) _ _ _ _).trans
      (naturalDerivation_h w x i j μ),
    fun w x i j p => (derivationAct_ι (A := MvPolynomial (Q.Entry d) ℂ) _ _ _ _).trans
      (naturalDerivation_e w x i j p),
    fun w x i j p => (derivationAct_ι (A := MvPolynomial (Q.Entry d) ℂ) _ _ _ _).trans
      (naturalDerivation_f w x i j p)⟩

section Framed

variable [Fintype Q.I₁]

/-- The natural derivations of the localised ring. -/
def framedDerivation (w : Q.I₀) :
    (gl (d w)).lieAlgebra ℂ →ₗ⁅ℂ⁆ Derivation ℂ (Localization.Away (framedDeterminant ℂ Q d))
      (Localization.Away (framedDeterminant ℂ Q d)) :=
  (localizedDerivationHom (Submonoid.powers (framedDeterminant ℂ Q d))).comp (naturalDerivation w)

theorem lie_framedDerivation {v w : Q.I₀} (h : v ≠ w) (x : (gl (d v)).lieAlgebra ℂ)
    (y : (gl (d w)).lieAlgebra ℂ) : ⁅framedDerivation v x, framedDerivation w y⁆ = 0 :=
  (LieHom.map_lie (localizedDerivationHom (Submonoid.powers (framedDeterminant ℂ Q d))) _
      _).symm.trans
    ((congrArg _ (lie_naturalDerivation h x y)).trans (map_zero _))

/-- The natural module algebra on the localised ring. -/
def framedAction : GlModuleAlgebra d (FramedCoordinateRing ℂ Q d) where
  atVertex w := derivationModuleAlgebra (A := Localization.Away (framedDeterminant ℂ Q d)) _
    (framedDerivation w)
  commute _ _ h := commute_derivationAct (A := Localization.Away (framedDeterminant ℂ Q d)) _ _
    (lie_framedDerivation h)

/-- The map from the polynomial ring to its localisation. -/
def toFramed : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] FramedCoordinateRing ℂ Q d :=
  IsScalarTower.toAlgHom ℂ (MvPolynomial (Q.Entry d) ℂ)
    (Localization.Away (framedDeterminant ℂ Q d))

theorem toFramed_gen (x : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource x)))
    (j : Fin (d (Q.doubledTarget x))) :
    toFramed (QuiverCoordinateRing.gen ℂ Q d x i j) = FramedCoordinateRing.gen ℂ Q d x i j :=
  rfl

/-- The map to the localisation is equivariant. -/
theorem framedAction_toFramed (w : Q.I₀) (h : (gl (d w)).envelopingAlgebra ℂ)
    (z : QuiverCoordinateRing ℂ Q d) :
    (framedAction.atVertex w).act h (toFramed z) =
      toFramed ((naturalAction.atVertex w).act h z) := by
  induction h using envelopingAlgebra_induction (gl (d w)) generalizing z with
  | hr r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact (map_smul toFramed r z).symm
  | hι y =>
    exact (derivationAct_ι (A := Localization.Away (framedDeterminant ℂ Q d)) _ _ _ _).trans
      ((localizedDerivation_algebraMap (Submonoid.powers (framedDeterminant ℂ Q d))
        (naturalDerivation w y) (z : MvPolynomial (Q.Entry d) ℂ)).trans
          (congrArg toFramed (derivationAct_ι (A := MvPolynomial (Q.Entry d) ℂ) _
            (naturalDerivation w) y z).symm))
  | hmul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb, ha]
  | hadd a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]

/-- **`O(M_fr(Q, d))` and `O(M_fr(Q, d)°)` have compatible natural actions.** -/
theorem exists_naturalAction_framed :
    ∃ (σ : GlModuleAlgebra d (QuiverCoordinateRing ℂ Q d))
      (σ' : GlModuleAlgebra d (FramedCoordinateRing ℂ Q d)),
      IsNaturalAction (QuiverCoordinateRing.gen ℂ Q d) σ ∧
        IsNaturalAction (FramedCoordinateRing.gen ℂ Q d) σ' ∧
          ∀ w h z, (σ'.atVertex w).act h (toFramed z) = toFramed ((σ.atVertex w).act h z) := by
  obtain ⟨hh, he, hf⟩ := isNaturalAction_naturalAction (Q := Q) (d := d)
  refine ⟨naturalAction, framedAction, ⟨hh, he, hf⟩,
    ⟨fun w x i j μ => ?_, fun w x i j p => ?_, fun w x i j p => ?_⟩, framedAction_toFramed⟩
  · rw [← toFramed_gen, framedAction_toFramed, hh, map_smul]
  · rw [← toFramed_gen, framedAction_toFramed, he, map_sub]
    congr 1 <;> split_ifs <;> simp [toFramed_gen]
  · rw [← toFramed_gen, framedAction_toFramed, hf, map_sub]
    congr 1 <;> split_ifs <;> simp [toFramed_gen]

end Framed

end QuantumGroup.QuiverFrobenius

end
