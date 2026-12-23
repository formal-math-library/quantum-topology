/-
The derivations of gl_d on the coordinates of a quiver: adjoints and the invariant denominator.
-/
import Canon.Lemmas.ShortProofs.QuiverFinite.AdjointInvariants
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Hom
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.NaturalAction
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# The derivations of `gl_d` on the coordinates of a quiver

The derivation of a family of matrices is adjoint, for the Fischer pairing, to that of the
conjugate transposed family, and all of them kill the product of the determinants of the moment
factors.

## Main results

* `ShortProofs.QuiverFinite.fischerInner_familyDerivation`: the adjoint.
* `ShortProofs.QuiverFinite.familyDerivation_framedDeterminant`: the invariance.
-/

noncomputable section

universe u v

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver Matrix MvPolynomial
open scoped ComplexConjugate

namespace ShortProofs.QuiverFinite

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ}

/-- The value of the derivation of a family on a variable. -/
theorem familyDerivation_X (A : ∀ r : Q.I₀, Matrix (Fin (d r)) (Fin (d r)) ℂ) (x : Q.I₁ ⊕ Q.I₁)
    (i : Fin (d (Q.doubledSource x))) (j : Fin (d (Q.doubledTarget x))) :
    familyDerivation A (X ⟨x, (i, j)⟩) =
      ∑ k, A (Q.doubledSource x) k i • X ⟨x, (k, j)⟩ -
        ∑ l, A (Q.doubledTarget x) j l • X ⟨x, (i, l)⟩ := by
  refine (congrFun (congrFun (map_familyDerivation A x) i) j).trans ?_
  rw [bracketWith_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by
      simp [coordMatrix, smul_eq_C_mul]
  · exact Finset.sum_congr rfl fun l _ => by
      simp [coordMatrix, smul_eq_C_mul, mul_comm]

/-- The values on the variables are linear. -/
theorem familyDerivation_X_mem (A : ∀ r : Q.I₀, Matrix (Fin (d r)) (Fin (d r)) ℂ)
    (e : Q.Entry d) :
    familyDerivation A (X e) ∈
      Submodule.span ℂ (Set.range (X : Q.Entry d → MvPolynomial (Q.Entry d) ℂ)) := by
  obtain ⟨x, i, j⟩ := e
  rw [familyDerivation_X]
  exact sub_mem (sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

variable [Fintype Q.I₁]

/-- **The derivation of a family is adjoint to that of its conjugate transpose.** -/
theorem fischerInner_familyDerivation (A : ∀ r : Q.I₀, Matrix (Fin (d r)) (Fin (d r)) ℂ)
    (p q : MvPolynomial (Q.Entry d) ℂ) :
    fischerInner (familyDerivation A p) q =
      fischerInner p (familyDerivation (fun r => (A r)ᴴ) q) := by
  classical
  refine fischerInner_derivation _ _ (familyDerivation_X_mem _) (familyDerivation_X_mem _) ?_ p q
  rintro ⟨x', k, l⟩ ⟨x, i, j⟩
  simp only [familyDerivation_X, coeff_sub, coeff_sum, coeff_smul, coeff_X, smul_eq_mul, map_sub,
    map_sum, map_mul]
  by_cases h : x = x'
  · subst h
    congr 1 <;>
      simp [Finsupp.single_left_inj, Prod.ext_iff, Finset.sum_ite_eq',
        apply_ite conj, ite_and, eq_comm (a := i), eq_comm (a := j)]
  · simp [Finsupp.single_left_inj, h, Ne.symm h]

/-- Conjugation by inverse matrices does not change determinants. -/
theorem det_conj_eq {n B : Type*} [Fintype n] [DecidableEq n] [CommRing B]
    {U V M : Matrix n n B} (h : V * U = 1) : (U * M * V).det = M.det := by
  rw [Matrix.det_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- One plus the product of conjugate rectangular matrices has an unchanged determinant. -/
theorem det_one_add_smul_conj {m n B : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [CommRing B] [Algebra ℂ B] {U V : Matrix m m B} {U' V' : Matrix n n B}
    (hUV : U * V = 1) (hVU : V * U = 1) (h' : V' * U' = 1) (c : ℂ) (X : Matrix m n B)
    (Y : Matrix n m B) :
    (1 + c • ((U * X * V') * (U' * Y * V))).det = (1 + c • (X * Y)).det := by
  refine Eq.trans ?_ (det_conj_eq hVU)
  congr 1
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUV, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V', h', Matrix.one_mul]

omit [Fintype Q.I₁] in
/-- The factors of a conjugate family are conjugate. -/
theorem det_sourceFactor_conj {B : Type*} [CommRing B] [Algebra ℂ B] (G : Q.MatrixFamily d B)
    (U V : ∀ r, Matrix (Fin (d r)) (Fin (d r)) B) (hVU : ∀ r, V r * U r = 1) (c : ℂ) (e : Q.I₁) :
    let G' : Q.MatrixFamily d B := fun x => U (Q.doubledSource x) * G x * V (Q.doubledTarget x)
    (sourceFactor c G' e).det = (sourceFactor c G e).det ∧
      (targetFactor c G' e).det = (targetFactor c G e).det := by
  intro G'
  have hUV : ∀ r, U r * V r = 1 := fun r => mul_eq_one_comm.1 (hVU r)
  have hcast : ∀ {a b : Q.I₀} (h : a = b) (M : Matrix (Fin (d a)) (Fin (d b)) B),
      ((U a * M * V b).submatrix id (Fin.cast (congrArg d h))).det =
        (M.submatrix id (Fin.cast (congrArg d h))).det := by
    rintro a b rfl M
    exact det_conj_eq (hVU a)
  unfold sourceFactor targetFactor
  split_ifs with h
  · exact ⟨hcast h _, hcast h.symm _⟩
  · exact ⟨det_one_add_smul_conj (hUV _) (hVU _) (hVU _) c (G (.inl e)) (G (.inr e)),
      det_one_add_smul_conj (hUV _) (hVU _) (hVU _) c (G (.inr e)) (G (.inl e))⟩

/-- The homomorphism to first order of a derivation. -/
def firstOrder {P : Type*} [CommRing P] [Algebra ℂ P] (D : Derivation ℂ P P) :
    P →ₐ[ℂ] TrivSqZeroExt P P :=
  AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom ℂ P P).toLinearMap +
      ((TrivSqZeroExt.inrHom P P).restrictScalars ℂ) ∘ₗ D.toLinearMap)
    (by refine TrivSqZeroExt.ext ?_ ?_ <;> simp)
    (fun a b => by refine TrivSqZeroExt.ext ?_ ?_ <;> simp [smul_eq_mul, mul_comm])

/-- **The denominator of the framed coordinate ring is invariant.** -/
theorem familyDerivation_framedDeterminant (A : ∀ r : Q.I₀, Matrix (Fin (d r)) (Fin (d r)) ℂ) :
    familyDerivation A (framedDeterminant ℂ Q d) = 0 := by
  let D := familyDerivation (Q := Q) (d := d) A
  let ψ := firstOrder D
  let ι := TrivSqZeroExt.inlAlgHom ℂ (MvPolynomial (Q.Entry d) ℂ) (MvPolynomial (Q.Entry d) ℂ)
  -- the first-order change of basis and its inverse
  let U : ∀ r, Matrix (Fin (d r)) (Fin (d r))
      (TrivSqZeroExt (MvPolynomial (Q.Entry d) ℂ) (MvPolynomial (Q.Entry d) ℂ)) := fun r =>
    1 + (constMatrix (Q.Entry d) (A r)ᵀ).map TrivSqZeroExt.inr
  let V : ∀ r, Matrix (Fin (d r)) (Fin (d r))
      (TrivSqZeroExt (MvPolynomial (Q.Entry d) ℂ) (MvPolynomial (Q.Entry d) ℂ)) := fun r =>
    1 - (constMatrix (Q.Entry d) (A r)ᵀ).map TrivSqZeroExt.inr
  have hsq : ∀ r, (constMatrix (Q.Entry d) (A r)ᵀ).map TrivSqZeroExt.inr *
      (constMatrix (Q.Entry d) (A r)ᵀ).map
        (TrivSqZeroExt.inr (R := MvPolynomial (Q.Entry d) ℂ)) = 0 := fun r =>
    Matrix.ext fun i j => by simp [Matrix.mul_apply]
  have hVU : ∀ r, V r * U r = 1 := fun r => by
    simp only [U, V, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hsq]
    abel
  have hψ : ∀ x, (coordMatrix x).map ψ = U (Q.doubledSource x) * (coordMatrix x).map ι *
      V (Q.doubledTarget x) := fun x => Matrix.ext fun i j => by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp [ψ, firstOrder, ι, U, V, Matrix.mul_apply, Matrix.one_apply, TrivSqZeroExt.fst_sum,
        Finset.sum_ite_eq, Finset.sum_ite_eq', apply_ite TrivSqZeroExt.fst]
    · have e : D (coordMatrix x i j) = _ := congrFun (congrFun (map_familyDerivation A x) i) j
      rw [bracketWith_apply] at e
      simp [ψ, firstOrder, ι, U, V, e, Matrix.mul_apply, Matrix.one_apply, TrivSqZeroExt.snd_sum,
        TrivSqZeroExt.fst_sum, Finset.sum_ite_eq, Finset.sum_ite_eq',
        apply_ite TrivSqZeroExt.fst, apply_ite TrivSqZeroExt.snd, sub_eq_add_neg,
        Finset.sum_add_distrib, constMatrix]
      ring
  suffices h : ψ (framedDeterminant ℂ Q d) = ι (framedDeterminant ℂ Q d) by
    simpa [ψ, firstOrder, ι, D] using congrArg TrivSqZeroExt.snd h
  rw [show framedDeterminant ℂ Q d = ∏ e, (sourceFactor (1 : ℂ) (coordMatrix (d := d)) e).det *
    (targetFactor (1 : ℂ) (coordMatrix (d := d)) e).det from rfl]
  simp only [map_prod, map_mul, AlgHom.map_det, AlgHom.mapMatrix_apply, map_sourceFactor,
    map_targetFactor, hψ]
  exact Finset.prod_congr rfl fun e _ =>
    congrArg₂ (· * ·) (det_sourceFactor_conj _ U V hVU 1 e).1
      (det_sourceFactor_conj _ U V hVU 1 e).2

end ShortProofs.QuiverFinite

end
