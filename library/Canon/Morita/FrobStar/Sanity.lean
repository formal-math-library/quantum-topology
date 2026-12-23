/-
Tests for stellar separable symmetric Frobenius algebras and their 1-morphisms: the invariance of
the Frobenius form under the structure isomorphism and under an anti-involution, its symmetry, the
dual numbers (not separable), the non-vanishing of the Frobenius form, the rational numbers with
their two stellar structures and with the forms `x ↦ c * x`, the matrices with the transpose and the
trace (where the structure isomorphism is needed on both sides of the compatibility), the two
pairings of a 1-morphism under the Frobenius forms, the Frobenius elements along a 1-morphism, the
identity 1-morphism and the composite of 1-morphisms of arbitrary objects, the equality of the forms
of two objects which the identity context joins, the compatibility of the stellar and Frobenius
structures along a 1-morphism of stellar algebras, the identity 1-morphism and a 1-morphism of the
rational numbers that is not the identity, the 1-morphism of the column and row vectors from the
rational numbers to the matrices (and the Frobenius form of the rational numbers for which it is
none), pairs of objects with no 1-morphism between them, and a pair of objects which only the law on
the structure isomorphisms keeps apart.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Canon.Frobenius.Witnesses.Examples
import Canon.Lemmas.Frobenius.Copairing
import Canon.Lemmas.Frobenius.GroundRing
import Canon.Lemmas.Morita.Compatible
import Canon.Lemmas.Morita.MatrixStellar
import Canon.Lemmas.Morita.StellarForm
import Canon.Lemmas.Morita.TwistObstruction
import Canon.Lemmas.Morita.TwistedUnitors
import Canon.Morita.FrobStar
import Canon.Morita.StellarComp

namespace Morita.FrobStarSanity

open CategoryTheory Bicategory MulOpposite Bimodule

open scoped TensorProduct

/-- In a stellar separable symmetric Frobenius algebra, the Frobenius form of the pairing `ε`
is invariant under the structure isomorphism: `λ (ε (σ n ⊗ σ m)) = λ (ε (n ⊗ m))`. -/
theorem form_counit_σ_σ (k : Type) [CommRing k] (X : FrobStar k) (n : X.stellar.s.N.carrier)
    (m : X.stellar.s.M.carrier) :
    X.form (X.stellar.s.counit.hom (tmul X.stellar.s.N.str X.stellar.s.M.str
        (X.stellar.σ.hom.g n) (X.stellar.σ.hom.f m))) =
      X.form (X.stellar.s.counit.hom (tmul X.stellar.s.N.str X.stellar.s.M.str n m)) :=
  (X.compatible n (X.stellar.σ.hom.f m)).trans
    (congrArg (fun z => X.form (X.stellar.s.counit.hom
      (tmul X.stellar.s.N.str X.stellar.s.M.str n z))) (X.stellar.σ_f_σ_f m))

/-- If the stellar structure of a stellar separable symmetric Frobenius algebra is that of an
anti-involution `τ`, then the Frobenius form is invariant under `τ`. -/
theorem form_involution (k : Type) [CommRing k] (X : FrobStar k)
    (τ : X.A.carrier ≃ₐ[k] X.A.op.carrier)
    (hτ : ∀ a : X.A.carrier, τ (Context.involution τ a) = Alg2.opEquiv X.A a)
    (h : X.stellar = Stellar.ofInvolution τ hτ) (a : X.A.carrier) :
    X.form (Context.involution τ a) = X.form a := by
  revert τ hτ h a
  obtain ⟨A, st, e, form, sep, frob, compat⟩ := X
  dsimp only
  intro τ hτ h a
  rw [h] at compat
  have h₂ : form (Context.involution τ a * 1) = form (a * Context.involution τ 1) :=
    (congrArg form (Stellar.ofInvolution_pairA τ hτ (Context.involution τ a) 1)).symm.trans
      ((compat a (1 : A.carrier)).trans
        (congrArg form (Stellar.ofInvolution_pairA τ hτ a (Context.involution τ 1))))
  have h₃ : Context.involution τ (1 : A.carrier) = 1 := by
    show (Alg2.opEquiv A).symm (τ 1) = 1
    rw [map_one]
    rfl
  rwa [h₃, mul_one, mul_one] at h₂

/-- The Frobenius form of a stellar separable symmetric Frobenius algebra is symmetric: it
takes the same value on `a * b` and on `b * a`. -/
theorem form_mul_comm (k : Type) [CommRing k] (X : FrobStar k) (a b : X.A.carrier) :
    X.form (a * b) = X.form (b * a) :=
  X.frobenius.symmetric a b

/-- The algebra of a stellar separable symmetric Frobenius algebra over the rational numbers
is not the algebra of dual numbers, which is a symmetric Frobenius algebra but not separable. -/
theorem ne_dualNumber (X : FrobStar ℚ) : X.A ≠ Alg2.of ℚ (DualNumber ℚ) := fun h =>
  Frobenius.DualNumberWitness.not_isSeparableAlgebra_dualNumber (h ▸ X.separable)

/-- The Frobenius form of a stellar separable symmetric Frobenius algebra is not zero, unless
the algebra is. -/
theorem form_ne_zero (k : Type) [CommRing k] (X : FrobStar k) [Nontrivial X.A.carrier] :
    X.form ≠ 0 := by
  intro h
  have h₁ := X.frobenius.frobenius.counit_rTensor
  rw [h, LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero] at h₁
  exact zero_ne_one h₁

/-- The rational numbers with the stellar structure of the identity, the Frobenius form
`x ↦ c * x` and the Frobenius element `c⁻¹ • (1 ⊗ 1)`, for a non-zero rational number `c`. -/
def rat (c : ℚˣ) : FrobStar ℚ where
  A := Alg2.of ℚ ℚ
  stellar := Stellar.unit ℚ
  e := ((c⁻¹ : ℚˣ) : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  form := (c : ℚ) • LinearMap.id
  separable := Frobenius.isSeparableAlgebra_groundRing ℚ
  frobenius := Frobenius.isSymmetricFrobeniusTriple_groundRing c
  compatible := fun (n : ℚ) (m : ℚ) => by
    rw [Stellar.unit_σ_hom_g_apply, Stellar.unit_σ_hom_f_apply]

/-- The rational numbers with the stellar structure whose structure isomorphism is `x ↦ -x`,
the identity as Frobenius form and the Frobenius element `1 ⊗ 1`. -/
def ratNeg : FrobStar ℚ where
  A := Alg2.of ℚ ℚ
  stellar := Stellar.unitNeg ℚ
  e := (((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  form := ((1 : ℚˣ) : ℚ) • LinearMap.id
  separable := Frobenius.isSeparableAlgebra_groundRing ℚ
  frobenius := Frobenius.isSymmetricFrobeniusTriple_groundRing 1
  compatible := fun (n : ℚ) (m : ℚ) => by
    show ((1 : ℚˣ) : ℚ) • ((((-1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) • n * m) =
      ((1 : ℚˣ) : ℚ) • (n * (((-1 : ℚˣ) : ℚ) • m))
    simp

/-- The `2 × 2` rational matrices with the stellar structure of the transpose, the trace as
Frobenius form and the Frobenius element `∑ Eᵢⱼ ⊗ Eⱼᵢ`. -/
noncomputable def matrix : FrobStar ℚ where
  A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)
  stellar := Stellar.ofInvolution (A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    (Matrix.transposeAlgEquiv (Fin 2) ℚ ℚ) fun _ => rfl
  e := Frobenius.MatrixWitness.copairing ℚ (Fin 2)
  form := Matrix.traceLinearMap (Fin 2) ℚ ℚ
  separable := Frobenius.MatrixWitness.isSeparableAlgebra_matrix
  frobenius := Frobenius.MatrixWitness.isSymmetricFrobeniusTriple_trace_copairing
  compatible := fun (n : Matrix (Fin 2) (Fin 2) ℚ) (m : Matrix (Fin 2) (Fin 2) ℚ) => by
    show Matrix.trace (n.transpose * m) = Matrix.trace (n * m.transpose)
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm]

/-- In the example of the matrices, the pairing is the product, the structure isomorphism is
the transpose and the Frobenius form is the trace: the compatibility reads
`tr (nᵀ * m) = tr (n * mᵀ)`. -/
theorem matrix_apply (n m : Matrix (Fin 2) (Fin 2) ℚ) :
    matrix.form (matrix.stellar.s.counit.hom (tmul matrix.stellar.s.N.str matrix.stellar.s.M.str
        (matrix.stellar.σ.hom.g n) m)) = Matrix.trace (n.transpose * m) ∧
      matrix.form (matrix.stellar.s.counit.hom (tmul matrix.stellar.s.N.str
        matrix.stellar.s.M.str n (matrix.stellar.σ.hom.f m))) = Matrix.trace (m.transpose * n) :=
  ⟨rfl, Matrix.trace_mul_comm n m.transpose⟩

/-- In the example of the matrices, the Frobenius form of the pairing is `tr (n * m)`. -/
theorem matrix_form_counit (n m : Matrix (Fin 2) (Fin 2) ℚ) :
    matrix.form (matrix.stellar.s.counit.hom (tmul matrix.stellar.s.N.str matrix.stellar.s.M.str
      n m)) = Matrix.trace (n * m) :=
  rfl

/-- The structure isomorphism is needed on both sides of the compatibility: the Frobenius form
of the pairing is not invariant under the structure isomorphism in its first argument alone.
For the `2 × 2` rational matrices with the transpose and the trace, `tr (nᵀ * m) ≠ tr (n * m)`
for `n = m` the matrix with the single non-zero entry `1` in the first row and second column. -/
theorem not_forall_form_counit_σ_left :
    ¬ ∀ (X : FrobStar ℚ) (n : X.stellar.s.N.carrier) (m : X.stellar.s.M.carrier),
      X.form (X.stellar.s.counit.hom (tmul X.stellar.s.N.str X.stellar.s.M.str
          (X.stellar.σ.hom.g n) m)) =
        X.form (X.stellar.s.counit.hom (tmul X.stellar.s.N.str X.stellar.s.M.str n m)) :=
  fun h => by
    have h₁ : Matrix.trace ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ).transpose *
        !![0, 1; 0, 0]) = Matrix.trace ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) *
        !![0, 1; 0, 0]) :=
      (matrix_apply !![0, 1; 0, 0] !![0, 1; 0, 0]).1.symm.trans
        ((h matrix (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)
          (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)).trans
          (matrix_form_counit !![0, 1; 0, 0] !![0, 1; 0, 0]))
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h₁

/-- A 1-morphism of `Frob*` carries the pairings of its Morita context `(M, N, ε, η)` to each
other under the Frobenius forms: `λ_B (η⁻¹ (m ⊗ n)) = λ_A (ε (n ⊗ m))`. -/
theorem hom_form_pairing (k : Type) [CommRing k] (X Y : FrobStar k) (F : FrobStar.Hom X Y)
    (m : F.f.M.carrier) (n : F.f.N.carrier) :
    Y.form (F.f.unit.inv (tmul F.f.M.str F.f.N.str m n)) =
      X.form (F.f.counit.hom (tmul F.f.N.str F.f.M.str n m)) :=
  F.compatible.pairing m n

section Element

variable {k : Type} [CommRing k] {A B : Alg2 k} (f : Context A B) {r : ℕ}
  (m : Fin r → f.M.carrier) (n : Fin r → f.N.carrier)

/-- The map `x ↦ η⁻¹ (mᵢ · x ⊗ nₗ)` from `A` to `B`. -/
def matrixEntry (i l : Fin r) : A.carrier →ₗ[k] B.carrier where
  toFun x := f.pairB (f.M.str.rsmul (op x) (m i)) (n l)
  map_add' x y := by
    rw [op_add, map_add, LinearMap.add_apply, Context.pairB, LinearMap.map_add₂, map_add]
  map_smul' c x := by
    rw [op_smul, map_smul, LinearMap.smul_apply, Context.pairB, LinearMap.map_smul₂, map_smul,
      RingHom.id_apply]

variable {f m n}

omit f m n in
/-- Multiplication by `w ⊗ 1` on the left. -/
theorem tmul_one_mul {R : Type} [Ring R] [Algebra k R] (w : R) (z : R ⊗[k] R) :
    (w ⊗ₜ[k] (1 : R)) * z = TensorProduct.map (LinearMap.mulLeft k w) LinearMap.id z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => rw [mul_add, hx, hy, map_add]

omit f m n in
/-- Multiplication by `1 ⊗ w` on the right. -/
theorem mul_one_tmul {R : Type} [Ring R] [Algebra k R] (z : R ⊗[k] R) (w : R) :
    z * ((1 : R) ⊗ₜ[k] w) = TensorProduct.map LinearMap.id (LinearMap.mulRight k w) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => rw [add_mul, hx, hy, map_add]

/-- The transferred Frobenius element of a Morita context compatible with two Frobenius forms:
for `η (1) = ∑ mᵢ ⊗ nᵢ` and `e = ∑ xⱼ ⊗ yⱼ` the element
`∑ η⁻¹ (mᵢ xⱼ ⊗ nₗ) ⊗ η⁻¹ (mₗ yⱼ ⊗ nᵢ)` makes `B` with the second form a Frobenius algebra. -/
theorem isFrobeniusTriple_transfer {lA : A.carrier →ₗ[k] k} {e : A.carrier ⊗[k] A.carrier}
    (he : Frobenius.IsSymmetricFrobeniusTriple lA e) {lB : B.carrier →ₗ[k] k}
    (hc : f.IsCompatible lA lB) (hm : ∑ i, f.pairB (m i) (n i) = 1) :
    Frobenius.IsFrobeniusTriple lB
      (∑ i, ∑ l, TensorProduct.map (matrixEntry f m n i l) (matrixEntry f m n l i) e) := by
  have hcomp : ∀ i l, lB ∘ₗ matrixEntry f m n i l =
      lA ∘ₗ LinearMap.mulLeft k (f.pairA (n l) (m i)) := fun i l => LinearMap.ext fun x =>
    (hc.pairing _ _).trans (congrArg lA (f.pairA_rsmul x _ _))
  have hdiag : ∀ i l, matrixEntry f m n l i (f.pairA (n l) (m i)) =
      f.pairB (m l) (n l) * f.pairB (m i) (n i) := fun i l =>
    (congrArg (f.pairB · (n i)) (f.rsmul_pairA (m l) (n l) (m i))).trans (f.pairB_lsmul _ _ _)
  refine ⟨fun w => ?_, ?_, ?_⟩
  · let c : Fin r → Fin r → A.carrier := fun p i => f.pairA (n p) (f.M.str.lsmul w (m i))
    have hleft : ∀ i l, LinearMap.mulLeft k w ∘ₗ matrixEntry f m n i l =
        ∑ p, matrixEntry f m n p l ∘ₗ LinearMap.mulLeft k (c p i) := fun i l =>
      LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sum_apply]
        show w * f.pairB (f.M.str.rsmul (op x) (m i)) (n l) =
          ∑ p, f.pairB (f.M.str.rsmul (op (c p i * x)) (m p)) (n l)
        rw [← f.pairB_lsmul]
        conv_lhs => rw [← one_mul w, ← hm, Finset.sum_mul]
        rw [map_sum, LinearMap.sum_apply, Context.pairB, LinearMap.map_sum₂, map_sum]
        refine Finset.sum_congr rfl fun p _ => congrArg (f.pairB · (n l)) ?_
        rw [← f.pairA_rsmul, f.rsmul_pairA, map_mul, Module.End.mul_apply, f.M.str.lsmul_rsmul]
    have hright : ∀ p l, ∑ i, matrixEntry f m n l i ∘ₗ LinearMap.mulRight k (c p i) =
        LinearMap.mulRight k w ∘ₗ matrixEntry f m n l p := fun p l => LinearMap.ext fun y => by
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.sum_apply]
      show ∑ i, f.pairB (f.M.str.rsmul (op (y * c p i)) (m l)) (n i) =
        f.pairB (f.M.str.rsmul (op y) (m l)) (n p) * w
      have h : ∀ i, f.pairB (f.M.str.rsmul (op (y * c p i)) (m l)) (n i) =
          f.pairB (f.M.str.rsmul (op y) (m l)) (n p) *
            (w * f.pairB (m i) (n i)) := fun i => by
        rw [← f.pairB_lsmul, ← f.pairB_rsmul, ← f.lsmul_pairA, op_mul, map_mul,
          Module.End.mul_apply]
        exact congrArg f.unit.inv (tmul_rsmul _ _ _)
      rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, ← Finset.mul_sum, hm, mul_one]
    have hsumL : ∀ (F : Fin r → A.carrier →ₗ[k] B.carrier) (G : A.carrier →ₗ[k] B.carrier)
        (z : A.carrier ⊗[k] A.carrier),
        TensorProduct.map (∑ p, F p) G z = ∑ p, TensorProduct.map (F p) G z := fun F G z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [TensorProduct.sum_tmul]
      | add x y hx hy => simp [hx, hy, Finset.sum_add_distrib]
    have hsumR : ∀ (F : A.carrier →ₗ[k] B.carrier) (G : Fin r → A.carrier →ₗ[k] B.carrier)
        (z : A.carrier ⊗[k] A.carrier),
        TensorProduct.map F (∑ p, G p) z = ∑ p, TensorProduct.map F (G p) z := fun F G z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [TensorProduct.tmul_sum]
      | add x y hx hy => simp [hx, hy, Finset.sum_add_distrib]
    simp only [Finset.mul_sum, Finset.sum_mul]
    calc ∑ i, ∑ l, (w ⊗ₜ[k] (1 : B.carrier)) *
          TensorProduct.map (matrixEntry f m n i l) (matrixEntry f m n l i) e
        = ∑ i, ∑ l, ∑ p, TensorProduct.map (matrixEntry f m n p l)
            (matrixEntry f m n l i ∘ₗ LinearMap.mulRight k (c p i)) e := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          rw [tmul_one_mul, TensorProduct.map_map, hleft, LinearMap.id_comp, hsumL]
          refine Finset.sum_congr rfl fun p _ => ?_
          have h := congrArg (TensorProduct.map (matrixEntry f m n p l) (matrixEntry f m n l i))
            (he.frobenius.central (c p i))
          rw [tmul_one_mul, mul_one_tmul, TensorProduct.map_map, TensorProduct.map_map] at h
          simpa using h
      _ = ∑ p, ∑ l, TensorProduct.map (matrixEntry f m n p l)
            (∑ i, matrixEntry f m n l i ∘ₗ LinearMap.mulRight k (c p i)) e := by
          simp only [hsumR]
          rw [Finset.sum_comm]
          exact (Finset.sum_congr rfl fun l _ => Finset.sum_comm).trans Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => ?_
          rw [hright, mul_one_tmul, TensorProduct.map_map, LinearMap.id_comp]
  · calc TensorProduct.lid k B.carrier (lB.rTensor B.carrier
          (∑ i, ∑ l, TensorProduct.map (matrixEntry f m n i l) (matrixEntry f m n l i) e))
        = ∑ i, ∑ l, matrixEntry f m n l i (TensorProduct.lid k A.carrier
            ((lB ∘ₗ matrixEntry f m n i l).rTensor A.carrier e)) := by
          simp only [map_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          clear he
          induction e using TensorProduct.induction_on with
          | zero => simp
          | tmul x y => simp
          | add x y hx hy => simp only [map_add, hx, hy]
      _ = ∑ i, ∑ l, f.pairB (m l) (n l) * f.pairB (m i) (n i) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          rw [hcomp, ← hdiag]
          exact congrArg _ (he.frobenius.snakeRelations.2 _)
      _ = 1 := by simp only [← Finset.sum_mul, hm, ← Finset.mul_sum, mul_one]
  · calc TensorProduct.rid k B.carrier (lB.lTensor B.carrier
          (∑ i, ∑ l, TensorProduct.map (matrixEntry f m n i l) (matrixEntry f m n l i) e))
        = ∑ i, ∑ l, matrixEntry f m n i l (TensorProduct.rid k A.carrier
            ((lB ∘ₗ matrixEntry f m n l i).lTensor A.carrier e)) := by
          simp only [map_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          clear he
          induction e using TensorProduct.induction_on with
          | zero => simp
          | tmul x y => simp
          | add x y hx hy => simp only [map_add, hx, hy]
      _ = ∑ i, ∑ l, f.pairB (m i) (n i) * f.pairB (m l) (n l) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          rw [hcomp, ← hdiag]
          exact congrArg _ ((congrArg
            (fun φ => TensorProduct.rid k A.carrier (φ.lTensor A.carrier e))
            (LinearMap.ext fun y => he.symmetric _ y)).trans (he.frobenius.snakeRelations.1 _))
      _ = 1 := by simp only [hm, ← Finset.mul_sum, mul_one]

end Element

/-- The Frobenius elements correspond along a 1-morphism of `Frob*`: for `η (1) = ∑ mᵢ ⊗ nᵢ` and
`e_A = ∑ xⱼ ⊗ yⱼ` the element `∑ η⁻¹ (mᵢ xⱼ ⊗ nₗ) ⊗ η⁻¹ (mₗ yⱼ ⊗ nᵢ)` is `e_B`.  So the
compatibility of the forms carries the condition `f_* e_A = e_B` on the elements with it. -/
theorem hom_element (k : Type) [CommRing k] (X Y : FrobStar k) (F : FrobStar.Hom X Y) {r : ℕ}
    (m : Fin r → F.f.M.carrier) (n : Fin r → F.f.N.carrier)
    (h : F.f.unit.hom (1 : Y.A.carrier) = ∑ i, tmul F.f.M.str F.f.N.str (m i) (n i)) :
    ∑ i, ∑ l, TensorProduct.map (matrixEntry F.f m n i l) (matrixEntry F.f m n l i) X.e = Y.e := by
  refine (isFrobeniusTriple_transfer X.frobenius F.compatible ?_).unique Y.frobenius.frobenius
  exact ((map_sum F.f.unit.inv _ _).symm.trans (congrArg (fun z => F.f.unit.inv z) h.symm)).trans
    (Alg2.hom_inv_apply F.f.unit _)

/-- The identity 1-morphism of the rational numbers with the Frobenius form `x ↦ c * x`: the
identity 1-morphism of stellar algebras, whose Morita context is compatible with the form and
itself. -/
def ratId (c : ℚˣ) : FrobStar.Hom (rat c) (rat c) where
  toHom := Stellar.Hom.id (Stellar.unit ℚ)
  compatible := Context.isCompatible_refl fun (x y : ℚ) =>
    congrArg (rat c).form (mul_comm x y)

/-- The Morita context of the identity 1-morphism is the identity context. -/
theorem ratId_f (c : ℚˣ) : (ratId c).f = Context.refl (Alg2.of ℚ ℚ) :=
  rfl

/-- The identity 1-morphism of an object `(A, s, σ, e, λ)` of `Frob*`: the identity 1-morphism
of its stellar algebra, whose Morita context, the identity context of `A`, is compatible with
`λ` and itself because `λ` is symmetric. -/
def identity {k : Type} [CommRing k] (X : FrobStar k) : FrobStar.Hom X X where
  toHom := Stellar.Hom.id X.stellar
  compatible := Context.isCompatible_refl X.frobenius.symmetric

/-- Every object of `Frob*` has a 1-morphism to itself whose Morita context is the identity. -/
theorem exists_hom_refl (k : Type) [CommRing k] (X : FrobStar k) :
    ∃ F : FrobStar.Hom X X, F.f = Context.refl X.A :=
  ⟨identity X, rfl⟩

/-- A 1-morphism of `Frob*` whose Morita context is the identity joins only objects with the same
Frobenius form. -/
theorem form_eq_of_hom_refl (k : Type) [CommRing k] (A : Alg2 k) (S T : Stellar A)
    (e e' : A.carrier ⊗[k] A.carrier) (l l' : A.carrier →ₗ[k] k)
    (hA : Frobenius.IsSeparableAlgebra k A.carrier)
    (he : Frobenius.IsSymmetricFrobeniusTriple l e)
    (he' : Frobenius.IsSymmetricFrobeniusTriple l' e') (hS) (hT)
    (F : FrobStar.Hom ⟨A, S, e, l, hA, he, hS⟩ ⟨A, T, e', l', hA, he', hT⟩)
    (hF : F.f = Context.refl A) : l' = l := by
  have hc : (Context.refl A).IsCompatible l l' := hF ▸ F.compatible
  refine LinearMap.ext fun a => ?_
  have h : l' ((1 : A.carrier) * a) = l (a * 1) := hc.pairing (1 : A.carrier) a
  rwa [one_mul, mul_one] at h

/-- The composite of two 1-morphisms of `Frob*`: the composite of the 1-morphisms of stellar
algebras, whose Morita context, the composite of the two Morita contexts, is again compatible
with the Frobenius forms. -/
def composite {k : Type} [CommRing k] {X Y Z : FrobStar k} (F : FrobStar.Hom X Y)
    (G : FrobStar.Hom Y Z) : FrobStar.Hom X Z where
  toHom := F.toHom.comp G.toHom
  compatible := Context.IsCompatible.comp Y.frobenius.symmetric Z.frobenius.symmetric
    F.compatible G.compatible

/-- The Morita contexts of the identity 1-morphism and of a composite of 1-morphisms of `Frob*`
are the identity context and the composite of the two contexts, and the two pairings of the
composite context have the same values under the Frobenius forms:
`λ_C (η⁻¹ (m ⊗ n)) = λ_A (ε (n ⊗ m))` for `m` in `M' ⊗ M` and `n` in `N ⊗ N'`. -/
theorem identity_composite_f (k : Type) [CommRing k] (X Y Z : FrobStar k) (F : FrobStar.Hom X Y)
    (G : FrobStar.Hom Y Z) (m : (F.f.comp G.f).M.carrier) (n : (F.f.comp G.f).N.carrier) :
    (identity X).f = Context.refl X.A ∧ (composite F G).f = F.f.comp G.f ∧
      Z.form ((F.f.comp G.f).unit.inv (tmul (F.f.comp G.f).M.str (F.f.comp G.f).N.str m n)) =
        X.form ((F.f.comp G.f).counit.hom
          (tmul (F.f.comp G.f).N.str (F.f.comp G.f).M.str n m)) :=
  ⟨rfl, rfl, (composite F G).compatible.pairing m n⟩

/-- The stellar and Frobenius structures stay compatible along 1-morphisms: for a stellar
separable symmetric Frobenius algebra `(A, s, σ, e, λ)`, a 1-morphism `(f, φ)` of stellar
algebras from `(A, s, σ)` to `(B, s_B, σ_B)` and a linear form `l` on `B` such that `f` is
compatible with `λ` and `l`, the form `l` is invariant under `σ_B`:
`l (ε_B (σ_B n ⊗ m)) = l (ε_B (n ⊗ σ_B m))`. -/
theorem hom_counit_σ (k : Type) [CommRing k] (X : FrobStar k) (B : Alg2 k) (T : Stellar B)
    (l : B.carrier →ₗ[k] k) (F : Stellar.Hom X.stellar T) (hF : F.f.IsCompatible X.form l)
    (n : T.s.N.carrier) (m : T.s.M.carrier) :
    l (T.s.counit.hom (tmul T.s.N.str T.s.M.str (T.σ.hom.g n) m)) =
      l (T.s.counit.hom (tmul T.s.N.str T.s.M.str n (T.σ.hom.f m))) :=
  F.map_counit_σ hF X.compatible n m

/-- A 1-morphism of `Frob*` from the rational numbers with the Frobenius form `x ↦ c * x` to
themselves which is not the identity: the identity Morita context, with the negative of the
canonical isomorphism from the transferred context. -/
def ratTwist (c : ℚˣ) : FrobStar.Hom (rat c) (rat c) where
  f := Context.refl (Alg2.of ℚ ℚ)
  φ := Context.transferRefl (Stellar.unit ℚ).s ≪≫ Context.smulIso (-1) (Stellar.unit ℚ).s
  φ_comp_σ := Context.transferRefl_smulIso_comp_conj (-1) (Stellar.unit ℚ).σ.hom
  compatible := Context.isCompatible_refl fun (x y : ℚ) =>
    congrArg (rat c).form (mul_comm x y)

/-- The isomorphisms of the identity 1-morphism `ratId c` and of the 1-morphism `ratTwist c`,
on the pure tensors of `ℚ ⊗ (ℚ ⊗ ℚ)`: the product of the three factors, and its negative. -/
theorem ratId_ratTwist_φ_apply (c : ℚˣ) (a b d : ℚ) :
    (ratId c).φ.hom.f (tmul (Alg2.flip (𝟙 (Alg2.of ℚ ℚ))).str
        ((Stellar.unit ℚ).s.M ≫ 𝟙 (Alg2.of ℚ ℚ)).str a
        (tmul (Stellar.unit ℚ).s.M.str (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str b d)) =
        a * b * d ∧
      (ratTwist c).φ.hom.f (tmul (Alg2.flip (𝟙 (Alg2.of ℚ ℚ))).str
        ((Stellar.unit ℚ).s.M ≫ 𝟙 (Alg2.of ℚ ℚ)).str a
        (tmul (Stellar.unit ℚ).s.M.str (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str b d)) =
        -(a * b * d) :=
  ⟨rfl, neg_one_smul ℚ (a * b * d)⟩

/-- The 1-morphism `ratTwist c` is not the identity 1-morphism of the rational numbers. -/
theorem ratTwist_ne_ratId (c : ℚˣ) : ratTwist c ≠ ratId c := fun h => by
  have h₁ : (ratTwist c).φ = (ratId c).φ :=
    eq_of_heq (Stellar.Hom.mk.inj (congrArg FrobStar.Hom.toHom h)).2
  have h₂ := congrArg (fun p : ((Stellar.unit ℚ).transfer (Context.refl (Alg2.of ℚ ℚ))).s ≅
      (Stellar.unit ℚ).s => p.hom.f (tmul (Alg2.flip (𝟙 (Alg2.of ℚ ℚ))).str
        ((Stellar.unit ℚ).s.M ≫ 𝟙 (Alg2.of ℚ ℚ)).str (1 : ℚ)
        (tmul (Stellar.unit ℚ).s.M.str (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str
          (1 : ℚ) (1 : ℚ)))) h₁
  have h₃ : ((-1 : ℚˣ) : ℚ) • ((1 : ℚ) * 1 * 1) = 1 * 1 * 1 := h₂
  norm_num at h₃

/-- The column vectors and the row vectors as a 1-morphism of `Frob*` from the rational
numbers with the Frobenius form `x ↦ x` to the `2 × 2` rational matrices with the transpose and
the trace: the Morita context is that of the columns and the rows, which is compatible with the
Frobenius forms since `tr (vecMulVec w v) = v ⬝ᵥ w`, and the isomorphism from the transferred
context to the context of the transpose is made of products of a column and a row. -/
noncomputable def columns : FrobStar.Hom (rat 1) matrix where
  f := Context.matrix ℚ (Fin 2)
  φ := Context.matrixTransferIso ℚ (Fin 2)
  φ_comp_σ := Context.matrixTransferIso_comp_σ ℚ (Fin 2)
  compatible := Context.isCompatible_of_pairing (fun x y => Matrix.trace_mul_comm x y)
    fun (w v : Fin 2 → ℚ) => by
      show Matrix.trace (Matrix.vecMulVec w v) = (1 : ℚ) • (v ⬝ᵥ w)
      rw [Matrix.trace_vecMulVec, one_smul, dotProduct_comm]

/-- The 1-morphism of the columns and rows from the rational numbers to the `2 × 2` rational
matrices: the pairings of its Morita context are `ε (v ⊗ w) = v ⬝ᵥ w` and
`η⁻¹ (w ⊗ v) = vecMulVec w v`, and its isomorphism is `φ (v ⊗ (a ⊗ v')) = a • vecMulVec v v'`
and `φ ((w ⊗ b) ⊗ w') = b • vecMulVec w w'` on the pure tensors of the two bimodules of the
transferred context. -/
theorem columns_apply (v v' w w' : Fin 2 → ℚ) (a b : ℚ) :
    columns.f.counit.hom (tmul columns.f.N.str columns.f.M.str v w) = v ⬝ᵥ w ∧
      columns.f.unit.inv (tmul columns.f.M.str columns.f.N.str w v) = Matrix.vecMulVec w v ∧
      columns.φ.hom.f (tmul (Alg2.flip columns.f.N).str ((rat 1).stellar.s.M ≫ columns.f.N).str
          v (tmul (rat 1).stellar.s.M.str columns.f.N.str a v')) = a • Matrix.vecMulVec v v' ∧
      columns.φ.hom.g (tmul (columns.f.M ≫ (rat 1).stellar.s.N).str (Alg2.flip columns.f.M).str
          (tmul columns.f.M.str (rat 1).stellar.s.N.str w b) w') = b • Matrix.vecMulVec w w' :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The Frobenius form is part of a 1-morphism of `Frob*`: from the rational numbers with the
Frobenius form `x ↦ 2 * x` to the `2 × 2` rational matrices with the trace, no 1-morphism has
the Morita context of the columns and the rows, since `tr (vecMulVec e e) = 1` and
`2 * (e ⬝ᵥ e) = 2` for the first basis vector `e`. -/
theorem hom_rat_two_matrix_f_ne (F : FrobStar.Hom (rat (Units.mk0 (2 : ℚ) two_ne_zero)) matrix) :
    F.f ≠ Context.matrix ℚ (Fin 2) := fun h => by
  have hc : (Context.matrix ℚ (Fin 2)).IsCompatible (rat (Units.mk0 (2 : ℚ) two_ne_zero)).form
      matrix.form := h ▸ F.compatible
  have h₁ : Matrix.trace (Matrix.vecMulVec (Pi.single 0 1 : Fin 2 → ℚ) (Pi.single 0 1)) =
      (2 : ℚ) • ((Pi.single 0 1 : Fin 2 → ℚ) ⬝ᵥ Pi.single 0 1) :=
    hc.pairing (Pi.single 0 1) (Pi.single 0 1)
  rw [Matrix.trace_vecMulVec] at h₁
  norm_num at h₁

/-- There is no 1-morphism of `Frob*` between the rational numbers with their two stellar
structures, with structure isomorphisms the identity and `x ↦ -x`. -/
theorem isEmpty_hom_rat_ratNeg : IsEmpty (FrobStar.Hom (rat 1) ratNeg) :=
  ⟨fun F => Stellar.transfer_unit_ne_unitNeg two_ne_zero F.f F.φ F.φ_comp_σ⟩

/-- Only the law `σ_B ∘ φ = φ̄ ∘ f_*σ_A` keeps the rational numbers with their two stellar
structures apart in `Frob*`: the identity Morita context `f` is compatible with the two Frobenius
forms, and the transfer of the first stellar context along `f` is isomorphic to the second one,
while there is no 1-morphism between the two objects (`isEmpty_hom_rat_ratNeg`). -/
theorem exists_iso_transfer_rat_ratNeg :
    ∃ f : Context (rat 1).A ratNeg.A,
      Nonempty (((rat 1).stellar.transfer f).s ≅ ratNeg.stellar.s) ∧
        f.IsCompatible (rat 1).form ratNeg.form :=
  ⟨Context.refl (Alg2.of ℚ ℚ), ⟨Context.transferRefl (Stellar.unit ℚ).s⟩,
    Context.isCompatible_refl fun (x y : ℚ) => congrArg (rat 1).form (mul_comm x y)⟩

/-- There is no 1-morphism of `Frob*` between the rational numbers with the Frobenius forms
`x ↦ x` and `x ↦ 2 * x`. -/
theorem isEmpty_hom_rat_one_two :
    IsEmpty (FrobStar.Hom (rat 1) (rat (Units.mk0 (2 : ℚ) two_ne_zero))) := by
  refine ⟨fun F => ?_⟩
  have : Nontrivial (rat 1).A.carrier := inferInstanceAs (Nontrivial ℚ)
  obtain ⟨n, m, hnm⟩ := F.f.exists_pairA_ne_zero
  have hx : ∀ x y : ℚ, y = x → (2 : ℚ) * y = 1 * x → x = 0 := fun x y h₀ h => by
    subst h₀
    linarith
  exact hnm (hx (F.f.pairA n m) (F.f.pairB m n) (Context.pairB_eq_pairA (k := ℚ) F.f m n)
    (F.compatible.pairing m n))

end Morita.FrobStarSanity
