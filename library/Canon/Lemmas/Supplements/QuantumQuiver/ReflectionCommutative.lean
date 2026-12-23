/-
The reflection equation algebra in rank one and at `q = 1`.
-/
import Canon.Lemmas.AlgebraicGroup.GeneralLinear
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionInvariance
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Commutative reflection equation algebras

The reflection equation algebra of rank one is the algebra of Laurent polynomials in its generator
(`exists_reflectionAlgebra_equiv_laurentPolynomial`).  At `q = 1` the reflection equation says that
the entries commute (`isReflection_one_iff`), and the reflection equation algebra is the algebra of
functions on `GL_N` (`exists_coordRing_equiv_reflectionAlgebra`).
-/

noncomputable section

universe u

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius Module.GeneralLinearBasis

namespace Supplements

section RankOne

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]

/-- Every `1 × 1` matrix satisfies the reflection equation. -/
theorem isReflection_of_rank_one (A : Matrix (Fin 1) (Fin 1) B) : IsReflection q A := by
  unfold IsReflection
  ext ⟨i, j⟩ ⟨a, b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, glRMatrix, Subsingleton.elim i 0,
    Subsingleton.elim j 0, Subsingleton.elim a 0, Subsingleton.elim b 0,
    Algebra.algebraMap_eq_smul_one]

variable (q) in
/-- **In rank one** the reflection equation algebra is the algebra of Laurent polynomials in its
generator. -/
theorem exists_reflectionAlgebra_equiv_laurentPolynomial :
    ∃ e : ReflectionAlgebra q 1 ≃ₐ[k] LaurentPolynomial k,
      e (reflGen q 1 0 0) = LaurentPolynomial.T 1 := by
  obtain ⟨-, h₁, h₂⟩ := isReflection_reflGen (N := 1) q
  have h₁' : reflGen q 1 0 0 * reflInv q 1 0 0 = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun h₁ 0) 0
  have h₂' : reflInv q 1 0 0 * reflGen q 1 0 0 = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun h₂ 0) 0
  let u : (ReflectionAlgebra q 1)ˣ := ⟨_, _, h₁', h₂'⟩
  let g : LaurentPolynomial k →ₐ[k] ReflectionAlgebra q 1 :=
    AddMonoidAlgebra.lift k _ ℤ ((Units.coeHom _).comp (zpowersHom _ u))
  have hg : g (LaurentPolynomial.T 1) = reflGen q 1 0 0 :=
    (AddMonoidAlgebra.lift_single _ _ _).trans (by simp [u])
  have hT : ∀ n : ℤ, (Matrix.of fun _ _ => LaurentPolynomial.T n) *
      (Matrix.of fun _ _ => LaurentPolynomial.T (-n)) =
        (1 : Matrix (Fin 1) (Fin 1) (LaurentPolynomial k)) := fun n => Matrix.ext fun i j => by
    rw [Subsingleton.elim i j, Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.of_apply, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero]
  let f : ReflectionAlgebra q 1 →ₐ[k] LaurentPolynomial k :=
    reflectionLift (Matrix.of fun _ _ => LaurentPolynomial.T 1)
      (Matrix.of fun _ _ => LaurentPolynomial.T (-1)) (isReflection_of_rank_one _)
      (hT 1) (hT (-1))
  have hf : f (reflGen q 1 0 0) = LaurentPolynomial.T 1 := reflectionLift_gen _ _ _ 0 0
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
  · exact (AddMonoidAlgebra.lift k _ ℤ).symm.injective
      (MonoidHom.ext_mint ((congrArg f hg).trans hf))
  · refine reflectionAlgHom_ext fun i j => ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact (congrArg g hf).trans hg

end RankOne

section ClassicalValue

variable {k : Type u} [CommRing k] {N : ℕ} {B : Type*} [Ring B] [Algebra k B]

/-- At `q = 1` the reflection equation says that the entries commute. -/
theorem isReflection_one_iff (A : Matrix (Fin N) (Fin N) B) :
    IsReflection (1 : kˣ) A ↔ ∀ i j a b, Commute (A i j) (A a b) := by
  have h : glRMatrix (1 : kˣ) N = 1 := by
    ext x y
    simp [glRMatrix, Matrix.one_apply, eq_comm]
  have h' : (rMat (1 : kˣ) N : Matrix _ _ B) = 1 := by
    rw [rMat, h, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [IsReflection, rMat21, h', Matrix.submatrix_one _ Prod.swap_injective, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, ← Matrix.ext_iff]
  simp only [Prod.forall, legOne_mul_legTwo_apply, legTwo_mul_legOne_apply, commute_iff_eq]
  exact ⟨fun H i j a b => H i a j b, fun H i a j b => H i j a b⟩

/-- **At `q = 1`** the reflection equation algebra is the algebra of functions on `GL_N`. -/
theorem exists_coordRing_equiv_reflectionAlgebra (k : Type u) [Field k] (N : ℕ) :
    ∃ e : CoordRing k N ≃ₐ[k] ReflectionAlgebra (1 : kˣ) N,
      ∀ i j, e (Ideal.Quotient.mk _ (MvPolynomial.X (false, i, j))) = reflGen 1 N i j := by
  obtain ⟨hR, h₁, h₂⟩ := isReflection_reflGen (N := N) (1 : kˣ)
  let Z := Subalgebra.center k (ReflectionAlgebra (1 : kˣ) N)
  have hZ : ∀ x : ReflectionAlgebra (1 : kˣ) N, (∀ i j, Commute x (reflGen 1 N i j)) → x ∈ Z := by
    refine fun x hx => Subalgebra.mem_center_iff.2 fun y => Eq.symm ?_
    have hy : y ∈ Subalgebra.centralizer k ({x} : Set (ReflectionAlgebra (1 : kˣ) N)) :=
      reflection_induction
        (fun i j => by simpa [Subalgebra.mem_centralizer_iff] using (hx i j).eq)
        (fun i j => by
          simpa [Subalgebra.mem_centralizer_iff] using (commute_inverse_entry h₁ h₂ hx i j).eq) y
    exact (Subalgebra.mem_centralizer_iff k).1 hy x rfl
  have hg : ∀ i j, reflGen (1 : kˣ) N i j ∈ Z := fun i j => hZ _ ((isReflection_one_iff _).1 hR i j)
  have hi : ∀ i j, reflInv (1 : kˣ) N i j ∈ Z := fun i j => hZ _ fun a b =>
    (commute_inverse_entry h₁ h₂ ((isReflection_one_iff _).1 hR a b) i j).symm
  let U : (Matrix (Fin N) (Fin N) Z)ˣ :=
    ⟨Matrix.of fun i j => ⟨_, hg i j⟩, Matrix.of fun i j => ⟨_, hi i j⟩,
      Matrix.ext fun i j => Subtype.ext (by
        simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using congrFun (congrFun h₁ i) j),
      Matrix.ext fun i j => Subtype.ext (by
        simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using congrFun (congrFun h₂ i) j)⟩
  let F := Z.val.comp ((points k N Z).symm U)
  have hF : ∀ i j, F (Ideal.Quotient.mk _ (MvPolynomial.X (false, i, j))) = reflGen 1 N i j :=
    fun i j => congrArg (fun V : (Matrix (Fin N) (Fin N) Z)ˣ => Z.val (V.val i j))
      ((points k N Z).apply_symm_apply U)
  let V := points k N (CoordRing k N) (AlgHom.id k _)
  let G : ReflectionAlgebra (1 : kˣ) N →ₐ[k] CoordRing k N :=
    reflectionLift V.val V.inv ((isReflection_one_iff _).2 fun _ _ _ _ => Commute.all _ _) V.val_inv
      V.inv_val
  refine ⟨AlgEquiv.ofAlgHom F G ?_ ?_, hF⟩
  · exact reflectionAlgHom_ext fun i j =>
      (congrArg F (reflectionLift_gen _ _ _ i j)).trans (hF i j)
  · exact (points k N _).injective (Units.ext (Matrix.ext fun i j =>
      (congrArg G (hF i j)).trans (reflectionLift_gen _ _ _ i j)))

end ClassicalValue

end Supplements
