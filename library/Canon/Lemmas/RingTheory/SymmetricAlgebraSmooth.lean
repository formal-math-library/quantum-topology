/-
Symmetric algebras of finite projective modules.
-/
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Smooth.Basic

/-!
# The total space of a finite projective module

The symmetric algebra of a finite projective module is smooth.  For the dual `Mᵛ` of a finite
projective module `M` it has an element `u` of `Sym Mᵛ ⊗ M` from which every element of `T ⊗ M`,
`T` an algebra, comes by exactly one map of algebras.

## Main results

* `SymmetricAlgebra.smooth`: smoothness.
* `SymmetricAlgebra.exists_universal_tensor`: the universal element.
-/

open TensorProduct

universe u v

variable {R : Type u} [CommRing R]

/-- A retract of a finitely presented algebra is finitely presented if the ring has finitely many
generators. -/
theorem Algebra.FinitePresentation.of_retract_mvPolynomial {ι : Type} [Finite ι] {A : Type*}
    [CommRing A] [Algebra R A] (p : MvPolynomial ι R →ₐ[R] A) (q : A →ₐ[R] MvPolynomial ι R)
    (h : p.comp q = AlgHom.id R A) : Algebra.FinitePresentation R A := by
  have hpq : ∀ a, p (q a) = a := fun a ↦ DFunLike.congr_fun h a
  refine Algebra.FinitePresentation.of_surjective (f := p) (fun a ↦ ⟨q a, hpq a⟩) ?_
  let J := Ideal.span (Set.range fun i ↦ MvPolynomial.X i - q (p (MvPolynomial.X i)))
  suffices h : RingHom.ker p.toRingHom = J from
    h ▸ Submodule.fg_span (Set.finite_range _)
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.2 ?_)
  · have hJ : ∀ y, y - q (p y) ∈ J := fun y ↦ by
      induction y using MvPolynomial.induction_on with
      | C r => simp [← MvPolynomial.algebraMap_eq]
      | add y z hy hz => simpa [add_sub_add_comm] using J.add_mem hy hz
      | mul_X y i hy =>
        rw [map_mul, map_mul, show y * MvPolynomial.X i - q (p y) * q (p (MvPolynomial.X i)) =
          (y - q (p y)) * MvPolynomial.X i +
            q (p y) * (MvPolynomial.X i - q (p (MvPolynomial.X i))) by ring]
        exact J.add_mem (J.mul_mem_right _ hy) (J.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩))
    simpa [show p x = 0 from hx] using hJ x
  · rintro _ ⟨i, rfl⟩
    simp [hpq]

namespace SymmetricAlgebra

variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Projective R M]

/-- The symmetric algebra of a projective module is formally smooth. -/
theorem formallySmooth : Algebra.FormallySmooth R (SymmetricAlgebra R M) :=
  .of_comp_surjective fun B _ _ I _ g ↦ by
    obtain ⟨f, hf⟩ := Module.projective_lifting_property (Ideal.Quotient.mkₐ R I).toLinearMap
      (g.toLinearMap.comp (ι R M)) (Ideal.Quotient.mkₐ_surjective R I)
    exact ⟨lift f, algHom_ext (LinearMap.ext fun m ↦ by simpa using LinearMap.congr_fun hf m)⟩

/-- **The symmetric algebra of a finite projective module is smooth.** -/
theorem smooth [Module.Finite R M] : Algebra.Smooth R (SymmetricAlgebra R M) where
  formallySmooth := formallySmooth
  finitePresentation := by
    classical
    obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
    refine .of_retract_mvPolynomial (MvPolynomial.aeval fun i ↦ ι R M (f (Pi.single i 1)))
      (lift ((Fintype.linearCombination R fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin n) R)) ∘ₗ g))
      (algHom_ext (LinearMap.ext fun m ↦ ?_))
    show MvPolynomial.aeval _ (lift _ (ι R M m)) = ι R M m
    rw [lift_ι_apply, LinearMap.comp_apply, Fintype.linearCombination_apply]
    simp only [map_sum, map_smul, MvPolynomial.aeval_X]
    simp only [← map_smul, ← map_sum]
    exact congrArg _ ((congrArg f (pi_eq_sum_univ' (g m)).symm).trans (LinearMap.congr_fun hfg m))

variable (R M) in
/-- **The universal element of the total space of a finite projective module.** -/
theorem exists_universal_tensor [Module.Finite R M] :
    ∃ u : SymmetricAlgebra R (Module.Dual R M) ⊗[R] M,
      ∀ (T : Type (max u v)) [CommRing T] [Algebra R T] (t : T ⊗[R] M),
        ∃! g : SymmetricAlgebra R (Module.Dual R M) →ₐ[R] T, g.toLinearMap.rTensor M u = t := by
  classical
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let c : Fin n → Module.Dual R M := fun i ↦ LinearMap.proj i ∘ₗ g
  let x : Fin n → M := fun i ↦ f (Pi.single i 1)
  have hx : ∀ m, ∑ i, c i m • x i = m := fun m ↦ by
    simp only [x, ← map_smul, ← map_sum]
    exact (congrArg f (pi_eq_sum_univ' (g m)).symm).trans (LinearMap.congr_fun hfg m)
  refine ⟨∑ i, ι R _ (c i) ⊗ₜ x i, fun T _ _ t ↦ ?_⟩
  let φ : Module.Dual R M →ₗ[R] T :=
    { toFun := fun d ↦ TensorProduct.rid R T (d.lTensor T t)
      map_add' := fun a b ↦ by simp [LinearMap.lTensor_add]
      map_smul' := fun r a ↦ by simp [LinearMap.lTensor_smul] }
  refine ⟨lift φ, ?_, fun g' hg' ↦ algHom_ext (LinearMap.ext fun d ↦ ?_)⟩
  · simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, lift_ι_apply]
    induction t with
    | zero => simp [φ]
    | add a b ha hb =>
      conv_rhs => rw [← ha, ← hb]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [φ, add_tmul]
    | tmul s m =>
      conv_rhs => rw [← hx m]
      rw [tmul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [φ, smul_tmul]
  · have hd : d = ∑ i, d (x i) • c i := LinearMap.ext fun m ↦ by
      conv_lhs => rw [← hx m]
      simp [mul_comm]
    show g' (ι R _ d) = lift φ (ι R _ d)
    rw [lift_ι_apply]
    conv_lhs => rw [hd]
    simp [φ, ← hg', map_sum]

end SymmetricAlgebra
