/-
Coordinates of a torus.
-/
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Smooth.Basic

/-!
# Coordinates of a torus

## Main result

* `StatementNotions.GenusOne.formallySmooth_addMonoidAlgebra`: a torus is smooth over the polynomial
  ring in a basis of its characters.
-/

open MvPolynomial Module

namespace StatementNotions.GenusOne

/-- **A basis of the characters of a torus** gives smooth coordinates. -/
theorem formallySmooth_addMonoidAlgebra {k σ Λ : Type*} [CommRing k] [AddCommGroup Λ]
    (b : Basis σ ℤ Λ) [Algebra (MvPolynomial σ k) (AddMonoidAlgebra k Λ)]
    [IsScalarTower k (MvPolynomial σ k) (AddMonoidAlgebra k Λ)]
    (h : ∀ i, algebraMap (MvPolynomial σ k) (AddMonoidAlgebra k Λ) (X i) = .single (b i) 1) :
    Algebra.FormallySmooth (MvPolynomial σ k) (AddMonoidAlgebra k Λ) := by
  refine .of_comp_surjective fun B _ _ I hI φ => ?_
  have hN : IsNilpotent I := ⟨2, hI⟩
  let : Algebra k B := ((algebraMap (MvPolynomial σ k) B).comp C).toAlgebra
  have : IsScalarTower k (MvPolynomial σ k) B := .of_algebraMap_eq fun _ => rfl
  have hs : ∀ x y : Λ, (.single (x + y) 1 : AddMonoidAlgebra k Λ) = .single x 1 * .single y 1 :=
    fun x y => by simp [AddMonoidAlgebra.single_mul_single]
  have hu : ∀ x : Λ, IsUnit (φ (.single x 1)) := fun x =>
    .map φ (.of_mul_eq_one (.single (-x) 1) (by
      rw [← hs, add_neg_cancel, AddMonoidAlgebra.one_def]))
  have hφ : ∀ i, Ideal.Quotient.mk I (algebraMap (MvPolynomial σ k) B (X i)) =
      φ (.single (b i) 1) := fun i => h i ▸ (φ.commutes (X i)).symm
  choose u hu' using fun i => hN.isUnit_quotient_mk_iff.1 (hφ i ▸ hu (b i))
  let e : Λ →ₗ[ℤ] Additive Bˣ := b.constr ℤ fun i => .ofMul (u i)
  let ψ : AddMonoidAlgebra k Λ →ₐ[k] B := AddMonoidAlgebra.lift k B Λ
    ((Units.coeHom B).comp (AddMonoidHom.toMultiplicativeLeft e.toAddMonoidHom))
  have hψ : ∀ i, ψ (.single (b i) 1) = algebraMap (MvPolynomial σ k) B (X i) := fun i => by
    simp [ψ, e, hu']
  have hC : ψ.comp (IsScalarTower.toAlgHom k (MvPolynomial σ k) (AddMonoidAlgebra k Λ)) =
      IsScalarTower.toAlgHom k (MvPolynomial σ k) B :=
    MvPolynomial.algHom_ext fun i => by simp [h, hψ]
  refine ⟨{ ψ with commutes' := fun p => DFunLike.congr_fun hC p },
    AlgHom.restrictScalars_injective k
      (AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _))⟩
  change Ideal.Quotient.mk I (ψ (.single x 1)) = φ (.single x 1)
  have hx : x ∈ AddSubgroup.closure (Set.range b) := by
    rw [← Submodule.span_int_eq_addSubgroupClosure, b.span_eq]
    trivial
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [hψ, hφ]
  | zero => rw [← AddMonoidAlgebra.one_def, map_one, map_one, map_one]
  | add x y _ _ hx hy => rw [hs, map_mul, map_mul, map_mul, hx, hy]
  | neg x _ hx =>
    refine (hu x).mul_left_cancel ?_
    rw [← map_mul, ← hs, ← hx, ← map_mul, ← map_mul, ← hs, add_neg_cancel,
      ← AddMonoidAlgebra.one_def, map_one, map_one, map_one]

end StatementNotions.GenusOne
