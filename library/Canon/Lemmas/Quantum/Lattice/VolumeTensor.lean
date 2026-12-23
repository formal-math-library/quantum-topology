import Canon.Quantum.Lattice.Interaction
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.PiTensorProduct

/-!
# The observables of a finite volume as a tensor product

The sources attach to a finite volume `Λ` of a quantum lattice system the tensor product of the
Hilbert spaces of its sites and the tensor product of their algebras of operators. The library
writes the Hilbert space in the basis of configurations and takes all operators on it
(`Quantum.Lattice.VolumeOp`). Both are the same.
-/

namespace Quantum.Lattice

open PiTensorProduct
open scoped TensorProduct

variable {V : Type*} [DecidableEq V]

/-- The coordinates of a matrix in the basis of matrix units are its entries. -/
private theorem stdBasis_repr_apply {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (i j : n) : (Matrix.stdBasis ℂ n n).repr A (i, j) = A i j := by
  simp [Matrix.stdBasis]

/-- The algebra of observables of a finite volume `Λ` is the tensor product of the algebras of
operators on the spaces `ℂ ^ d x` of its sites: the space of configurations is the tensor product
of these spaces, by `e`, with the product of the inner products, and the tensor product of
operators `A x` goes, under an isomorphism of star algebras, to the operator that takes a product
vector `⊗ v x` to `⊗ A x (v x)`. -/
theorem exists_volumeOp_algEquiv_piTensorProduct (d : V → ℕ) (Λ : Finset V) :
    ∃ (e : (⨂[ℂ] x : Λ, EuclideanSpace ℂ (Fin (d x))) ≃ₗ[ℂ]
          EuclideanSpace ℂ (∀ x : Λ, Fin (d x)))
      (Φ : (⨂[ℂ] x : Λ, EuclideanSpace ℂ (Fin (d x)) →L[ℂ] EuclideanSpace ℂ (Fin (d x))) ≃ₐ[ℂ]
          VolumeOp d Λ),
      (∀ v w, inner ℂ (e (tprod ℂ v)) (e (tprod ℂ w)) = ∏ x, inner ℂ (v x) (w x)) ∧
      (∀ A v, Φ (tprod ℂ A) (e (tprod ℂ v)) = e (tprod ℂ fun x => A x (v x))) ∧
      ∀ A, star (Φ (tprod ℂ A)) = Φ (tprod ℂ fun x => star (A x)) := by
  -- the isomorphism of the spaces, in the bases of configurations
  let e : (⨂[ℂ] x : Λ, EuclideanSpace ℂ (Fin (d x))) ≃ₗ[ℂ]
      EuclideanSpace ℂ (∀ x : Λ, Fin (d x)) :=
    (Basis.piTensorProduct fun x : Λ => (EuclideanSpace.basisFun (Fin (d x)) ℂ).toBasis).equiv
      (EuclideanSpace.basisFun (∀ x : Λ, Fin (d x)) ℂ).toBasis (Equiv.refl _)
  have he (v : ∀ x : Λ, EuclideanSpace ℂ (Fin (d x))) (c : ∀ x : Λ, Fin (d x)) :
      (e (tprod ℂ v)).ofLp c = ∏ x, (v x).ofLp (c x) := by
    have h : (EuclideanSpace.basisFun (∀ x : Λ, Fin (d x)) ℂ).toBasis.repr (e (tprod ℂ v)) =
        (Basis.piTensorProduct fun x : Λ =>
          (EuclideanSpace.basisFun (Fin (d x)) ℂ).toBasis).repr (tprod ℂ v) := by
      simp only [e, Module.Basis.equiv, LinearEquiv.trans_apply, Equiv.refl_symm,
        Module.Basis.reindex_refl, LinearEquiv.apply_symm_apply]
    simpa using DFunLike.congr_fun h c
  -- the isomorphism of the operators, in the bases of matrix units
  let M : (⨂[ℂ] x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) ≃ₗ[ℂ]
      Matrix (∀ x : Λ, Fin (d x)) (∀ x : Λ, Fin (d x)) ℂ :=
    (Basis.piTensorProduct fun x : Λ => Matrix.stdBasis ℂ (Fin (d x)) (Fin (d x))).equiv
      (Matrix.stdBasis ℂ (∀ x : Λ, Fin (d x)) (∀ x : Λ, Fin (d x)))
      (Equiv.arrowProdEquivProdArrow Λ (fun x => Fin (d x)) fun x => Fin (d x))
  have hM (A : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) (a c : ∀ x : Λ, Fin (d x)) :
      M (tprod ℂ A) a c = ∏ x, A x (a x) (c x) := by
    let σ := Equiv.arrowProdEquivProdArrow Λ (fun x => Fin (d x)) fun x => Fin (d x)
    have h := DFunLike.congr_fun (LinearEquiv.apply_symm_apply
      ((Matrix.stdBasis ℂ (∀ x : Λ, Fin (d x)) (∀ x : Λ, Fin (d x))).reindex σ.symm).repr
      ((Basis.piTensorProduct fun x : Λ => Matrix.stdBasis ℂ (Fin (d x)) (Fin (d x))).repr
        (tprod ℂ A))) (σ.symm (a, c))
    rw [Module.Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      Basis.piTensorProduct_repr_tprod_apply] at h
    exact (stdBasis_repr_apply (M (tprod ℂ A)) a c).symm.trans (h.trans
      (Finset.prod_congr rfl fun x _ => stdBasis_repr_apply (A x) (a x) (c x)))
  let L : (⨂[ℂ] x : Λ, EuclideanSpace ℂ (Fin (d x)) →L[ℂ] EuclideanSpace ℂ (Fin (d x))) ≃ₗ[ℂ]
      VolumeOp d Λ :=
    (PiTensorProduct.congr fun x : Λ =>
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (d x))).toAlgEquiv.toLinearEquiv.symm) ≪≫ₗ M ≪≫ₗ
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ∀ x : Λ, Fin (d x))).toAlgEquiv.toLinearEquiv
  have hLM (A : ∀ x : Λ, EuclideanSpace ℂ (Fin (d x)) →L[ℂ] EuclideanSpace ℂ (Fin (d x))) :
      L (tprod ℂ A) = Matrix.toEuclideanCLM (𝕜 := ℂ)
        (M (tprod ℂ fun x => (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (A x))) := by
    simp only [L, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod]
    rfl
  have hL (A : ∀ x : Λ, EuclideanSpace ℂ (Fin (d x)) →L[ℂ] EuclideanSpace ℂ (Fin (d x)))
      (v : ∀ x : Λ, EuclideanSpace ℂ (Fin (d x))) :
      L (tprod ℂ A) (e (tprod ℂ v)) = e (tprod ℂ fun x => A x (v x)) := by
    have hA (x : Λ) (i : Fin (d x)) : (A x (v x)).ofLp i =
        ∑ j, (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (A x) i j * (v x).ofLp j := by
      conv_lhs => rw [← (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply (A x)]
      rfl
    ext c
    rw [hLM, he, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    simp only [hM, he, hA, ← Finset.prod_mul_distrib, Finset.prod_univ_sum,
      Fintype.piFinset_univ]
  have hext {T T' : VolumeOp d Λ} (h : ∀ v, T (e (tprod ℂ v)) = T' (e (tprod ℂ v))) : T = T' := by
    have h' : T.toLinearMap ∘ₗ e.toLinearMap = T'.toLinearMap ∘ₗ e.toLinearMap :=
      PiTensorProduct.ext (MultilinearMap.ext fun v => h v)
    refine ContinuousLinearMap.ext fun x => ?_
    simpa using LinearMap.congr_fun h' (e.symm x)
  let Φ := PiTensorProduct.liftAlgHom (R := ℂ) (L.toLinearMap.compMultilinearMap (tprod ℂ))
    (hext fun v => hL 1 v) fun A B => hext fun v => (hL (A * B) v).trans
      ((hL A fun x => B x (v x)).symm.trans (congrArg (L (tprod ℂ A)) (hL B v).symm))
  have hΦ : Φ.toLinearMap = L.toLinearMap := PiTensorProduct.ext (MultilinearMap.ext fun A => by
    simp [Φ])
  have hΦL (X) : Φ X = L X := LinearMap.congr_fun hΦ X
  refine ⟨e, AlgEquiv.ofBijective Φ ?_, fun v w => ?_, fun A v => ?_, fun A => ?_⟩
  · rw [show ⇑Φ = L from funext hΦL]
    exact L.bijective
  · simp only [PiLp.inner_apply, he, RCLike.inner_apply, Finset.prod_univ_sum, map_prod,
      Finset.prod_mul_distrib, Fintype.piFinset_univ]
  · rw [AlgEquiv.coe_ofBijective, hΦL, hL]
  · refine (congrArg star ((hΦL _).trans (hLM A))).trans ((map_star _ _).symm.trans
      ((congrArg _ (Matrix.ext fun a c => ?_)).trans ((hΦL _).trans (hLM _)).symm))
    rw [Matrix.star_apply, hM, hM, star_prod]
    exact Finset.prod_congr rfl fun x _ => by rw [map_star, Matrix.star_apply]

end Quantum.Lattice
