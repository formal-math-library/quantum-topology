import Canon.Lemmas.RingTheory.BaseChangeMap
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Base change to a polynomial ring

If `S` is the polynomial ring over `R` in elements `v i` along `φ`, a base change of an
`R`-module `M` along `φ` is the direct sum of copies of `M` indexed by the monomials in the
`v i`.

## Main results

* `RingHom.IsBaseChangeMap.bijective_sum_monomials`.
-/

noncomputable section

universe u

open TensorProduct

namespace RingHom.IsBaseChangeMap

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S} {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N] {u : M →+ N}

/-- The base change along a polynomial extension is free on the monomials. -/
theorem bijective_sum_monomials (hu : φ.IsBaseChangeMap u) {σ : Type*} (v : σ → S)
    (hv : Function.Bijective (MvPolynomial.eval₂Hom φ v)) :
    Function.Bijective fun c : (σ →₀ ℕ) →₀ M =>
      c.sum fun a m => (a.prod fun i k => v i ^ k) • u m := by
  classical
  let := φ.toAlgebra
  let : Module R N := Module.compHom N φ
  have : IsScalarTower R S N := .of_algebraMap_smul fun _ _ => rfl
  let ul : M →ₗ[R] N := { u with map_smul' := hu.map_smul }
  have hu' : IsBaseChange S ul := hu.isBaseChange (φ := φ) rfl ul fun _ => rfl
  let e : MvPolynomial σ R ≃ₗ[R] S := LinearEquiv.ofBijective
    ({ toFun := MvPolynomial.eval₂Hom φ v
       map_add' := map_add _
       map_smul' := fun r x => by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval₂Hom_C]
        rfl } : MvPolynomial σ R →ₗ[R] S) hv
  let b : Module.Basis (σ →₀ ℕ) R S := (MvPolynomial.basisMonomials σ R).map e
  have hb : ∀ a, b a = a.prod fun i k => v i ^ k := fun a => by
    simp [b, e]
  let E : ((σ →₀ ℕ) →₀ M) ≃+ N :=
    (((finsuppScalarLeft R M (σ →₀ ℕ)).symm.trans
      (TensorProduct.congr b.repr.symm (LinearEquiv.refl R M))).trans
        (hu'.equiv.restrictScalars R)).toAddEquiv
  have hE : ∀ a (m : M), E (Finsupp.single a m) = (a.prod fun i k => v i ^ k) • u m := fun a m => by
    simp [E, IsBaseChange.equiv_tmul, hb, ul]
  convert E.bijective using 1
  funext c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, ← hx, ← hy]
    exact Finsupp.sum_add_index' (fun a => by simp) fun a m n => by simp [smul_add]
  | single a m => simp [hE]

end RingHom.IsBaseChangeMap

end
