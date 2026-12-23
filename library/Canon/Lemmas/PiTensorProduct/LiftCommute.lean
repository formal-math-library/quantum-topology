import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Algebra homomorphisms out of a finite tensor product of algebras

A family of algebra homomorphisms `φ i : A i →ₐ[R] S` with pairwise commuting ranges
induces an algebra homomorphism `⨂[R] i, A i →ₐ[R] S`.
-/

open scoped TensorProduct

namespace PiTensorProduct

variable {ι R S : Type*} [Fintype ι] {A : ι → Type*} [CommSemiring R]
  [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] [Semiring S] [Algebra R S]

/-- The product of the values of pairwise commuting monoid homomorphisms, split at one index. -/
theorem noncommPiCoprod_update [DecidableEq ι] (φ : ∀ i, A i →* S)
    (h : Pairwise fun i j => ∀ x y, Commute (φ i x) (φ j y)) (x : ∀ i, A i) (i : ι) (v : A i) :
    MonoidHom.noncommPiCoprod φ h (Function.update x i v) =
      MonoidHom.noncommPiCoprod φ h (Function.update x i 1) * φ i v := by
  have : Function.update x i v = Function.update x i 1 * Pi.mulSingle i v := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [this, map_mul, MonoidHom.noncommPiCoprod_mulSingle]

/-- The monoid homomorphism `x ↦ ∏ i, φ i (x i)` attached to algebra homomorphisms with pairwise
commuting ranges. -/
noncomputable def commProdHom (φ : ∀ i, A i →ₐ[R] S)
    (h : Pairwise fun i j => ∀ x y, Commute (φ i x) (φ j y)) : (∀ i, A i) →* S :=
  MonoidHom.noncommPiCoprod (fun i => ((φ i : A i →+* S) : A i →* S)) (h.mono fun _ _ hc => hc)

/-- The multilinear map `x ↦ ∏ i, φ i (x i)` attached to algebra homomorphisms with pairwise
commuting ranges. -/
noncomputable def commProd (φ : ∀ i, A i →ₐ[R] S)
    (h : Pairwise fun i j => ∀ x y, Commute (φ i x) (φ j y)) : MultilinearMap R A S where
  toFun x := commProdHom φ h x
  map_update_add' x i v w := by
    unfold commProdHom
    rw [noncommPiCoprod_update _ _ x i (v + w), noncommPiCoprod_update _ _ x i v,
      noncommPiCoprod_update _ _ x i w]
    simp [mul_add]
  map_update_smul' x i c v := by
    unfold commProdHom
    rw [noncommPiCoprod_update _ _ x i (c • v), noncommPiCoprod_update _ _ x i v]
    simp

/-- The algebra homomorphism out of a finite tensor product of algebras induced by algebra
homomorphisms with pairwise commuting ranges. -/
noncomputable def liftCommute (φ : ∀ i, A i →ₐ[R] S)
    (h : Pairwise fun i j => ∀ x y, Commute (φ i x) (φ j y)) : (⨂[R] i, A i) →ₐ[R] S :=
  liftAlgHom (commProd φ h) (map_one (commProdHom φ h)) (fun x y => map_mul (commProdHom φ h) x y)

/-- On a pure tensor the induced homomorphism is the product of the values. -/
theorem liftCommute_tprod (φ : ∀ i, A i →ₐ[R] S)
    (h : Pairwise fun i j => ∀ x y, Commute (φ i x) (φ j y)) (x : ∀ i, A i) :
    liftCommute φ h (tprod R x) = commProdHom φ h x := by
  simp [liftCommute, commProd]

/-- The induced homomorphism restricts to `φ i` on the `i`-th tensor factor. -/
@[simp]
theorem liftCommute_single [DecidableEq ι] (φ : ∀ i, A i →ₐ[R] S)
    (h : Pairwise fun i j => ∀ x y, Commute (φ i x) (φ j y)) (i : ι) (a : A i) :
    liftCommute φ h (singleAlgHom i a) = φ i a := by
  rw [singleAlgHom_apply, liftCommute_tprod]
  exact MonoidHom.noncommPiCoprod_mulSingle _ i a

/-- The induced homomorphism is the only one restricting to `φ i` on each factor. -/
theorem liftCommute_unique [DecidableEq ι] (φ : ∀ i, A i →ₐ[R] S)
    (h : Pairwise fun i j => ∀ x y, Commute (φ i x) (φ j y)) (F : (⨂[R] i, A i) →ₐ[R] S)
    (hF : ∀ i, F.comp (singleAlgHom i) = φ i) : F = liftCommute φ h := by
  apply algHom_ext
  intro i
  rw [hF i]
  ext a
  exact (liftCommute_single φ h i a).symm

/-- An algebra homomorphism out of a finite tensor product of algebras takes its values in a
subalgebra as soon as it does so on each tensor factor. -/
theorem algHom_mem_of_forall_single [DecidableEq ι] (F : (⨂[R] i, A i) →ₐ[R] S)
    (C : Subalgebra R S) (h : ∀ i a, F (singleAlgHom i a) ∈ C) (u : ⨂[R] i, A i) : F u ∈ C := by
  induction u using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul]
    refine C.smul_mem ?_ r
    have hx : tprod R x ∈ (C.comap F).toSubsemiring.toSubmonoid := by
      have key := tprod_noncommProd (R := R) (Finset.univ : Finset ι)
        (fun i => Pi.mulSingle i (x i)) (fun i _ j _ _ => Pi.mulSingle_apply_commute x i j)
      rw [Finset.noncommProd_mulSingle x] at key
      rw [key]
      refine Submonoid.noncommProd_mem _ _ _ _ fun i _ => ?_
      exact h i (x i)
    exact hx
  | add u v hu hv =>
    rw [map_add]
    exact C.add_mem hu hv

end PiTensorProduct
