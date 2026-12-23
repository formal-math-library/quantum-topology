import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Functions on a curve are determined by their derivatives at a point

Let `D` be a vector field with `D t = 1` on an affine curve over a field of characteristic zero.  A
function all of whose derivatives along `D` vanish at a point is zero, and a function with
coefficients in a vector space `W` has them in a subspace `V` as soon as its derivatives at the
point lie in `V`.

## Main results

* `SatakeTheory.CoarseFunctor.eq_zero_of_iterate`: the vanishing.
* `SatakeTheory.CoarseFunctor.mem_range_of_iterate`: the coefficients.
* `SatakeTheory.CoarseFunctor.mem_range_of_lTensor`: they may be seen on a smaller open curve.
-/

noncomputable section

open Polynomial
open scoped TensorProduct

namespace SatakeTheory.CoarseFunctor

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- In an algebra integral over `k[s]` every element is integral over `k` modulo an ideal that
contains a polynomial in `s`. -/
theorem isIntegral_mk {s : A} (hs : (aeval s : k[X] →ₐ[k] A).toRingHom.IsIntegral) {I : Ideal A}
    {p : k[X]} (hp : p ≠ 0) (hpI : aeval s p ∈ I) (a : A) :
    IsIntegral k (Ideal.Quotient.mk I a) := by
  let _ : Algebra k[X] A := (aeval s : k[X] →ₐ[k] A).toRingHom.toAlgebra
  have hs' : IsIntegral k (Ideal.Quotient.mk I s) :=
    IsAlgebraic.isIntegral ⟨p, hp, by
      rw [← Ideal.Quotient.mkₐ_eq_mk k, aeval_algHom_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hpI⟩
  let C := integralClosure k (A ⧸ I)
  let _ : Algebra k[X] C := (aeval (⟨_, hs'⟩ : C)).toRingHom.toAlgebra
  have : IsScalarTower k[X] C (A ⧸ I) := .of_algebraMap_eq fun q ↦ by
    exact (aeval_algHom_apply (Ideal.Quotient.mkₐ k I) s q).symm.trans
      (aeval_algHom_apply C.val (⟨_, hs'⟩ : C) q)
  have ha : IsIntegral k[X] (Ideal.Quotient.mk I a) :=
    (show IsIntegral k[X] a from hs a).map (Ideal.Quotient.mkₐ k[X] I)
  exact isIntegral_trans (A := C) _ ha.tower_top

/-- **A function is zero if its derivatives at a point are.** -/
theorem eq_zero_of_iterate [CharZero k] [IsDomain A] {s : A}
    (hs : (aeval s : k[X] →ₐ[k] A).toRingHom.IsIntegral) (D : Derivation k A A) {t : A}
    (ht : D t = 1) (x : A →ₐ[k] k) {f : A} (hf : ∀ n, x (D^[n] f) = 0) : f = 0 := by
  have hmul : ∀ n (a f : A), (∀ m, x (D^[m] f) = 0) → x (D^[n] (a * f)) = 0 := by
    intro n
    induction n with
    | zero =>
      intro a f hf
      rw [Function.iterate_zero_apply, map_mul, show x f = 0 from hf 0, mul_zero]
    | succ n ih =>
      intro a f hf
      rw [Function.iterate_succ_apply, D.leibniz, smul_eq_mul, smul_eq_mul, iterate_map_add,
        map_add, ih a (D f) fun m ↦ hf (m + 1), mul_comm, ih (D a) f hf, add_zero]
  let I : Ideal A :=
    { carrier := {f | ∀ n, x (D^[n] f) = 0}
      zero_mem' := fun n ↦ by rw [iterate_map_zero, map_zero]
      add_mem' := fun ha hb n ↦ by rw [iterate_map_add, map_add, ha n, hb n, add_zero]
      smul_mem' := fun a f hf n ↦ hmul n a f hf }
  by_contra hne
  let _ : Algebra k[X] A := (aeval s : k[X] →ₐ[k] A).toRingHom.toAlgebra
  obtain ⟨p, hpI, hp⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (I.comap_ne_bot_of_integral_mem (R := k[X]) hne hf (hs f))
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 fun h ↦ one_ne_zero
    ((map_one x).symm.trans ((h ▸ Submodule.mem_top : (1 : A) ∈ I) 0))
  have hint := isIntegral_mk hs hp (show aeval s p ∈ I from hpI) t
  have hmk : ∀ q : k[X], aeval (Ideal.Quotient.mk I t) q = 0 ↔ aeval t q ∈ I := fun q ↦ by
    rw [← Ideal.Quotient.mkₐ_eq_mk k, aeval_algHom_apply]
    exact Ideal.Quotient.eq_zero_iff_mem
  set q := minpoly k (Ideal.Quotient.mk I t)
  have hq : aeval t (derivative q) ∈ I := by
    have h := D.map_aeval q t
    rw [ht, smul_eq_mul, mul_one] at h
    exact h ▸ fun n ↦ (hmk q).1 (minpoly.aeval k _) (n + 1)
  have hd : derivative q = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt
    (minpoly.dvd k _ ((hmk _).2 hq)) (degree_derivative_lt (minpoly.ne_zero hint))
  exact (minpoly.natDegree_pos hint).ne' (derivative_eq_zero.1 hd)

/-- **A function has coefficients in a subspace if its derivatives at a point do.** -/
theorem mem_range_of_iterate [CharZero k] [IsDomain A] {s : A}
    (hs : (aeval s : k[X] →ₐ[k] A).toRingHom.IsIntegral) (D : Derivation k A A) {t : A}
    (ht : D t = 1) (x : A →ₐ[k] k) {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ₗ[k] W) {b : W ⊗[k] A}
    (hb : ∀ n, TensorProduct.rid k W
      (x.toLinearMap.lTensor W (((D : A →ₗ[k] A).lTensor W)^[n] b)) ∈ LinearMap.range f) :
    b ∈ LinearMap.range (f.rTensor A) := by
  classical
  let N := W ⧸ LinearMap.range f
  let g : W →ₗ[k] N := (LinearMap.range f).mkQ
  refine (rTensor_exact A (LinearMap.exact_map_mkQ_range f)
    (Submodule.mkQ_surjective _) b).1 ?_
  let B := Module.Basis.ofVectorSpace k N
  refine (TensorProduct.equivFinsuppOfBasisLeft (N := A) B).injective (Finsupp.ext fun i ↦ ?_)
  rw [map_zero, Finsupp.zero_apply, TensorProduct.equivFinsuppOfBasisLeft_apply]
  let L : W ⊗[k] A →ₗ[k] A := TensorProduct.lid k A ∘ₗ (B.coord i ∘ₗ g).rTensor A
  have hL : Function.Semiconj L ((D : A →ₗ[k] A).lTensor W) D := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul w a => simp [L]
  have hx : ∀ z, x (L z) = B.coord i (g (TensorProduct.rid k W (x.toLinearMap.lTensor W z))) :=
    fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul w a => simp [L, mul_comm]
  have h : L b = 0 := eq_zero_of_iterate hs D ht x fun n ↦ by
    rw [← (hL.iterate_right n).eq, hx]
    have := (Submodule.Quotient.mk_eq_zero (LinearMap.range f)).2 (hb n)
    exact (congrArg (B.coord i) this).trans (map_zero _)
  rw [← h]
  simp only [L, LinearMap.comp_apply, LinearMap.rTensor_comp_apply, LinearEquiv.coe_coe, g]

/-- A function with coefficients in a vector space has them in a subspace if its image in a larger
algebra of functions does. -/
theorem mem_range_of_lTensor {A' : Type*} [CommRing A'] [Algebra k A'] (i : A →ₐ[k] A')
    (hi : Function.Injective i) {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ₗ[k] W) {b : W ⊗[k] A}
    (hb : i.toLinearMap.lTensor W b ∈ LinearMap.range (f.rTensor A')) :
    b ∈ LinearMap.range (f.rTensor A) := by
  have hex := LinearMap.exact_map_mkQ_range f
  have hsurj := Submodule.mkQ_surjective (LinearMap.range f)
  refine (rTensor_exact A hex hsurj b).1 (Module.Flat.lTensor_preserves_injective_linearMap
    (M := W ⧸ LinearMap.range f) i.toLinearMap hi ?_)
  rw [map_zero, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor]
  exact (rTensor_exact A' hex hsurj _).2 hb

end SatakeTheory.CoarseFunctor

end
