import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.TupleRows
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Tensor products of families of coefficients

A module whose elements are given by families of coefficients in a ring `R` is pure if the elements
of its tensor product with any module are given by families as well.  Functions with coefficients in
a field are pure after base change, and so are the modules that are cut out of them by row-finite
matrices.

## Main definitions

* `SatakeTheory.CoarseFunctor.tensorFamily`: the coefficients of the elements of a tensor product.

## Main results

* `SatakeTheory.CoarseFunctor.injective_tensorFamily_baseChange`: families over a field.
* `SatakeTheory.CoarseFunctor.injective_tensorFamily_of_sum_eq_id`: summands.
* `SatakeTheory.CoarseFunctor.injective_and_range_consCoefficients`: products, one factor at a time.
-/

noncomputable section

open TensorProduct

namespace SatakeTheory.CoarseFunctor

variable {R G F P Q M : Type*} [CommRing R] [AddCommGroup G] [Module R G] [AddCommGroup F]
  [Module R F] [AddCommGroup M] [Module R M]

variable (M) in
/-- The coefficients of the elements of a tensor product. -/
def tensorFamily (γ : G →ₗ[R] P → R) : G ⊗[R] M →ₗ[R] P → M :=
  LinearMap.pi fun p => TensorProduct.lid R M ∘ₗ (LinearMap.proj p ∘ₗ γ).rTensor M

@[simp]
theorem tensorFamily_tmul (γ : G →ₗ[R] P → R) (g : G) (m : M) (p : P) :
    tensorFamily M γ (g ⊗ₜ m) p = γ g p • m :=
  rfl

theorem range_tensorFamily (γ : G →ₗ[R] P → R) : LinearMap.range (tensorFamily M γ) =
    Submodule.span R {f | ∃ e ∈ LinearMap.range γ, ∃ m : M, f = fun p => e p • m} := by
  rw [LinearMap.range_eq_map, ← TensorProduct.span_tmul_eq_top, Submodule.map_span]
  refine congrArg _ (Set.ext fun f => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨g, m, rfl⟩, rfl⟩
    exact ⟨γ g, ⟨g, rfl⟩, m, rfl⟩
  · rintro ⟨_, ⟨g, rfl⟩, m, rfl⟩
    exact ⟨g ⊗ₜ m, ⟨g, m, rfl⟩, rfl⟩

/-- Purity depends on the families only. -/
theorem injective_tensorFamily_of_range_eq {γ : G →ₗ[R] P → R} (hγ : Function.Injective γ)
    {β : F →ₗ[R] P → R} (hβ : Function.Injective β) (h : LinearMap.range γ = LinearMap.range β)
    (hβ' : Function.Injective (tensorFamily M β)) : Function.Injective (tensorFamily M γ) := by
  let E := LinearEquiv.ofInjective γ hγ ≪≫ₗ LinearEquiv.ofEq _ _ h ≪≫ₗ
    (LinearEquiv.ofInjective β hβ).symm
  have hE (g) : β (E g) = γ g :=
    congrArg Subtype.val ((LinearEquiv.ofInjective β hβ).apply_symm_apply _)
  have key : tensorFamily M γ = tensorFamily M β ∘ₗ (E.rTensor M).toLinearMap :=
    TensorProduct.ext' fun g m => funext fun p => by simp [hE]
  rw [key]
  exact hβ'.comp (E.rTensor M).injective

/-- **Products, one factor at a time**, with the first factor pure. -/
theorem injective_and_range_consCoefficients {M' : Type*} [AddCommGroup M'] [Module R M'] {n : ℕ}
    {E : Fin (n + 1) → Submodule R (P → R)} {γ : G →ₗ[R] P → R} (hγ : LinearMap.range γ = E 0)
    (hγ' : Function.Injective (tensorFamily M' γ)) {y : M' →ₗ[R] (Fin n → P) → M}
    (hy : Function.Injective y) (hy' : LinearMap.range y = tupleSpan M fun i => E i.succ) :
    Function.Injective (consCoefficients y ∘ₗ tensorFamily M' γ) ∧
      LinearMap.range (consCoefficients y ∘ₗ tensorFamily M' γ) = tupleSpan M E := by
  refine ⟨(injective_consCoefficients hy).comp hγ', ?_⟩
  rw [LinearMap.range_comp, range_tensorFamily, hγ, map_consCoefficients hy']

/-- **Summands**: a module that is a summand of finitely many copies of a pure one, where the
coefficients are given by row-finite matrices. -/
theorem injective_tensorFamily_of_sum_eq_id {γ : G →ₗ[R] P → R} {β : F →ₗ[R] Q → R}
    (hβ : Function.Injective (tensorFamily M β)) {ι : Type*} [Fintype ι] {φ : ι → G →ₗ[R] F}
    {ψ : ι → F →ₗ[R] G} (h : ∑ a, ψ a ∘ₗ φ a = LinearMap.id) {r : ι → Q → P →₀ R}
    (hr : ∀ a g, β (φ a g) = rowMap R (r a) (γ g)) : Function.Injective (tensorFamily M γ) := by
  have key (a) (z : G ⊗[R] M) :
      tensorFamily M β ((φ a).rTensor M z) = rowMap M (r a) (tensorFamily M γ z) := by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul g m =>
      funext q
      rw [LinearMap.rTensor_tmul, tensorFamily_tmul, hr]
      exact (((LinearMap.toSpanSingleton R M m).map_finsupp_linearCombination (r a q)))
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have hz' (a) : (φ a).rTensor M z = 0 := hβ (by rw [key, hz, map_zero, map_zero])
  have h' : (∑ a, ψ a ∘ₗ φ a).rTensor M = ∑ a, (ψ a).rTensor M ∘ₗ (φ a).rTensor M := by
    rw [← LinearMap.coe_rTensorHom, map_sum]
    simp [LinearMap.rTensor_comp]
  have := LinearMap.congr_fun h' z
  simpa [h, hz'] using this

variable {k A : Type*} [Field k] [Algebra k R] [AddCommGroup A] [Module k A]

/-- **Families over a field** stay pure after base change. -/
theorem injective_tensorFamily_baseChange {e : A →ₗ[k] Q → k} (he : Function.Injective e)
    {β : R ⊗[k] A →ₗ[R] Q → R} (hβ : ∀ r a q, β (r ⊗ₜ a) q = e a q • r) :
    Function.Injective (tensorFamily M β) := by
  classical
  let _ : Module k M := Module.compHom M (algebraMap k R)
  have : IsScalarTower k R M := .of_algebraMap_smul fun _ _ => rfl
  let b := Module.Basis.ofVectorSpace k M
  let E := TensorProduct.comm R (R ⊗[k] A) M ≪≫ₗ
    AlgebraTensorModule.cancelBaseChange k R R M A
  have key (z : (R ⊗[k] A) ⊗[R] M) (q i) :
      b.repr (tensorFamily M β z q) i = e (TensorProduct.equivFinsuppOfBasisLeft b (E z) i) q := by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, Pi.add_apply, Finsupp.add_apply, hx, hy]
    | tmul g m =>
      induction g with
      | zero => simp
      | add x y hx hy =>
        simp only [add_tmul, map_add, Pi.add_apply, Finsupp.add_apply, hx, hy]
      | tmul r a =>
        simp [E, hβ, mul_comm]
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  refine E.injective ((TensorProduct.equivFinsuppOfBasisLeft b).injective ?_)
  rw [map_zero, map_zero]
  refine Finsupp.ext fun i => he (funext fun q => ?_)
  rw [← key, hz]
  simp

end SatakeTheory.CoarseFunctor
