/-
Maps of products of vector spaces along a bijection of the factors.
-/
import Canon.Lemmas.PiTensorProduct.PairValue

/-!
# Maps of products along a bijection of the factors

Linear maps between the factors of two products, numbered by two types with a bijection between
them, give a linear map of the products.

## Main definitions

* `PiTensorProduct.mapAlong`: the map.

## Main results

* `PiTensorProduct.dualDistrib_mapAlong`: its pairings with products of functionals.
-/

universe w v v'

namespace PiTensorProduct

open Module
open scoped TensorProduct

variable {k : Type w} [Field k] {ι κ : Type*} {V : ι → Type v} [∀ i, AddCommGroup (V i)]
  [∀ i, Module k (V i)] {V' : κ → Type v'} [∀ i, AddCommGroup (V' i)] [∀ i, Module k (V' i)]
  (σ : ι ≃ κ) (U : ∀ i, V i →ₗ[k] V' (σ i))

/-- The product of linear maps between the factors of two products that correspond under a
bijection. -/
noncomputable def mapAlong : (⨂[k] i, V i) →ₗ[k] ⨂[k] i, V' i :=
  (reindex k V' σ.symm).symm.toLinearMap ∘ₗ map U

/-- The map on a product of vectors. -/
theorem mapAlong_tprod {u : ∀ i, V i} {u' : ∀ i, V' i} (h : ∀ i, u' (σ i) = U i (u i)) :
    mapAlong σ U (⨂ₜ[k] i, u i) = ⨂ₜ[k] i, u' i := by
  refine ((reindex k V' σ.symm).symm_apply_eq).2 ?_
  rw [map_tprod]
  refine Eq.trans ?_ (reindex_tprod (R := k) (s := V') σ.symm u').symm
  exact congrArg (tprod k) (funext fun i => (h i).symm)

/-- Every family over `ι` with values in the factors `V' (σ i)` comes from a family over `κ`. -/
theorem exists_apply_eq {κ : Type*} {ι : Type*} (σ : ι ≃ κ) {P : κ → Type*} (f : ∀ i, P (σ i)) :
    ∃ g : ∀ i, P i, ∀ i, g (σ i) = f i :=
  ⟨Equiv.piCongrLeft P σ f, fun i => Equiv.piCongrLeft_apply_apply P σ f i⟩

/-- The pairings of the map with products of functionals. -/
theorem dualDistrib_mapAlong [Finite ι] [Finite κ] {φ : ∀ i, Dual k (V i)} {φ' : ∀ i, Dual k (V' i)}
    (h : ∀ i u, φ i u = φ' (σ i) (U i u)) (z : ⨂[k] i, V i) :
    dualDistrib (⨂ₜ[k] i, φ' i) (mapAlong σ U z) = dualDistrib (⨂ₜ[k] i, φ i) z := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    obtain ⟨u', hu'⟩ := exists_apply_eq σ fun i => U i (u i)
    rw [map_smul, map_smul, map_smul, mapAlong_tprod σ U hu', dualDistrib_apply, dualDistrib_apply]
    refine congrArg _ (Fintype.prod_equiv σ _ _ fun i => ?_).symm
    rw [h, hu']
  | add z z' hz hz' => simp only [map_add, hz, hz']

end PiTensorProduct
