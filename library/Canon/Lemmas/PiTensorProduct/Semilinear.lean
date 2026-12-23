/-
The tensor product of a family of semilinear maps; spanning families of pure tensors.
-/
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Tensor products of semilinear maps

For a ring endomorphism `σ` of a commutative ring `R` and maps `g i : s i →ₛₗ[σ] t i`, the map
`PiTensorProduct.mapSemilinear σ g : (⨂[R] i, s i) →ₛₗ[σ] ⨂[R] i, t i` sends a pure tensor
`⨂ₜ i, x i` to `⨂ₜ i, g i (x i)`.  For `σ = id` this is `PiTensorProduct.map`.

If every member of a finite family of modules is spanned by a family of vectors, the tensor
product of the family is spanned by the pure tensors of these vectors
(`PiTensorProduct.span_range_tprod_of_span`).
-/

open scoped TensorProduct

namespace PiTensorProduct

section Semilinear

variable {ι : Type*} {R : Type*} [CommSemiring R] (σ : R →+* R)
  {s : ι → Type*} [∀ i, AddCommMonoid (s i)] [∀ i, Module R (s i)]
  {t : ι → Type*} [∀ i, AddCommMonoid (t i)] [∀ i, Module R (t i)]
  (g : ∀ i, s i →ₛₗ[σ] t i)

/-- The tensor product of a family of `σ`-semilinear maps, as an additive map: the pure tensor
`⨂ₜ i, x i` with coefficient `r` is sent to `σ r • ⨂ₜ i, g i (x i)`. -/
noncomputable def mapSemilinearAddHom : (⨂[R] i, s i) →+ ⨂[R] i, t i :=
  liftAddHom (fun p : R × ∀ i, s i => σ p.1 • ⨂ₜ[R] i, g i (p.2 i))
    (fun r f i hf => by
      have h : g i (f i) = 0 := by rw [hf, map_zero]
      change σ r • (tprod R fun j => g j (f j)) = 0
      rw [(tprod R).map_coord_zero i h, smul_zero])
    (fun f => by
      change σ 0 • (tprod R fun j => g j (f j)) = 0
      rw [map_zero, zero_smul])
    (fun r f i m₁ m₂ => by
      have h : ∀ m : s i, (fun j => g j (Function.update f i m j)) =
          Function.update (fun j => g j (f j)) i (g i m) := fun m =>
        funext fun j => Function.apply_update (fun k => g k) f i m j
      change σ r • tprod R (fun j => g j (Function.update f i m₁ j)) +
          σ r • tprod R (fun j => g j (Function.update f i m₂ j)) =
        σ r • tprod R (fun j => g j (Function.update f i (m₁ + m₂) j))
      rw [h, h, h, ← smul_add, map_add, MultilinearMap.map_update_add])
    (fun r r' f => by
      change σ r • (tprod R fun j => g j (f j)) + σ r' • (tprod R fun j => g j (f j)) =
        σ (r + r') • (tprod R fun j => g j (f j))
      rw [map_add, add_smul])
    (fun r f i r' => by
      have h : (fun j => g j (Function.update f i (r' • f i) j)) =
          Function.update (fun j => g j (f j)) i (σ r' • g i (f i)) := by
        funext j
        rw [Function.apply_update (fun k => g k) f i (r' • f i) j, LinearMap.map_smulₛₗ]
      change σ r • tprod R (fun j => g j (Function.update f i (r' • f i) j)) =
        σ (r' * r) • (tprod R fun j => g j (f j))
      rw [h, MultilinearMap.map_update_smul, Function.update_eq_self, smul_smul, map_mul,
        mul_comm])

/-- The value of the tensor product of semilinear maps on a pure tensor with a coefficient. -/
theorem mapSemilinearAddHom_tprodCoeff (r : R) (f : ∀ i, s i) :
    mapSemilinearAddHom σ g (tprodCoeff R r f) = σ r • ⨂ₜ[R] i, g i (f i) :=
  rfl

/-- The tensor product of a family of `σ`-semilinear maps `g i : s i →ₛₗ[σ] t i`: the
`σ`-semilinear map `(⨂[R] i, s i) →ₛₗ[σ] ⨂[R] i, t i` with `⨂ₜ i, x i ↦ ⨂ₜ i, g i (x i)`. -/
noncomputable def mapSemilinear : (⨂[R] i, s i) →ₛₗ[σ] ⨂[R] i, t i where
  toFun := mapSemilinearAddHom σ g
  map_add' := map_add _
  map_smul' a z := by
    induction z using PiTensorProduct.induction_on' with
    | tprodCoeff r f =>
      rw [smul_tprodCoeff', mapSemilinearAddHom_tprodCoeff, mapSemilinearAddHom_tprodCoeff,
        smul_eq_mul, map_mul, mul_smul]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- The tensor product of semilinear maps sends `⨂ₜ i, x i` to `⨂ₜ i, g i (x i)`. -/
theorem mapSemilinear_tprod (f : ∀ i, s i) :
    mapSemilinear σ g (⨂ₜ[R] i, f i) = ⨂ₜ[R] i, g i (f i) := by
  rw [tprod_eq_tprodCoeff_one]
  change mapSemilinearAddHom σ g (tprodCoeff R 1 f) = _
  rw [mapSemilinearAddHom_tprodCoeff, map_one, one_smul]

end Semilinear

section Span

variable {ι : Type*} [Fintype ι] {R : Type*} [CommSemiring R] {s : ι → Type*}
  [∀ i, AddCommMonoid (s i)] [∀ i, Module R (s i)]

/-- Pure tensors of members of spanning families span the tensor product. -/
theorem span_range_tprod_of_span {κ : ι → Type*} (e : ∀ i, κ i → s i)
    (he : ∀ i, Submodule.span R (Set.range (e i)) = ⊤) :
    Submodule.span R (Set.range fun J : ∀ i, κ i => tprod R fun i => e i (J i)) = ⊤ := by
  classical
  have key : ∀ (t : Finset ι) (x : ∀ i, s i), (∀ i, i ∉ t → x i ∈ Set.range (e i)) →
      tprod R x ∈ Submodule.span R (Set.range fun J : ∀ i, κ i => tprod R fun i => e i (J i)) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro x hx
      choose J hJ using fun i => hx i (Finset.notMem_empty i)
      exact Submodule.subset_span ⟨J, congrArg (tprod R) (funext hJ)⟩
    | insert a t ha ih =>
      intro x hx
      have hP : ∀ v ∈ Submodule.span R (Set.range (e a)), tprod R (Function.update x a v) ∈
          Submodule.span R (Set.range fun J : ∀ i, κ i => tprod R fun i => e i (J i)) := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem v hv =>
          refine ih _ fun i hi => ?_
          by_cases hia : i = a
          · subst hia
            rw [Function.update_self]
            exact hv
          · rw [Function.update_of_ne hia]
            exact hx i fun h => (Finset.mem_insert.mp h).elim hia hi
        | zero =>
          rw [MultilinearMap.map_update_zero]
          exact Submodule.zero_mem _
        | add v w _ _ hv hw =>
          rw [MultilinearMap.map_update_add]
          exact Submodule.add_mem _ hv hw
        | smul c v _ hv =>
          rw [MultilinearMap.map_update_smul]
          exact Submodule.smul_mem _ c hv
      have h1 := hP (x a) (by rw [he a]; exact Submodule.mem_top)
      rwa [Function.update_eq_self] at h1
  rw [eq_top_iff, ← span_tprod_eq_top]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  exact key Finset.univ x fun i hi => absurd (Finset.mem_univ i) hi

end Span

end PiTensorProduct
