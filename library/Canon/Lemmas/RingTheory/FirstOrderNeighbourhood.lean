import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# First-order neighbourhoods of points

An algebra of finite type over a field `k` is onto the square-zero extension of `k` by its cotangent
space at a point, and this is the largest one.

## Main results

* `TrivSqZeroExt.exists_surjective`: the first-order neighbourhood of a point.
* `TrivSqZeroExt.finrank_le_finrank_cotangent`: it is the largest.
* `TensorProduct.exists_surjective_rTensor_eq_zero`: a tensor vanishes in a quotient of small
  codimension.
-/

noncomputable section

open Module TensorProduct

universe u

variable {k R N : Type u} [Field k] [CommRing R] [Algebra k R] [AddCommGroup N] [Module k N]
  [Module kᵐᵒᵖ N] [IsCentralScalar k N] {x : R →ₐ[k] k}

/-- The cotangent space of an algebra of finite type at a point is finite-dimensional. -/
theorem Algebra.FiniteType.finite_cotangent [Algebra.FiniteType k R] (x : R →ₐ[k] k) :
    Module.Finite k (RingHom.ker x).Cotangent := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : Module.Finite k (R ⧸ RingHom.ker x) :=
    .of_surjective (Algebra.linearMap k (R ⧸ RingHom.ker x)) fun q ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨x r, (Ideal.Quotient.eq (x := algebraMap k R (x r))).2 (by simp [RingHom.mem_ker])⟩
  have : IsScalarTower k (R ⧸ RingHom.ker x) (RingHom.ker x).Cotangent :=
    .of_algebraMap_smul fun t c ↦ algebraMap_smul R t c
  have : Module.Finite R (RingHom.ker x).Cotangent :=
    .of_surjective _ (RingHom.ker x).toCotangent_surjective
  have : Module.Finite (R ⧸ RingHom.ker x) (RingHom.ker x).Cotangent :=
    .of_restrictScalars_finite R _ _
  exact .trans (R ⧸ RingHom.ker x) _

namespace TrivSqZeroExt

/-- A linear map on the functions that vanish at a point which is zero on their products is a map
to a square-zero extension. -/
theorem exists_algHom (q : RingHom.ker x →ₗ[k] N) (hq : ∀ a b : RingHom.ker x, q (a * b) = 0) :
    ∃ f : R →ₐ[k] TrivSqZeroExt k N, (fstHom k k N).comp f = x ∧
      ∀ a : RingHom.ker x, f a = inr (q a) := by
  let p : R →ₗ[k] RingHom.ker x := (LinearMap.id - Algebra.linearMap k R ∘ₗ
    x.toLinearMap).codRestrict ((RingHom.ker x).restrictScalars k) fun r ↦ by simp [RingHom.mem_ker]
  have hp (r : R) : (p r : R) = r - algebraMap k R (x r) := rfl
  have hpa (a : RingHom.ker x) : p a = a := Subtype.ext (by simp [hp, show x a = 0 from a.2])
  have hpq (r s : R) : q (p (r * s)) = x r • q (p s) + x s • q (p r) := by
    have : p (r * s) = x r • p s + x s • p r + p r * p s := Subtype.ext (by
      simp only [hp, Submodule.coe_add, Submodule.coe_smul_of_tower, map_mul, Algebra.smul_def,
        MulMemClass.coe_mul]
      ring)
    rw [this, map_add, map_add, hq, add_zero, map_smul, map_smul]
  have h1 : q (p 1) = 0 := by simpa using hpq 1 1
  refine ⟨AlgHom.ofLinearMap ((inlAlgHom k k N).toLinearMap ∘ₗ x.toLinearMap +
    (inrHom k N).restrictScalars k ∘ₗ q ∘ₗ p) ?_ ?_, ?_, ?_⟩
  · ext <;> simp [h1]
  · intro r s
    ext <;> simp [hpq]
  · ext r
    simp
  · intro a
    ext <;> simp [hpa, show x a = 0 from a.2]

/-- An algebra of finite type is onto the first-order neighbourhood of a point. -/
theorem exists_surjective [Algebra.FiniteType k R] (x : R →ₐ[k] k) :
    ∃ f : R →ₐ[k] TrivSqZeroExt k (Fin (finrank k (RingHom.ker x).Cotangent) → k),
      (fstHom k k _).comp f = x ∧ Function.Surjective f := by
  have := Algebra.FiniteType.finite_cotangent x
  let e := (finBasis k (RingHom.ker x).Cotangent).equivFun
  obtain ⟨f, hf, hfe⟩ := exists_algHom (x := x)
    (e.toLinearMap ∘ₗ (RingHom.ker x).toCotangent.restrictScalars k) fun a b ↦ by
      have : (RingHom.ker x).toCotangent (a * b) = 0 := (Ideal.toCotangent_eq_zero _ _).2
        (by rw [sq]; exact Ideal.mul_mem_mul a.2 b.2)
      simp [this]
  refine ⟨f, hf, fun z ↦ ?_⟩
  obtain ⟨c, hc⟩ := e.surjective z.snd
  obtain ⟨a, rfl⟩ := (RingHom.ker x).toCotangent_surjective c
  refine ⟨algebraMap k R z.fst + a, ?_⟩
  rw [map_add, hfe, f.commutes]
  ext <;> simp [hc, algebraMap_eq_inl]

/-- The dimension of a first-order neighbourhood is at most that of the cotangent space. -/
theorem finrank_le_finrank_cotangent [Algebra.FiniteType k R] {f : R →ₐ[k] TrivSqZeroExt k N}
    (hf : Function.Surjective f) (hx : (fstHom k k N).comp f = x) :
    finrank k N ≤ finrank k (RingHom.ker x).Cotangent := by
  have := Algebra.FiniteType.finite_cotangent x
  let g : RingHom.ker x →ₗ[k] N := (sndHom k N).restrictScalars k ∘ₗ f.toLinearMap ∘ₗ
    ((RingHom.ker x).restrictScalars k).subtype
  have hg : Function.Surjective g := fun n ↦ by
    obtain ⟨r, hr⟩ := hf (inr n)
    exact ⟨⟨r, by simp [RingHom.mem_ker, ← hx, hr]⟩, congrArg snd hr⟩
  obtain ⟨σ, hσ⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg)
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (RingHom.ker x).toCotangent.restrictScalars k ∘ₗ σ)
    ((injective_iff_map_eq_zero _).2 fun n hn ↦ ?_)
  have h₁ : f (σ n) ∈ RingHom.ker (fstHom k k N).toRingHom ^ 2 :=
    Ideal.le_comap_pow f 2 (Ideal.pow_right_mono (fun a ha ↦ (DFunLike.congr_fun hx a).trans ha) 2
      ((Ideal.toCotangent_eq_zero _ _).1 hn))
  rw [show RingHom.ker (fstHom k k N).toRingHom ^ 2 = ⊥ from kerIdeal_sq k N] at h₁
  exact (LinearMap.congr_fun hσ n).symm.trans (congrArg snd h₁)

end TrivSqZeroExt

/-- A tensor vanishes in a quotient of small codimension. -/
theorem TensorProduct.exists_surjective_rTensor_eq_zero {M Q : Type u} [AddCommGroup M] [Module k M]
    [Module.Finite k M] [AddCommGroup Q] [Module k Q] [Module.Finite k Q] (t : M ⊗[k] Q) :
    ∃ (e : ℕ) (φ : M →ₗ[k] (Fin e → k)), Function.Surjective φ ∧ φ.rTensor Q t = 0 ∧
      finrank k M ≤ e + finrank k Q := by
  obtain ⟨m, rfl⟩ := TensorProduct.eq_repr_basis_right (finBasis k Q) t
  let W := Submodule.span k (Set.range m)
  refine ⟨finrank k (M ⧸ W), (finBasis k (M ⧸ W)).equivFun.toLinearMap ∘ₗ W.mkQ,
    (finBasis k (M ⧸ W)).equivFun.surjective.comp W.mkQ_surjective, ?_, ?_⟩
  · rw [map_finsuppSum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have : W.mkQ (m i) = 0 := (Submodule.Quotient.mk_eq_zero W).2 (Submodule.subset_span ⟨i, rfl⟩)
    simp [this]
  · rw [← W.finrank_quotient_add_finrank]
    exact Nat.add_le_add_left ((finrank_range_le_card m).trans_eq (Fintype.card_fin _)) _
