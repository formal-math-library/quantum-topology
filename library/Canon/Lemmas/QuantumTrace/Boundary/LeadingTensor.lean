/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Boundary.Leading

/-!
# Leading terms with coefficients in a module

The criterion of the leading terms (`LinearMap.injective_of_leading_of_mem`) shows more than
injectivity: a linear map `T` with pairwise different leading terms on a spanning family stays
injective after the tensor product with any module `L`.  Indeed an element of `M ⊗ L` is a sum
of tensors `x i ⊗ l i` over the spanning family, and a functional `φ` of the target, extended to
`φ ⊗ id : N ⊗ L → L`, reads off the coefficient `l i` of the largest leading term up to a unit.

For the triangular decomposition `ρ` of a triangulated surface this gives: if the classes of
plus normal tangles of pairwise different types span the stated skein module, then `ρ ⊗ id_L`
is injective for every module `L`.  This is what the splitting theorem needs for a surface of
which only some components are triangulated, `L` being the stated skein module of the rest.

## Main statements

* `LinearMap.rTensor_injective_of_leading_of_mem`: the criterion of the leading terms, with
  coefficients in a module.
* `LinearMap.rTensor_injective_of_comp_eq`: injectivity after the tensor product with a module
  passes through a commutative square with two linear equivalences.
* `Skein.IsTriangularDecomposition.rTensor_injective_of_span_isPlusNormal`: the injectivity
  criterion for the triangular decomposition, with coefficients in a module.
-/

open scoped Manifold ContDiff TensorProduct
open Surface

noncomputable section

universe u v t

/-- **The criterion of the leading terms, with coefficients in a module.**  Let the linear map
`T` have pairwise different leading terms on a spanning family `x`, read through linear
functionals `φ l` of its target as in `LinearMap.injective_of_leading_of_mem`.  Then for every
module `L` the map `T ⊗ id_L` is injective. -/
theorem LinearMap.rTensor_injective_of_leading_of_mem {R M N Λ ι Γ : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [PartialOrder Γ]
    (L : Type*) [AddCommGroup L] [Module R L]
    (φ : Λ → N →ₗ[R] R) (D : Λ → Γ) (V : Set Λ) (T : M →ₗ[R] N) (x : ι → M) (k : ι → Λ)
    (hk : Function.Injective k) (hV : ∀ i, k i ∈ V)
    (hspan : Submodule.span R (Set.range x) = ⊤)
    (hlead : ∀ i, IsUnit (φ (k i) (T (x i))))
    (hlow : ∀ i, ∀ l ∈ V, φ l (T (x i)) ≠ 0 → l = k i ∨ D l < D (k i)) :
    Function.Injective (T.rTensor L) := by
  classical
  -- every tensor is a sum of tensors `x i ⊗ c i`
  have hrep : ∀ y : M ⊗[R] L, ∃ c : ι →₀ L, y = c.sum fun i l => x i ⊗ₜ[R] l := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul m l =>
      have hm : m ∈ Submodule.span R (Set.range x) := hspan ▸ Submodule.mem_top
      obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hm
      refine ⟨a.mapRange (· • l) (zero_smul R l), ?_⟩
      rw [Finsupp.sum_mapRange_index fun i => by simp, Finsupp.sum, TensorProduct.sum_tmul,
        Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ => TensorProduct.smul_tmul _ _ _
    | add y y' hy hy' =>
      obtain ⟨c, rfl⟩ := hy
      obtain ⟨c', rfl⟩ := hy'
      exact ⟨c + c', (Finsupp.sum_add_index' (fun i => by simp)
        fun i l l' => TensorProduct.tmul_add _ _ _).symm⟩
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨c, rfl⟩ := hrep y
  suffices hc : c = 0 by simp [hc]
  by_contra hc
  have hs : c.support.Nonempty := Finsupp.support_nonempty_iff.2 hc
  obtain ⟨m, hm, hmax⟩ := (c.support.image fun i => D (k i)).exists_maximal (hs.image _)
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hm
  -- the functional `φ (k i₀)` with coefficients in `L`
  set ψ : N ⊗[R] L →ₗ[R] L :=
    (TensorProduct.lid R L).toLinearMap ∘ₗ (φ (k i₀)).rTensor L with hψ
  have hsum : ψ (T.rTensor L (c.sum fun i l => x i ⊗ₜ[R] l)) =
      ∑ i ∈ c.support, φ (k i₀) (T (x i)) • c i := by
    rw [Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.rTensor_tmul, hψ, LinearMap.comp_apply, LinearMap.rTensor_tmul]
    exact TensorProduct.lid_tmul _ _
  have hzero : ∀ i ∈ c.support, i ≠ i₀ → φ (k i₀) (T (x i)) • c i = 0 := by
    intro i hi hne
    by_contra h
    have h' : φ (k i₀) (T (x i)) ≠ 0 := fun h0 => h (by rw [h0, zero_smul])
    rcases hlow i _ (hV i₀) h' with heq | hlt
    · exact hne (hk heq).symm
    · exact absurd (hmax (Finset.mem_image_of_mem _ hi) hlt.le) (not_le_of_gt hlt)
  rw [hy, map_zero, Finset.sum_eq_single_of_mem i₀ hi₀ hzero] at hsum
  exact Finsupp.mem_support_iff.1 hi₀ ((hlead i₀).smul_eq_zero.1 hsum.symm)

/-- **Injectivity with coefficients passes through a commutative square.**  If
`T₂ ∘ J = Λ ∘ T₁` for linear equivalences `J` and `Λ`, and `T₁ ⊗ id_L` is injective, then
`T₂ ⊗ id_L` is injective. -/
theorem LinearMap.rTensor_injective_of_comp_eq {R M₁ M₂ N₁ N₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₁]
    [Module R N₁] [AddCommGroup N₂] [Module R N₂] (L : Type*) [AddCommGroup L] [Module R L]
    (J : M₁ ≃ₗ[R] M₂) (Λ : N₁ ≃ₗ[R] N₂) {T₁ : M₁ →ₗ[R] N₁} {T₂ : M₂ →ₗ[R] N₂}
    (h : T₂ ∘ₗ J.toLinearMap = Λ.toLinearMap ∘ₗ T₁)
    (hinj : Function.Injective (T₁.rTensor L)) : Function.Injective (T₂.rTensor L) := by
  have h2 : T₂.rTensor L ∘ₗ (J.rTensor L).toLinearMap =
      (Λ.rTensor L).toLinearMap ∘ₗ T₁.rTensor L := by
    have h3 := congrArg (LinearMap.rTensor L) h
    rwa [LinearMap.rTensor_comp, LinearMap.rTensor_comp] at h3
  intro y y' hyy'
  obtain ⟨z, rfl⟩ := (J.rTensor L).surjective y
  obtain ⟨z', rfl⟩ := (J.rTensor L).surjective y'
  have h4 : Λ.rTensor L (T₁.rTensor L z) = Λ.rTensor L (T₁.rTensor L z') :=
    (LinearMap.congr_fun h2 z).symm.trans (hyy'.trans (LinearMap.congr_fun h2 z'))
  rw [hinj ((Λ.rTensor L).injective h4)]

namespace Skein

variable {R : Type*} [CommRing R] {S : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {F : Type v} {E : Type t} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E}

/-- **Injectivity of the triangular decomposition with coefficients in a module.**  Let `ρ` be
the triangular decomposition of the stated skein algebra of a surface for a triangulation, with
the faces read on the model triangle.  If the classes of a family of plus normal stated tangles
of pairwise different types span the stated skein module, then `ρ ⊗ id_L` is injective for
every module `L` over the ground ring. -/
theorem IsTriangularDecomposition.rTensor_injective_of_span_isPlusNormal [Fintype F] {w : Rˣ}
    {ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hρ : IsTriangularDecomposition lam ModelTriangle.triangulation.{u} ρ)
    {χ : F → ModelTriangle.{u} → S} (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    {ι : Type*} (x : ι → StatedSurfaceTangle (𝓡∂ 2) S) (ν : ι → E → ℕ × ℕ)
    (hν : Function.Injective ν) (hx : ∀ i, IsPlusNormal lam χ (x i) (ν i))
    (hspan : Submodule.span R (Set.range fun i => StatedSkein.mk o R w⁻¹ (x i)) = ⊤)
    (L : Type*) [AddCommGroup L] [Module R L] :
    Function.Injective (ρ.toLinearMap.rTensor L) := by
  obtain ⟨φ, -, hmem⟩ := hρ.exists_leadingCoord hχ
  exact LinearMap.rTensor_injective_of_leading_of_mem L
    (fun l : F → (((Fin 3 → ℤ) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) ×
      ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))) × ((ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) =>
        tprodForm fun f => φ (l f))
    (fun l f => (l f).1.1.1)
    {l | ∀ f i, ¬ lam.IsBoundaryEdge (lam.side f i) →
      ∃ p : ℕ, sideIndex (l f) i = Sum.inl (0, p, 0)}
    ρ.toLinearMap (fun i => StatedSkein.mk o R w⁻¹ (x i)) (fun i => leadIndex lam (ν i))
    (fun i i' h => hν (leadIndex_injective h))
    (fun i f e hb => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hinner⟩ := hx i
      exact ⟨(ν i (lam.side f e)).1, by rw [sideIndex_leadIndex, hinner _ hb]⟩)
    hspan (fun i => (hmem _ _ (hx i)).1) fun i => (hmem _ _ (hx i)).2

end Skein
