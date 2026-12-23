/-
The fundamental cycles of a disjoint union of oriented manifolds.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Manifold.LocalCycle

/-!
# Fundamental cycles of a disjoint union

Every fundamental cycle of a disjoint union of two oriented manifolds is the sum of the images
of a fundamental cycle of the first and of a fundamental cycle of the second; this is the
converse of `Manifold.IsFundamentalCycle.sum`.

A singular simplex of a disjoint union lies in one summand, so a singular chain of `X ⊕ Y` is,
in a unique way, the sum of the image of a chain of `X` and the image of a chain of `Y`.  This
splitting commutes with the boundary, and the two parts of a chain carried by a subset are
carried by its preimages in the summands.

## Main results

* `AlgebraicTopology.exists_singularChainPush_inl_add_inr`: every chain of `X ⊕ Y` splits.
* `AlgebraicTopology.singularChainPush_inl_add_inr_inj`: the splitting is unique.
* `Manifold.IsFundamentalCycle.of_sum_left`, `Manifold.IsFundamentalCycle.of_sum_right`: the
  parts of a fundamental cycle of `M ⊕ M'` are fundamental cycles of `M` and of `M'`.
* `Manifold.IsFundamentalCycle.exists_sum`: every fundamental cycle of `M ⊕ M'` is a sum of
  fundamental cycles of the summands.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace AlgebraicTopology

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every singular chain of a disjoint union is the sum of the image of a chain of the first
summand and the image of a chain of the second. -/
theorem exists_singularChainPush_inl_add_inr (n : ℕ) (c : singularChain (X ⊕ Y) n) :
    ∃ (c₁ : singularChain X n) (c₂ : singularChain Y n),
      c = singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) c₁ +
        singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) c₂ := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by rw [map_zero, map_zero, add_zero]⟩
  | add c d hc hd =>
    obtain ⟨c₁, c₂, rfl⟩ := hc
    obtain ⟨d₁, d₂, rfl⟩ := hd
    exact ⟨c₁ + d₁, c₂ + d₂, by rw [map_add, map_add]; abel⟩
  | single σ a =>
    rcases exists_singularSimplexMap_inl_or_inr n σ with ⟨σ', rfl⟩ | ⟨σ', rfl⟩
    · exact ⟨Finsupp.single σ' a, 0, by rw [singularChainPush_single, map_zero, add_zero]⟩
    · exact ⟨0, Finsupp.single σ' a, by rw [singularChainPush_single, map_zero, zero_add]⟩

/-- The coefficient of a simplex of the first summand in a chain of a disjoint union is its
coefficient in the first part of the chain. -/
theorem singularChainPush_inl_add_inr_apply_inl (n : ℕ) (c₁ : singularChain X n)
    (c₂ : singularChain Y n) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) c₁ +
      singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) c₂)
        (singularSimplexMap n ContinuousMap.sumInl σ) = c₁ σ := by
  have h₁ : singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) c₁
      (singularSimplexMap n ContinuousMap.sumInl σ) = c₁ σ :=
    Finsupp.mapDomain_apply (singularSimplexMap_injective n Sum.inl_injective) c₁ σ
  have h₂ : singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) c₂
      (singularSimplexMap n ContinuousMap.sumInl σ) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨σ', h⟩ => singularSimplexMap_inl_ne_inr n σ σ' h.symm
  rw [Finsupp.add_apply, h₁, h₂, add_zero]

/-- The coefficient of a simplex of the second summand in a chain of a disjoint union is its
coefficient in the second part of the chain. -/
theorem singularChainPush_inl_add_inr_apply_inr (n : ℕ) (c₁ : singularChain X n)
    (c₂ : singularChain Y n) (σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) :
    (singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) c₁ +
      singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) c₂)
        (singularSimplexMap n ContinuousMap.sumInr σ) = c₂ σ := by
  have h₁ : singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) c₁
      (singularSimplexMap n ContinuousMap.sumInr σ) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨σ', h⟩ => singularSimplexMap_inl_ne_inr n σ' σ h
  have h₂ : singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) c₂
      (singularSimplexMap n ContinuousMap.sumInr σ) = c₂ σ :=
    Finsupp.mapDomain_apply (singularSimplexMap_injective n Sum.inr_injective) c₂ σ
  rw [Finsupp.add_apply, h₁, h₂, zero_add]

/-- The splitting of a singular chain of a disjoint union along the two summands is unique. -/
theorem singularChainPush_inl_add_inr_inj (n : ℕ) {c₁ d₁ : singularChain X n}
    {c₂ d₂ : singularChain Y n} :
    singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) c₁ +
        singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) c₂ =
      singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) d₁ +
        singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) d₂ ↔ c₁ = d₁ ∧ c₂ = d₂ := by
  refine ⟨fun h => ⟨Finsupp.ext fun σ => ?_, Finsupp.ext fun σ => ?_⟩, fun h => by rw [h.1, h.2]⟩
  · rw [← singularChainPush_inl_add_inr_apply_inl n c₁ c₂ σ, h,
      singularChainPush_inl_add_inr_apply_inl]
  · rw [← singularChainPush_inl_add_inr_apply_inr n c₁ c₂ σ, h,
      singularChainPush_inl_add_inr_apply_inr]

/-- If a chain of a disjoint union is carried by a subset `T`, its first part is carried by the
preimage of `T` in the first summand. -/
theorem mem_singularChainsIn_preimage_inl {T : Set (X ⊕ Y)} {n : ℕ} {c₁ : singularChain X n}
    {c₂ : singularChain Y n}
    (h : singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) c₁ +
      singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) c₂ ∈
        singularChainsIn (X ⊕ Y) T n) :
    c₁ ∈ singularChainsIn X (Sum.inl ⁻¹' T) n := by
  have hsum : c₁ = ∑ σ ∈ c₁.support, Finsupp.single σ (c₁ σ) := (Finsupp.sum_single c₁).symm
  rw [hsum]
  refine Submodule.sum_mem _ fun σ hσ =>
    single_mem_singularChainsIn_of_forall_mem σ (fun t => ?_) _
  exact (mem_singularChainsIn_iff _).1 h (singularSimplexMap n ContinuousMap.sumInl σ)
    (Finsupp.mem_support_iff.2 (by
      rw [singularChainPush_inl_add_inr_apply_inl]; exact Finsupp.mem_support_iff.1 hσ)) t

/-- If a chain of a disjoint union is carried by a subset `T`, its second part is carried by the
preimage of `T` in the second summand. -/
theorem mem_singularChainsIn_preimage_inr {T : Set (X ⊕ Y)} {n : ℕ} {c₁ : singularChain X n}
    {c₂ : singularChain Y n}
    (h : singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ Y)) c₁ +
      singularChainPush n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) c₂ ∈
        singularChainsIn (X ⊕ Y) T n) :
    c₂ ∈ singularChainsIn Y (Sum.inr ⁻¹' T) n := by
  have hsum : c₂ = ∑ σ ∈ c₂.support, Finsupp.single σ (c₂ σ) := (Finsupp.sum_single c₂).symm
  rw [hsum]
  refine Submodule.sum_mem _ fun σ hσ =>
    single_mem_singularChainsIn_of_forall_mem σ (fun t => ?_) _
  exact (mem_singularChainsIn_iff _).1 h (singularSimplexMap n ContinuousMap.sumInr σ)
    (Finsupp.mem_support_iff.2 (by
      rw [singularChainPush_inl_add_inr_apply_inr]; exact Finsupp.mem_support_iff.1 hσ)) t

end AlgebraicTopology

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M M' : Type} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M']
  [IsManifold I 1 M] [IsManifold I 1 M']

/-- The first part of a fundamental cycle of a disjoint union of two oriented manifolds is a
fundamental cycle of the first manifold. -/
theorem IsFundamentalCycle.of_sum_left {o : Orientation I M} {o' : Orientation I M'} {n : ℕ}
    {z₁ : singularChain M n} {z₂ : singularChain M' n}
    (hz : IsFundamentalCycle (o.sum o')
      (singularChainPush n (ContinuousMap.sumInl : C(M, M ⊕ M')) z₁ +
        singularChainPush n (ContinuousMap.sumInr : C(M', M ⊕ M')) z₂)) :
    IsFundamentalCycle o z₁ := by
  obtain ⟨hn, hb, hloc⟩ := hz
  refine ⟨hn, ?_, fun x hx => ?_⟩
  · rw [map_add, singularChainBoundary_singularChainPush,
      singularChainBoundary_singularChainPush] at hb
    have h := mem_singularChainsIn_preimage_inl hb
    rwa [ModelWithCorners.boundary_disjointUnion, Set.preimage_union,
      Set.preimage_image_eq _ Sum.inl_injective, Set.preimage_inl_image_inr,
      Set.union_empty] at h
  · obtain ⟨a, b, t₀, τ, w, u, c, hab, hbo, ht₀, hsum, hτ, hu, hw⟩ :=
      hloc (Sum.inl x) (ModelWithCorners.interiorPoint_inl x hx)
    rcases exists_singularSimplexMap_inl_or_inr n τ with ⟨τ', rfl⟩ | ⟨τ', rfl⟩
    · obtain ⟨w₁, w₂, rfl⟩ := exists_singularChainPush_inl_add_inr (n + 1) w
      obtain ⟨u₁, u₂, rfl⟩ := exists_singularChainPush_inl_add_inr n u
      refine ⟨a, b, t₀, τ', w₁, u₁, c, hab, hbo, ht₀, ?_, fun t => ?_, ?_, ?_⟩
      · rw [hsum]
        exact extChartAt_inl_apply
      · obtain ⟨h1, h2⟩ := hτ t
        refine ⟨by rw [← extChartAt_inl_target (M' := M')]; exact h1, ?_⟩
        rw [extChartAt_inl_symm] at h2
        exact Sum.inl_injective h2
      · have h := mem_singularChainsIn_preimage_inl hu
        have hset : (Sum.inl ⁻¹' {(Sum.inl x : M ⊕ M')}ᶜ : Set M) = {x}ᶜ := by
          ext y
          simp
        rwa [hset] at h
      · rw [map_add, singularChainBoundary_singularChainPush,
          singularChainBoundary_singularChainPush] at hw
        have h : singularChainPush n (ContinuousMap.sumInl : C(M, M ⊕ M'))
              (singularChainBoundary M (n + 1) w₁) +
            singularChainPush n (ContinuousMap.sumInr : C(M', M ⊕ M'))
              (singularChainBoundary M' (n + 1) w₂) =
            singularChainPush n (ContinuousMap.sumInl : C(M, M ⊕ M'))
              (z₁ - Finsupp.single τ' c - u₁) +
            singularChainPush n (ContinuousMap.sumInr : C(M', M ⊕ M')) (z₂ - u₂) := by
          refine hw.trans ?_
          simp only [map_sub, singularChainPush_single]
          abel
        exact ((singularChainPush_inl_add_inr_inj n).1 h).1
    · exact absurd ((hτ t₀).2.trans (congrFun (extChartAt_inl_symm x) _)) Sum.inr_ne_inl

/-- The second part of a fundamental cycle of a disjoint union of two oriented manifolds is a
fundamental cycle of the second manifold. -/
theorem IsFundamentalCycle.of_sum_right {o : Orientation I M} {o' : Orientation I M'} {n : ℕ}
    {z₁ : singularChain M n} {z₂ : singularChain M' n}
    (hz : IsFundamentalCycle (o.sum o')
      (singularChainPush n (ContinuousMap.sumInl : C(M, M ⊕ M')) z₁ +
        singularChainPush n (ContinuousMap.sumInr : C(M', M ⊕ M')) z₂)) :
    IsFundamentalCycle o' z₂ := by
  obtain ⟨hn, hb, hloc⟩ := hz
  refine ⟨hn, ?_, fun x hx => ?_⟩
  · rw [map_add, singularChainBoundary_singularChainPush,
      singularChainBoundary_singularChainPush] at hb
    have h := mem_singularChainsIn_preimage_inr hb
    rwa [ModelWithCorners.boundary_disjointUnion, Set.preimage_union,
      Set.preimage_image_eq _ Sum.inr_injective, Set.preimage_inr_image_inl,
      Set.empty_union] at h
  · obtain ⟨a, b, t₀, τ, w, u, c, hab, hbo, ht₀, hsum, hτ, hu, hw⟩ :=
      hloc (Sum.inr x) (ModelWithCorners.interiorPoint_inr x hx)
    rcases exists_singularSimplexMap_inl_or_inr n τ with ⟨τ', rfl⟩ | ⟨τ', rfl⟩
    · exact absurd ((hτ t₀).2.trans (congrFun (extChartAt_inr_symm x) _)) Sum.inl_ne_inr
    · obtain ⟨w₁, w₂, rfl⟩ := exists_singularChainPush_inl_add_inr (n + 1) w
      obtain ⟨u₁, u₂, rfl⟩ := exists_singularChainPush_inl_add_inr n u
      refine ⟨a, b, t₀, τ', w₂, u₂, c, hab, hbo, ht₀, ?_, fun t => ?_, ?_, ?_⟩
      · rw [hsum]
        exact extChartAt_inr_apply
      · obtain ⟨h1, h2⟩ := hτ t
        refine ⟨by rw [← extChartAt_inr_target (M := M)]; exact h1, ?_⟩
        rw [extChartAt_inr_symm] at h2
        exact Sum.inr_injective h2
      · have h := mem_singularChainsIn_preimage_inr hu
        have hset : (Sum.inr ⁻¹' {(Sum.inr x : M ⊕ M')}ᶜ : Set M') = {x}ᶜ := by
          ext y
          simp
        rwa [hset] at h
      · rw [map_add, singularChainBoundary_singularChainPush,
          singularChainBoundary_singularChainPush] at hw
        have h : singularChainPush n (ContinuousMap.sumInl : C(M, M ⊕ M'))
              (singularChainBoundary M (n + 1) w₁) +
            singularChainPush n (ContinuousMap.sumInr : C(M', M ⊕ M'))
              (singularChainBoundary M' (n + 1) w₂) =
            singularChainPush n (ContinuousMap.sumInl : C(M, M ⊕ M')) (z₁ - u₁) +
            singularChainPush n (ContinuousMap.sumInr : C(M', M ⊕ M'))
              (z₂ - Finsupp.single τ' c - u₂) := by
          refine hw.trans ?_
          simp only [map_sub, singularChainPush_single]
          abel
        exact ((singularChainPush_inl_add_inr_inj n).1 h).2

/-- **The fundamental cycles of a disjoint union** are the sums of a fundamental cycle of the
first summand and a fundamental cycle of the second. -/
theorem IsFundamentalCycle.exists_sum {o : Orientation I M} {o' : Orientation I M'} {n : ℕ}
    {z : singularChain (M ⊕ M') n} (hz : IsFundamentalCycle (o.sum o') z) :
    ∃ (z₁ : singularChain M n) (z₂ : singularChain M' n),
      IsFundamentalCycle o z₁ ∧ IsFundamentalCycle o' z₂ ∧
      z = singularChainPush n (ContinuousMap.sumInl : C(M, M ⊕ M')) z₁ +
        singularChainPush n (ContinuousMap.sumInr : C(M', M ⊕ M')) z₂ := by
  obtain ⟨z₁, z₂, rfl⟩ := exists_singularChainPush_inl_add_inr n z
  exact ⟨z₁, z₂, hz.of_sum_left, hz.of_sum_right, rfl⟩

end Manifold
