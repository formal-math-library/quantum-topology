/-
A cochain that is a cocycle on small simplices extends to a cocycle.
-/
import Canon.AlgebraicTopology.RelativeSum
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.SingularHomology.SubdivisionCarried

/-!
# Cocycles from cochains on small simplices

Let the interiors of the members of `𝒰` cover a space.  A cochain whose coboundary vanishes on
the small simplices agrees on them with a cocycle, and this cocycle vanishes on the simplices in
every subset on whose small simplices the cochain vanishes.  The cocycle is the cochain composed
with the chain map `1 - ∂ D - D ∂` onto small chains.

## Main result

* `AlgebraicTopology.exists_cocycle_eq_on_small`
-/

open CategoryTheory Simplicial Opposite SingularSubdivision

universe u v w

noncomputable section

namespace AlgebraicTopology

variable {W : Type u} [TopologicalSpace W] {R : Type w} [CommRing R] {A : Type v}
  [AddCommGroup A] [Module R A] {𝒰 : Set (Set W)}

/-- The first correction `ψ - δψ ∘ D` of a cochain whose coboundary vanishes on small simplices
is a cocycle. -/
theorem singularCoboundary_sub_cochainComp_singHop (h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ) {k : ℕ}
    {ψ : singularCochain W A k} (hψ : IsVanishingOnSmall 𝒰 (singularCoboundary R W A k ψ)) :
    singularCoboundary R W A k (ψ - cochainComp (singularCoboundary R W A k ψ)
      (singHop (X := TopCat.of W) 𝒰 k)) = 0 := by
  funext τ
  let c : singularChain W (k + 1) := Finsupp.single τ 1
  let b : singularChain W (k + 1) :=
    singularChainBoundary W (k + 1 + 1) (singHop (X := TopCat.of W) 𝒰 (k + 1) c)
  let v : singularChain W (k + 1) :=
    singHop (X := TopCat.of W) 𝒰 k (singularChainBoundary W (k + 1) c)
  have hsmall : Finsupp.linearCombination ℤ (singularCoboundary R W A k ψ) (c - b - v) = 0 := by
    refine hψ.linearCombination_eq_zero fun ρ hρ => ?_
    obtain ⟨V, hV, hρV⟩ := exists_mem_of_mem_support_sub_singHop h𝒰 rfl rfl hρ
    exact ⟨V, hV, Set.range_subset_iff.2 hρV⟩
  have hd : Finsupp.linearCombination ℤ (singularCoboundary R W A k ψ) b = 0 := by
    simp only [b]
    rw [← linearCombination_singularCoboundary_eq (R := R), singularCoboundary_singularCoboundary,
      Finsupp.linearCombination_zero, LinearMap.zero_apply]
  have hc : Finsupp.linearCombination ℤ (singularCoboundary R W A k ψ) c =
      singularCoboundary R W A k ψ τ := by
    simp only [c, Finsupp.linearCombination_single, one_smul]
  rw [map_sub, map_sub, hd, sub_zero, hc] at hsmall
  rw [map_sub, Pi.sub_apply,
    singularCoboundary_apply_eq_linearCombination (R := R) k (cochainComp _ _),
    linearCombination_cochainComp, Pi.zero_apply]
  exact hsmall

/-- **A cochain that is a cocycle on small simplices agrees on them with a cocycle.**  The
cocycle vanishes on the simplices in each subset on whose small simplices the cochain
vanishes. -/
theorem exists_cocycle_eq_on_small (h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ) {k : ℕ}
    {ψ : singularCochain W A k} (hψ : IsVanishingOnSmall 𝒰 (singularCoboundary R W A k ψ)) :
    ∃ φ : singularCochain W A k, singularCoboundary R W A k φ = 0 ∧
      (∀ σ, (∃ V ∈ 𝒰, ∀ t, SingularSimplex.toMap σ t ∈ V) → φ σ = ψ σ) ∧
      ∀ S : Set W, (∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ S) →
          (∃ V ∈ 𝒰, ∀ t, SingularSimplex.toMap σ t ∈ V) → ψ σ = 0) →
        ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ S) → φ σ = 0 := by
  have hzero : ∀ (n : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌),
      (∃ V ∈ 𝒰, ∀ t, SingularSimplex.toMap σ t ∈ V) →
        singHop (X := TopCat.of W) 𝒰 n (Finsupp.single σ 1) = 0 := fun n σ hσ => by
    obtain ⟨V, hV, hσV⟩ := hσ
    apply (chainEquiv (TopCat.of W) (n + 1)).injective
    rw [chainEquiv_singHop, chainEquiv_single, map_zero]
    exact hop_single_of_isSmall ⟨V, hV, Set.range_subset_iff.2 hσV⟩
  -- a chain of small simplices in `S`
  have hval : ∀ {S : Set W}, (∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ S) →
      (∃ V ∈ 𝒰, ∀ t, SingularSimplex.toMap σ t ∈ V) → ψ σ = 0) →
      ∀ c : singularChain W k, c ∈ singularChainsIn W S k →
        SmallSupp 𝒰 (chainEquiv (TopCat.of W) k c) → Finsupp.linearCombination ℤ ψ c = 0 := by
    intro S hS c hc hsm
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    obtain ⟨V, hV, hρV⟩ := hsm _ ((mem_support_chainEquiv (TopCat.of W) k c ρ).1 hρ)
    rw [hS ρ ((mem_singularChainsIn_iff c).1 hc ρ hρ) ⟨V, hV, fun t => hρV ⟨t, rfl⟩⟩, smul_zero]
  set ψ₁ := ψ - cochainComp (singularCoboundary R W A k ψ) (singHop (X := TopCat.of W) 𝒰 k)
    with hψ₁
  have hψ₁d := singularCoboundary_sub_cochainComp_singHop h𝒰 hψ
  cases k with
  | zero =>
    refine ⟨ψ₁, hψ₁d, fun σ hσ => ?_, fun S hS σ hσ => ?_⟩
    · simp only [hψ₁, Pi.sub_apply, cochainComp]
      rw [hzero _ σ hσ, map_zero, sub_zero]
    · have hmem := single_mem_singularChainsIn_of_forall_mem σ hσ 1
      let b : singularChain W 0 := singularChainBoundary W (0 + 1)
        (singHop (X := TopCat.of W) 𝒰 0 (Finsupp.single σ 1))
      have hD := singHop_mem_singularChainsIn 𝒰 hmem
      have hb : b ∈ singularChainsIn W S 0 :=
        singularChainBoundary_mem_singularChainsIn (n := 0 + 1) hD
      have h := hval hS (Finsupp.single σ 1 - b) (Submodule.sub_mem _ hmem hb) (by
        rw [map_sub, show chainEquiv (TopCat.of W) 0 b = _ from
          (chainEquiv_intBoundary (TopCat.of W) 0 _).trans
            (congrArg _ (chainEquiv_singHop (X := TopCat.of W) 𝒰 0 _)), chainEquiv_single]
        exact smallSupp_step_zero h𝒰 _)
      rw [map_sub, Finsupp.linearCombination_single, one_smul] at h
      simp only [hψ₁, Pi.sub_apply, cochainComp]
      rw [linearCombination_singularCoboundary_eq]
      exact h
  | succ m =>
    refine ⟨ψ₁ - singularCoboundary R W A m (cochainComp ψ (singHop (X := TopCat.of W) 𝒰 m)),
      by rw [map_sub, hψ₁d, singularCoboundary_singularCoboundary, sub_zero],
      fun σ hσ => ?_, fun S hS σ hσ => ?_⟩
    · obtain ⟨V, hV, hσV⟩ := hσ
      have hd : singHop (X := TopCat.of W) 𝒰 m
          (singularChainBoundary W (m + 1) (Finsupp.single σ 1)) = 0 := by
        rw [singularChainBoundary_single_succ, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, hzero _ _ ⟨V, hV, fun t => ?_⟩, smul_zero]
        obtain ⟨t', ht'⟩ := toMap_δ_mem_range σ i t
        rw [← ht']
        exact hσV t'
      rw [Pi.sub_apply, singularCoboundary_apply_eq_linearCombination (R := R) m,
        linearCombination_cochainComp, hd, map_zero, sub_zero]
      simp only [hψ₁, Pi.sub_apply, cochainComp]
      rw [hzero _ σ ⟨V, hV, hσV⟩, map_zero, sub_zero]
    · have hmem := single_mem_singularChainsIn_of_forall_mem σ hσ 1
      let b : singularChain W (m + 1) := singularChainBoundary W (m + 1 + 1)
        (singHop (X := TopCat.of W) 𝒰 (m + 1) (Finsupp.single σ 1))
      let v : singularChain W (m + 1) := singHop (X := TopCat.of W) 𝒰 m
        (singularChainBoundary W (m + 1) (Finsupp.single σ 1))
      have hdσ := singularChainBoundary_mem_singularChainsIn (n := m + 1) hmem
      have hv : v ∈ singularChainsIn W S (m + 1) := singHop_mem_singularChainsIn 𝒰 hdσ
      have hD := singHop_mem_singularChainsIn 𝒰 hmem
      have hb : b ∈ singularChainsIn W S (m + 1) :=
        singularChainBoundary_mem_singularChainsIn (n := m + 1 + 1) hD
      let c : singularChain W (m + 1) := Finsupp.single σ 1
      have h := hval hS (c - b - v)
        (Submodule.sub_mem _ (Submodule.sub_mem _ hmem hb) hv) fun ρ' hρ' => by
          obtain ⟨ρ, rfl⟩ := (simplexEquiv (TopCat.of W) (m + 1)).surjective ρ'
          rw [← mem_support_chainEquiv (TopCat.of W)] at hρ'
          obtain ⟨V, hV, hρV⟩ := exists_mem_of_mem_support_sub_singHop h𝒰 rfl rfl hρ'
          exact ⟨V, hV, Set.range_subset_iff.2 hρV⟩
      rw [map_sub, map_sub, Finsupp.linearCombination_single, one_smul] at h
      rw [Pi.sub_apply, singularCoboundary_apply_eq_linearCombination (R := R) m,
        linearCombination_cochainComp]
      simp only [hψ₁, Pi.sub_apply, cochainComp]
      rw [linearCombination_singularCoboundary_eq]
      exact h

end AlgebraicTopology
