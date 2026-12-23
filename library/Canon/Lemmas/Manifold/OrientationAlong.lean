/-
Chains which represent the orientation along a compact set, and cochains which vanish off it.
-/
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.Duality.Support

/-!
# Chains representing the orientation along a compact set

Let `K` be a compact set of interior points of an oriented manifold of dimension `n`.  A chain
`μ` of degree `n` *represents the orientation along `K`* when its boundary misses `K` and `μ`
represents the orientation at every point of `K` (`Manifold.IsLocalCycleAt`).  Two such chains
are homologous relative to the complement of `K`, so a cocycle of degree `n` which vanishes on
the chains missing `K` takes the same value on both.  The cup product of any cochain with a
cochain `η` that vanishes on the chains missing `K` vanishes on these chains too; so the values
on `μ` of the cup products `ψ ∪ η`, for cocycles `ψ` and `η`, do not depend on `μ`.

## Main results

* `AlgebraicTopology.linearCombination_cochainCup_eq_zero_of_mem_singularChainsIn`: the cup
  product with a cochain vanishing on the chains carried by `S` vanishes on these chains.
* `Manifold.linearCombination_eq_of_isLocalCycleAt`: a cocycle vanishing off `K` takes the same
  value on any two chains that represent the orientation along `K`.
* `Manifold.IsLocalCycleAt.neg_of_toFun_eq_neg`: reversing the orientation.
* `Manifold.IsFundamentalCycle.isLocalCycleAt_univ`: a fundamental cycle of a closed manifold
  represents the orientation along the whole manifold.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace AlgebraicTopology

universe u v

variable {X : Type u} [TopologicalSpace X]

/-- Let the integral cochain `η` vanish on the chains carried by a subset `S`.  Then the cup
product `ψ ∪ η`, for a cochain `ψ` with values in an abelian group, vanishes on the chains
carried by `S`: the back face of a simplex lying in `S` lies in `S`. -/
theorem linearCombination_cochainCup_eq_zero_of_mem_singularChainsIn {A : Type v}
    [AddCommGroup A] {p q : ℕ} {S : Set X} (η : singularCochain X ℤ q)
    (hη : ∀ c ∈ singularChainsIn X S q, Finsupp.linearCombination ℤ η c = 0)
    (ψ : singularCochain X A p) (u : singularChain X (p + q))
    (hu : u ∈ singularChainsIn X S (p + q)) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.lsmul ℤ A).flip p q ψ η) u = 0 := by
  rw [Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  have h1 : ∀ t, SingularSimplex.toMap
      ((TopCat.toSSet.obj (TopCat.of X)).map (backFace q (p + q)).op τ) t ∈ S := fun t => by
    rw [SingularSimplex.toMap_map_op_apply]
    exact (mem_singularChainsIn_iff u).1 hu τ hτ _
  have h2 := hη _ (single_mem_singularChainsIn_of_forall_mem _ h1 1)
  rw [Finsupp.linearCombination_single, one_smul] at h2
  show u τ • cochainCup (LinearMap.lsmul ℤ A).flip p q ψ η τ = 0
  rw [cochainCup_apply, h2]
  simp

end AlgebraicTopology

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Let `K` be a compact set of interior points of an oriented manifold of dimension `n`, and
let `μ` and `μ'` be chains whose boundaries miss `K` and which represent the orientation at every
point of `K`.  A cocycle of degree `n` which vanishes on the chains missing `K` takes the same
value on `μ` and on `μ'`. -/
theorem linearCombination_eq_of_isLocalCycleAt [T2Space M] [FiniteDimensional ℝ E]
    {o : Orientation I M} {n : ℕ} (hn : finrank ℝ E = n) {K : Set M} (hK : IsCompact K)
    (hKi : ∀ x ∈ K, I.IsInteriorPoint x) {μ μ' : singularChain M n}
    (hμ : singularChainBoundary M n μ ∈ singularChainsIn M Kᶜ (n - 1))
    (hμl : ∀ x ∈ K, IsLocalCycleAt o μ x)
    (hμ' : singularChainBoundary M n μ' ∈ singularChainsIn M Kᶜ (n - 1))
    (hμl' : ∀ x ∈ K, IsLocalCycleAt o μ' x)
    {A : Type} [AddCommGroup A] {ξ : singularCochain M A n}
    (hξ : ξ ∈ singularCocyclesB ℤ M A n)
    (hξK : ∀ u ∈ singularChainsIn M Kᶜ n, Finsupp.linearCombination ℤ ξ u = 0) :
    Finsupp.linearCombination ℤ ξ μ = Finsupp.linearCombination ℤ ξ μ' := by
  have hloc : ∀ x ∈ K, HomologousRel {x}ᶜ (μ' - μ) 0 := fun x hx => by
    obtain ⟨w, u, hu, hw⟩ := IsLocalCycleAt.homologousRel hn (hKi x hx) (hμl x hx) (hμl' x hx)
    exact ⟨-w, -u, Submodule.neg_mem _ hu, by rw [map_neg, hw]; abel⟩
  have hb : singularChainBoundary M n (μ' - μ) ∈ singularChainsIn M Kᶜ (n - 1) := by
    rw [map_sub]
    exact Submodule.sub_mem _ hμ' hμ
  obtain ⟨w, u, hu, hw⟩ := (isLocallyDetected_of_isInteriorPoint (I := I) hn hK hKi).2
    (μ' - μ) hb hloc
  have h1 : Finsupp.linearCombination ℤ ξ (singularChainBoundary M (n + 1) w) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := ℤ), mem_singularCocycles.1 hξ]
    simp
  have h2 := congrArg (Finsupp.linearCombination ℤ ξ) hw
  rw [h1, map_sub, map_sub, map_sub, map_zero, hξK u hu, sub_zero, zero_sub] at h2
  exact (sub_eq_zero.1 (neg_eq_zero.1 h2.symm)).symm

/-- Reversing the orientation replaces a chain which represents the orientation at a point by
its negative. -/
theorem IsLocalCycleAt.neg_of_toFun_eq_neg {o o' : Orientation I M} {n : ℕ}
    {z : singularChain M n} {x : M} (ho : o'.toFun x = -o.toFun x) (h : IsLocalCycleAt o z x) :
    IsLocalCycleAt o' (-z) x := by
  obtain ⟨a, b, t₀, τ, w, u, c, hab, hor, ht₀, hsum, hτ, hu, hw⟩ := h
  refine ⟨a, b, t₀, τ, -w, -u, -c, hab, ?_, ht₀, hsum, hτ, Submodule.neg_mem _ hu, ?_⟩
  · rcases hor with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · exact Or.inr ⟨by rw [ho, hb]; exact (neg_neg (o.toFun x)).symm, by rw [hc]⟩
    · exact Or.inl ⟨by rw [ho, hb], by rw [hc, neg_neg]⟩
  · rw [map_neg, hw, Finsupp.single_neg]
    abel

/-- A fundamental cycle of a closed manifold represents the orientation along the whole
manifold: the manifold is a compact set of interior points, the boundary of the cycle misses it,
the cycle represents the orientation at every point, and every cochain vanishes on the chains
that miss the manifold, as there are none but zero. -/
theorem IsFundamentalCycle.isLocalCycleAt_univ [CompactSpace M] [BoundarylessManifold I M]
    {o : Orientation I M} {n : ℕ} {μ : singularChain M n} (hμ : IsFundamentalCycle o μ) :
    IsCompact (Set.univ : Set M) ∧ (∀ x ∈ (Set.univ : Set M), I.IsInteriorPoint x) ∧
      singularChainBoundary M n μ ∈ singularChainsIn M (Set.univ : Set M)ᶜ (n - 1) ∧
      (∀ x ∈ (Set.univ : Set M), IsLocalCycleAt o μ x) ∧
      ∀ (q : ℕ) (η : singularCochain M ℤ q), ∀ c ∈ singularChainsIn M (Set.univ : Set M)ᶜ q,
        Finsupp.linearCombination ℤ η c = 0 := by
  refine ⟨isCompact_univ, fun x _ => BoundarylessManifold.isInteriorPoint, ?_,
    fun x _ => hμ.2.2 x BoundarylessManifold.isInteriorPoint, fun q η c hc => ?_⟩
  · rw [hμ.boundary_eq_zero]
    exact Submodule.zero_mem _
  · rw [eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) hc hc, map_zero]

end Manifold
