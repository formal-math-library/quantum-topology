/-
Integral duality on a closed oriented manifold.
-/
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Manifold.FundamentalCycleRigid
import Canon.Lemmas.MixedLemmas.Duality.All

/-!
# Integral duality on closed manifolds

Let `μ` be a fundamental cycle of a closed oriented manifold.  Every integral cycle is homologous to
the cap product of a cocycle with `μ`, and a cocycle whose cap product with `μ` is a boundary is a
coboundary.

## Main results

* `MixedLemmas.Duality.exists_cocycle_capChain_sub_eq`: duality is onto.
* `MixedLemmas.Duality.exists_singularCoboundary_eq`: duality is injective.
-/

open AlgebraicTopology Set
open scoped Manifold ContDiff

namespace MixedLemmas.Duality

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {o : Manifold.Orientation (𝓡 n) M} {μ : singularChain M n}

omit [NeZero n] [T2Space M] in
/-- A fundamental cycle of a closed manifold is a fundamental chain of the whole manifold. -/
private theorem isOrientedFundamentalChain (hμ : Manifold.IsFundamentalCycle o μ) :
    IsOrientedFundamentalChain (fun z x => Manifold.IsLocalCycleAt o z x) univ μ := by
  refine ⟨?_, fun x _ => hμ.2.2 x BoundarylessManifold.isInteriorPoint⟩
  rw [compl_univ, ← ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 n) (M := M)]
  exact hμ.2.1

/-- A manifold with a fundamental cycle is compact. -/
private theorem compactSpace (hμ : Manifold.IsFundamentalCycle o μ) :
    CompactSpace M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact hμ.compactSpace

/-- **Integral duality on a closed manifold, onto.**  Every integral cycle is homologous to the cap
product of a cocycle with the fundamental cycle. -/
theorem exists_cocycle_capChain_sub_eq (hμ : Manifold.IsFundamentalCycle o μ) {p q : ℕ}
    (hpq : p + q = n) {z : singularChain M p} (hz : singularChainBoundary M p z = 0) :
    ∃ α : singularCochain M ℤ q, singularCoboundary ℤ M ℤ q α = 0 ∧
      ∃ f : singularChain M (p + 1),
        singularChainBoundary M (p + 1) f = capChain p q n α μ - z := by
  have := compactSpace hμ
  have hO := Manifold.isOrientation_isLocalCycleAt o finrank_euclideanSpace_fin (NeZero.ne n)
    fun _ => BoundarylessManifold.isInteriorPoint
  have hmem : ∀ {k : ℕ} (c : singularChain M k), c ∈ singularChainsIn M univ k := fun c =>
    (mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _
  obtain ⟨α, hα⟩ := (hasDuality_of_isOpen hO (NeZero.ne n) isOpen_univ).exists_isDual hpq z
    (hmem z) hz
  obtain ⟨K, hK, -, hαK, -⟩ := id hα
  obtain ⟨f, -, hf⟩ := hα.sub_mem_boundariesIn hO isOpen_univ hpq isCompact_univ subset_rfl
    (relativeCocycles_compl_mono (subset_univ K) hαK) (hmem μ) (isOrientedFundamentalChain hμ)
  exact ⟨α, hαK.2, f, hf⟩

/-- **Integral duality on a closed manifold, injective.**  A cocycle whose cap product with the
fundamental cycle is a boundary is a coboundary. -/
theorem exists_singularCoboundary_eq (hμ : Manifold.IsFundamentalCycle o μ) {p q : ℕ}
    (hpq : p + (q + 1) = n) {β : singularCochain M ℤ (q + 1)}
    (hβ : singularCoboundary ℤ M ℤ (q + 1) β = 0) {f : singularChain M (p + 1)}
    (hf : singularChainBoundary M (p + 1) f = capChain p (q + 1) n β μ) :
    ∃ α : singularCochain M ℤ q, singularCoboundary ℤ M ℤ q α = β := by
  have := compactSpace hμ
  have hO := Manifold.isOrientation_isLocalCycleAt o finrank_euclideanSpace_fin (NeZero.ne n)
    fun _ => BoundarylessManifold.isInteriorPoint
  have hmem : ∀ {k : ℕ} (c : singularChain M k), c ∈ singularChainsIn M univ k := fun c =>
    (mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _
  obtain ⟨K, -, -, hK⟩ :=
    (hasDuality_of_isOpen hO (NeZero.ne n) isOpen_univ).isCompactCoboundary
      hpq (α := β) ⟨univ, isCompact_univ, subset_rfl, ⟨mem_relativeCochains_iff_forall.2 fun _ h =>
        (h (stdSimplex.vertex 0) (mem_univ _)).elim, hβ⟩, μ, hmem μ, isOrientedFundamentalChain hμ, f, hmem f,
        hf.trans (sub_zero _).symm⟩
  obtain ⟨α, -, h⟩ := mem_relativeCoboundaries_iff.1 hK
  exact ⟨α, h⟩

end MixedLemmas.Duality
