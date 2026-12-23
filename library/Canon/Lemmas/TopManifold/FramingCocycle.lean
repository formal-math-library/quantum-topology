/-
Cocycles supported near a parallel copy of a framed surface, with the intersection numbers.
-/
import Canon.Lemmas.RelativeCohomology.IntegralDetection
import Canon.Lemmas.TopManifold.FramingClass

/-!
# A cocycle carried near a framed surface

The intersection number with a parallel copy of a framed compact surface is defined on the
chains whose boundary misses the copy.  The relative cycles are a direct summand of the chains, so
for every ring of coefficients it is the evaluation of a cocycle that vanishes on the simplices
which miss a given set containing the copy.

## Main results

* `TopManifold.Framing.exists_cocycle_degree`: the cocycle.
-/

open CategoryTheory Set Topology AlgebraicTopology

noncomputable section

namespace TopManifold.Framing

/-- A functional on the homology relative to the complement of a set is, in any ring of
coefficients, the evaluation of a cocycle that vanishes off a larger set. -/
theorem exists_cocycle_of_functional {W : Type} [TopologicalSpace W] (R : Type) [CommRing R]
    {Z A : Set W} (hA : Z ⊆ A)
    (L : relativeHomology ℤ (univ : Set W) Zᶜ (subset_univ _) 2 →ₗ[ℤ] ℤ) :
    ∃ τ ∈ relativeCocycles R W R Aᶜ 2, ∀ z : singularChain W 2,
      singularChainBoundary W 2 z = 0 →
        Finsupp.linearCombination ℤ τ z = ((L (relChainClass Zᶜ 2 z) : ℤ) : R) := by
  have hAZ : Aᶜ ⊆ Zᶜ := compl_subset_compl.2 hA
  have hmem : ∀ z : relativeCycles W Aᶜ 2,
      singularChainBoundary W 2 (z : singularChain W 2) ∈ singularChainsIn W Zᶜ 1 := fun z =>
    singularChainsIn_mono hAZ 1 z.2
  let f : relativeCycles W Aᶜ 2 → R := fun z =>
    ((L (relChainClass Zᶜ 2 (z : singularChain W 2)) : ℤ) : R)
  have hadd : ∀ z z', f (z + z') = f z + f z' := fun z z' => by
    have h1 := congrArg L (relChainClass_add (hmem z) (hmem z'))
    rw [LinearMap.map_add] at h1
    exact (congrArg (fun t : ℤ => (t : R)) h1).trans (Int.cast_add _ _)
  have hzero : ∀ z : relativeCycles W Aᶜ 2,
      HomologousRel Zᶜ (z : singularChain W 2) 0 → f z = 0 := fun z h => by
    have h0 : f z = f z + f z := by
      have h1 := congrArg L (relChainClass_eq_of_homologousRel (hmem z) h)
      have h2 : f 0 = f 0 + f 0 := by
        conv_lhs => rw [← add_zero (0 : relativeCycles W Aᶜ 2)]
        exact hadd 0 0
      have h3 : f z = f 0 := congrArg (fun t : ℤ => (t : R)) h1
      rw [h3]
      exact h2
    exact left_eq_add.1 h0
  obtain ⟨τ, ⟨hτ, hτc⟩, hτe⟩ := exists_mem_relativeCocycles_eq_int
    (AddMonoidHom.mk' f hadd).toIntLinearMap
    (fun z hz => hzero z ⟨0, -(z : singularChain W 2),
      neg_mem (singularChainsIn_mono hAZ 2 hz), by simp⟩)
    (fun w z hz => hzero z ⟨-w, 0, zero_mem _, by simp [hz]⟩)
  refine ⟨τ, ⟨mem_relativeCochains_iff_forall.2 (mem_relativeCochains_iff_forall.1 hτ),
    funext fun σ => ?_⟩, fun z hz => ?_⟩
  · rw [singularCoboundary_apply_eq_linearCombination (R := R),
      ← singularCoboundary_apply_eq_linearCombination (R := ℤ)]
    exact congrFun hτc σ
  · exact hτe ⟨z, by
      rw [mem_relativeCycles, hz]
      exact zero_mem _⟩

variable {W : Type} [TopologicalSpace W] [T2Space W] {S : Type} [TopologicalSpace S]
  [CompactSpace S] (ν : C(S × Plane, W)) (hν : IsOpenEmbedding ν)

/-- The intersection number with a parallel copy, on the homology relative to its complement. -/
def copyDegree (v : Plane) :
    relativeHomology ℤ (univ : Set W) (chart ν hν v).zeroSetᶜ (subset_univ _) 2 →ₗ[ℤ] ℤ :=
  haveI := (chart ν hν v).isIso_map_incl ℤ 2
  planeDegree.toLinearMap ∘ₗ
    (inv (relativeHomology.map ℤ (chart ν hν v).incl (subset_univ (chart ν hν v).puncturedNhd)
        (subset_univ (chart ν hν v).zeroSetᶜ) (mapsTo_univ (chart ν hν v).incl univ)
        (chart ν hν v).mapsTo_incl 2) ≫
      relativeHomology.map ℤ (chart ν hν v).toMap (subset_univ (chart ν hν v).puncturedNhd)
        (subset_univ _) (mapsTo_univ (chart ν hν v).toMap univ) (chart ν hν v).mapsTo_toMap 2).hom

/-- The intersection number of a class, computed relative to the complement of a copy. -/
theorem copyDegree_toRelative (v : Plane) (x : (singularChainComplexB ℤ W).homology 2) :
    copyDegree ν hν v ((ZeroSetChart.toRelative ℤ (chart ν hν v).zeroSetᶜ 2).hom x) =
      degree ν hν x := by
  have := (chart ν hν v).isIso_map_incl ℤ 2
  simp only [copyDegree, degree, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← localClass_chart ν hν v, ZeroSetChart.localClass]
  rfl

/-- **A cocycle near a parallel copy with the intersection numbers as values.** -/
theorem exists_cocycle_degree (R : Type) [CommRing R] (v : Plane) {A : Set W}
    (hA : (range fun s => ν (s, v)) ⊆ A) :
    ∃ τ ∈ relativeCocycles R W R Aᶜ 2, ∀ z : singularChain W 2,
      singularChainBoundary W 2 z = 0 → Finsupp.linearCombination ℤ τ z =
        ((degree ν hν (cycleClass ℤ (singularChainComplexB ℤ W) 2
          ((singularChainLinearEquivFinsupp ℤ W 2).symm z)) : ℤ) : R) := by
  obtain ⟨τ, hτ, hτe⟩ := exists_cocycle_of_functional R ((zeroSet_chart ν hν v).subset.trans hA)
    (copyDegree ν hν v)
  refine ⟨τ, hτ, fun z hz => ?_⟩
  rw [hτe z hz, ← ZeroSetChart.toRelative_cycleClass (chart ν hν v).zeroSetᶜ 1 z hz,
    copyDegree_toRelative]

end TopManifold.Framing
