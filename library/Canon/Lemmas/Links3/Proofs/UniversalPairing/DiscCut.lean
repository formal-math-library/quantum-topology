import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.DiscCut
import Canon.Published3.Manifold.GluedIn
import Canon.Published3.Topology.ProductNeighbourhood

/-!
# Cutting along discs

The proofs cut a surface along the core of an annulus and a 3-manifold along the middle of a thick
disc, and cap the ends. The annulus and the thick disc are product neighbourhoods which are smooth
outside the core and the middle, and capping the ends of a closed cut is removing the cut and gluing
in the caps.

## Main results

* `Published3.Links.isGluedIn_iff_isCapped`
* `Published3.Links.isBand_iff_isProductNeighbourhood`
* `Published3.Links.isThickDisc_iff_isProductNeighbourhood`
-/

open Set Function Topology UniversalPairing BordismB
open scoped Manifold ContDiff

namespace Published3.Links

/-- **Capping the ends of a cut.**  A manifold with a closed subset removed and another manifold
glued in is the manifold cut along the subset with the ends capped. -/
theorem isGluedIn_iff_isCapped {E H P C Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace C]
    [ChartedSpace H C] [TopologicalSpace Q] [ChartedSpace H Q] {I : ModelWithCorners ℝ E H}
    {K : Set P} {Z : Set C} {κ : C → P} {i : C → Q} {f : P → Q} :
    IsGluedIn I I I K Z κ f i ↔ IsClosed K ∧ IsCapped I K Z κ i f := by
  constructor
  · intro h
    have ha : ∀ z ∉ Z, f (κ z) = i z := fun z hz => (h.apply_eq_iff _ (h.mapsTo hz) z).2 ⟨hz, rfl⟩
    refine ⟨h.isClosed, h.isLocalDiffeomorph, h.injective,
      fun x hx => h.isLocalDiffeomorphOn ⟨x, hx⟩, h.injOn, fun z hz => h.mapsTo hz, ha,
      Subset.antisymm ?_ fun y hy => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, he⟩
      exact ((h.apply_eq_iff x hx z).1 he.symm).1 hz
    · rcases h.union_eq_univ.superset (mem_univ y) with hy' | ⟨z, rfl⟩
      · exact hy'
      · have hz : z ∉ Z := fun hz => hy ⟨z, hz, rfl⟩
        exact ⟨κ z, h.mapsTo hz, ha z hz⟩
  · rintro ⟨hK, h⟩
    refine ⟨hK, fun x => h.isLocalDiffeomorphAt x x.2, h.injOn, h.isLocalDiffeomorph, h.injective,
      eq_univ_of_forall fun y => ?_, fun z hz => h.notMem z hz, fun x hx z =>
        ⟨h.eq_of_apply_eq hx, fun ⟨hz, he⟩ => he ▸ h.apply_eq z hz⟩⟩
    rcases h.exists_eq y with ⟨z, -, hz⟩ | hx
    · exact .inr ⟨z, hz⟩
    · exact .inl hx

variable {S : ClosedOrientedManifold 2}

/-- **Annuli in a surface** are the product neighbourhoods of their cores which are smooth outside
the core. -/
theorem isBand_iff_isProductNeighbourhood {k : Circle × ℝ → S.carrier} :
    IsBand k ↔ IsProductNeighbourhood ∅ ∅ (fun u => k (u, 0)) k ∧
      ∀ b v, v ≠ 0 → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (k ∘ planePolar b) v :=
  ⟨fun h => ⟨⟨h.isOpenEmbedding, fun _ => rfl, by simp⟩, h.isLocalDiffeomorphAt⟩,
    fun h => ⟨h.1.isOpenEmbedding, h.2⟩⟩

/-- **Thick discs in a manifold** `A` bounded by a surface are the product neighbourhoods of their
middle discs which are smooth outside the middle. The map `k` is the part on the boundary. -/
theorem isThickDisc_iff_isProductNeighbourhood {A : SigmaManifold S} {k : Circle × ℝ → S.carrier}
    {d : Disc × ℝ → A.carrier} :
    IsThickDisc A k d ↔
      IsProductNeighbourhood {z : Disc | ‖(z : ℂ)‖ = 1} (range A.boundaryMap)
          (fun z => d (z, 0)) d ∧
        (∀ u t, d (rimPoint u, t) = A.boundaryMap (k (u, t))) ∧
        ∀ b x, x ≠ 0 → IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (d ∘ halfPolar b) x := by
  constructor
  · intro h
    refine ⟨⟨h.isOpenEmbedding, fun _ => rfl,
      Subset.antisymm (fun q hq => ⟨h.norm_eq q hq, trivial⟩) ?_⟩, h.apply_rimPoint,
      h.isLocalDiffeomorphAt⟩
    rintro ⟨z, t⟩ ⟨hz, -⟩
    obtain ⟨u, rfl⟩ := exists_rimPoint_eq hz
    exact ⟨k (u, t), (h.apply_rimPoint u t).symm⟩
  · rintro ⟨h, hk, hd⟩
    exact ⟨h.isOpenEmbedding, hk, fun q hq => (h.preimage_eq.subset hq).1, hd⟩

end Published3.Links
