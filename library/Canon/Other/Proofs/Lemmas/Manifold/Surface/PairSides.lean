import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarCapping
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.InteriorHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BorderedEuler
import Canon.Other.Proofs.Lemmas.Manifold.SubsurfaceInterior
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FinitePoints
import Canon.Other.Proofs.Manifold.Surface.BoundingPair

/-!
# The two sides of a bounding pair

The cores of a bounding pair cut a connected closed surface into two connected open parts: the
interior of the subsurface that they bound, whose Euler characteristic is that of the subsurface,
and the complement of the subsurface.

## Main definitions

* `Canon.IsPairSide h a b W`: `W` is a subsurface of genus `h` bounded by the bands `a` and `b`,
  as in the definition of a bounding pair.

## Main results

* `Canon.IsPairSide.isConnected_inter`, `Canon.IsPairSide.hasEulerChar_inter`: the inside;
* `Canon.IsBoundingPair.isConnected_compl_side`: the outside.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- The set `W` is a subsurface of genus `h` bounded by the cores of the bands `a` and `b`, on
the left of the first and on the right of the second. -/
structure IsPairSide {M : Type} [TopologicalSpace M] (h : ℕ) (a b : ℝ × ℝ → M) (W : Set M) :
    Prop where
  isSurfaceOfType : IsSurfaceOfType h 2 W
  boundary_eq : Subtype.val '' manifoldBoundary 2 W = Band.core a ∪ Band.core b
  mem_left : ∀ q, a q ∈ W ↔ 0 ≤ q.2
  mem_right : ∀ q, b q ∈ W ↔ q.2 ≤ 0

/-- A point is off the cores of two bands when it is on neither. -/
lemma mem_coreCompl_pair {M : Type} {a b : ℝ × ℝ → M} {y : M} :
    y ∈ coreCompl ![a, b] ↔ y ∉ Band.core a ∧ y ∉ Band.core b := by
  simp [coreCompl, Band.core, Fin.forall_fin_two]

variable {S : ClosedOrientedManifold 2} {P : Set S.carrier} {h : ℕ}
  {a b : ℝ × ℝ → S.carrier} {W : Set S.carrier}

namespace IsBoundingPair

/-- A bounding pair has a subsurface. -/
lemma exists_isPairSide (hab : IsBoundingPair S.orientation P h a b) :
    ∃ W, IsPairSide h a b W := by
  obtain ⟨W, h1, h2, h3, h4⟩ := hab.bounds
  exact ⟨W, h1, h2, h3, h4⟩

/-- Both members of a bounding pair are bands. -/
lemma isAnnularBand_pair (hab : IsBoundingPair S.orientation P h a b) (i : Fin 2) :
    IsAnnularBand (𝓡 2) (![a, b] i) := by
  fin_cases i
  exacts [hab.isBand_left, hab.isBand_right]

/-- The bands of a bounding pair are disjoint. -/
lemma pairwise_disjoint_pair (hab : IsBoundingPair S.orientation P h a b) :
    Pairwise (Disjoint on fun i => range (![a, b] i)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, hab.disjoint, hab.disjoint.symm, absurd rfl hij]

end IsBoundingPair

namespace IsPairSide

/-- The subsurface is closed. -/
lemma isClosed (hW : IsPairSide h a b W) : IsClosed W :=
  (isCompact_iff_compactSpace.2 hW.isSurfaceOfType.compactSpace).isClosed

/-- The outside meets no core. -/
lemma compl_subset_coreCompl (hW : IsPairSide h a b W) : Wᶜ ⊆ coreCompl ![a, b] := fun _ hy =>
  mem_coreCompl_pair.2 ⟨fun ⟨_, ht⟩ => hy (ht ▸ (hW.mem_left _).2 le_rfl),
    fun ⟨_, ht⟩ => hy (ht ▸ (hW.mem_right _).2 le_rfl)⟩

/-- The inside is the interior of the subsurface. -/
lemma image_manifoldInterior (hW : IsPairSide h a b W) :
    Subtype.val '' manifoldInterior 2 W = W ∩ coreCompl ![a, b] := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hb : (x : S.carrier) ∉ Band.core a ∪ Band.core b := by
      rw [← hW.boundary_eq]
      rintro ⟨x', hx', hxx'⟩
      exact hx' (Subtype.ext hxx' ▸ hx)
    exact ⟨x.2, mem_coreCompl_pair.2 (not_or.1 hb)⟩
  · rintro ⟨hyW, hy⟩
    refine ⟨⟨y, hyW⟩, not_not.1 fun hni => ?_, rfl⟩
    have : y ∈ Band.core a ∪ Band.core b := hW.boundary_eq ▸ ⟨⟨y, hyW⟩, hni, rfl⟩
    exact this.elim (mem_coreCompl_pair.1 hy).1 (mem_coreCompl_pair.1 hy).2

/-- The inside is open. -/
lemma isOpen_inter (hW : IsPairSide h a b W) : IsOpen (W ∩ coreCompl ![a, b]) := by
  rw [← hW.image_manifoldInterior, isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have hn := mem_nhds_of_mem_manifoldInterior (𝓡 2) finrank_euclideanSpace_fin hx
  refine Filter.mem_of_superset (interior_mem_nhds.2 hn) fun y hy => ?_
  obtain ⟨O, hOW, hO, hyO⟩ := mem_interior.1 hy
  obtain ⟨c, -, hemb, hcO, hc0⟩ := exists_modelSpace_embedding_subset
    (E := EuclideanSpace ℝ (Fin 2)) hO hyO
  refine ⟨⟨y, hOW hyO⟩, ?_, rfl⟩
  let g : EuclideanSpace ℝ (Fin 2) → W := fun v => ⟨c v, hOW (hcO (mem_range_self v))⟩
  have hgi : IsOpenEmbedding g := by
    refine ⟨⟨⟨?_⟩, fun v w e => hemb.injective (congrArg Subtype.val e)⟩, ?_⟩
    · rw [IsInducing.subtypeVal.eq_induced, induced_compose]
      exact hemb.eq_induced
    · rw [show range g = Subtype.val ⁻¹' range c from Set.ext fun z =>
        ⟨fun ⟨v, hv⟩ => ⟨v, congrArg Subtype.val hv⟩, fun ⟨v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩]
      exact hemb.isOpen_range.preimage continuous_subtype_val
  exact ⟨(hgi.toOpenPartialHomeomorph g).symm, by simpa using ⟨0, Subtype.ext hc0⟩⟩

/-- The inside is connected. -/
lemma isConnected_inter (hW : IsPairSide h a b W) (hd : Disjoint (range a) (range b))
    (ha : IsAnnularBand (𝓡 2) a) : IsConnected (W ∩ coreCompl ![a, b]) := by
  refine ⟨⟨a (0, 1), (hW.mem_left _).2 zero_le_one,
    mem_coreCompl_pair.2 ⟨fun ⟨t, ht⟩ => ?_, fun ⟨t, ht⟩ => ?_⟩⟩, ?_⟩
  · simpa using (ha.injective_mod _ _ ht).1
  · exact disjoint_left.1 hd (mem_range_self _) ⟨_, ht⟩
  · rw [← hW.image_manifoldInterior]
    have := hW.isSurfaceOfType.connectedSpace
    exact hW.isSurfaceOfType.orientable.1.isPreconnected_manifoldInterior.image _
      continuous_subtype_val.continuousOn

/-- The inside has the Euler characteristic of the subsurface. -/
lemma hasEulerChar_inter (hW : IsPairSide h a b W) :
    HasEulerChar ↥(W ∩ coreCompl ![a, b]) (surfaceEulerChar h 2) := by
  have := hW.isSurfaceOfType.compactSpace
  obtain ⟨e⟩ := hW.isSurfaceOfType.orientable.1.nonempty_homotopyEquiv_manifoldInterior
  exact ((hW.isSurfaceOfType.hasEulerChar two_pos).of_homotopyEquiv e.symm).of_homeomorph
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr hW.image_manifoldInterior))

end IsPairSide

/-- The outside of a bounding pair on a connected surface is connected. -/
theorem IsBoundingPair.isConnected_compl_side [ConnectedSpace S.carrier]
    (hab : IsBoundingPair S.orientation P h a b) (hW : IsPairSide h a b W) :
    IsConnected Wᶜ := by
  refine ⟨⟨a (0, -1), fun h' => absurd ((hW.mem_left _).1 h') (by norm_num)⟩, ?_⟩
  have hA : IsPreconnected (a '' {q | q.2 < 0}) :=
    ((convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0).isPreconnected).image _
      hab.isBand_left.contMDiff.continuous.continuousOn
  have hB : IsPreconnected (b '' {q | 0 < q.2}) :=
    ((convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0).isPreconnected).image _
      hab.isBand_right.contMDiff.continuous.continuousOn
  have hAW : a '' {q | q.2 < 0} ⊆ Wᶜ := by
    rintro _ ⟨q, hq, rfl⟩ h'
    exact absurd ((hW.mem_left q).1 h') (not_le.2 hq)
  have hBW : b '' {q | 0 < q.2} ⊆ Wᶜ := by
    rintro _ ⟨q, hq, rfl⟩ h'
    exact absurd ((hW.mem_right q).1 h') (not_le.2 hq)
  have hopen := hab.isBand_left.isLocalDiffeomorph.isOpenMap.isOpen_range
  have hopen' := hab.isBand_right.isLocalDiffeomorph.isOpenMap.isOpen_range
  -- the part holding the first strip is everything
  have key : ∀ A B : Set S.carrier, IsOpen A → IsOpen B → A ∪ B = Wᶜ → Disjoint A B →
      a '' {q | q.2 < 0} ⊆ A → B = ∅ := by
    intro A B hAo hBo hcov hd ha
    have hmemA : ∀ q, a q ∈ B → False := fun q hq => by
      have hqW : a q ∈ Wᶜ := hcov ▸ Or.inr hq
      exact disjoint_left.1 hd (ha ⟨q, not_le.1 fun h' => hqW ((hW.mem_left q).2 h'), rfl⟩) hq
    by_contra hne
    obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 hne
    rcases hB.subset_or_subset hAo hBo hd (hBW.trans hcov.symm.subset) with hb | hb
    · -- then the rest would be open and closed in the surface
      have hmemB : ∀ q, b q ∈ B → False := fun q hq => by
        have hqW : b q ∈ Wᶜ := hcov ▸ Or.inr hq
        exact disjoint_left.1 hd (hb ⟨q, not_le.1 fun h' => hqW ((hW.mem_right q).2 h'), rfl⟩) hq
      have hcl : IsClosed B := by
        have : Bᶜ = A ∪ (W ∩ coreCompl ![a, b]) ∪ range a ∪ range b := by
          ext y
          simp only [mem_compl_iff, mem_union]
          refine ⟨fun hy => ?_, ?_⟩
          · by_cases hyW : y ∈ W
            · by_cases hc : y ∈ coreCompl ![a, b]
              · exact Or.inl (Or.inl (Or.inr ⟨hyW, hc⟩))
              · rw [mem_coreCompl_pair, not_and_or, not_not, not_not] at hc
                rcases hc with ⟨t, ht⟩ | ⟨t, ht⟩
                exacts [Or.inl (Or.inr ⟨_, ht⟩), Or.inr ⟨_, ht⟩]
            · exact Or.inl (Or.inl (Or.inl ((hcov.symm.subset hyW).resolve_right hy)))
          · rintro (((hy | hy) | ⟨q, rfl⟩) | ⟨q, rfl⟩) hyB
            exacts [disjoint_left.1 hd hy hyB, hcov.subset (Or.inr hyB) hy.1, hmemA q hyB,
              hmemB q hyB]
        exact isOpen_compl_iff.1 (this ▸ ((hAo.union hW.isOpen_inter).union hopen).union hopen')
      have := IsClopen.eq_univ ⟨hcl, hBo⟩ ⟨z, hz⟩
      exact hmemA (0, -1) (this ▸ mem_univ _)
    · -- then the first core would separate
      let V := B ∪ range b ∪ (W ∩ coreCompl ![a, b])
      obtain ⟨x, -, hxA, hxV⟩ := hab.nonseparating_left A V hAo
        ((hBo.union hopen').union hW.isOpen_inter) (fun x hx => by
          by_cases hxW : x ∈ W
          · by_cases hc : x ∈ Band.core b
            · obtain ⟨t, rfl⟩ := hc
              exact Or.inr (Or.inl (Or.inr ⟨_, rfl⟩))
            · exact Or.inr (Or.inr ⟨hxW, mem_coreCompl_pair.2 ⟨hx, hc⟩⟩)
          · exact (hcov.symm.subset hxW).imp id fun h' => Or.inl (Or.inl h'))
        ⟨a (0, -1), fun ⟨t, ht⟩ => by simpa using (hab.isBand_left.injective_mod _ _ ht).1,
          ha ⟨(0, -1), by simp, rfl⟩⟩
        ⟨z, fun ⟨t, ht⟩ => hmemA (t, 0) (by rwa [show a (t, 0) = z from ht]), Or.inl (Or.inl hz)⟩
      rcases hxV with (hxB | ⟨q, rfl⟩) | hxW
      · exact disjoint_left.1 hd hxA hxB
      · have hqW : b q ∈ Wᶜ := hcov ▸ Or.inl hxA
        exact disjoint_left.1 hd hxA
          (hb ⟨q, not_le.1 fun h' => hqW ((hW.mem_right q).2 h'), rfl⟩)
      · exact hcov.subset (Or.inl hxA) hxW.1
  intro u v hu hv hsub hune hvne
  by_contra hne
  have hd : Disjoint (Wᶜ ∩ u) (Wᶜ ∩ v) :=
    disjoint_left.2 fun x hx hx' => hne ⟨x, hx.1, hx.2, hx'.2⟩
  have hcov : Wᶜ ∩ u ∪ Wᶜ ∩ v = Wᶜ := by rw [← inter_union_distrib_left, inter_eq_left.2 hsub]
  have hO : ∀ {w}, IsOpen w → IsOpen (Wᶜ ∩ w) := fun hw => hW.isClosed.isOpen_compl.inter hw
  rcases hA.subset_or_subset (hO hu) (hO hv) hd (hAW.trans hcov.symm.subset) with ha | ha
  · exact hvne.ne_empty (key _ _ (hO hu) (hO hv) hcov hd ha)
  · exact hune.ne_empty (key _ _ (hO hv) (hO hu) (by rw [union_comm, hcov]) hd.symm ha)

end Canon

end
