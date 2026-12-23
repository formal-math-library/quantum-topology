import Canon.Lemmas.NormalSurfaces.TorusFamily.Basic
import Canon.Manifold3.TorusDecomposition.Proofs.BoundaryPiece
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyOrientable
import Canon.Manifold3.TorusDecomposition.Proofs.PieceOfCollar
import Canon.Manifold3.TorusDecomposition.Proofs.PieceSlope
import Canon.Manifold3.TorusDecomposition.Proofs.RemoveTorus

/-!
# Families with the fewest tori do not cross

Let the tori of a second family cross those of a decomposition with the fewest tori in circles
whose segments in the pieces are all essential annuli.  At a crossing circle the segments on the
two sides give the pieces there fibrations with the slope of the circle, so the torus through the
circle can be left out.  Hence there is no crossing.

## Main results

* `NormalSurfaces.TorusUniqueness.disjoint_of_isReduced`.
-/

noncomputable section

open Set Function Manifold3
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.TorusUniqueness

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

section Collar

variable {S : Set M} {c : ↥S × ℝ → M}

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- The ends of the band are in the frontier of the cut manifold. -/
theorem mem_frontier_cutSet (hc : Topology.IsOpenEmbedding c) (x : S) {s : ℝ}
    (hs : s = 1 ∨ s = -1) : c (x, s) ∈ frontier (cutSet c) := by
  have hmem := mem_cutSet_end hc x hs
  refine ⟨subset_closure hmem, fun hi => ?_⟩
  have hcl : c (x, s) ∈ closure (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) := by
    refine image_closure_subset_closure_image hc.continuous ⟨(x, s), ?_, rfl⟩
    have h2 : s ∈ closure (Ioo (-1 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num)]
      rcases hs with rfl | rfl <;> norm_num
    have h1 : ((x, s) : S × ℝ) ∈ closure (({x} : Set S) ×ˢ Ioo (-1 : ℝ) 1) := by
      rw [closure_prod_eq]
      exact ⟨subset_closure rfl, h2⟩
    exact closure_mono (fun p hp => (mem_prod.1 hp).2) h1
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hcl _ isOpen_interior hi
  exact interior_subset hy hy'

end Collar

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- A crossing circle of a reduced position gives, in the piece on either side, an essential
annulus whose rim at the end `0` lies in the copy of its torus and runs through the circle. -/
theorem exists_side_annulus {𝒯 𝒯' : Set (Set M)}
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯')
    {c : ↥(⋃₀ 𝒯) × ℝ → M} (hc : Topology.IsOpenEmbedding c)
    (hint : range c ⊆ (𝓡∂ 3).interior M) (hv : IsVertical c (⋃₀ 𝒯'))
    (hred : IsReduced (⋃₀ 𝒯') (cutSet c)) (x₀ : ↥(⋃₀ 𝒯)) (hx₀ : (x₀ : M) ∈ ⋃₀ 𝒯')
    (y : M) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hy : c (x₀, s) ∈ connectedComponentIn (cutSet c) y) :
    ∃ (a : C(Circle × I, ↥(connectedComponentIn (cutSet c) y))) (γ : C(Circle, ↥(⋃₀ 𝒯))),
      IsEssentialAnnulus a ∧
      range (fun p => (a p : M)) = connectedComponentIn (⋃₀ 𝒯' ∩ cutSet c) (c (x₀, s)) ∧
      (∀ z, (a (z, 0) : M) = c (γ z, s)) ∧ x₀ ∈ range γ ∧
      (∀ z, (γ z : M) ∈ ⋃₀ 𝒯') ∧
      ∀ z, (γ z : M) ∈ connectedComponentIn (⋃₀ 𝒯) x₀ := by
  have hq := mem_cutSet_end hc x₀ hs
  have hqf := mem_frontier_cutSet hc x₀ hs
  set q : M := c (x₀, s)
  set B : Set M := ⋃₀ 𝒯'
  have hqB : q ∈ B := (hv x₀ s).2 hx₀
  have hbd : Canon.manifoldBoundary 3 M = (𝓡∂ 3).boundary M := Canon.manifoldBoundary_eq_boundary
  have hBint : ∀ z ∈ B, z ∉ (𝓡∂ 3).boundary M := by
    rintro z ⟨S, hS, hz⟩
    exact disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary
      (TorusFamily.subset_interior_of_mem h' hS hz)
  have hKd : Disjoint (connectedComponentIn (B ∩ cutSet c) q) (Canon.manifoldBoundary 3 M) :=
    disjoint_left.2 fun z hz hzb => hBint z (connectedComponentIn_subset _ _ hz).1 (hbd ▸ hzb)
  have hK0 : q ∈ connectedComponentIn (B ∩ cutSet c) q := mem_connectedComponentIn ⟨hqB, hq⟩
  obtain ⟨a₀, ha₀, hra₀⟩ := hred q ⟨hqB, hq⟩ ⟨q, hK0, hqf⟩ hKd
  -- read the annulus in the given piece
  revert a₀
  rw [← connectedComponentIn_eq hy]
  intro a₀ ha₀ hra₀
  have hScomp : IsCompact (⋃₀ 𝒯) := (TorusFamily.finite h).isCompact_sUnion fun T hT =>
    TorusFamily.isCompact (TorusFamily.isIncompressibleTorus_of_mem h hT)
  have hQbd : Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) y) =
      Subtype.val ⁻¹' (c '' {p | p.2 = 1 ∨ p.2 = -1} ∪ (𝓡∂ 3).boundary M) :=
    manifoldBoundary_piece hScomp hc (connectedComponentIn_nonempty_iff.1 ⟨_, hy⟩)
  obtain ⟨⟨z₀, u⟩, hu⟩ := hra₀.symm.subset hK0
  have hu' : u = 0 ∨ u = 1 := (ha₀.mem_boundary_iff (z₀, u)).1 (by
    rw [hQbd]
    exact .inl ⟨(x₀, s), hs, hu.symm⟩)
  obtain ⟨a, ha, hra, z, hz⟩ : ∃ a : C(Circle × I, ↥(connectedComponentIn (cutSet c) y)),
      IsEssentialAnnulus a ∧
      range (fun p => (a p : M)) = connectedComponentIn (B ∩ cutSet c) q ∧
      ∃ z, (a (z, 0) : M) = q := by
    rcases hu' with rfl | rfl
    · exact ⟨a₀, ha₀, hra₀, z₀, hu⟩
    · refine ⟨turnOver a₀, ha₀.flip, ?_, z₀, by rw [turnOver_apply]; simpa using hu⟩
      rw [← hra₀]
      refine Subset.antisymm (range_subset_iff.2 fun p => ⟨(p.1, σ p.2), rfl⟩)
        (range_subset_iff.2 fun p => ⟨(p.1, σ p.2), ?_⟩)
      simp [turnOver_apply]
  -- the rim lies on the copy of the torus at the end `s`
  have hae : a (1, 0) ∈ connectedComponentIn
      (Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) y)) ⟨q, hy⟩ := by
    rw [← show a (z, 0) = ⟨q, hy⟩ from Subtype.ext hz]
    exact (isPreconnected_range (rim a 0).continuous).subset_connectedComponentIn (mem_range_self z)
      (range_subset_iff.2 fun w => (ha.mem_boundary_iff _).2 (.inl rfl)) (mem_range_self 1)
  obtain ⟨δ, -, hδ, hδT⟩ := exists_rim_eq_collar hScomp hc hint x₀ hs hy a ha (.inl rfl) hae
  refine ⟨a, δ, ha, hra, hδ,
    ⟨z, (Prod.ext_iff.1 (hc.injective ((hδ z).symm.trans hz))).1⟩, fun w => ?_, hδT⟩
  exact (hv (δ w) s).1 (hδ w ▸ (connectedComponentIn_subset _ _ (hra.subset ⟨(w, 0), rfl⟩)).1)

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- A simple loop of the tori in a crossing circle, pushed to an end of the band, is a
reparametrised rim of the annulus on that side. -/
theorem exists_side_annulus_comp_rim {𝒯 𝒯' : Set (Set M)}
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯')
    {c : ↥(⋃₀ 𝒯) × ℝ → M} (hc : Topology.IsOpenEmbedding c)
    (hint : range c ⊆ (𝓡∂ 3).interior M) (hv : IsVertical c (⋃₀ 𝒯'))
    (hred : IsReduced (⋃₀ 𝒯') (cutSet c)) (γ : C(Circle, ↥(⋃₀ 𝒯))) (hγi : Injective γ)
    (hγB : ∀ z, (γ z : M) ∈ ⋃₀ 𝒯') {y : M} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hy : c (γ 1, s) ∈ connectedComponentIn (cutSet c) y) :
    ∃ a : C(Circle × I, ↥(connectedComponentIn (cutSet c) y)), IsEssentialAnnulus a ∧
      range (fun p => (a p : M)) = connectedComponentIn (⋃₀ 𝒯' ∩ cutSet c) (c (γ 1, s)) ∧
      (∀ z, (a (z, 0) : M) ∈ c '' {p | p.2 = s}) ∧
      ∀ f : Circle → ↥(connectedComponentIn (cutSet c) y), (∀ z, (f z : M) = c (γ z, s)) →
        ∃ r : C(Circle, Circle), Injective r ∧ rim a 0 ∘ r = f := by
  obtain ⟨a, δ, ha, hra, hδ, ⟨z₀, hz₀⟩, -, -⟩ :=
    exists_side_annulus h h' hc hint hv hred (γ 1) (hγB 1) y s hs hy
  refine ⟨a, ha, hra, fun z => ⟨(δ z, s), rfl, (hδ z).symm⟩, fun f hf => ?_⟩
  have hγc : Continuous fun z => c (γ z, s) :=
    hc.continuous.comp (γ.continuous.prodMk continuous_const)
  have hfc : Continuous f :=
    Topology.IsEmbedding.subtypeVal.continuous_iff.2 (hγc.congr fun z => (hf z).symm)
  have hfi : Injective f := fun u v e => hγi (Prod.ext_iff.1 (hc.injective
    ((hf u).symm.trans ((congrArg Subtype.val e).trans (hf v))))).1
  have hScomp : IsCompact (⋃₀ 𝒯) := (TorusFamily.finite h).isCompact_sUnion fun T hT =>
    TorusFamily.isCompact (TorusFamily.isIncompressibleTorus_of_mem h hT)
  have hfb : ∀ z, f z ∈ Canon.manifoldBoundary 3 ↥(connectedComponentIn (cutSet c) y) := fun z => by
    rw [manifoldBoundary_piece hScomp hc (connectedComponentIn_nonempty_iff.1 ⟨_, hy⟩)]
    exact .inl ⟨(γ z, s), hs, (hf z).symm⟩
  have hfa : range f ⊆ range a := range_subset_iff.2 fun z => by
    have hK : ∀ w, c (γ w, s) ∈ ⋃₀ 𝒯' ∩ cutSet c := fun w =>
      ⟨(hv (γ w) s).2 (hγB w), (mem_cutSet_end hc (γ w) hs)⟩
    have hzK : c (γ z, s) ∈ connectedComponentIn (⋃₀ 𝒯' ∩ cutSet c) (c (γ 1, s)) :=
      (isPreconnected_range hγc).subset_connectedComponentIn (mem_range_self 1)
        (range_subset_iff.2 hK) (mem_range_self z)
    obtain ⟨w, hw⟩ := hra.symm.subset hzK
    exact ⟨w, Subtype.ext (hw.trans (hf z).symm)⟩
  have h0 : f 1 ∈ range (rim a 0) :=
    ⟨z₀, Subtype.ext (show (a (z₀, 0) : M) = f 1 by rw [hδ, hf, hz₀])⟩
  exact exists_comp_eq_of_range_subset (f := ⟨f, hfc⟩) (ha.injective_rim 0) hfi
    (ha.range_subset_rim (f := ⟨f, hfc⟩) hfb hfa h0)

/-- The pieces beside a crossing circle have fibrations with the slope of the circle on each
side. -/
theorem exists_hasSlope_crossing (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    {𝒯 𝒯' : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯') {c : ↥(⋃₀ 𝒯) × ℝ → M}
    (hc : Topology.IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)
    (hint : range c ⊆ (𝓡∂ 3).interior M) (hv : IsVertical c (⋃₀ 𝒯'))
    (hred : IsReduced (⋃₀ 𝒯') (cutSet c)) (γ : C(Circle, ↥(⋃₀ 𝒯))) (hγi : Injective γ)
    (hγB : ∀ z, (γ z : M) ∈ ⋃₀ 𝒯') (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ S : SeifertFibration ↥(connectedComponentIn (cutSet c) (c (γ 1, s))),
      ∀ s' : ℝ, (s' = 1 ∨ s' = -1) →
        c (γ 1, s') ∈ connectedComponentIn (cutSet c) (c (γ 1, s)) →
        ∀ f : Circle → ↥(connectedComponentIn (cutSet c) (c (γ 1, s))),
          (∀ z, (f z : M) = c (γ z, s')) → HasSlope S f := by
  have hmem := (mem_cutSet_end hc (γ 1) hs)
  have hne : 𝒯.Nonempty := by
    obtain ⟨T, hT, -⟩ := (γ 1).2
    exact ⟨T, hT⟩
  obtain ⟨hYb, hYSA⟩ := borderedPiece_of_collar hM hirr h hne hc h0 hint hmem
  have hYo : IsOrientableManifold ↥(connectedComponentIn (cutSet c) (c (γ 1, s))) :=
    manifold3IsOrientable_piece_tori hM (TorusFamily.finite h) (TorusFamily.pairwiseDisjoint h)
      (fun R => TorusFamily.isIncompressibleTorus_of_mem h) hc hmem
  have hScomp : IsCompact (⋃₀ 𝒯) := (TorusFamily.finite h).isCompact_sUnion fun T hT =>
    TorusFamily.isCompact (TorusFamily.isIncompressibleTorus_of_mem h hT)
  obtain ⟨a, ha, hra, harim, hafit⟩ := exists_side_annulus_comp_rim h h' hc hint hv hred γ hγi hγB
    hs (mem_connectedComponentIn hmem)
  -- the rims of the annulus are on ends, so the piece is Seifert fibred and toral
  have hY : IsToralPiece ↥(connectedComponentIn (cutSet c) (c (γ 1, s))) := by
    rcases hYSA with ⟨⟨S⟩⟩ | hA
    · exact hYb.isToralPiece_of_seifertFibration S
    obtain ⟨S, -⟩ := hYb.exists_hasSlope_of_isGeomAtoroidal hYo (hYb.isGeomAtoroidal hA) a ha
      fun i hi => by
      have hai := (ha.mem_boundary_iff ((1 : Circle), i)).2 hi
      rcases (manifoldBoundary_piece hScomp hc hmem).subset hai with hE | hb
      · exact nonempty_torus_component_end (TorusFamily.finite h) (TorusFamily.pairwiseDisjoint h)
          (fun R => TorusFamily.isIncompressibleTorus_of_mem h) hc h0 hint hmem ⟨_, hai⟩ hE
      · obtain ⟨R, hR, haR⟩ :=
          (connectedComponentIn_subset _ _ (hra.subset (mem_range_self ((1 : Circle), i)))).1
        exact absurd hb (disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary
          (TorusFamily.subset_interior_of_mem h' hR haR))
    exact hYb.isToralPiece_of_seifertFibration S
  have hcases : ∀ s', (s' = 1 ∨ s' = -1) → s' = s ∨ s' = -s := fun s' hs' => by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp
  by_cases hother : c (γ 1, -s) ∈ connectedComponentIn (cutSet c) (c (γ 1, s))
  · obtain ⟨b, hb, hrb, hbrim, hbfit⟩ := exists_side_annulus_comp_rim h h' hc hint hv hred γ hγi
      hγB (s := -s) (by rcases hs with rfl | rfl <;> simp) hother
    -- different copies of the torus are different components of the boundary
    have hfar : b (1, 0) ∉ connectedComponentIn (Canon.manifoldBoundary 3
        ↥(connectedComponentIn (cutSet c) (c (γ 1, s)))) (a (1, 0)) := fun hb0 => by
      obtain ⟨⟨u, t⟩, (ht : t = s), hu⟩ := harim 1
      obtain rfl := ht
      rw [show a (1, 0) = ⟨c (u, t), hu ▸ (a (1, 0)).2⟩ from Subtype.ext hu.symm,
        connectedComponentIn_boundary_piece hScomp hc hint u hs] at hb0
      obtain ⟨v, ⟨-, hvt⟩, hvb⟩ := hb0
      obtain ⟨v', (hv' : v'.2 = -t), hvb'⟩ := hbrim 1
      rw [← hc.injective (hvb'.trans hvb.symm), hv'] at hvt
      rcases hs with rfl | rfl <;> norm_num at hvt
    have hab : Disjoint (range a) (range b) ∨ range a = range b := by
      refine (em (Disjoint (range a) (range b))).imp_right fun hd => ?_
      obtain ⟨_, ⟨u, rfl⟩, w, hw⟩ := not_disjoint_iff.1 hd
      refine Subtype.val_injective.image_injective ?_
      rw [← range_comp, ← range_comp]
      exact hra.trans (((connectedComponentIn_eq (hra.subset ⟨u, rfl⟩)).trans
        (connectedComponentIn_eq (hrb.subset ⟨w, congrArg Subtype.val hw⟩)).symm).trans hrb.symm)
    obtain ⟨S, hSa, hSb⟩ := exists_hasSlope_pair hY hYo hYSA ha hb hfar hab
    refine ⟨S, fun s' hs' _ f hf => ?_⟩
    obtain rfl | rfl := hcases s' hs'
    · obtain ⟨r, hr, rfl⟩ := hafit f hf
      exact hSa.comp r hr
    · obtain ⟨r, hr, rfl⟩ := hbfit f hf
      exact hSb.comp r hr
  · obtain ⟨S, hSa, -⟩ := exists_hasSlope hY hYo hYSA ha
    refine ⟨S, fun s' hs' hm f hf => ?_⟩
    obtain rfl | rfl := hcases s' hs'
    · obtain ⟨r, hr, rfl⟩ := hafit f hf
      exact hSa.comp r hr
    · exact absurd hm hother

/-- A minimal decomposition is crossed by no family of incompressible tori that is in
reduced position to it. -/
theorem disjoint_of_isReduced (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    {𝒯 𝒯' : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮)
    (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯') {c : ↥(⋃₀ 𝒯) × ℝ → M}
    (hc : Topology.IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)
    (hint : range c ⊆ (𝓡∂ 3).interior M) (hv : IsVertical c (⋃₀ 𝒯'))
    (hred : IsReduced (⋃₀ 𝒯') (cutSet c)) : Disjoint (⋃₀ 𝒯) (⋃₀ 𝒯') := by
  rw [Set.disjoint_left]
  intro p hpT hpB
  obtain ⟨T, hT, hpTT⟩ := id hpT
  obtain ⟨a, γ, ha, -, hγ, -, hγB, hγT⟩ := exists_side_annulus h h' hc hint hv hred ⟨p, hpT⟩ hpB
    (c (⟨p, hpT⟩, 1)) 1 (.inl rfl)
    (mem_connectedComponentIn (mem_cutSet_end hc _ (.inl rfl)))
  have hγi : Injective γ := fun z w e => ha.injective_rim 0 <|
    show a (z, 0) = a (w, 0) from Subtype.ext (by rw [hγ, hγ, e])
  have hγT' : ∀ z, (γ z : M) ∈ T := fun z =>
    TorusFamily.connectedComponentIn_sUnion_tori h hT hpTT ▸ hγT z
  exact hleast _ (sdiff_singleton_ssubset.2 hT) (isTorusDecomposition_sdiff_of_hasSlope hM h hT
    hc h0 γ hγT' (exists_hasSlope_crossing hM hirr h h' hc h0 hint hv hred γ hγi hγB))

end NormalSurfaces.TorusUniqueness

end
