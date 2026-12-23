/-
The components of a domain of a closed surface that is bounded by circles.
-/
import Canon.HomologyTheories.Proofs.Surface.CollaredDomain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SurfaceDomain
import Canon.Lemmas.Surface.KernelCovering
import Canon.Topology.DeformationRetract

/-!
# Components of domains of closed surfaces

A component of a domain that is bounded by disjoint circles is open in the domain and is bounded by
those of the circles that it contains.  The region between a collared domain and a larger domain is
bounded by the circles of both.

## Main results

* `Surface.exists_isOfType_component`: the components and their types.
* `Surface.isPreconnected_of_isDeformationRetract`: a space that retracts by deformation onto a
  connected set is connected.
* `Surface.frontier_region`: the region between two domains.
-/

open Set Function Topology HomologyTheories

noncomputable section

namespace Surface

open FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S] {g : ℕ} {K N D : Set S} {κ : Type}
  {β : κ → Circle × ℝ → S}

/-- **Components of a domain bounded by circles.** -/
theorem exists_isOfType_component (hS : IsOfType S g 0 0) {W : Set S} (hW : IsClosed W)
    (hreg : closure (interior W) = W) {ι : Type} [Finite ι] {γ : ι → Circle → S}
    (hγ : ∀ i, IsEmbedding (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hfr : frontier W = ⋃ i, range (γ i)) {x : S} (hx : x ∈ W) :
    IsClosed (connectedComponentIn W x) ∧ IsClosed (W \ connectedComponentIn W x) ∧
      frontier (connectedComponentIn W x) =
        ⋃ i : {i // range (γ i) ⊆ connectedComponentIn W x}, range (γ i) ∧
      ∃ h, IsOfType (connectedComponentIn W x) h
        (Nat.card {i // range (γ i) ⊆ connectedComponentIn W x}) 0 := by
  have := hS.t2Space
  have := hS.locallyPathConnectedSpace
  set P := connectedComponentIn W x with hP
  have hxP : x ∈ P := mem_connectedComponentIn hx
  have hPW : P ⊆ W := connectedComponentIn_subset W x
  have hgrow : ∀ {A : Set S}, IsPreconnected A → A ⊆ W → (A ∩ P).Nonempty → A ⊆ P :=
    fun hA hAW ⟨y, hyA, hyP⟩ =>
      (hA.subset_connectedComponentIn hyA hAW).trans (connectedComponentIn_eq hyP).ge
  have hPc : IsClosed P := isClosed_of_closure_subset <|
    hgrow isPreconnected_connectedComponentIn.closure (closure_minimal hPW hW)
      ⟨x, subset_closure hxP, hxP⟩
  -- collars along the frontier
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  choose β hβ hβ0 using fun i => exists_band_of_isEmbedding hS (hγ i)
  obtain ⟨c, hc, hc0⟩ := SkeinStructure.Guts.exists_isCollaredPiece hW hreg
    (fun i => β (e.symm i)) (fun i => hβ _)
    (by
      simp only [hβ0]
      exact fun i j hij => hd (e.symm.injective.ne hij))
    (by
      simp only [hβ0]
      rw [hfr, ← e.symm.surjective.iUnion_comp])
  -- a neighbourhood of each point of the piece is in it, as far as it is in the domain
  have hopen : ∀ y ∈ P, ∃ O : Set S, IsOpen O ∧ y ∈ O ∧ O ∩ W ⊆ P := fun y hy => by
    by_cases hyi : y ∈ interior W
    · obtain ⟨O, ⟨hO, hyO, hOc⟩, hOW⟩ :=
        (LocallyConnectedSpace.open_connected_basis y).mem_iff.1 (isOpen_interior.mem_nhds hyi)
      exact ⟨O, hO, hyO, inter_subset_left.trans
        (hgrow hOc.isPreconnected (hOW.trans interior_subset) ⟨y, hyO, hy⟩)⟩
    · obtain ⟨⟨i, z⟩, hz⟩ := hc.frontier_eq.subset ⟨subset_closure (hPW hy), hyi⟩
      have hz : c ((i, z), 0) = y := hz
      refine ⟨c '' {p | p.1.1 = i}, hc.isOpenEmbedding.isOpenMap _
        ((isOpen_discrete {i}).preimage (continuous_fst.comp continuous_fst)),
        ⟨((i, z), 0), rfl, hz⟩, ?_⟩
      rintro _ ⟨⟨⟨⟨j, w⟩, t⟩, hj, rfl⟩, hyW⟩
      obtain rfl : j = i := hj
      have ht := (hc.mem_iff _ _).1 hyW
      refine hgrow (A := (fun p : Circle × ℝ => c ((j, p.1), p.2)) '' (univ ×ˢ Iic 0))
        ((isPreconnected_univ.prod isPreconnected_Iic).image _
          (hc.isOpenEmbedding.continuous.comp (by fun_prop)).continuousOn)
        (image_subset_iff.2 fun p hp => (hc.mem_iff _ _).2 hp.2)
        ⟨y, ⟨(z, 0), ⟨trivial, self_mem_Iic⟩, hz⟩, hy⟩ ⟨(w, t), ⟨trivial, ht⟩, rfl⟩
  choose! O hO hyO hOP using hopen
  have hPO : P = W ∩ ⋃ y ∈ P, O y := by
    refine Subset.antisymm (fun y hy => ⟨hPW hy, mem_biUnion hy (hyO y hy)⟩) ?_
    rintro y ⟨hyW, hy⟩
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hy
    exact hOP z hz ⟨hyz, hyW⟩
  set U := ⋃ y ∈ P, O y with hU
  have hUo : IsOpen U := isOpen_biUnion hO
  have hint : interior P = interior W ∩ U := by rw [hPO, interior_inter, hUo.interior_eq]
  have hWP : IsClosed (W \ P) := by
    have : W \ P = W \ U := by
      ext y
      refine ⟨fun h => ⟨h.1, fun h' => h.2 (hPO.symm.subset ⟨h.1, h'⟩)⟩, fun h =>
        ⟨h.1, fun h' => h.2 (hPO.subset h').2⟩⟩
    rw [this]
    exact hW.sdiff hUo
  have hregP : closure (interior P) = P := by
    refine (closure_minimal interior_subset hPc).antisymm fun y hy => ?_
    rw [hint, inter_comm]
    refine hUo.inter_closure ⟨(hPO.subset hy).2, hreg.symm.subset (hPW hy)⟩
  have hfrP : frontier P = ⋃ i : {i // range (γ i) ⊆ P}, range (γ i) := by
    have h1 : frontier P = frontier W ∩ P := by
      rw [hPc.frontier_eq, hW.frontier_eq, hint]
      ext y
      refine ⟨fun h => ⟨⟨hPW h.1, fun h' => h.2 ⟨h', (hPO.subset h.1).2⟩⟩, h.1⟩, fun h =>
        ⟨h.2, fun h' => h.1.2 h'.1⟩⟩
    rw [h1, hfr]
    ext y
    constructor
    · rintro ⟨hy, hyP⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨⟨i, hgrow (isPreconnected_range (hγ i).continuous)
        ((subset_iUnion _ i).trans (hfr.symm.subset.trans hW.frontier_subset)) ⟨y, hi, hyP⟩⟩, hi⟩
    · intro hy
      obtain ⟨⟨i, hi⟩, hyi⟩ := mem_iUnion.1 hy
      exact ⟨mem_iUnion.2 ⟨i, hyi⟩, hi hyi⟩
  refine ⟨hPc, hWP, hfrP, ?_⟩
  let e' := Finite.equivFin {i // range (γ i) ⊆ P}
  obtain ⟨h, hh, -⟩ := exists_isOfType_of_frontier hS hPc
    ⟨⟨x, hxP⟩, isPreconnected_connectedComponentIn⟩ hregP (γ := fun i => γ (e'.symm i))
    (fun i => hγ _)
    (fun i j hij => hd (Subtype.val_injective.ne (e'.symm.injective.ne hij)))
    (by rw [hfrP, ← e'.symm.surjective.iUnion_comp])
  exact ⟨h, hh⟩

/-- A space that retracts by deformation onto a connected subset is connected. -/
theorem isPreconnected_of_isDeformationRetract
    (hK : Topology.IsDeformationRetract (Subtype.val ⁻¹' K : Set N)) (hKc : IsPreconnected K)
    (hKN : K ⊆ N) : IsPreconnected N := by
  obtain ⟨r, hr, ⟨H⟩⟩ := hK
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rcases N.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact isPreconnected_empty
    · exact (hr ⟨x, hx⟩).elim
  refine isPreconnected_of_forall x₀ fun y hy => ?_
  have hp : IsPreconnected (range fun t => (H (t, ⟨y, hy⟩) : S)) :=
    isPreconnected_range (continuous_subtype_val.comp (H.continuous.comp (by fun_prop)))
  refine ⟨K ∪ range fun t => (H (t, ⟨y, hy⟩) : S), union_subset hKN ?_, .inl hx₀,
    .inr ⟨0, by simp⟩, hKc.union (r ⟨y, hy⟩ : S) (hr _) ⟨1, by simp⟩ hp⟩
  rintro _ ⟨t, rfl⟩
  exact Subtype.coe_prop _

/-- The region between a collared domain and a larger domain. -/
theorem frontier_region (hD : IsCollaredDomain D β) (hDc : IsClosed D) (hN : IsClosed N)
    (hreg : closure (interior N) = N) (hDN : D ⊆ interior N) :
    closure (interior (N \ interior D)) = N \ interior D ∧
      frontier (N \ interior D) = (⋃ i, range fun z => β i (z, 0)) ∪ frontier N := by
  have hW : IsClosed (N \ interior D) := hN.sdiff isOpen_interior
  have hfr : frontier D = ⋃ i, range fun z => β i (z, 0) := by
    rw [hD.frontier_eq]
    refine iUnion_congr fun i => ?_
    ext y
    simp
  -- the middle circles are limits from both sides
  have hlim : ∀ i z (O : Set S), IsOpen O → β i (z, 0) ∈ O → ∃ t > 0, β i (z, t) ∈ O ∧
      β i (z, -t) ∈ O := fun i z O hO h => by
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, β i (z, t) ∈ O ∧ β i (z, -t) ∈ O := by
      have hc := (hD.isOpenEmbedding i).continuous
      refine Filter.Eventually.and ?_ ?_
      · exact ((hc.comp (Continuous.prodMk_right z)).tendsto 0).eventually (hO.mem_nhds h)
      · exact ((hc.comp ((Continuous.prodMk_right z).comp continuous_neg)).tendsto 0).eventually
          (hO.mem_nhds (by simpa using h))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨ε / 2, by positivity, hball (by simp [abs_of_pos hε, hε])⟩
  have hint : interior (N \ interior D) = interior N \ D := by
    refine Subset.antisymm (fun y hy => ?_) (interior_maximal
      (sdiff_subset_sdiff interior_subset interior_subset) (isOpen_interior.sdiff hDc))
    refine ⟨interior_mono sdiff_subset hy, fun hyD => ?_⟩
    have hyf : y ∈ frontier D := by
      rw [hDc.frontier_eq]
      exact ⟨hyD, (interior_subset hy).2⟩
    rw [hfr] at hyf
    obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hyf
    obtain ⟨t, ht, -, h⟩ := hlim i z _ isOpen_interior hy
    refine (interior_subset h).2 (interior_maximal (s := D) (t := β i '' (univ ×ˢ Iio 0)) ?_
      ((hD.isOpenEmbedding i).isOpenMap _ (isOpen_univ.prod isOpen_Iio))
      ⟨(z, -t), ⟨trivial, by simpa using ht⟩, rfl⟩)
    rintro _ ⟨⟨w, s⟩, ⟨-, hs⟩, rfl⟩
    exact (hD.mem_iff i w s).2 (le_of_lt hs)
  refine ⟨(closure_minimal interior_subset hW).antisymm fun y hy => ?_, ?_⟩
  · rw [hint]
    by_cases hyD : y ∈ D
    · have hyf : y ∈ frontier D := by
        rw [hDc.frontier_eq]
        exact ⟨hyD, hy.2⟩
      rw [hfr] at hyf
      obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hyf
      refine mem_closure_iff.2 fun O hO hyO => ?_
      obtain ⟨t, ht, h, -⟩ := hlim i z _ (hO.inter isOpen_interior) ⟨hyO, hDN hyD⟩
      exact ⟨_, h.1, h.2, fun h' => not_lt.2 ((hD.mem_iff i z t).1 h') ht⟩
    · rw [sdiff_eq, inter_comm]
      exact hDc.isOpen_compl.inter_closure ⟨hyD, hreg.symm.subset hy.1⟩
  · rw [hW.frontier_eq, hint, ← hfr, hDc.frontier_eq, hN.frontier_eq]
    ext y
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hyD : y ∈ D
      · exact .inl ⟨hyD, h2⟩
      · exact .inr ⟨h1, fun h => h3 ⟨h, hyD⟩⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨interior_subset (hDN h1), h2⟩, fun h => h.2 h1⟩
      · exact ⟨⟨h1, fun h => h2 (hDN (interior_subset h))⟩, fun h => h2 h.1⟩

end Surface
