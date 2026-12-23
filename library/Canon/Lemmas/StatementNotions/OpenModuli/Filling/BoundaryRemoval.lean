/-
A surface without a closed part of its boundary is a surface without finitely many points.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.CircleCollapse
import Canon.Lemmas.Surface.DiscShrink
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact

/-!
# Removing a closed part of the boundary of a surface

Let `P` be a closed part of the boundary of a compact surface with finitely many components. The
surface without `P` is homeomorphic to a compact surface without one point for each component of
`P`: an arc of `P` is collapsed to a point of the boundary, and a circle of `P` to an interior
point.

## Main results

* `StatementNotions.OpenModuli.exists_homeomorph_compl_finite`.
-/

open Set Metric Topology Complex Function

noncomputable section

namespace StatementNotions.OpenModuli

/-- A continuous map of a compact space onto a Hausdorff space that is injective off a set `A`, and
takes no value there that it takes in `A`, identifies the complement of `A` with the complement of
its image. -/
theorem nonempty_homeomorph_compl_of_collapse {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f)
    (hs : Surjective f) {A : Set X} (h : ∀ x ∉ A, ∀ y, f x = f y → x = y) :
    Nonempty (↥Aᶜ ≃ₜ ↥(f '' A)ᶜ) := by
  have hpre : Aᶜ = f ⁻¹' (f '' A)ᶜ := by
    ext x
    refine ⟨?_, fun hx hxA => hx (mem_image_of_mem f hxA)⟩
    rintro hx ⟨y, hy, hxy⟩
    exact hx (h x hx y hxy.symm ▸ hy)
  have hb : Bijective ((f '' A)ᶜ.restrictPreimage f) :=
    ⟨fun x y hxy => Subtype.ext (h x (hpre.ge x.2) y (congrArg Subtype.val hxy)),
      (f '' A)ᶜ.restrictPreimage_surjective hs⟩
  exact ⟨(Homeomorph.setCongr hpre).trans
    ((Equiv.ofBijective _ hb).toHomeomorphOfContinuousClosed (hf.restrictPreimage)
      (hf.isClosedMap.restrictPreimage _))⟩

section Discs

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Finite ι] {D : ι → ℂ → M}

/-- Finitely many discs with disjoint closures are the unit discs of planes that are disjoint. -/
theorem exists_disjoint_discs {D₀ : ι → EuclideanSpace ℝ (Fin 2) → M}
    (hD₀ : ∀ j, IsOpenEmbedding (D₀ j))
    (hd : Pairwise fun i j => Disjoint (D₀ i '' closedBall 0 1) (D₀ j '' closedBall 0 1)) :
    ∃ D : ι → ℂ → M, (∀ j, IsOpenEmbedding (D j)) ∧
      (Pairwise fun i j => Disjoint (range (D i)) (range (D j))) ∧
      ∀ j, D j '' ball 0 1 = D₀ j '' ball 0 1 ∧ D j '' sphere 0 1 = D₀ j '' sphere 0 1 := by
  have hK : ∀ j, IsCompact (D₀ j '' closedBall 0 1) := fun j =>
    (isCompact_closedBall 0 1).image (hD₀ j).continuous
  obtain ⟨O, hO, hOd⟩ := Pairwise.exists_mem_filter_of_disjoint
    (l := fun j => 𝓝ˢ (D₀ j '' closedBall 0 1)) fun i j hij =>
      (SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij)).disjoint_nhdsSet
  choose D' hD' hr _ hb _ hs using fun j => Surface.exists_isOpenEmbedding_range_subset (hD₀ j)
    isOpen_interior (subset_interior_iff_mem_nhdsSet.2 (hO j))
  let E : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := orthonormalBasisOneI.repr
  refine ⟨fun j => D' j ∘ E, fun j => (hD' j).comp E.toHomeomorph.isOpenEmbedding,
    fun i j hij => (hOd hij).mono ?_ ?_, fun j => ⟨?_, ?_⟩⟩
  · exact (range_comp_subset_range _ _).trans ((hr i).trans interior_subset)
  · exact (range_comp_subset_range _ _).trans ((hr j).trans interior_subset)
  · rw [image_comp, E.image_ball, map_zero, hb]
  · rw [image_comp, E.image_sphere, map_zero, hs]

/-- Maps of the plane that are the identity far out are transported along disjoint planes. -/
theorem exists_transport (hD : ∀ j, IsOpenEmbedding (D j))
    (hd : Pairwise fun i j => Disjoint (range (D i)) (range (D j))) {F : ι → ℂ → ℂ}
    (hF : ∀ j, Continuous (F j)) (hF2 : ∀ j z, 2 ≤ ‖z‖ → F j z = z) :
    ∃ f : M → M, Continuous f ∧ (∀ j z, f (D j z) = D j (F j z)) ∧
      ∀ x ∉ ⋃ j, range (D j), f x = x := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨id, continuous_id, fun j => h.elim j, fun x _ => rfl⟩
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let D' : ι × ℂ → M := fun p => D p.1 p.2
  have hD' : IsOpenEmbedding D' := by
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun j => (hD j).continuous) ?_ fun U hU => ?_
    · rintro ⟨i, z⟩ ⟨j, w⟩ h
      obtain rfl : i = j := by_contra fun hij =>
        disjoint_left.1 (hd hij) (mem_range_self z) ⟨w, h.symm⟩
      exact Prod.ext rfl ((hD i).injective h)
    · have : D' '' U = ⋃ j, D j '' (Prod.mk j ⁻¹' U) := by
        ext x
        simp [D']
      rw [this]
      exact isOpen_iUnion fun j => (hD j).isOpenMap _ (hU.preimage (by fun_prop))
  let F' : ι × ℂ → ι × ℂ := fun p => (p.1, F p.1 p.2)
  have hF' : Continuous F' := continuous_prod_of_discrete_left.2 fun j =>
    continuous_const.prodMk (hF j)
  refine ⟨RadialCollapse.transport hD' F', ?_, fun j z =>
    RadialCollapse.transport_apply hD' F' (j, z), fun x hx =>
      RadialCollapse.transport_of_notMem hD' F' ?_⟩
  · have := RadialCollapse.continuousOn_transport hD' isOpen_univ
      (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 2)) hF'.continuousOn
      (f := F') fun p hp => Prod.ext rfl (hF2 _ _ ?_)
    · rwa [compl_univ, image_empty, compl_empty, continuousOn_univ] at this
    · by_contra hlt
      exact hp ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_le.1 hlt).le⟩
  · rintro ⟨p, rfl⟩
    exact hx (mem_iUnion.2 ⟨p.1, p.2, rfl⟩)

omit [T2Space M] [Finite ι] in
/-- A point of the plane `D j` lies in the union of the images of the sets `S i` exactly when it
comes from `S j`. -/
theorem apply_mem_iUnion_image_iff (hD : ∀ j, IsOpenEmbedding (D j))
    (hd : Pairwise fun i j => Disjoint (range (D i)) (range (D j))) {S : ι → Set ℂ} {j : ι}
    {z : ℂ} : D j z ∈ ⋃ i, D i '' S i ↔ z ∈ S j := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨j, z, h, rfl⟩⟩
  obtain ⟨i, w, hw, hwz⟩ := mem_iUnion.1 h
  obtain rfl : i = j := by_contra fun hij =>
    disjoint_left.1 (hd hij) (mem_range_self w) ⟨z, hwz.symm⟩
  rwa [← (hD i).injective hwz]

omit [T2Space M] [Finite ι] in
/-- A connected part of the union of disjoint planes that meets one of them lies in it. -/
theorem subset_range_of_isPreconnected (hD : ∀ j, IsOpenEmbedding (D j))
    (hd : Pairwise fun i j => Disjoint (range (D i)) (range (D j))) {T : Set M}
    (hT : IsPreconnected T) (hTD : T ⊆ ⋃ j, range (D j)) {j : ι} {z : ℂ} (hz : D j z ∈ T) :
    T ⊆ range (D j) := by
  refine hT.subset_left_of_subset_union (v := ⋃ i ∈ {i | i ≠ j}, range (D i))
    (hD j).isOpen_range (isOpen_biUnion fun i _ => (hD i).isOpen_range)
    (disjoint_iUnion₂_right.2 fun i hi => hd (Ne.symm hi)) (fun t ht => ?_)
    ⟨_, hz, mem_range_self z⟩
  obtain ⟨i, w, rfl⟩ := mem_iUnion.1 (hTD ht)
  by_cases hi : i = j
  · exact Or.inl (hi ▸ mem_range_self w)
  · exact Or.inr (mem_iUnion₂.2 ⟨i, hi, mem_range_self w⟩)

/-- **Collapsing closed parts of finitely many circles.**  Let `S j` be closed parts of the unit
circles of disjoint planes `D j` in a compact space. A map of the space onto itself is injective off
the open unit discs and the `S j`, and identifies two points of the `S j` exactly when a connected
part of them contains both. It preserves the disc of `D j`, or collapses it to its centre if `S j`
is the whole circle. -/
theorem exists_circles_collapse [CompactSpace M] (hD : ∀ j, IsOpenEmbedding (D j))
    (hd : Pairwise fun i j => Disjoint (range (D i)) (range (D j))) {S : ι → Set ℂ}
    (hS : ∀ j, IsClosed (S j)) (hsub : ∀ j, S j ⊆ sphere 0 1) (hne : ∀ j, (S j).Nonempty) :
    ∃ f : M → M, Continuous f ∧ Surjective f ∧
      (∀ x ∉ ⋃ j, D j '' (ball 0 1 ∪ S j), ∀ y, f x = f y → x = y) ∧
      (∀ T ⊆ ⋃ j, D j '' S j, IsPreconnected T → ∀ x ∈ T, ∀ y ∈ T, f x = f y) ∧
      (∀ x ∈ ⋃ j, D j '' S j, ∀ y ∈ ⋃ j, D j '' S j, f x = f y →
        ∃ T ⊆ ⋃ j, D j '' S j, IsPreconnected T ∧ x ∈ T ∧ y ∈ T) ∧
      (∀ j, S j ≠ sphere 0 1 → f '' (D j '' ball 0 1) = D j '' ball 0 1 ∧
        f '' (D j '' S j) ⊆ D j '' sphere 0 1) ∧
      ∀ j, S j = sphere 0 1 → ∀ z, ‖z‖ ≤ 1 → f (D j z) = D j 0 := by
  choose F hFc hFs hF2 hFi hFT hFS hFn hF0 using fun j =>
    exists_circleCollapse (hS j) (hsub j) (hne j)
  obtain ⟨f, hf, hfD, hf0⟩ := exists_transport hD hd hFc hF2
  have hij : ∀ i j z w, D i z = D j w → i = j := fun i j z w h => by_contra fun hij =>
    disjoint_left.1 (hd hij) (mem_range_self z) ⟨w, h.symm⟩
  refine ⟨f, hf, fun x => ?_, fun x hx y h => ?_, fun T hTS hT x hx y hy => ?_,
    fun x hx y hy h => ?_, fun j hj => ⟨?_, ?_⟩, fun j hj z hz => ?_⟩
  · by_cases hx : x ∈ ⋃ j, range (D j)
    · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨w, rfl⟩ := hFs j z
      exact ⟨D j w, hfD j w⟩
    · exact ⟨x, hf0 x hx⟩
  · by_cases hx' : x ∈ ⋃ j, range (D j) <;> by_cases hy' : y ∈ ⋃ j, range (D j)
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx'
      obtain ⟨j, w, rfl⟩ := mem_iUnion.1 hy'
      rw [hfD, hfD] at h
      obtain rfl := hij _ _ _ _ h
      rw [hFi i z (fun hz => hx (mem_iUnion.2 ⟨i, z, hz, rfl⟩)) w ((hD i).injective h)]
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx'
      rw [hfD, hf0 y hy'] at h
      exact (hy' (mem_iUnion.2 ⟨i, _, h⟩)).elim
    · obtain ⟨j, w, rfl⟩ := mem_iUnion.1 hy'
      rw [hfD, hf0 x hx'] at h
      exact (hx' (mem_iUnion.2 ⟨j, _, h.symm⟩)).elim
    · rwa [hf0 x hx', hf0 y hy'] at h
  · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (hTS hx)
    have hTj : T ⊆ range (D j) := subset_range_of_isPreconnected hD hd hT
      (hTS.trans (iUnion_mono fun i => image_subset_range _ _)) hx
    obtain ⟨w, rfl⟩ := hTj hy
    have hT' : IsPreconnected (D j ⁻¹' T) := by
      rw [← (hD j).isInducing.isPreconnected_image, image_preimage_eq_of_subset hTj]
      exact hT
    rw [hfD, hfD, hFT j (D j ⁻¹' T) (fun t ht =>
      (apply_mem_iUnion_image_iff hD hd).1 (hTS ht)) hT' z hx w hy]
  · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 hy
    rw [hfD, hfD] at h
    obtain rfl := hij _ _ _ _ h
    obtain ⟨T, hTS, hT, hzT, hwT⟩ := hFS i z hz w hw ((hD i).injective h)
    exact ⟨D i '' T, (image_mono hTS).trans (subset_iUnion (fun i => D i '' S i) i),
      hT.image _ (hD i).continuous.continuousOn, mem_image_of_mem _ hzT, mem_image_of_mem _ hwT⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hfD]
      refine mem_image_of_mem _ ?_
      rwa [mem_ball_zero_iff, hFn j hj, ← mem_ball_zero_iff]
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, rfl⟩ := hFs j z
      refine ⟨_, mem_image_of_mem _ ?_, hfD j w⟩
      rwa [mem_ball_zero_iff, hFn j hj, ← mem_ball_zero_iff] at hz
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hfD]
    refine mem_image_of_mem _ ?_
    rw [mem_sphere_zero_iff_norm, hFn j hj, ← mem_sphere_zero_iff_norm]
    exact hsub j hz
  · rw [hfD, hF0 j hj z hz]

end Discs

/-- A map that identifies exactly the points of the same component takes as many values as there
are components. -/
theorem ncard_range_of_forall_eq_iff {X Y : Type*} [TopologicalSpace X]
    [Finite (ConnectedComponents X)] {Φ : X → Y}
    (h : ∀ x y, Φ x = Φ y ↔ (x : ConnectedComponents X) = y) :
    (range Φ).Finite ∧ (range Φ).ncard = Nat.card (ConnectedComponents X) := by
  let s : ConnectedComponents X → X := surjInv ConnectedComponents.surjective_coe
  have hs : ∀ c, (s c : ConnectedComponents X) = c := surjInv_eq _
  have hr : range Φ = range (Φ ∘ s) := by
    refine Subset.antisymm ?_ (range_comp_subset_range _ _)
    rintro _ ⟨x, rfl⟩
    exact ⟨x, (h _ _).2 (hs x)⟩
  have hi : Injective (Φ ∘ s) := fun c c' hc => by rw [← hs c, ← hs c', (h _ _).1 hc]
  rw [hr]
  exact ⟨finite_range _, by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective _ hi).symm]⟩

/-- **A closed part of the boundary of a surface becomes a finite set.**  Let `P` be a closed part
of the boundary of a compact surface that meets every circle and has finitely many components. The
surface without `P` is a compact surface `K` of the same genus without a finite set `Q` that meets
every circle and has one point for every component of `P`; the points of `Q` in the interior stand
for the circles that `P` contains. -/
theorem exists_homeomorph_compl_finite {W : Type*} [TopologicalSpace W] {g b : ℕ}
    (hW : Surface.IsOfType W g b 0) {P : Set W} (hP : IsClosed P)
    (hPb : P ⊆ TopManifold.boundary 2 W) [Finite (ConnectedComponents P)]
    (hmeet : ∀ y ∈ TopManifold.boundary 2 W,
      (connectedComponentIn (TopManifold.boundary 2 W) y ∩ P).Nonempty) :
    ∃ (b' : ℕ) (K : Set (Surface.standard g)) (Q : Set K), Surface.IsOfType K g b' 0 ∧ Q.Finite ∧
      Q.ncard = Nat.card (ConnectedComponents P) ∧
      b' + (Q \ TopManifold.boundary 2 K).ncard = b ∧ (b' = 0 → P = TopManifold.boundary 2 W) ∧
      (∀ y ∈ TopManifold.boundary 2 K,
        (connectedComponentIn (TopManifold.boundary 2 K) y ∩ Q).Nonempty) ∧
      Nonempty (↥Pᶜ ≃ₜ ↥Qᶜ) := by
  classical
  have := hW.compactSpace
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  have hpl : ∀ x : Surface.standard g, Surface.IsPlanarAt x := fun x =>
    Surface.StandardModel.exists_chart g x
  obtain ⟨D₀, P₀, hD₀, hd₀, -, hP₀, ⟨e⟩⟩ := hW
  obtain rfl := Finset.card_eq_zero.1 hP₀
  obtain ⟨D, hD, hd, hDD⟩ := exists_disjoint_discs hD₀ hd₀
  have hij : ∀ {i j z w}, D i z = D j w → i = j := fun {i j z w} h => by_contra fun hij =>
    disjoint_left.1 (hd hij) (mem_range_self z) ⟨w, h.symm⟩
  -- the surface inside the closed surface
  let ε : W → Surface.standard g := fun x => (e x : Surface.standard g)
  have hε : IsEmbedding ε := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hεr : range ε = (⋃ j, D j '' ball 0 1)ᶜ := by
    have : range ε = range (Subtype.val ∘ e) := rfl
    rw [this, range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe, Finset.coe_empty,
      union_empty]
    simp only [(hDD _).1]
  have hbd : ∀ x, x ∈ TopManifold.boundary 2 W ↔ ε x ∈ ⋃ j, D j '' sphere 0 1 := fun x => by
    rw [← e.injective.mem_set_image, TopManifold.image_boundary,
      Surface.mem_boundary_compl_discs_iff D₀ _ hpl hD₀ hd₀ (Finset.finite_toSet _) (by simp)]
    simp only [(hDD _).2]
    rfl
  -- the parts of the circles
  let S : Fin b → Set ℂ := fun j => {z | z ∈ sphere 0 1 ∧ D j z ∈ ε '' P}
  have hεP : ε '' P = ⋃ j, D j '' S j := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨j, z, hz, hzp⟩ := mem_iUnion.1 ((hbd p).1 (hPb hp))
      exact mem_iUnion.2 ⟨j, z, ⟨hz, hzp ▸ mem_image_of_mem ε hp⟩, hzp⟩
    · intro hx
      obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx
      exact hz.2
  have hS : ∀ j, IsClosed (S j) := fun j => isClosed_sphere.inter
    ((hP.isCompact.image hε.continuous).isClosed.preimage (hD j).continuous)
  have hne : ∀ j, (S j).Nonempty := fun j => by
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    obtain ⟨y, hy⟩ : D j 1 ∈ range ε := by
      rw [hεr]
      intro h
      have := (apply_mem_iUnion_image_iff hD hd).1 h
      simp at this
    have hyb : y ∈ TopManifold.boundary 2 W := (hbd y).2 (hy ▸ mem_iUnion.2 ⟨j, 1, h1, rfl⟩)
    obtain ⟨p, hpC, hp⟩ := hmeet y hyb
    have hC : ε '' connectedComponentIn (TopManifold.boundary 2 W) y ⊆ ⋃ j, D j '' sphere 0 1 := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hbd x).1 (connectedComponentIn_subset _ _ hx)
    have hr := subset_range_of_isPreconnected hD hd
      (isPreconnected_connectedComponentIn.image ε hε.continuous.continuousOn)
      (hC.trans (iUnion_mono fun i => image_subset_range _ _))
      (j := j) (z := 1) (hy ▸ mem_image_of_mem ε (mem_connectedComponentIn hyb))
    obtain ⟨w, hw⟩ := hr (mem_image_of_mem ε hpC)
    refine ⟨w, ?_, hw ▸ mem_image_of_mem ε hp⟩
    have := hC (mem_image_of_mem ε hpC)
    rw [← hw] at this
    exact (apply_mem_iUnion_image_iff hD hd).1 this
  obtain ⟨f, hf, hfs, hfi, hfT, hfS, hfn, hf0⟩ :=
    exists_circles_collapse hD hd hS (fun j => inter_subset_left) hne
  -- the surface without the discs of the other circles
  let J : Set (Fin b) := {j | S j ≠ sphere 0 1}
  let ν : Fin J.ncard ≃ J := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq J)).symm
  let K : Set (Surface.standard g) := ((⋃ i, D₀ (ν i) '' ball 0 1) ∪
    ((∅ : Finset (Surface.standard g)) : Set (Surface.standard g)))ᶜ
  have hν : Pairwise fun i j =>
      Disjoint (D₀ (ν i) '' closedBall 0 1) (D₀ (ν j) '' closedBall 0 1) :=
    fun i j hij => hd₀ fun h => hij (ν.injective (Subtype.ext h))
  have hK : Surface.IsOfType K g J.ncard 0 :=
    ⟨fun i => D₀ (ν i), ∅, fun i => hD₀ _, hν, by simp, rfl, ⟨Homeomorph.refl _⟩⟩
  have hKm : ∀ x, x ∈ K ↔ ∀ j ∈ J, x ∉ D j '' ball 0 1 := fun x => by
    simp only [K, Finset.coe_empty, union_empty, mem_compl_iff, mem_iUnion, not_exists,
      (hDD _).1]
    exact ⟨fun h j hj => by simpa using h (ν.symm ⟨j, hj⟩), fun h i => h _ (ν i).2⟩
  have hKb : ∀ x : K, x ∈ TopManifold.boundary 2 K ↔
      ∃ j ∈ J, (x : Surface.standard g) ∈ D j '' sphere 0 1 := fun x => by
    rw [Surface.mem_boundary_compl_discs_iff (fun i => D₀ (ν i)) _ hpl (fun i => hD₀ _) hν
      (Finset.finite_toSet _) (by simp), mem_iUnion]
    simp only [(hDD _).2]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, (ν i).2, hi⟩, fun ⟨j, hj, h⟩ => ⟨ν.symm ⟨j, hj⟩, by simpa using h⟩⟩
  -- the values of the collapse
  have hfJ : ∀ j ∈ J, ∀ z ∈ S j, f (D j z) ∈ D j '' sphere 0 1 := fun j hj z hz =>
    (hfn j hj).2 (mem_image_of_mem _ (mem_image_of_mem _ hz))
  have hfJ' : ∀ j ∉ J, ∀ z ∈ S j, f (D j z) = D j 0 := fun j hj z hz =>
    hf0 j (not_not.1 hj) z (mem_sphere_zero_iff_norm.1 hz.1).le
  have hQK : f '' (ε '' P) ⊆ K := by
    rw [hεP]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx
    refine (hKm _).2 fun i hi => ?_
    rintro ⟨w, hw, h⟩
    by_cases hj : j ∈ J
    · obtain ⟨u, hu, hu'⟩ := hfJ j hj z hz
      rw [← hu'] at h
      obtain rfl := hij h
      rw [(hD i).injective h, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hu] at hw
      exact lt_irrefl _ hw
    · rw [hfJ' j hj z hz] at h
      exact hj (hij h ▸ hi)
  have hrange : range (fun p : P => f (ε p)) = f '' (ε '' P) := by
    rw [image_image]
    exact (image_eq_range (fun x => f (ε x)) P).symm
  obtain ⟨hfin, hcard⟩ := ncard_range_of_forall_eq_iff (X := P) (Φ := fun p => f (ε p))
    fun p q => by
      have hεp : ∀ p : P, ε p ∈ ⋃ j, D j '' S j := fun p => hεP ▸ mem_image_of_mem ε p.2
      rw [ConnectedComponents.coe_eq_coe']
      constructor
      · intro h
        obtain ⟨T, hTS, hT, hpT, hqT⟩ := hfS _ (hεp p) _ (hεp q) h
        have hi : IsEmbedding fun p : P => ε p := hε.comp IsEmbedding.subtypeVal
        have hT' : IsPreconnected ((fun p : P => ε p) ⁻¹' T) := by
          rw [← hi.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
          · exact hT
          · rw [← image_eq_range, hεP]
            exact hTS
        exact hT'.subset_connectedComponent hqT hpT
      · intro h
        refine hfT _ ?_ ((isPreconnected_connectedComponent (x := q)).image (fun p : P => ε p)
          (hε.continuous.comp continuous_subtype_val).continuousOn) _ (mem_image_of_mem _ h) _
          (mem_image_of_mem _ mem_connectedComponent)
        rintro _ ⟨r, -, rfl⟩
        exact hεp r
  rw [hrange] at hfin hcard
  refine ⟨J.ncard, K, Subtype.val ⁻¹' (f '' (ε '' P)), hK,
    hfin.preimage Subtype.val_injective.injOn, ?_, ?_, fun hJ => ?_, fun y hy => ?_, ?_⟩
  · rw [ncard_preimage_of_injective_subset_range Subtype.val_injective (by simpa using hQK), hcard]
  · have h1 : Subtype.val '' ((Subtype.val ⁻¹' (f '' (ε '' P)) : Set K) \
        TopManifold.boundary 2 K) = (fun j => D j 0) '' Jᶜ := by
      ext x
      constructor
      · rintro ⟨y, ⟨hy, hyb⟩, rfl⟩
        rw [mem_preimage, hεP] at hy
        obtain ⟨_, hx, hxy⟩ := hy
        obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx
        have hj : j ∉ J := fun hj => hyb ((hKb y).2 ⟨j, hj, hxy ▸ hfJ j hj z hz⟩)
        exact ⟨j, hj, by rw [← hxy, hfJ' j hj z hz]⟩
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨z, hz⟩ := hne j
        have h2 : D j 0 ∈ f '' (ε '' P) := by
          rw [← hfJ' j hj z hz]
          exact mem_image_of_mem f hz.2
        refine ⟨⟨_, hQK h2⟩, ⟨h2, fun hb => ?_⟩, rfl⟩
        obtain ⟨i, hi, w, -, hw⟩ := (hKb _).1 hb
        exact hj (hij hw ▸ hi)
    rw [← ncard_image_of_injective _ Subtype.val_injective, h1,
      ncard_image_of_injective _ fun i j h => hij h, ncard_add_ncard_compl, Nat.card_fin]
  · rw [ncard_eq_zero] at hJ
    refine hPb.antisymm fun x hx => ?_
    obtain ⟨j, z, hz, hzx⟩ := mem_iUnion.1 ((hbd x).1 hx)
    have hj : S j = sphere 0 1 := by_contra fun h => (hJ ▸ h : j ∈ (∅ : Set (Fin b)))
    rw [← hj] at hz
    exact hε.injective.mem_set_image.1 (hzx ▸ hz.2)
  · obtain ⟨j, hj, hyj⟩ := (hKb y).1 hy
    obtain ⟨z, hz⟩ := hne j
    have hsub : D j '' sphere 0 1 ⊆ K := by
      rintro _ ⟨u, hu, rfl⟩
      refine (hKm _).2 fun i hi => ?_
      rintro ⟨w, hw, h⟩
      obtain rfl := hij h
      rw [(hD i).injective h, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hu] at hw
      exact lt_irrefl _ hw
    have hpre : IsPreconnected (Subtype.val ⁻¹' (D j '' sphere 0 1) : Set K) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hsub]
      exact (isPreconnected_sphere (by simp [rank_real_complex]) 0 1).image _
        (hD j).continuous.continuousOn
    exact ⟨⟨_, hsub (hfJ j hj z hz)⟩, hpre.subset_connectedComponentIn hyj
      (fun x hx => (hKb x).2 ⟨j, hj, hx⟩) (hfJ j hj z hz), mem_image_of_mem f hz.2⟩
  · obtain ⟨h⟩ := nonempty_homeomorph_compl_of_collapse hf hfs hfi
    have hA : ⋃ j, D j '' (ball 0 1 ∪ S j) = (⋃ j, D j '' ball 0 1) ∪ ε '' P := by
      simp only [image_union, iUnion_union_distrib, hεP]
    have h1 : range (ε ∘ (Subtype.val : ↥Pᶜ → W)) = (⋃ j, D j '' (ball 0 1 ∪ S j))ᶜ := by
      rw [range_comp, Subtype.range_coe, hA, compl_union, ← hεr, image_compl_eq_range_sdiff_image
        hε.injective, sdiff_eq]
    have h2 : range (Subtype.val ∘
        (Subtype.val : ↥(Subtype.val ⁻¹' (f '' (ε '' P)) : Set K)ᶜ → K)) =
        (f '' ⋃ j, D j '' (ball 0 1 ∪ S j))ᶜ := by
      rw [range_comp, Subtype.range_coe, ← preimage_compl, Subtype.image_preimage_coe, hA,
        image_union, compl_union]
      ext x
      simp only [mem_inter_iff, hKm, mem_compl_iff, image_iUnion, mem_iUnion, not_exists]
      refine and_congr_left fun hx => ⟨fun h j hj => ?_, fun h j hj hxj => h j ?_⟩
      · by_cases hjJ : j ∈ J
        · exact h j hjJ ((hfn j hjJ).1 ▸ hj)
        · obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hj
          obtain ⟨w, hw⟩ := hne j
          refine hx ⟨D j w, hw.2, ?_⟩
          rw [hfJ' j hjJ w hw, hf0 j (not_not.1 hjJ) z (mem_ball_zero_iff.1 hz).le]
      · rw [(hfn j hj).1]
        exact hxj
    exact ⟨(hε.comp IsEmbedding.subtypeVal).toHomeomorph.trans ((Homeomorph.setCongr h1).trans
      (h.trans ((Homeomorph.setCongr h2.symm).trans
        (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).toHomeomorph.symm)))⟩

end StatementNotions.OpenModuli
