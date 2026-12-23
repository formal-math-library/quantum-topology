import Canon.Topology.IBundle
import Canon.Lemmas.Topology.UnitInterval
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Basic properties of `I`-bundles

Elementary facts about `IsIBundle`: the projection is a continuous, open, closed and proper
surjection, the fibres are arcs, the notion is invariant under homeomorphisms of the total space
and of the base, it restricts to subsets of the base, products with a fixed space are again
`I`-bundles, and the total space is compact, connected, Hausdorff or second countable when the
base is.

The total space of an `I`-bundle over a manifold without boundary of dimension `m` is a manifold
with boundary of dimension `m + 1`: charts of the base and local trivialisations give charts with
values in `ℝ^m × [0, 1]`, which is locally a half-space (`IsIBundle.exists_chart_prod`,
`IsIBundle.nonempty_chartedSpace`).  In particular an `I`-bundle over a surface is a 3-manifold
with boundary.
-/

open Bundle Topology Set

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

namespace IsIBundle

/-- The projection of an `I`-bundle maps the neighbourhood filter of a point onto that of its
image. -/
theorem map_nhds (h : IsIBundle p) (x : E) : Filter.map p (𝓝 x) = 𝓝 (p x) := by
  obtain ⟨e, he⟩ := h (p x)
  exact e.map_proj_nhds (e.mem_source.2 he)

/-- The projection of an `I`-bundle is continuous. -/
protected theorem continuous (h : IsIBundle p) : Continuous p :=
  continuous_iff_continuousAt.2 fun x => (h.map_nhds x).le

/-- The projection of an `I`-bundle is an open map. -/
protected theorem isOpenMap (h : IsIBundle p) : IsOpenMap p :=
  IsOpenMap.of_nhds_le fun x => (h.map_nhds x).ge

/-- The projection of an `I`-bundle is surjective. -/
protected theorem surjective (h : IsIBundle p) : Function.Surjective p := fun b =>
  let ⟨e, he⟩ := h b
  let ⟨x, _, hx⟩ := e.proj_surjOn_baseSet he
  ⟨x, hx⟩

/-- The projection of an `I`-bundle is a quotient map. -/
protected theorem isQuotientMap (h : IsIBundle p) : IsQuotientMap p :=
  h.isOpenMap.isQuotientMap h.continuous h.surjective

/-- Every fibre of an `I`-bundle is homeomorphic to the unit interval. -/
theorem nonempty_fiber_homeomorph (h : IsIBundle p) (b : B) :
    Nonempty (p ⁻¹' {b} ≃ₜ unitInterval) :=
  let ⟨e, he⟩ := h b
  ⟨e.preimageSingletonHomeomorph he⟩

/-- The projection of an `I`-bundle is a closed map, by the tube lemma: the fibres are compact. -/
protected theorem isClosedMap (h : IsIBundle p) : IsClosedMap p := by
  intro s hs
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro b hb
  obtain ⟨e, he⟩ := h b
  have hO : IsOpen (e.target ∩ e.toOpenPartialHomeomorph.symm ⁻¹' sᶜ) :=
    e.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hs.isOpen_compl
  have hsub : ({b} : Set B) ×ˢ (univ : Set unitInterval) ⊆
      e.target ∩ e.toOpenPartialHomeomorph.symm ⁻¹' sᶜ := by
    rintro ⟨b', t⟩ ⟨hb', -⟩
    have hb'' : b' = b := hb'
    subst hb''
    have ht : ((b', t) : B × unitInterval) ∈ e.target := e.mem_target.2 he
    refine ⟨ht, fun hmem => hb ⟨_, hmem, ?_⟩⟩
    exact e.proj_symm_apply ht
  obtain ⟨u, v, hu, -, hbu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hO hsub
  refine Filter.mem_of_superset (hu.mem_nhds (hbu rfl)) ?_
  rintro b' hb' ⟨x, hxs, rfl⟩
  have hmem : (p x, (e x).2) ∈ e.target ∩ e.toOpenPartialHomeomorph.symm ⁻¹' sᶜ :=
    huv ⟨hb', hv (mem_univ _)⟩
  have hx : x ∈ e.source := e.mem_source.2 (e.mem_target.1 hmem.1)
  have hxe : e.toOpenPartialHomeomorph.symm (p x, (e x).2) = x := by
    rw [e.mk_proj_snd hx]
    exact e.toOpenPartialHomeomorph.left_inv hx
  exact hmem.2 (by rw [hxe]; exact hxs)

/-- The projection of an `I`-bundle is a proper map. -/
protected theorem isProperMap (h : IsIBundle p) : IsProperMap p := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨h.continuous, h.isClosedMap, fun b => ?_⟩
  obtain ⟨f⟩ := h.nonempty_fiber_homeomorph b
  have : CompactSpace (p ⁻¹' {b}) := f.symm.compactSpace
  exact isCompact_iff_compactSpace.2 this

/-- The total space of an `I`-bundle over a compact base is compact. -/
theorem compactSpace (h : IsIBundle p) [CompactSpace B] : CompactSpace E :=
  ⟨by simpa using h.isProperMap.isCompact_preimage isCompact_univ⟩

/-- The total space of an `I`-bundle over a Hausdorff base is Hausdorff. -/
theorem t2Space (h : IsIBundle p) [T2Space B] : T2Space E := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hp : p x = p y
  · obtain ⟨e, he⟩ := h (p x)
    have hx : x ∈ e.source := e.mem_source.2 he
    have hy : y ∈ e.source := e.mem_source.2 (hp ▸ he)
    have hne : e x ≠ e y := fun heq => hxy (e.toOpenPartialHomeomorph.injOn hx hy heq)
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hne
    refine ⟨e.source ∩ e ⁻¹' u, e.source ∩ e ⁻¹' v,
      e.toOpenPartialHomeomorph.isOpen_inter_preimage hu,
      e.toOpenPartialHomeomorph.isOpen_inter_preimage hv, ⟨hx, hxu⟩, ⟨hy, hyv⟩, ?_⟩
    exact Set.disjoint_left.2 fun z hz hz' => Set.disjoint_left.1 huv hz.2 hz'.2
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hp
    exact ⟨p ⁻¹' u, p ⁻¹' v, hu.preimage h.continuous, hv.preimage h.continuous, hxu, hyv,
      huv.preimage p⟩

/-- The total space of an `I`-bundle over a second countable base is second countable. -/
theorem secondCountableTopology (h : IsIBundle p) [SecondCountableTopology B] :
    SecondCountableTopology E := by
  choose e he using h
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable (fun b => (e b).baseSet)
    fun b => (e b).open_baseSet
  have hT' : Countable T := hT.to_subtype
  have hsc : ∀ b : T, SecondCountableTopology (e b).source := fun b =>
    (e b).sourceHomeomorphBaseSetProd.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun b : T => (e b).source) (fun b => (e b).open_source) ?_
  refine eq_univ_of_forall fun x => ?_
  have hx : p x ∈ ⋃ b ∈ T, (e b).baseSet := by
    rw [hcov]
    exact mem_iUnion.2 ⟨p x, he (p x)⟩
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 hx
  exact mem_iUnion.2 ⟨⟨b, hb⟩, (e b).mem_source.2 hxb⟩

/-- An `I`-bundle stays one after a homeomorphism of the total space. -/
theorem comp_homeomorph (h : IsIBundle p) {E' : Type*} [TopologicalSpace E'] (f : E' ≃ₜ E) :
    IsIBundle (p ∘ f) := fun b =>
  let ⟨e, he⟩ := h b
  ⟨e.compHomeomorph f, he⟩

/-- An `I`-bundle stays one after a homeomorphism of the base. -/
theorem homeomorph_comp (h : IsIBundle p) {B' : Type*} [TopologicalSpace B'] (g : B ≃ₜ B') :
    IsIBundle (g ∘ p) := fun b' =>
  let ⟨e, he⟩ := h (g.symm b')
  ⟨e.homeomorphComp g, he⟩

/-- The part of an `I`-bundle over a subset of the base is an `I`-bundle over that subset. -/
theorem restrictPreimage (h : IsIBundle p) (s : Set B) : IsIBundle (s.restrictPreimage p) :=
  fun b =>
  let ⟨e, he⟩ := h b
  ⟨e.restrictPreimage ⟨b, b.2, he⟩, he⟩

/-- The base of an `I`-bundle with compact total space is compact. -/
theorem compactSpace_base (h : IsIBundle p) [CompactSpace E] : CompactSpace B :=
  ⟨by
    rw [← h.surjective.range_eq]
    exact isCompact_range h.continuous⟩

/-- A connected base carries only connected `I`-bundles: the fibres are arcs. -/
theorem connectedSpace (h : IsIBundle p) [ConnectedSpace B] : ConnectedSpace E := by
  have hfib : ∀ b : B, IsConnected (p ⁻¹' {b}) := fun b => by
    obtain ⟨f⟩ := h.nonempty_fiber_homeomorph b
    have : ConnectedSpace (p ⁻¹' {b}) := f.symm.surjective.connectedSpace f.symm.continuous
    exact isConnected_iff_connectedSpace.2 this
  have := h.isQuotientMap.isCoinducing.isConnected_preimage_of_isClosed hfib isClosed_univ
    isConnected_univ
  rw [preimage_univ] at this
  exact connectedSpace_iff_univ.2 this

/-- The base of a connected `I`-bundle is connected. -/
theorem connectedSpace_base (h : IsIBundle p) [ConnectedSpace E] : ConnectedSpace B :=
  h.surjective.connectedSpace h.continuous

/-- The product of an `I`-bundle with a fixed space `C` is an `I`-bundle over the product of
the base with `C`. -/
theorem prodMap (h : IsIBundle p) (C : Type*) [TopologicalSpace C] :
    IsIBundle (Prod.map p (id : C → C)) := by
  rintro ⟨b, c⟩
  obtain ⟨e, he⟩ := h b
  let φ : (B × unitInterval) × C ≃ₜ (B × C) × unitInterval :=
    { toFun := fun x => ((x.1.1, x.2), x.1.2)
      invFun := fun y => ((y.1.1, y.2), y.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨{ toOpenPartialHomeomorph :=
              (e.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl C)).transHomeomorph φ
            baseSet := e.baseSet ×ˢ univ
            open_baseSet := e.open_baseSet.prod isOpen_univ
            source_eq := ?_
            target_eq := ?_
            proj_toFun := ?_ }, ⟨he, mem_univ c⟩⟩
  · ext x
    simp [e.mem_source]
  · ext y
    simp [φ, e.mem_target]
  · rintro ⟨x, c'⟩ hx
    have hx' : x ∈ e.source := by simpa using hx
    simp [φ, e.coe_fst hx']

end IsIBundle

/-- Being an `I`-bundle is a local property over the base, for a continuous projection. -/
theorem isIBundle_iff_continuous_and_forall_exists_isOpen :
    IsIBundle p ↔ Continuous p ∧
      ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ IsIBundle (U.restrictPreimage p) := by
  constructor
  · intro h
    exact ⟨h.continuous, fun b => ⟨univ, isOpen_univ, mem_univ b, h.restrictPreimage univ⟩⟩
  · rintro ⟨hp, h⟩ b
    obtain ⟨U, hU, hb, hI⟩ := h b
    obtain ⟨e, he⟩ := hI ⟨b, hb⟩
    have hne : U.Nonempty := ⟨b, hb⟩
    refine ⟨Trivialization.domExtend (proj := p) (hU.preimage hp) (e.codExtend hU hne), ?_⟩
    change b ∈ Subtype.val '' e.baseSet
    exact ⟨⟨b, hb⟩, he, rfl⟩

/-- A bundle that is globally a product with the unit interval is an `I`-bundle. -/
theorem IsHomeomorphicTrivialFiberBundle.isIBundle
    (h : IsHomeomorphicTrivialFiberBundle unitInterval p) : IsIBundle p := by
  obtain ⟨e, he⟩ := h.exists_trivialization
  exact fun b => ⟨e, he ▸ mem_univ b⟩

/-- The product bundle `B × [0, 1] → B` is an `I`-bundle. -/
theorem isIBundle_fst (B : Type*) [TopologicalSpace B] :
    IsIBundle (Prod.fst : B × unitInterval → B) :=
  (isHomeomorphicTrivialFiberBundle_fst (B := B) (F := unitInterval)).isIBundle

/-- The projection of a Mathlib fibre bundle with model fibre the unit interval is an
`I`-bundle. -/
theorem FiberBundle.isIBundle_proj (F : B → Type*) [TopologicalSpace (TotalSpace unitInterval F)]
    [∀ b, TopologicalSpace (F b)] [FiberBundle unitInterval F] :
    IsIBundle (π unitInterval F) := fun b =>
  ⟨trivializationAt unitInterval F b, mem_baseSet_trivializationAt unitInterval F b⟩

/-! ### `I`-bundles over manifolds -/

namespace IsIBundle

/-- A chart of the base around `p x` gives a chart of the total space around `x`, with values in
the product of the model with the unit interval. -/
theorem exists_chart_prod (h : IsIBundle p) {H : Type*} [TopologicalSpace H]
    (φ : OpenPartialHomeomorph B H) {x : E} (hx : p x ∈ φ.source) :
    ∃ ψ : OpenPartialHomeomorph E (H × unitInterval), x ∈ ψ.source := by
  obtain ⟨e, he⟩ := h (p x)
  have hxe : x ∈ e.source := e.mem_source.2 he
  refine ⟨e.toOpenPartialHomeomorph.trans (φ.prod (OpenPartialHomeomorph.refl unitInterval)),
    hxe, ?_⟩
  have h1 : (e x).1 = p x := e.coe_fst hxe
  exact ⟨h1 ▸ hx, mem_univ _⟩

/-- Over a manifold without boundary of dimension `m`, the total space of an `I`-bundle is a
manifold with boundary of dimension `m + 1`: it has an atlas modelled on the half-space. -/
theorem nonempty_chartedSpace (h : IsIBundle p) (m : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) B] :
    Nonempty (ChartedSpace (EuclideanHalfSpace (m + 1)) E) := by
  have hex : ∀ x : E, ∃ c : OpenPartialHomeomorph E (EuclideanHalfSpace (m + 1)),
      x ∈ c.source := fun x => by
    obtain ⟨ψ, hψ⟩ := h.exists_chart_prod (chartAt (EuclideanSpace ℝ (Fin m)) (p x))
      (mem_chart_source _ (p x))
    obtain ⟨χ, hχ⟩ := unitInterval.exists_prod_chart m (ψ x)
    exact ⟨ψ.trans χ, hψ, hχ⟩
  exact ⟨{ atlas := Set.range fun x => Classical.choose (hex x)
           chartAt := fun x => Classical.choose (hex x)
           mem_chart_source := fun x => Classical.choose_spec (hex x)
           chart_mem_atlas := fun x => Set.mem_range_self x }⟩

end IsIBundle
