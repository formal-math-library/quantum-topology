import Canon.Lemmas.Links3.Covering.FoxCompletion
import Canon.Lemmas.Topology.BranchedCover.Unbranched

/-!
# Branched coverings are completions of coverings

* `isBranchedCovering_iff_exists_homeomorph`: a map that is a covering off `B` is a branched
  covering over `B` exactly when its domain is the completion of this covering, in the sense of Fox.
-/

open Set Topology TopologicalSpace Published3

namespace Published3.FoxCompletion

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {q : E → X}

/-- The component that a point of the completion has over an open set is the one of each of its
points. -/
theorem component_eq (y : FoxCompletion q) {U : Opens X} (hU : proj q y ∈ U) {x : E}
    (hx : x ∈ component y U hU) : component y U hU = connectedComponentIn (q ⁻¹' U) x := by
  obtain ⟨x', -, h⟩ := y.2.1 ⟨U, hU⟩
  have h' : component y U hU = connectedComponentIn (q ⁻¹' U) x' := h
  exact h'.trans (connectedComponentIn_eq (h' ▸ hx))

/-- The components that a point of the completion has are not empty. -/
theorem component_nonempty (y : FoxCompletion q) {U : Opens X} (hU : proj q y ∈ U) :
    (component y U hU).Nonempty := by
  obtain ⟨x, hx, h⟩ := y.2.1 ⟨U, hU⟩
  have h' : component y U hU = connectedComponentIn (q ⁻¹' U) x := h
  exact ⟨x, h' ▸ mem_connectedComponentIn hx⟩

/-- A point of the completion has smaller components over smaller open sets. -/
theorem component_mono (y : FoxCompletion q) {U V : Opens X} (hUV : U ≤ V) (hU : proj q y ∈ U) :
    component y U hU ⊆ component y V (hUV hU) :=
  y.2.2 (show (⟨U, hU⟩ : OpenNhdsOf (proj q y)) ≤ ⟨V, hUV hU⟩ from hUV)

/-- The points of the completion with the same component over `U` as the point `y`. -/
def cell (y : FoxCompletion q) (U : Opens X) (hU : proj q y ∈ U) : Set (FoxCompletion q) :=
  {y' | ∃ h : proj q y' ∈ U, component y' U h = component y U hU}

theorem isOpen_cell (y : FoxCompletion q) {U : Opens X} (hU : proj q y ∈ U) :
    IsOpen (cell y U hU) :=
  isOpen_generateFrom_of_mem ⟨U, _, rfl⟩

theorem mem_cell (y : FoxCompletion q) {U : Opens X} (hU : proj q y ∈ U) : y ∈ cell y U hU :=
  ⟨hU, rfl⟩

/-- Smaller open sets have smaller cells. -/
theorem cell_mono (y : FoxCompletion q) {U V : Opens X} (hUV : U ≤ V) (hU : proj q y ∈ U) :
    cell y U hU ⊆ cell y V (hUV hU) := fun y' ⟨h, hy'⟩ => by
  obtain ⟨x, hx⟩ := component_nonempty y hU
  exact ⟨hUV h, (component_eq y' _ (component_mono y' hUV h (hy' ▸ hx))).trans
    (component_eq y _ (component_mono y hUV hU hx)).symm⟩

/-- The cells of a point of the completion are a basis of its neighbourhoods. -/
theorem exists_cell_subset (y : FoxCompletion q) {N : Set (FoxCompletion q)} (hN : N ∈ 𝓝 y) :
    ∃ (U : Opens X) (hU : proj q y ∈ U), cell y U hU ⊆ N := by
  obtain ⟨O, hON, hO, hy⟩ := mem_nhds_iff.1 hN
  have key : ∀ O, GenerateOpen {s | ∃ (U : Opens X) (K : Set E),
      s = {y : FoxCompletion q | ∃ hU : y.1.1 ∈ U, y.1.2 ⟨U, hU⟩ = K}} O → y ∈ O →
      ∃ (U : Opens X) (hU : proj q y ∈ U), cell y U hU ⊆ O := by
    intro O hO
    induction hO with
    | basic s hs =>
      obtain ⟨U, K, rfl⟩ := hs
      rintro ⟨hU, rfl⟩
      exact ⟨U, hU, Subset.rfl⟩
    | univ => exact fun _ => ⟨⊤, trivial, subset_univ _⟩
    | inter s t _ _ hs ht =>
      rintro ⟨h1, h2⟩
      obtain ⟨U, hU, hUs⟩ := hs h1
      obtain ⟨V, hV, hVt⟩ := ht h2
      exact ⟨U ⊓ V, ⟨hU, hV⟩, subset_inter ((cell_mono y inf_le_left _).trans hUs)
        ((cell_mono y inf_le_right _).trans hVt)⟩
    | sUnion S _ hS =>
      rintro ⟨s, hs, hys⟩
      obtain ⟨U, hU, hUs⟩ := hS s hs hys
      exact ⟨U, hU, hUs.trans (subset_sUnion_of_mem hs)⟩
  obtain ⟨U, hU, h⟩ := key O hO hy
  exact ⟨U, hU, h.trans hON⟩

/-- A point of the covering lies in a cell if it lies in its component. -/
theorem of_mem_cell_iff (y : FoxCompletion q) {U : Opens X} (hU : proj q y ∈ U) {x : E} :
    of q x ∈ cell y U hU ↔ x ∈ component y U hU := by
  constructor
  · rintro ⟨h, hx⟩
    exact hx ▸ (mem_connectedComponentIn h : x ∈ connectedComponentIn (q ⁻¹' U) x)
  · intro hx
    have h := component_eq y hU hx
    exact ⟨connectedComponentIn_subset (q ⁻¹' U) x (h ▸ hx), h.symm⟩

/-- The part of a cell in the covering is dense in the cell. -/
theorem cell_subset_closure (y : FoxCompletion q) {U : Opens X} (hU : proj q y ∈ U) :
    cell y U hU ⊆ closure (of q '' component y U hU) := fun y' hy' => by
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  obtain ⟨V, hV, hVN⟩ :=
    exists_cell_subset y' (Filter.inter_mem hN ((isOpen_cell y hU).mem_nhds hy'))
  obtain ⟨x, hx⟩ := component_nonempty y' hV
  have h := hVN ((of_mem_cell_iff y' hV).2 hx)
  exact ⟨_, h.1, x, (of_mem_cell_iff y hU).1 h.2, rfl⟩

/-- **The components of the preimages** of open sets in the completion are the cells. -/
theorem connectedComponentIn_proj (hc : Continuous (of q)) (y : FoxCompletion q) {U : Opens X}
    (hU : proj q y ∈ U) : connectedComponentIn (proj q ⁻¹' U) y = cell y U hU := by
  refine Subset.antisymm ?_ ?_
  · have hv : IsOpen {y' | proj q y' ∈ U ∧ y' ∉ cell y U hU} := isOpen_iff_mem_nhds.2
      fun y' ⟨h1, h2⟩ => Filter.mem_of_superset ((isOpen_cell y' h1).mem_nhds (mem_cell y' h1))
        fun _ ⟨h3, h4⟩ => ⟨h3, fun ⟨_, h5⟩ => h2 ⟨h1, h4.symm.trans h5⟩⟩
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_cell y hU) hv
      (disjoint_left.2 fun _ h1 h2 => h2.2 h1) (fun y' hy' => ?_)
      ⟨y, mem_connectedComponentIn hU, mem_cell y hU⟩
    by_cases h : y' ∈ cell y U hU
    exacts [Or.inl h, Or.inr ⟨connectedComponentIn_subset (proj q ⁻¹' U) y hy', h⟩]
  · refine IsPreconnected.subset_connectedComponentIn ?_ (mem_cell y hU) fun y' hy' => hy'.1
    obtain ⟨x, hx, h⟩ := y.2.1 ⟨U, hU⟩
    have h' : component y U hU = connectedComponentIn (q ⁻¹' U) x := h
    refine IsPreconnected.subset_closure (s := of q '' component y U hU) ?_ ?_
      (cell_subset_closure y hU)
    · exact (h' ▸ isPreconnected_connectedComponentIn).image _ hc.continuousOn
    · rintro _ ⟨x, hx, rfl⟩
      exact (of_mem_cell_iff y hU).2 hx

end Published3.FoxCompletion

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- **A branched covering is the completion of its part off `B`**, in the sense of Fox. -/
theorem IsBranchedCovering.exists_homeomorph (h : IsBranchedCovering p B) {E : Type*}
    [TopologicalSpace E] {i : E → M} (hi : IsInducing i) (hr : range i = p ⁻¹' Bᶜ) {q : E → X}
    (hq : p ∘ i = q) : ∃ e : M ≃ₜ FoxCompletion q,
      (∀ y, FoxCompletion.proj _ (e y) = p y) ∧ ∀ x, e (i x) = FoxCompletion.of _ x := by
  subst hq
  refine FoxCompletion.exists_homeomorph_of_existsUnique h.hasBasis_nhds
    (fun hK => h.existsUnique_mem hK.2 hK.1) hi.continuous (fun x => ?_)
    fun x => ⟨fun N => ⟨fun hN => ?_, fun ⟨V, hV, hVN⟩ =>
      Filter.mem_of_superset (hV.1.mem_nhds hV.2.1) hVN⟩⟩
  · refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨V, hVN, -, -, ⟨z, hz, hzB⟩, -⟩ := h.exists_isConnected_diff_preimage x hN
    exact ⟨z, hVN hz, hr.symm.subset hzB⟩
  · obtain ⟨V, hVN, hV, hxV, hVB⟩ := h.exists_isConnected_diff_preimage x hN
    rw [sdiff_eq, ← preimage_compl, ← hr, ← image_preimage_eq_inter_range] at hVB
    exact ⟨V, ⟨hV, hxV, image_nonempty.1 hVB.nonempty,
      hi.isPreconnected_image.1 hVB.isPreconnected⟩, hVN⟩

/-- **Branched coverings are determined by their part off `B`**: a homeomorphism of the coverings of
the complement of `B` extends to the branched coverings. -/
theorem IsBranchedCovering.exists_homeomorph_extending (h : IsBranchedCovering p B) {M' : Type*}
    [TopologicalSpace M'] {p' : M' → X} (h' : IsBranchedCovering p' B)
    (φ : ↥(p ⁻¹' Bᶜ) ≃ₜ ↥(p' ⁻¹' Bᶜ)) (hφ : ∀ x, p' (φ x) = p x) :
    ∃ e : M ≃ₜ M', (∀ x, p' (e x) = p x) ∧ ∀ x : ↥(p ⁻¹' Bᶜ), e x = φ x := by
  obtain ⟨e, he, heo⟩ := h.exists_homeomorph IsInducing.subtypeVal Subtype.range_coe rfl
  obtain ⟨e', he', heo'⟩ := h'.exists_homeomorph (IsInducing.subtypeVal.comp φ.isInducing)
    (by rw [range_comp, φ.surjective.range_eq, image_univ, Subtype.range_coe]) (funext hφ)
  refine ⟨e.trans e'.symm, fun x => ?_, fun x => e'.symm_apply_eq.2 ((heo x).trans (heo' x).symm)⟩
  rw [← he, ← he', Homeomorph.trans_apply, e'.apply_symm_apply]
  rfl

/-- A map onto `X` that is a covering off `B` is a branched covering over `B` if its domain is the
completion of this covering. -/
theorem IsBranchedCovering.of_completion (hs : Function.Surjective p) (hcov : IsCoveringMapOn p Bᶜ)
    (hX : ∀ y, ∀ N ∈ 𝓝 y, ∃ V ⊆ N, IsOpen V ∧ y ∈ V ∧ IsConnected (V \ B)) {E : Type*}
    [TopologicalSpace E] {q : E → X} {i : E → M} (hi : Continuous i) (hr : range i = p ⁻¹' Bᶜ)
    (e : M ≃ₜ FoxCompletion q) (he : ∀ y, FoxCompletion.proj q (e y) = p y)
    (heo : ∀ x, e (i x) = FoxCompletion.of q x) : IsBranchedCovering p B := by
  have hc : Continuous (FoxCompletion.of q) := by
    rw [← show e ∘ i = FoxCompletion.of q from funext heo]
    exact e.continuous.comp hi
  have hpU : ∀ U : Set X, e '' (p ⁻¹' U) = FoxCompletion.proj q ⁻¹' U := fun U => by
    rw [e.image_eq_preimage_symm]
    ext y
    rw [mem_preimage, mem_preimage, mem_preimage, ← he, e.apply_symm_apply]
  -- the components of the preimages are the cells
  have hcomp : ∀ (x : M) (U : Opens X) (hU : FoxCompletion.proj q (e x) ∈ U),
      connectedComponentIn (p ⁻¹' U) x = e ⁻¹' FoxCompletion.cell (e x) U hU := fun x U hU => by
    have hx : x ∈ p ⁻¹' (U : Set X) := show p x ∈ U from he x ▸ hU
    rw [← FoxCompletion.connectedComponentIn_proj hc, ← hpU, ← e.image_connectedComponentIn hx,
      e.preimage_image]
  have hmem : ∀ (x : M) (U : Opens X) (hU : FoxCompletion.proj q (e x) ∈ U),
      i ⁻¹' connectedComponentIn (p ⁻¹' U) x = FoxCompletion.component (e x) U hU :=
    fun x U hU => by
    ext z
    rw [hcomp x U hU, mem_preimage, mem_preimage, heo, FoxCompletion.of_mem_cell_iff]
  have hN : ∀ (x : M), ∀ N ∈ 𝓝 x, ∃ U : Opens X, FoxCompletion.proj q (e x) ∈ U ∧
      connectedComponentIn (p ⁻¹' U) x ⊆ N := fun x N hN => by
    obtain ⟨U, hU, hUN⟩ := FoxCompletion.exists_cell_subset (e x) (e.isOpenMap.image_mem_nhds hN)
    rw [← e.image_preimage (FoxCompletion.cell _ _ _), ← hcomp, image_subset_image_iff e.injective]
      at hUN
    exact ⟨U, hU, hUN⟩
  have ho : ∀ (x : M) (U : Opens X), FoxCompletion.proj q (e x) ∈ U →
      IsOpen (connectedComponentIn (p ⁻¹' U) x) := fun x U hU =>
    hcomp x U hU ▸ (FoxCompletion.isOpen_cell _ hU).preimage e.continuous
  refine ⟨hs, hcov, fun y _ => hX y _, fun x N hxN => ?_,
    fun x => ⟨fun N => ⟨fun hxN => ?_, fun ⟨U, ⟨hU, hxU⟩, hUN⟩ => ?_⟩⟩, fun {y K} hK h => ?_⟩
  · obtain ⟨U, hU, hUN⟩ := hN x N hxN
    refine ⟨_, hUN, ho x U hU, mem_connectedComponentIn (show p x ∈ U from he x ▸ hU), ?_⟩
    obtain ⟨x', -, h⟩ := (e x).2.1 ⟨U, hU⟩
    have h' : FoxCompletion.component (e x) U hU = connectedComponentIn (q ⁻¹' U) x' := h
    have h2 : IsConnected (FoxCompletion.component (e x) U hU) :=
      ⟨FoxCompletion.component_nonempty _ hU, h' ▸ isPreconnected_connectedComponentIn⟩
    rw [sdiff_eq, ← preimage_compl, ← hr, ← image_preimage_eq_inter_range, hmem x U hU]
    exact h2.image _ hi.continuousOn
  · obtain ⟨U, hU, hUN⟩ := hN x N hxN
    exact ⟨U, ⟨U.isOpen, he x ▸ hU⟩, hUN⟩
  · exact Filter.mem_of_superset ((ho x ⟨U, hU⟩ ((he x).symm ▸ hxU)).mem_nhds
      (mem_connectedComponentIn hxU)) hUN
  · choose x hx hxK using h
    have hx' : ∀ U, FoxCompletion.proj q (e (x U)) ∈ U.toOpens := fun U => (he _).symm ▸ hx U
    have hK' : ∀ U, i ⁻¹' K U = FoxCompletion.component (e (x U)) U.1 (hx' U) := fun U =>
      (congrArg (i ⁻¹' ·) (hxK U)).trans (hmem (x U) U.1 (hx' U))
    let w : FoxCompletion q := ⟨⟨y, fun U => i ⁻¹' K U⟩, fun U =>
      let ⟨z, hz, h⟩ := (e (x U)).2.1 ⟨U.1, hx' U⟩
      ⟨z, hz, (hK' U).trans h⟩, fun U V hUV => preimage_mono (hK hUV)⟩
    have hKw : ∀ U x', x' ∈ K U ↔ e x' ∈ FoxCompletion.cell w U.1 U.mem := fun U x' => by
      rw [hxK, show connectedComponentIn (p ⁻¹' U) (x U) = _ from hcomp (x U) U.1 (hx' U)]
      exact exists_congr fun _ => (hK' U).symm ▸ Iff.rfl
    refine ⟨e.symm w, ⟨?_, fun U => ?_⟩, fun x' ⟨hy, hx'K⟩ => ?_⟩
    · rw [← he, e.apply_symm_apply]
      rfl
    · rw [hKw, e.apply_symm_apply]
      exact FoxCompletion.mem_cell w U.mem
    · rw [← e.symm_apply_apply x']
      refine congrArg e.symm (FoxCompletion.ext ((he x').trans hy) fun U hU hU' => ?_)
      exact ((hKw ⟨U, hU'⟩ x').1 (hx'K _)).2

/-- **Branched coverings are the completions of coverings**: a map `p` onto `X` that is a covering
off `B` is a branched covering over `B` exactly when the complement of `B` is dense and locally
connected in `X`, and the domain of `p` is the completion of this covering in the sense of Fox. -/
theorem isBranchedCovering_iff_exists_homeomorph : IsBranchedCovering p B ↔
    Function.Surjective p ∧ IsCoveringMapOn p Bᶜ ∧
      (∀ y, ∀ N ∈ 𝓝 y, ∃ V ⊆ N, IsOpen V ∧ y ∈ V ∧ IsConnected (V \ B)) ∧
        ∃ e : M ≃ₜ FoxCompletion (fun x : ↥(p ⁻¹' Bᶜ) => p x),
          (∀ y, FoxCompletion.proj _ (e y) = p y) ∧
            ∀ x : ↥(p ⁻¹' Bᶜ), e x = FoxCompletion.of _ x :=
  ⟨fun h => ⟨h.surjective, h.isCoveringMapOn, fun y _ => h.exists_isConnected_diff y,
    h.exists_homeomorph IsInducing.subtypeVal Subtype.range_coe rfl⟩,
      fun ⟨hs, hcov, hX, e, he, heo⟩ =>
      .of_completion hs hcov hX continuous_subtype_val Subtype.range_coe e he heo⟩

/-- **The completion of a covering** of the complement of a closed set `B` is a branched covering
over `B`, if the complement is dense and locally connected in the space and each point of `B` has a
point of the completion over it. -/
theorem Published3.FoxCompletion.isBranchedCovering_proj {E : Type*}
    [TopologicalSpace E] {q : E → X}
    (hB : IsClosed B) (hq : IsCoveringMapOn q Bᶜ) (hqB : ∀ x, q x ∉ B)
    (hX : ∀ y, ∀ N ∈ 𝓝 y, ∃ V ⊆ N, IsOpen V ∧ y ∈ V ∧ IsConnected (V \ B))
    (hs : Function.Surjective (proj q)) : IsBranchedCovering (proj q) B := by
  have := locallyConnectedSpace_of_exists_isConnected_diff hX
  have := hq.locallyConnectedSpace hqB
  have hqc : Continuous q := continuous_iff_continuousAt.2 fun x => hq.continuousAt (hqB x)
  have hc : Continuous (of q) := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨U, K, rfl⟩
    refine isOpen_iff_mem_nhds.2 fun x ⟨hU, hK⟩ => ?_
    filter_upwards [((U.isOpen.preimage hqc).connectedComponentIn).mem_nhds
      (mem_connectedComponentIn (show x ∈ q ⁻¹' U from hU))] with x' hx'
    exact ⟨connectedComponentIn_subset (q ⁻¹' U) x hx', (connectedComponentIn_eq hx').symm.trans hK⟩
  have hemb : IsEmbedding (of q) := by
    refine ⟨isInducing_iff_nhds.2 fun x => le_antisymm hc.continuousAt.le_comap fun N hN => ?_,
      fun x x' h => ?_⟩
    · obtain ⟨V, hV, hxV, hVN, -⟩ := (hq (q x) (hqB x)).exists_connectedComponentIn_subset hN
      refine Filter.mem_comap.2 ⟨_, (isOpen_cell (of q x) (U := ⟨V, hV⟩) hxV).mem_nhds
        (mem_cell _ _), fun x' hx' => hVN ((of_mem_cell_iff _ _).1 hx')⟩
    · have hx : q x = q x' := congrArg (proj q) h
      refine ((hq _ (hqB x)).existsUnique_mem (isConsistent_connectedComponentIn q x).2
        (isConsistent_connectedComponentIn q x).1).unique
          ⟨rfl, fun U => mem_connectedComponentIn U.mem⟩ ⟨hx.symm, fun U => ?_⟩
      have hxU : q x' ∈ U.1 := by rw [← hx]; exact U.mem
      exact (component_congr h U.1 U.mem hxU).symm.subset
        (mem_connectedComponentIn (F := q ⁻¹' U) hxU)
  have hr : range (of q) = proj q ⁻¹' Bᶜ := by
    refine Subset.antisymm (range_subset_iff.2 hqB) fun y hy => ?_
    obtain ⟨x, ⟨hx, hxK⟩, -⟩ := (hq _ hy).existsUnique_mem y.2.2 y.2.1
    exact ⟨x, ext hx fun U hU hU' => (component_eq y hU' (hxK ⟨U, hU'⟩)).symm⟩
  refine .of_completion hs (.of_isCoveringMap_restrictPreimage _ hB.isOpen_compl ?_ ?_) hX hc hr
    (.refl _) (fun _ => rfl) fun _ => rfl
  · exact isOpen_iff_mem_nhds.2 fun y hy => Filter.mem_of_superset
      ((isOpen_cell y (U := ⟨Bᶜ, hB.isOpen_compl⟩) hy).mem_nhds (mem_cell y _)) fun _ h => h.1
  · let φ : q ⁻¹' Bᶜ ≃ₜ proj q ⁻¹' Bᶜ := ((Homeomorph.setCongr (eq_univ_of_forall hqB)).trans
      (Homeomorph.Set.univ E)).trans (hemb.toHomeomorph.trans (.setCongr hr))
    exact (IsCoveringMap.comp_homeomorph_iff φ).1 hq.isCoveringMap_restrictPreimage
