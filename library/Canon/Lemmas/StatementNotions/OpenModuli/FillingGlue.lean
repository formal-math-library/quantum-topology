/-
Cut systems and filling systems of surfaces glued along their ends.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.ThinStrip
import Canon.Lemmas.StatementNotions.OpenModuli.EndPush

/-!
# Gluing filling systems

Let two surfaces be glued along some of their ends, which become strips of the new surface. Filling
systems of the pieces give one of the new surface.

## Main result

* `StatementNotions.OpenModuli.IsFillingSystem.glue`.
-/

open Set TopologicalSpace Manifold
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- The components of the image of an open set are the images of its components, also when a
disjoint open set is added. -/
theorem connectedComponentIn_image_union {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} (hf : Topology.IsOpenEmbedding f) {N : Set X} (hN : IsOpen N) {V : Set Z}
    (hV : IsOpen V) (hd : Disjoint (f '' N) V) {x : X} (hx : x ∈ N) :
    connectedComponentIn (f '' N ∪ V) (f x) = f '' connectedComponentIn N x := by
  have hfx : f x ∈ f '' N ∪ V := .inl (mem_image_of_mem f hx)
  refine Subset.antisymm ?_ ((isPreconnected_connectedComponentIn.image f
    hf.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn hx))
      ((image_mono (connectedComponentIn_subset N x)).trans subset_union_left))
  have h : connectedComponentIn (f '' N ∪ V) (f x) ⊆ f '' N :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union (hf.isOpenMap N hN) hV hd
      (connectedComponentIn_subset _ _) ⟨_, mem_connectedComponentIn hfx, mem_image_of_mem f hx⟩
  have h' := h.trans (image_subset_range f N)
  rw [← image_preimage_eq_of_subset h']
  refine image_mono ((isPreconnected_connectedComponentIn.preimage_of_isOpenMap hf.injective
    hf.isOpenMap h').subset_connectedComponentIn (mem_connectedComponentIn hfx) fun y hy => ?_)
  exact (hf.injective.mem_set_image).1 (h hy)

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace (EuclideanHalfSpace 2) X] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [ChartedSpace (EuclideanHalfSpace 2) Z]

theorem isClosed_iUnion_arc [T2Space X] {ι : Type*} [Finite ι] (κ : ι → Strip X) :
    IsClosed (⋃ i, range (κ i).arc.1) :=
  isClosed_iUnion_of_finite fun i => (isCompact_range (κ i).arc.1.continuous).isClosed

theorem isOpenEmbedding_of_isLocalDiffeomorph {f : X → Z}
    (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hinj : Function.Injective f) :
    Topology.IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf.contMDiff.continuous hinj hf.isOpenMap

theorem range_arc_map {f : X → Z} (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f)
    (hinj : Function.Injective f) (κ : Strip X) :
    range (κ.map hf hinj).arc.1 = f '' range κ.arc.1 := range_comp f κ.arc.1

/-- Cut systems of two disjoint open parts of a surface and disjoint arcs that are the complement of
these parts form a cut system. -/
theorem IsCutSystem.sum [T2Space X] [T2Space Y] {f : X → Z}
    (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hfi : Function.Injective f) {g : Y → Z}
    (hg : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ g) (hgi : Function.Injective g)
    (hd : Disjoint (range f) (range g)) {α β o : Type*} [Finite α] [Finite β] {κ : α → Strip X}
    (hκ : IsCutSystem κ) {l : β → Strip Y} (hl : IsCutSystem l) {μ : o → Strip Z}
    (hμ : Pairwise fun i j => Disjoint (range (μ i).arc.1) (range (μ j).arc.1))
    (hμ' : ⋃ i, range (μ i).arc.1 = (range f ∪ range g)ᶜ) :
    IsCutSystem (Sum.elim (Sum.elim (Strip.map hf hfi ∘ κ) (Strip.map hg hgi ∘ l)) μ) := by
  have hm : ∀ i, range (μ i).arc.1 ⊆ (range f ∪ range g)ᶜ := fun i =>
    (subset_iUnion (fun i => range (μ i).arc.1) i).trans hμ'.le
  have hκ' : ∀ i, range (κ i |>.map hf hfi).arc.1 ⊆ range f := fun i => by
    rw [range_arc_map]
    exact image_subset_range f _
  have hl' : ∀ i, range (l i |>.map hg hgi).arc.1 ⊆ range g := fun i => by
    rw [range_arc_map]
    exact image_subset_range g _
  have h1 : ∀ i j, Disjoint (range (κ i |>.map hf hfi).arc.1) (range (l j |>.map hg hgi).arc.1) :=
    fun i j => hd.mono (hκ' i) (hl' j)
  have h2 : ∀ i j, Disjoint (range (κ i |>.map hf hfi).arc.1) (range (μ j).arc.1) := fun i j =>
    disjoint_compl_right.mono ((hκ' i).trans subset_union_left) (hm j)
  have h3 : ∀ i j, Disjoint (range (l i |>.map hg hgi).arc.1) (range (μ j).arc.1) := fun i j =>
    disjoint_compl_right.mono ((hl' i).trans subset_union_right) (hm j)
  constructor
  · rintro ((i | i) | i) ((j | j) | j) hij
    · simp only [Sum.elim_inl, Function.comp_apply, range_arc_map]
      exact (disjoint_image_iff hfi).2 (hκ.disjoint fun h => hij (by rw [h]))
    · exact h1 i j
    · exact h2 i j
    · exact (h1 j i).symm
    · simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, range_arc_map]
      exact (disjoint_image_iff hgi).2 (hl.disjoint fun h => hij (by rw [h]))
    · exact h3 i j
    · exact (h2 j i).symm
    · exact (h3 j i).symm
    · exact hμ fun h => hij (by rw [h])
  · have hM := (isClosed_iUnion_arc κ).isOpen_compl
    have hN := (isClosed_iUnion_arc l).isOpen_compl
    have hfe := isOpenEmbedding_of_isLocalDiffeomorph hf hfi
    have hge := isOpenEmbedding_of_isLocalDiffeomorph hg hgi
    have hW : (⋃ i, range (Sum.elim (Sum.elim (Strip.map hf hfi ∘ κ) (Strip.map hg hgi ∘ l)) μ
        i).arc.1)ᶜ = f '' (⋃ i, range (κ i).arc.1)ᶜ ∪ g '' (⋃ i, range (l i).arc.1)ᶜ := by
      simp only [iUnion_sum, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, range_arc_map, hμ',
        ← image_iUnion]
      rw [compl_union, compl_compl]
      ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_union, mem_image, not_or]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨x, rfl⟩ | ⟨y, rfl⟩⟩
        · exact .inl ⟨x, fun h => h1 ⟨x, h, rfl⟩, rfl⟩
        · exact .inr ⟨y, fun h => h2 ⟨y, h, rfl⟩, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨⟨fun ⟨x', hx', h⟩ => hx (hfi h ▸ hx'),
            fun ⟨y, _, h⟩ => disjoint_left.1 hd ⟨x, rfl⟩ ⟨y, h⟩⟩, .inl ⟨x, rfl⟩⟩
        · exact ⟨⟨fun ⟨x, _, h⟩ => disjoint_left.1 hd ⟨x, h⟩ ⟨y, rfl⟩,
            fun ⟨y', hy', h⟩ => hy (hgi h ▸ hy')⟩, .inr ⟨y, rfl⟩⟩
    have hdd : Disjoint (f '' (⋃ i, range (κ i).arc.1)ᶜ) (g '' (⋃ i, range (l i).arc.1)ᶜ) :=
      hd.mono (image_subset_range f _) (image_subset_range g _)
    intro z hz
    rw [← mem_compl_iff, hW] at hz
    rw [hW]
    rcases hz with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [connectedComponentIn_image_union hfe hM (hge.isOpenMap _ hN) hdd hx]
      have := hκ.simplyConnected x hx
      exact (hfe.isEmbedding.homeomorphImage _).symm.toHomotopyEquiv.simplyConnectedSpace
    · rw [union_comm, connectedComponentIn_image_union hge hN (hfe.isOpenMap _ hM) hdd.symm hy]
      have := hl.simplyConnected y hy
      exact (hge.isEmbedding.homeomorphImage _).symm.toHomotopyEquiv.simplyConnectedSpace

section Classes

variable {f : X → Z} (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hinj : Function.Injective f)

theorem mapArcs_arcClasses {ι : Type*} (κ : ι → Strip X) :
    mapArcs hf '' arcClasses κ = arcClasses (Strip.map hf hinj ∘ κ) := by
  simp only [arcClasses, image_iUnion, image_pair]
  rfl

theorem arcClasses_sum {α β : Type*} (κ : α → Strip X) (l : β → Strip X) :
    arcClasses (Sum.elim κ l) = arcClasses κ ∪ arcClasses l := iUnion_sum

end Classes

/-- A finite cut system, together with the constant paths and the ends, gives a filling system. -/
theorem IsCutSystem.isFillingSystem {ι α : Type*} [Finite ι] {κ : ι → Strip X} (hκ : IsCutSystem κ)
    (c : α → Strip X) :
    IsFillingSystem c (constantArcs ((𝓡∂ 2).boundary X) ∪ arcClasses c ∪ arcClasses κ) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨n, κ ∘ e.symm, ⟨fun i j hij => hκ.disjoint (e.symm.injective.ne hij), ?_⟩, ?_⟩
  · have := hκ.simplyConnected
    rwa [← e.symm.surjective.iUnion_comp] at this
  · rw [arcClasses, arcClasses, arcClasses, ← e.symm.surjective.iUnion_comp]
    rfl

theorem constantArcs_union {i : X → Z} (hi : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ i) {j : Y → Z}
    (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hZ : range i ∪ range j = univ) :
    constantArcs ((𝓡∂ 2).boundary Z) = mapArcs hi '' constantArcs ((𝓡∂ 2).boundary X) ∪
      mapArcs hj '' constantArcs ((𝓡∂ 2).boundary Y) := by
  refine Subset.antisymm ?_ (union_subset (ArcClass.image_constantArcs_subset _ _)
    (ArcClass.image_constantArcs_subset _ _))
  rintro _ ⟨⟨z, hz⟩, rfl⟩
  rcases hZ.ge (mem_univ z) with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact .inl ⟨_, ⟨⟨x, (hi.preimage_boundary (by simp)).le hz⟩, rfl⟩, rfl⟩
  · exact .inr ⟨_, ⟨⟨y, (hj.preimage_boundary (by simp)).le hz⟩, rfl⟩, rfl⟩

/-- If two surfaces are glued along some of their ends, filling systems of the pieces give one of
the new surface. -/
theorem IsFillingSystem.glue [T2Space X] [T2Space Y] {i : X → Z}
    (hi : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ i) (hii : Function.Injective i) {j : Y → Z}
    (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hji : Function.Injective j)
    (hZ : range i ∪ range j = univ) {o : Type*} [Finite o] {c : o → Strip X} {d : o → Strip Y}
    (hcd : ∀ a z, i ((c a).toFun z) = j ((d a).toFun z))
    (hij : range i ∩ range j ⊆ ⋃ a, range (i ∘ (c a).toFun))
    (hc : Function.Injective fun p : o × halfAnnulus => (c p.1).toFun p.2)
    (hcc : ∀ a, ∀ r > 1, IsClosed ((c a).toFun '' {z | r ≤ ‖z.1.1‖}))
    (hdc : ∀ a, ∀ r < 8, IsClosed ((d a).toFun '' {z | ‖z.1.1‖ ≤ r})) {α β : Type*}
    {p : α → Strip X} {q : β → Strip Y} {A : Set (ArcClass ((𝓡∂ 2).boundary X))}
    {B : Set (ArcClass ((𝓡∂ 2).boundary Y))} (hA : IsFillingSystem (Sum.elim p c) A)
    (hB : IsFillingSystem (Sum.elim d q) B) :
    IsFillingSystem (Sum.elim (Strip.map hi hii ∘ p) (Strip.map hj hji ∘ q))
      (mapArcs hi '' A ∪ mapArcs hj '' B) := by
  have hd : Function.Injective fun p : o × halfAnnulus => (d p.1).toFun p.2 := fun p q h =>
    hc (hii (by simpa only [hcd] using congrArg j h))
  obtain ⟨s, hs, hsi, hsr, hsA⟩ := exists_push hc hcc (b := 3) (by norm_num) (by norm_num)
  obtain ⟨t, ht, hti, htr, htA⟩ := exists_push_invert hd hdc (b := 3) (by norm_num) (by norm_num)
  obtain ⟨n, κ, hκ, rfl⟩ := hA
  obtain ⟨m, l, hl, rfl⟩ := hB
  have hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (i ∘ s) := fun x =>
    IsLocalDiffeomorphAt.comp (hf := hs x) (hg := hi _)
  have hg : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (j ∘ t) := fun x =>
    IsLocalDiffeomorphAt.comp (hf := ht x) (hg := hj _)
  have hsr' : ∀ x a z, s x = (c a).toFun z → ‖z.1.1‖ < 3 := fun x a z h => not_le.1 fun hz =>
    hsr.le (mem_range_self x) (mem_iUnion.2 ⟨a, z, hz, h.symm⟩)
  have htr' : ∀ y a z, t y = (d a).toFun z → 3 < ‖z.1.1‖ := fun x a z h => not_le.1 fun hz =>
    htr.le (mem_range_self x) (mem_iUnion.2 ⟨a, z, hz, h.symm⟩)
  have hμ : ∀ a, range ((c a).map hi hii).arc.1 = i '' ((c a).toFun '' {z | ‖z.1.1‖ = 3}) :=
    fun a => by rw [range_arc_map, Strip.range_arc]
  have key := hκ.sum hf (hii.comp hsi) hg (hji.comp hti) ?_ hl (μ := fun a => (c a).map hi hii)
    (fun a b hab => ?_) ?_
  · convert key.isFillingSystem _ using 1
    have h1 : arcClasses (fun a => (c a).map hi hii) = mapArcs hi '' arcClasses c :=
      (mapArcs_arcClasses hi hii c).symm
    have h2 : mapArcs hj '' arcClasses d = mapArcs hi '' arcClasses c := by
      rw [mapArcs_arcClasses hj hji, mapArcs_arcClasses hi hii]
      congr 1
      exact funext fun a => Strip.ext (funext fun z => (hcd a z).symm)
    have h3 : arcClasses (Strip.map hf (hii.comp hsi) ∘ κ) = mapArcs hi '' arcClasses κ := by
      rw [← mapArcs_arcClasses]
      exact image_congr fun A _ => (mapArcs_comp hi hs hf A).trans (congrArg _ (hsA A))
    have h4 : arcClasses (Strip.map hg (hji.comp hti) ∘ l) = mapArcs hj '' arcClasses l := by
      rw [← mapArcs_arcClasses]
      exact image_congr fun A _ => (mapArcs_comp hj ht hg A).trans (congrArg _ (htA A))
    simp only [arcClasses_sum, image_union, constantArcs_union hi hj hZ, h1, h2, h3, h4,
      ← mapArcs_arcClasses]
    ext A
    simp only [mem_union]
    tauto
  · rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    obtain ⟨a, z, hz⟩ := mem_iUnion.1 (hij ⟨mem_range_self (s x), t y, h⟩)
    exact lt_asymm (hsr' x a z (hii hz.symm)) (htr' y a z (hji (h.trans (hz.symm.trans (hcd a z)))))
  · simp only [hμ]
    refine (disjoint_image_iff hii).2 (disjoint_left.2 ?_)
    rintro _ ⟨z, -, rfl⟩ ⟨w, -, h⟩
    exact hab (Prod.mk.inj (@hc (a, z) (b, w) h.symm)).1
  · simp only [hμ]
    ext w
    constructor
    · rintro hw (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · obtain ⟨a, _, ⟨z, hz, rfl⟩, h⟩ := mem_iUnion.1 hw
        exact (hsr' x a z (hii h.symm)).ne hz
      · obtain ⟨a, _, ⟨z, hz, rfl⟩, h⟩ := mem_iUnion.1 hw
        exact (htr' y a z (hji (h.symm.trans (hcd a z)))).ne' hz
    · intro hw
      rw [mem_compl_iff, mem_union, not_or] at hw
      rcases hZ.ge (mem_univ w) with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 fun h => hw.1 (by
          obtain ⟨x', h⟩ := hsr.ge (show x ∈ _ from h)
          exact ⟨x', congrArg i h⟩))
        refine mem_iUnion.2 ⟨a, _, ⟨z, le_antisymm (not_lt.1 fun h => hw.2 ?_) hz, rfl⟩, rfl⟩
        obtain ⟨y, hy⟩ := htr.ge (show (d a).toFun z ∉ _ from fun h' => by
          obtain ⟨b, z', hz', h'⟩ := mem_iUnion.1 h'
          obtain ⟨-, rfl⟩ := Prod.mk.inj (@hd (b, z') (a, z) h')
          exact not_le.2 h hz')
        exact ⟨y, (congrArg j hy).trans (hcd a z).symm⟩
      · obtain ⟨a, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 fun h => hw.2 (by
          obtain ⟨y', h⟩ := htr.ge (show y ∈ _ from h)
          exact ⟨y', congrArg j h⟩))
        refine mem_iUnion.2 ⟨a, _, ⟨z, le_antisymm hz (not_lt.1 fun h => hw.1 ?_), rfl⟩, hcd a z⟩
        obtain ⟨x, hx⟩ := hsr.ge (show (c a).toFun z ∉ _ from fun h' => by
          obtain ⟨b, z', hz', h'⟩ := mem_iUnion.1 h'
          obtain ⟨-, rfl⟩ := Prod.mk.inj (@hc (b, z') (a, z) h')
          exact not_le.2 h hz')
        exact ⟨x, (congrArg i hx).trans (hcd a z)⟩

end StatementNotions.OpenModuli
