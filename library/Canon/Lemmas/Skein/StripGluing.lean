/-
Gluing surfaces along boundary components: the topology of the gluing maps, and the states of
the pieces.
-/
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Lemmas.Skein.TangleEndOrder
import Canon.Surface.EdgeGluing
import Canon.Lemmas.QuantumTrace.TorusMap
import Canon.Lemmas.Surface.IdealRealization.Boundary
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.TopManifold.Boundary

/-!
# Surfaces glued along boundary components

Gluing maps in three settings: the strip glued from its two halves, the gluings of two boundary
edges of an oriented smooth surface, and the gluings of triangulated surfaces along boundary
edges.  In each of them the maps are shown to glue boundary components in the topological sense:
closed embeddings that meet along a boundary component, or a quotient map that identifies two.

The strip `[0, 1] × ℝ` is obtained by gluing two copies of itself along a boundary line of each:
the maps `Skein.stripLeft` and `Skein.stripRight` onto its two halves are closed embeddings whose
images cover the strip and meet along the middle line, which is the image of the boundary line
`x = 1` of the first copy and of the boundary line `x = 0` of the second.  The same gluing is a
gluing of the disjoint union of the two copies to itself.

## Main results

* `Skein.connectedComponentIn_inl`, `Skein.connectedComponentIn_inr`: connected components in a
  subset of a disjoint union.
* `Skein.connectedComponentIn_boundary_strip`: the boundary components of the strip are its two
  boundary lines.
* `Skein.isClosedEmbedding_stripLeft`, `Skein.isClosedEmbedding_stripRight`,
  `Skein.range_stripLeft`, `Skein.range_stripRight`: the two maps onto the halves of the strip.
* `Skein.stripHalves_boundaryGluing`: the two maps glue two strips along a boundary line of each.
* `Skein.sumElim_boundarySelfGluing`: two maps that glue two surfaces along a boundary component
  of each induce a map that glues the disjoint union to itself.
* `Skein.not_boundarySelfGluing_id`, `Skein.strip_not_boundaryGluing_id`: the identity map glues
  nothing.
* `Skein.boundarySelfGluing_of_isEdgeGluing`: the projection of a gluing of two boundary edges of
  an oriented smooth surface (`Surface.IsEdgeGluing`) is a quotient map that identifies two
  different boundary components.
* `Skein.StatedTangle.exists_labels_of_bandSystemSet_eq`,
  `Skein.StatedTangle.finite_setOf_fst_eq`: a stated tangle has the ends of any parametrisation
  of its bands, so with finitely many labels a set of bands carries finitely many states; the
  pieces of a glued tangle have given bands, hence finitely many compatible states.
* `Surface.IdealTriangulation.mem_boundary_iff`,
  `Surface.IdealTriangulation.connectedComponentIn_boundary_eq`: the boundary of a triangulated
  surface is the union of its boundary edges, and these are its connected components.
* `Surface.IdealTriangulation.isClosedEmbedding_of_faceMap`: a subcomplex of a triangulated
  surface is closed.
* `Surface.IdealTriangulation.Gluing.boundaryGluing`: the two maps of a gluing of triangulated
  surfaces are closed embeddings that cover the glued surface and meet along the image of one
  boundary component of each.
* `Surface.IdealTriangulation.SelfGluing.boundarySelfGluing`: the map of a self-gluing of a
  triangulated surface is a quotient map that identifies two different boundary components.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

section Components

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]

/-- A connected component of a subset of a disjoint union, at a point of the first summand, is
the image of the connected component in the first summand. -/
theorem connectedComponentIn_inl {X : Set α} {Y : Set β} {x : α} (hx : x ∈ X) :
    connectedComponentIn (Sum.inl '' X ∪ Sum.inr '' Y) (Sum.inl x) =
      Sum.inl '' connectedComponentIn X x := by
  have hC := isPreconnected_connectedComponentIn (F := Sum.inl '' X ∪ Sum.inr '' Y)
    (x := (Sum.inl x : α ⊕ β))
  have hxC : (Sum.inl x : α ⊕ β) ∈
      connectedComponentIn (Sum.inl '' X ∪ Sum.inr '' Y) (Sum.inl x) :=
    mem_connectedComponentIn (Or.inl ⟨x, hx, rfl⟩)
  have hsub : connectedComponentIn (Sum.inl '' X ∪ Sum.inr '' Y) (Sum.inl x) ⊆
      range (Sum.inl : α → α ⊕ β) :=
    hC.subset_isClopen isClopen_range_inl ⟨_, hxC, x, rfl⟩
  apply Subset.antisymm
  · have hpre := hC.preimage_of_isOpenMap Sum.inl_injective isOpenMap_inl hsub
    have hsubX : Sum.inl ⁻¹' connectedComponentIn (Sum.inl '' X ∪ Sum.inr '' Y)
        (Sum.inl x : α ⊕ β) ⊆ X := by
      intro a ha
      rcases connectedComponentIn_subset _ _ ha with ⟨a', ha', e⟩ | ⟨b, -, e⟩
      · rw [← Sum.inl_injective e]
        exact ha'
      · cases e
    have key := hpre.subset_connectedComponentIn hxC hsubX
    intro p hp
    obtain ⟨a, rfl⟩ := hsub hp
    exact ⟨a, key hp, rfl⟩
  · refine IsPreconnected.subset_connectedComponentIn ?_ ?_ ?_
    · exact isPreconnected_connectedComponentIn.image _ continuous_inl.continuousOn
    · exact ⟨x, mem_connectedComponentIn hx, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact Or.inl ⟨a, connectedComponentIn_subset _ _ ha, rfl⟩

/-- A connected component of a subset of a disjoint union, at a point of the second summand, is
the image of the connected component in the second summand. -/
theorem connectedComponentIn_inr {X : Set α} {Y : Set β} {y : β} (hy : y ∈ Y) :
    connectedComponentIn (Sum.inl '' X ∪ Sum.inr '' Y) (Sum.inr y) =
      Sum.inr '' connectedComponentIn Y y := by
  have hC := isPreconnected_connectedComponentIn (F := Sum.inl '' X ∪ Sum.inr '' Y)
    (x := (Sum.inr y : α ⊕ β))
  have hyC : (Sum.inr y : α ⊕ β) ∈
      connectedComponentIn (Sum.inl '' X ∪ Sum.inr '' Y) (Sum.inr y) :=
    mem_connectedComponentIn (Or.inr ⟨y, hy, rfl⟩)
  have hsub : connectedComponentIn (Sum.inl '' X ∪ Sum.inr '' Y) (Sum.inr y) ⊆
      range (Sum.inr : β → α ⊕ β) :=
    hC.subset_isClopen isClopen_range_inr ⟨_, hyC, y, rfl⟩
  apply Subset.antisymm
  · have hpre := hC.preimage_of_isOpenMap Sum.inr_injective isOpenMap_inr hsub
    have hsubY : Sum.inr ⁻¹' connectedComponentIn (Sum.inl '' X ∪ Sum.inr '' Y)
        (Sum.inr y : α ⊕ β) ⊆ Y := by
      intro b hb
      rcases connectedComponentIn_subset _ _ hb with ⟨a, -, e⟩ | ⟨b', hb', e⟩
      · cases e
      · rw [← Sum.inr_injective e]
        exact hb'
    have key := hpre.subset_connectedComponentIn hyC hsubY
    intro p hp
    obtain ⟨b, rfl⟩ := hsub hp
    exact ⟨b, key hp, rfl⟩
  · refine IsPreconnected.subset_connectedComponentIn ?_ ?_ ?_
    · exact isPreconnected_connectedComponentIn.image _ continuous_inr.continuousOn
    · exact ⟨y, mem_connectedComponentIn hy, rfl⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact Or.inr ⟨b, connectedComponentIn_subset _ _ hb, rfl⟩

end Components

/-! ### The two halves of the strip -/

/-- The connected component of a boundary point of the strip `[0, 1] × ℝ` in the boundary is the
boundary line through it. -/
theorem connectedComponentIn_boundary_strip {x : Icc (0 : ℝ) 1 × ℝ}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) :
    connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x =
      {z | (z.1 : ℝ) = (x.1 : ℝ)} := by
  have hf : Continuous (fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  apply Subset.antisymm
  · intro z hz
    refine (eq_of_connectedComponentIn_eq hf.continuousOn (fun y hy => ?_) hx
      (connectedComponentIn_subset _ _ hz) (connectedComponentIn_eq hz)).symm
    rcases (mem_boundary_strip_iff y).1 hy with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  · refine IsPreconnected.subset_connectedComponentIn ?_ rfl ?_
    · have e : {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = (x.1 : ℝ)} =
          range (fun y : ℝ => (x.1, y)) := by
        ext z
        constructor
        · intro hz
          exact ⟨z.2, Prod.ext (Subtype.ext hz.symm) rfl⟩
        · rintro ⟨y, rfl⟩
          rfl
      rw [e]
      exact isPreconnected_range (by fun_prop)
    · intro z hz
      rw [mem_boundary_strip_iff] at hx ⊢
      rw [show (z.1 : ℝ) = (x.1 : ℝ) from hz]
      exact hx

/-- The map of the strip onto its left half is a closed embedding. -/
theorem isClosedEmbedding_stripLeft : Topology.IsClosedEmbedding stripLeft := by
  have hf : Continuous (fun t : Icc (0 : ℝ) 1 =>
      (⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩ : Icc (0 : ℝ) 1)) :=
    Continuous.subtype_mk (by fun_prop) _
  have hinj : Function.Injective (fun t : Icc (0 : ℝ) 1 =>
      (⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩ : Icc (0 : ℝ) 1)) := by
    intro s t h
    have e := congrArg Subtype.val h
    simp only at e
    exact Subtype.ext (by linarith)
  exact (hf.isClosedEmbedding hinj).prodMap (Homeomorph.refl ℝ).isClosedEmbedding

/-- The map of the strip onto its right half is a closed embedding. -/
theorem isClosedEmbedding_stripRight : Topology.IsClosedEmbedding stripRight := by
  have hf : Continuous (fun t : Icc (0 : ℝ) 1 =>
      (⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩ : Icc (0 : ℝ) 1)) :=
    Continuous.subtype_mk (by fun_prop) _
  have hinj : Function.Injective (fun t : Icc (0 : ℝ) 1 =>
      (⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩ : Icc (0 : ℝ) 1)) := by
    intro s t h
    have e := congrArg Subtype.val h
    simp only at e
    exact Subtype.ext (by linarith)
  exact (hf.isClosedEmbedding hinj).prodMap (Homeomorph.refl ℝ).isClosedEmbedding

/-- The image of the map onto the left half of the strip. -/
theorem range_stripLeft : range stripLeft = {z | (z.1 : ℝ) ≤ 1 / 2} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    simp only [stripLeft, mem_ofPred_eq]
    linarith [w.1.2.2]
  · intro hz
    refine ⟨(⟨2 * (z.1 : ℝ), ?_⟩, z.2), ?_⟩
    · exact ⟨by linarith [z.1.2.1], by linarith [show (z.1 : ℝ) ≤ 1 / 2 from hz]⟩
    · refine Prod.ext (Subtype.ext ?_) rfl
      simp only [stripLeft]
      ring

/-- The image of the map onto the right half of the strip. -/
theorem range_stripRight : range stripRight = {z | 1 / 2 ≤ (z.1 : ℝ)} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    simp only [stripRight, mem_ofPred_eq]
    linarith [w.1.2.1]
  · intro hz
    refine ⟨(⟨2 * (z.1 : ℝ) - 1, ?_⟩, z.2), ?_⟩
    · exact ⟨by linarith [show 1 / 2 ≤ (z.1 : ℝ) from hz], by linarith [z.1.2.2]⟩
    · refine Prod.ext (Subtype.ext ?_) rfl
      simp only [stripRight]
      ring

/-- The two halves of the strip cover it. -/
theorem range_stripLeft_union_range_stripRight : range stripLeft ∪ range stripRight = univ := by
  rw [range_stripLeft, range_stripRight]
  ext z
  simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
  exact le_total _ _

/-- The two halves of the strip meet along the middle line. -/
theorem range_stripLeft_inter_range_stripRight :
    range stripLeft ∩ range stripRight = {z | (z.1 : ℝ) = 1 / 2} := by
  rw [range_stripLeft, range_stripRight]
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

/-- The middle line is the image of the boundary line `x = 1` under the map onto the left
half. -/
theorem stripLeft_image_line_one :
    stripLeft '' {z | (z.1 : ℝ) = 1} = {z | (z.1 : ℝ) = 1 / 2} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : (z.1 : ℝ) = 1 := hz
    simp only [stripLeft, mem_ofPred_eq, hz']
  · intro hw
    have hw' : (w.1 : ℝ) = 1 / 2 := hw
    refine ⟨(⟨1, right_mem_Icc.2 zero_le_one⟩, w.2), rfl, ?_⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    simp only [stripLeft, hw']

/-- The middle line is the image of the boundary line `x = 0` under the map onto the right
half. -/
theorem stripRight_image_line_zero :
    stripRight '' {z | (z.1 : ℝ) = 0} = {z | (z.1 : ℝ) = 1 / 2} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : (z.1 : ℝ) = 0 := hz
    simp only [stripRight, mem_ofPred_eq, hz']
    norm_num
  · intro hw
    have hw' : (w.1 : ℝ) = 1 / 2 := hw
    refine ⟨(⟨0, left_mem_Icc.2 zero_le_one⟩, w.2), rfl, ?_⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    simp only [stripRight, hw']
    norm_num

/-- **Two strips glued along a boundary line.**  The maps onto the two halves of the strip are
closed embeddings, their images cover the strip, and the two images meet exactly along the image
of the boundary component `x = 1` of the first copy, which is the image of the boundary component
`x = 0` of the second copy. -/
theorem stripHalves_boundaryGluing :
    Topology.IsClosedEmbedding stripLeft ∧ Topology.IsClosedEmbedding stripRight ∧
      range stripLeft ∪ range stripRight = univ ∧
      ∃ x₁ ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
        ∃ x₂ ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
          range stripLeft ∩ range stripRight = stripLeft '' connectedComponentIn
            (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x₁ ∧
          range stripLeft ∩ range stripRight = stripRight '' connectedComponentIn
            (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x₂ := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 := (stripPath_mem_boundary_iff z0).2 (Or.inl rfl)
  have h1 := (stripPath_mem_boundary_iff z1).2 (Or.inr rfl)
  refine ⟨isClosedEmbedding_stripLeft, isClosedEmbedding_stripRight,
    range_stripLeft_union_range_stripRight, stripPath 1, h1, stripPath 0, h0, ?_, ?_⟩
  · rw [connectedComponentIn_boundary_strip h1, stripPath_fst_coe z1, stripLeft_image_line_one]
    exact range_stripLeft_inter_range_stripRight
  · rw [connectedComponentIn_boundary_strip h0, stripPath_fst_coe z0, stripRight_image_line_zero]
    exact range_stripLeft_inter_range_stripRight

/-! ### From a gluing of two pieces to a self-gluing of their disjoint union -/

section SumElim

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ S₂ : Type u} [TopologicalSpace S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] [TopologicalSpace S₂] [ChartedSpace H S₂]

/-- If two maps glue two surfaces along a boundary component of each, then the induced map on
the disjoint union glues two boundary components of the disjoint union to each other: it is a
quotient map, the two components are different and have the same image, and two different points
have the same image only if one lies on the first component and the other one on the second. -/
theorem sumElim_boundarySelfGluing {j₁ : S₁ → S} {j₂ : S₂ → S}
    (h : Topology.IsClosedEmbedding j₁ ∧ Topology.IsClosedEmbedding j₂ ∧
      range j₁ ∪ range j₂ = univ ∧
      ∃ x₁ ∈ I.boundary S₁, ∃ x₂ ∈ I.boundary S₂,
        range j₁ ∩ range j₂ = j₁ '' connectedComponentIn (I.boundary S₁) x₁ ∧
        range j₁ ∩ range j₂ = j₂ '' connectedComponentIn (I.boundary S₂) x₂) :
    Topology.IsQuotientMap (Sum.elim j₁ j₂) ∧
      ∃ x₁ ∈ I.boundary (S₁ ⊕ S₂), ∃ x₂ ∈ I.boundary (S₁ ⊕ S₂),
        x₂ ∉ connectedComponentIn (I.boundary (S₁ ⊕ S₂)) x₁ ∧
        Sum.elim j₁ j₂ '' connectedComponentIn (I.boundary (S₁ ⊕ S₂)) x₁ =
          Sum.elim j₁ j₂ '' connectedComponentIn (I.boundary (S₁ ⊕ S₂)) x₂ ∧
        ∀ x y, Sum.elim j₁ j₂ x = Sum.elim j₁ j₂ y → x = y ∨
          (x ∈ connectedComponentIn (I.boundary (S₁ ⊕ S₂)) x₁ ∧
            y ∈ connectedComponentIn (I.boundary (S₁ ⊕ S₂)) x₂) ∨
          (x ∈ connectedComponentIn (I.boundary (S₁ ⊕ S₂)) x₂ ∧
            y ∈ connectedComponentIn (I.boundary (S₁ ⊕ S₂)) x₁) := by
  obtain ⟨h₁, h₂, hcov, x₁, hx₁, x₂, hx₂, e₁, e₂⟩ := h
  have hb : I.boundary (S₁ ⊕ S₂) = Sum.inl '' I.boundary S₁ ∪ Sum.inr '' I.boundary S₂ :=
    ModelWithCorners.boundary_disjointUnion
  have c₁ : connectedComponentIn (I.boundary (S₁ ⊕ S₂)) (Sum.inl x₁) =
      Sum.inl '' connectedComponentIn (I.boundary S₁) x₁ := by
    rw [hb]
    exact connectedComponentIn_inl hx₁
  have c₂ : connectedComponentIn (I.boundary (S₁ ⊕ S₂)) (Sum.inr x₂) =
      Sum.inr '' connectedComponentIn (I.boundary S₂) x₂ := by
    rw [hb]
    exact connectedComponentIn_inr hx₂
  have hsurj : Function.Surjective (Sum.elim j₁ j₂) := by
    intro s
    have hs : s ∈ range j₁ ∪ range j₂ := by
      rw [hcov]
      exact mem_univ s
    rcases hs with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr b, rfl⟩
  refine ⟨(h₁.isClosedMap.sumElim h₂.isClosedMap).isQuotientMap
    (h₁.continuous.sumElim h₂.continuous) hsurj, Sum.inl x₁, ?_, Sum.inr x₂, ?_, ?_, ?_, ?_⟩
  · rw [hb]
    exact Or.inl ⟨x₁, hx₁, rfl⟩
  · rw [hb]
    exact Or.inr ⟨x₂, hx₂, rfl⟩
  · rw [c₁]
    rintro ⟨a, -, e⟩
    cases e
  · rw [c₁, c₂, image_image, image_image]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← e₁, ← e₂]
  · have key : ∀ (a : S₁) (b : S₂), j₁ a = j₂ b →
        a ∈ connectedComponentIn (I.boundary S₁) x₁ ∧
          b ∈ connectedComponentIn (I.boundary S₂) x₂ := by
      intro a b hab
      have hmem : j₁ a ∈ range j₁ ∩ range j₂ := ⟨⟨a, rfl⟩, ⟨b, hab.symm⟩⟩
      constructor
      · rw [e₁] at hmem
        obtain ⟨a', ha', e⟩ := hmem
        rw [← h₁.injective e]
        exact ha'
      · rw [e₂] at hmem
        obtain ⟨b', hb', e⟩ := hmem
        rw [← h₂.injective (e.trans hab)]
        exact hb'
    rw [c₁, c₂]
    rintro (a | b) (a' | b') hxy
    · exact Or.inl (congrArg Sum.inl (h₁.injective hxy))
    · obtain ⟨ha, hb'⟩ := key a b' hxy
      exact Or.inr (Or.inl ⟨⟨a, ha, rfl⟩, ⟨b', hb', rfl⟩⟩)
    · obtain ⟨ha, hb'⟩ := key a' b hxy.symm
      exact Or.inr (Or.inr ⟨⟨b, hb', rfl⟩, ⟨a', ha, rfl⟩⟩)
    · exact Or.inl (congrArg Sum.inr (h₂.injective hxy))

end SumElim

/-! ### The identity glues nothing -/

section Identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The identity map does not glue two boundary components to each other: two different
components do not have the same image. -/
theorem not_boundarySelfGluing_id :
    ¬ ∃ x₁ ∈ I.boundary S, ∃ x₂ ∈ I.boundary S,
      x₂ ∉ connectedComponentIn (I.boundary S) x₁ ∧
      (id : S → S) '' connectedComponentIn (I.boundary S) x₁ =
        id '' connectedComponentIn (I.boundary S) x₂ := by
  rintro ⟨x₁, -, x₂, hx₂, hne, e⟩
  rw [image_id, image_id] at e
  exact hne (e ▸ mem_connectedComponentIn hx₂)

end Identity

/-! ### Gluing two boundary edges of an oriented smooth surface -/

section EdgeGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₀ : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [TopologicalSpace S₀] [ChartedSpace H S₀] [IsManifold I ∞ S₀]

/-- The projection of a gluing of two boundary edges of an oriented smooth surface is a quotient
map, the two edges are different boundary components with the same image, and two different
points have the same image only if one lies on the first edge and the other one on the second:
the smoothness and the orientations are forgotten. -/
theorem boundarySelfGluing_of_isEdgeGluing {o₀ : Manifold.Orientation I S₀}
    {o : Manifold.Orientation I S} {a b : Set S₀} {pr : S₀ → S}
    (h : Surface.IsEdgeGluing o₀ o a b pr) :
    Topology.IsQuotientMap pr ∧
      ∃ x₁ ∈ I.boundary S₀, ∃ x₂ ∈ I.boundary S₀,
        x₂ ∉ connectedComponentIn (I.boundary S₀) x₁ ∧
        pr '' connectedComponentIn (I.boundary S₀) x₁ =
          pr '' connectedComponentIn (I.boundary S₀) x₂ ∧
        ∀ x y, pr x = pr y → x = y ∨
          (x ∈ connectedComponentIn (I.boundary S₀) x₁ ∧
            y ∈ connectedComponentIn (I.boundary S₀) x₂) ∨
          (x ∈ connectedComponentIn (I.boundary S₀) x₂ ∧
            y ∈ connectedComponentIn (I.boundary S₀) x₁) := by
  obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hab, -, -, hq, himg, -, -, hfib, -⟩ := h
  exact ⟨hq, x, hx, y, hy, fun hmem => hab (connectedComponentIn_eq hmem), himg, hfib⟩

end EdgeGluing

section EdgeGluingSum

universe w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S S₁ S₂ : Type w} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]

/-- A gluing of two boundary edges of the disjoint union of two oriented smooth surfaces, one
edge in each surface, whose projection is a closed map, glues the two surfaces along a boundary
component of each: the two restrictions of the projection are closed embeddings, they cover the
glued surface, and their images meet exactly along the common image of the two edges, which are
boundary components of the two surfaces. -/
theorem boundaryGluing_of_isEdgeGluing_sum {o₀ : Manifold.Orientation I (S₁ ⊕ S₂)}
    {o : Manifold.Orientation I S} {a₁ : Set S₁} {b₂ : Set S₂} {j₁ : S₁ → S} {j₂ : S₂ → S}
    (h : Surface.IsEdgeGluing o₀ o (Sum.inl '' a₁) (Sum.inr '' b₂) (Sum.elim j₁ j₂))
    (hc : IsClosedMap (Sum.elim j₁ j₂)) :
    Topology.IsClosedEmbedding j₁ ∧ Topology.IsClosedEmbedding j₂ ∧
      range j₁ ∪ range j₂ = univ ∧
      ∃ x₁ ∈ I.boundary S₁, ∃ x₂ ∈ I.boundary S₂,
        range j₁ ∩ range j₂ = j₁ '' connectedComponentIn (I.boundary S₁) x₁ ∧
        range j₁ ∩ range j₂ = j₂ '' connectedComponentIn (I.boundary S₂) x₂ := by
  obtain ⟨⟨x, hx, ea⟩, ⟨y, hy, eb⟩, -, -, -, hq, himg, -, -, hfib, -⟩ := h
  have hb : I.boundary (S₁ ⊕ S₂) = Sum.inl '' I.boundary S₁ ∪ Sum.inr '' I.boundary S₂ :=
    ModelWithCorners.boundary_disjointUnion
  have hxa : x ∈ Sum.inl '' a₁ := by
    rw [ea]
    exact mem_connectedComponentIn hx
  obtain ⟨x₁, -, rfl⟩ := hxa
  have hyb : y ∈ Sum.inr '' b₂ := by
    rw [eb]
    exact mem_connectedComponentIn hy
  obtain ⟨y₂, -, rfl⟩ := hyb
  have hx₁ : x₁ ∈ I.boundary S₁ := by
    rw [hb] at hx
    rcases hx with ⟨z, hz, e⟩ | ⟨z, -, e⟩
    · exact Sum.inl_injective e ▸ hz
    · cases e
  have hy₂ : y₂ ∈ I.boundary S₂ := by
    rw [hb] at hy
    rcases hy with ⟨z, -, e⟩ | ⟨z, hz, e⟩
    · cases e
    · exact Sum.inr_injective e ▸ hz
  have ca : a₁ = connectedComponentIn (I.boundary S₁) x₁ := by
    rw [hb, connectedComponentIn_inl hx₁] at ea
    exact Sum.inl_injective.image_injective ea
  have cb : b₂ = connectedComponentIn (I.boundary S₂) y₂ := by
    rw [hb, connectedComponentIn_inr hy₂] at eb
    exact Sum.inr_injective.image_injective eb
  have hinj₁ : Function.Injective j₁ := by
    intro u v e
    rcases hfib (Sum.inl u) (Sum.inl v) e with h0 | ⟨-, ⟨z, -, hz⟩⟩ | ⟨⟨z, -, hz⟩, -⟩
    · exact Sum.inl_injective h0
    · cases hz
    · cases hz
  have hinj₂ : Function.Injective j₂ := by
    intro u v e
    rcases hfib (Sum.inr u) (Sum.inr v) e with h0 | ⟨⟨z, -, hz⟩, -⟩ | ⟨-, ⟨z, -, hz⟩⟩
    · exact Sum.inr_injective h0
    · cases hz
    · cases hz
  have key : ∀ u v, j₁ u = j₂ v → u ∈ a₁ ∧ v ∈ b₂ := by
    intro u v e
    rcases hfib (Sum.inl u) (Sum.inr v) e with h0 | ⟨⟨z, hz, ez⟩, ⟨w, hw, ew⟩⟩ | ⟨⟨z, -, hz⟩, -⟩
    · cases h0
    · exact ⟨Sum.inl_injective ez ▸ hz, Sum.inr_injective ew ▸ hw⟩
    · cases hz
  refine ⟨.of_continuous_injective_isClosedMap (hq.continuous.comp continuous_inl) hinj₁
      (hc.comp isClosedMap_inl),
    .of_continuous_injective_isClosedMap (hq.continuous.comp continuous_inr) hinj₂
      (hc.comp isClosedMap_inr), ?_, x₁, hx₁, y₂, hy₂, ?_, ?_⟩
  · refine eq_univ_of_forall fun s => ?_
    obtain ⟨z | z, rfl⟩ := hq.surjective s
    · exact Or.inl ⟨z, rfl⟩
    · exact Or.inr ⟨z, rfl⟩
  · rw [← ca]
    ext s
    constructor
    · rintro ⟨⟨u, rfl⟩, ⟨v, e⟩⟩
      exact ⟨u, (key u v e.symm).1, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hmem : j₁ u ∈ Sum.elim j₁ j₂ '' (Sum.inr '' b₂) := by
        rw [← himg]
        exact ⟨Sum.inl u, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨_, ⟨v, -, rfl⟩, e⟩ := hmem
      exact ⟨⟨u, rfl⟩, ⟨v, e⟩⟩
  · rw [← cb]
    ext s
    constructor
    · rintro ⟨⟨u, e⟩, ⟨v, rfl⟩⟩
      exact ⟨v, (key u v e).2, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      have hmem : j₂ v ∈ Sum.elim j₁ j₂ '' (Sum.inl '' a₁) := by
        rw [himg]
        exact ⟨Sum.inr v, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨_, ⟨u, -, rfl⟩, e⟩ := hmem
      exact ⟨⟨u, e⟩, ⟨v, rfl⟩⟩

end EdgeGluingSum

/-- The strip is not glued from two copies of itself by the identity maps: the two images meet
along the whole strip, which is not a boundary component. -/
theorem strip_not_boundaryGluing_id :
    ¬ ∃ x₁ ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
      range (id : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) ∩ range id =
        id '' connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x₁ := by
  rintro ⟨x₁, -, e⟩
  rw [range_id, inter_self, image_id] at e
  have hmem : ((⟨1 / 2, by norm_num, by norm_num⟩, 0) : Icc (0 : ℝ) 1 × ℝ) ∈
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x₁ := by
    rw [← e]
    exact mem_univ _
  have hb := (mem_boundary_strip_iff _).1 (connectedComponentIn_subset _ _ hmem)
  norm_num at hb

/-! ### The states of a tangle with given bands -/

section States

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- The heights of the ends of a stated tangle with a given label over a given point of the
surface form a closed set of reals. -/
theorem StatedTangle.isClosed_setOf_mem_ends (T : StatedTangle I X L) (l : L) (z : S) :
    IsClosed {x : ℝ | (z, x) ∈ T.1.2 l} := by
  obtain ⟨n, m, c, a, σ, h, -, he⟩ := T.2
  have : {x : ℝ | (z, x) ∈ T.1.2 l} =
      ⋃ e : {e : Fin m × Bool // σ e.1 e.2 = l ∧ (a e.1 (endParam e.2, 0)).1 = z},
        (fun s => (a e.1.1 (endParam e.1.2, s)).2) '' Icc (-1 : ℝ) 1 := by
    ext x
    rw [he, mem_ofPred_eq, mem_bandEnds_iff, mem_iUnion]
    constructor
    · rintro ⟨e, hσ, s, hs, hp⟩
      have h1 : (a e.1 (endParam e.2, 0)).1 = z := by
        rw [← (h.2.1 e.1 _ (endParam_mem e.2) s hs).2, hp]
      exact ⟨⟨e, hσ, h1⟩, s, hs, congrArg Prod.snd hp⟩
    · rintro ⟨⟨e, hσ, h1⟩, s, hs, hx⟩
      refine ⟨e, hσ, s, hs, Prod.ext ?_ hx⟩
      rw [(h.2.1 e.1 _ (endParam_mem e.2) s hs).2]
      exact h1
  rw [this]
  refine isClosed_iUnion_of_finite fun e => (isCompact_Icc.image_of_continuousOn ?_).isClosed
  exact continuous_snd.comp_continuousOn ((h.1.2.1 e.1.1).continuousOn.comp (by fun_prop)
    fun s hs => endParam_mem_bandRect e.1.2 hs)

/-- **A tangle has the ends of any parametrisation of its bands.**  If the labels are finitely
many, a stated tangle whose bands are those of a parametrised boundary tangle has the ends of
this parametrisation, with some labels: along each end the label is constant. -/
theorem StatedTangle.exists_labels_of_bandSystemSet_eq [Finite L] (T : StatedTangle I X L)
    {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X c a) (hB : T.1.1 = bandSystemSet c a) :
    ∃ σ : Fin m → Bool → L, T.1.2 = bandEnds a σ := by
  -- a point has at most one label
  have huniq : ∀ {p : S × ℝ} {l l' : L}, p ∈ T.1.2 l → p ∈ T.1.2 l' → l = l' := by
    intro p l l' hl hl'
    obtain ⟨n', m', c', a', σ', h', -, he'⟩ := T.2
    rw [he'] at hl hl'
    obtain ⟨e, hσ, s, hs, rfl⟩ := mem_bandEnds_iff.1 hl
    obtain ⟨e', hσ', s', hs', hp'⟩ := mem_bandEnds_iff.1 hl'
    have : e = e' := h'.eq_of_mem_endSegment ⟨s, hs, rfl⟩ ⟨s', hs', hp'⟩
    rw [← hσ, ← hσ', this]
  -- every point of an end of the parametrisation has a label
  have hex : ∀ (e : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      ∃ l, a e.1 (endParam e.2, s) ∈ T.1.2 l := by
    intro e s hs
    have hr := endParam_mem_bandRect e.2 hs
    have : a e.1 (endParam e.2, s) ∈ {p | ∃ l, p ∈ T.1.2 l} := by
      rw [T.iUnion_ends_eq_inter_boundary, hB]
      refine ⟨Or.inr (mem_iUnion.2 ⟨e.1, _, hr, rfl⟩), (h.1.2.2.2.2.1 e.1 _ hr).2 ?_⟩
      cases e.2
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact this
  -- along an end of the parametrisation the label is constant
  have hseg : ∀ (e : Fin m × Bool) (l : L) (s₀ : ℝ), s₀ ∈ Icc (-1 : ℝ) 1 →
      a e.1 (endParam e.2, s₀) ∈ T.1.2 l →
      ∀ s ∈ Icc (-1 : ℝ) 1, a e.1 (endParam e.2, s) ∈ T.1.2 l := by
    intro e l s₀ hs₀ hl
    set z : S := (a e.1 (endParam e.2, 0)).1 with hz
    set g : ℝ → ℝ := fun s => (a e.1 (endParam e.2, s)).2 with hg
    have hpt : ∀ s ∈ Icc (-1 : ℝ) 1, a e.1 (endParam e.2, s) = (z, g s) := fun s hs =>
      Prod.ext (h.2.1 e.1 _ (endParam_mem e.2) s hs).2 rfl
    have hgc : ContinuousOn g (Icc (-1 : ℝ) 1) :=
      continuous_snd.comp_continuousOn ((h.1.2.1 e.1).continuousOn.comp (by fun_prop)
        fun s hs => endParam_mem_bandRect e.2 hs)
    have hA : ∀ l' : L, IsClosed (Icc (-1 : ℝ) 1 ∩ g ⁻¹' {x | (z, x) ∈ T.1.2 l'}) := fun l' =>
      hgc.preimage_isClosed_of_isClosed isClosed_Icc (T.isClosed_setOf_mem_ends l' z)
    have hv : IsClosed (⋃ l' ∈ {l' : L | l' ≠ l},
        Icc (-1 : ℝ) 1 ∩ g ⁻¹' {x | (z, x) ∈ T.1.2 l'}) :=
      (Set.toFinite _).isClosed_biUnion fun l' _ => hA l'
    have hcov : Icc (-1 : ℝ) 1 ⊆ (Icc (-1 : ℝ) 1 ∩ g ⁻¹' {x | (z, x) ∈ T.1.2 l}) ∪
        ⋃ l' ∈ {l' : L | l' ≠ l}, Icc (-1 : ℝ) 1 ∩ g ⁻¹' {x | (z, x) ∈ T.1.2 l'} := by
      intro s hs
      obtain ⟨l', hl'⟩ := hex e s hs
      rw [hpt s hs] at hl'
      by_cases hll : l' = l
      · exact Or.inl ⟨hs, hll ▸ hl'⟩
      · exact Or.inr (mem_biUnion (show l' ∈ {l' : L | l' ≠ l} from hll) ⟨hs, hl'⟩)
    have hdis : Icc (-1 : ℝ) 1 ∩ ((Icc (-1 : ℝ) 1 ∩ g ⁻¹' {x | (z, x) ∈ T.1.2 l}) ∩
        ⋃ l' ∈ {l' : L | l' ≠ l}, Icc (-1 : ℝ) 1 ∩ g ⁻¹' {x | (z, x) ∈ T.1.2 l'}) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro s ⟨-, ⟨-, h1⟩, h2⟩
      obtain ⟨l', hl', -, h3⟩ := mem_iUnion₂.1 h2
      exact hl' (huniq h3 h1)
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_Icc) _ _ (hA l) hv
      hcov hdis with h1 | h1
    · intro s hs
      rw [hpt s hs]
      exact (h1 hs).2
    · exfalso
      obtain ⟨l', hl', -, h3⟩ := mem_iUnion₂.1 (h1 hs₀)
      rw [hpt s₀ hs₀] at hl
      exact hl' (huniq h3 hl)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  choose σ hσ using fun e => hex e 0 h0
  refine ⟨fun j b => σ (j, b), funext fun l => Set.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · have hpb : p ∈ T.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
      rw [← T.iUnion_ends_eq_inter_boundary]
      exact ⟨l, hp⟩
    obtain ⟨j, t, ht, s, hs, rfl⟩ := h.exists_end_of_mem_boundary (hB ▸ hpb.1) hpb.2
    have hmem : ∃ b, endParam b = t := by
      rcases ht with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨b, rfl⟩ := hmem
    have h1 := hseg (j, b) l s hs hp 0 h0
    have h2 : σ (j, b) = l := huniq (hσ (j, b)) h1
    exact mem_bandEnds_iff.2 ⟨(j, b), h2, s, hs, rfl⟩
  · obtain ⟨e, he, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp
    exact he ▸ hseg e (σ e) 0 h0 (hσ e) s hs

/-- **A tangle has finitely many states.**  If the labels are finitely many, only finitely many
stated tangles have a given set of bands. -/
theorem StatedTangle.finite_setOf_fst_eq [Finite L] (B : Set (S × ℝ)) :
    {T : StatedTangle I X L | T.1.1 = B}.Finite := by
  by_cases hne : ∃ T₀ : StatedTangle I X L, T₀.1.1 = B
  · obtain ⟨T₀, rfl⟩ := hne
    obtain ⟨n, m, c, a, σ₀, h, hB, -⟩ := T₀.2
    refine (Set.finite_range fun σ : Fin m → Bool → L =>
      (⟨(T₀.1.1, bandEnds a σ), ⟨n, m, c, a, σ, h, hB, rfl⟩⟩ : StatedTangle I X L)).subset ?_
    intro T hT
    obtain ⟨σ, hσ⟩ := StatedTangle.exists_labels_of_bandSystemSet_eq T h (hT.trans hB)
    exact ⟨σ, Subtype.ext (Prod.ext hT.symm hσ.symm)⟩
  · convert Set.finite_empty
    rw [eq_empty_iff_forall_notMem]
    exact fun T hT => hne ⟨T, hT⟩

end States

end Skein

/-!
## Triangulated surfaces

The boundary of a surface with an ideal triangulation, and the maps of a gluing of triangulated
surfaces along boundary edges.  Smoothness plays no part: the boundary of a surface charted over
the half-plane is determined by its topology.
-/

open Topology

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- The surface is a quotient of the disjoint union of its faces. -/
theorem isQuotientMap_faceMap :
    IsQuotientMap fun p : (_ : F) × idealTriangle => T.faceMap p.1 p.2 :=
  T.toHomeomorph.isQuotientMap.comp IdealRealization.isQuotientMap_mk

/-- A subset of the surface is closed exactly when its trace on every face is closed. -/
theorem isClosed_iff {C : Set S} :
    IsClosed C ↔ ∀ f, IsClosed {x : idealTriangle | T.faceMap f x ∈ C} := by
  rw [← T.isQuotientMap_faceMap.isClosed_preimage, isClosed_sigma_iff]
  rfl

/-- The points of the side `k` of the ideal triangle form a preconnected set. -/
theorem _root_.Surface.isPreconnected_side (k : Fin 3) :
    IsPreconnected {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have h : (Subtype.val '' {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0}) =
      idealTriangle ∩ {x : Fin 3 → ℝ | x (k + 2) = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, h0⟩
      exact ⟨⟨x, hx⟩, h0, rfl⟩
  rw [h]
  refine (convex_idealTriangle.inter ?_).isPreconnected
  intro x hx y hy a b _ _ _
  simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  rw [hx, hy]
  simp

/-- The points of the side `k` of the ideal triangle form a closed set. -/
theorem _root_.Surface.isClosed_side (k : Fin 3) :
    IsClosed {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} :=
  isClosed_eq ((continuous_apply (k + 2)).comp continuous_subtype_val) continuous_const

variable {T}

/-- The points of a face that lie on a boundary edge are the points of its side with that
label. -/
theorem faceMap_mem_edgeSet_iff_of_isBoundaryEdge {f : F} {k : Fin 3}
    (hb : T.IsBoundaryEdge (T.side f k)) {g : F} {x : idealTriangle} :
    T.faceMap g x ∈ T.edgeSet (T.side f k) ↔ g = f ∧ (x : Fin 3 → ℝ) (k + 2) = 0 := by
  obtain ⟨p₀, -, huniq⟩ := hb
  constructor
  · rintro ⟨f', k', y, he, hy, hs⟩
    have h1 : (f', k') = (f, k) := (huniq (f', k') he).trans (huniq (f, k) rfl).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    rcases T.faceMap_eq_faceMap_iff.1 hs with ⟨rfl, rfl⟩ | ⟨l, l', hne, hside, hl, hl', -, -⟩
    · exact ⟨rfl, hy⟩
    · exfalso
      obtain rfl := side_unique y.2 hl hy
      exact hne ((huniq (f', l) rfl).trans (huniq (g, l') hside.symm).symm)
  · rintro ⟨rfl, hx⟩
    exact T.faceMap_mem_edgeSet hx

/-- A boundary edge is a closed subset of the surface. -/
theorem isClosed_edgeSet_of_isBoundaryEdge {e : E} (hb : T.IsBoundaryEdge e) :
    IsClosed (T.edgeSet e) := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  rw [T.isClosed_iff]
  intro g
  by_cases hg : g = f
  · subst hg
    have : {x : idealTriangle | T.faceMap g x ∈ T.edgeSet (T.side g k)} =
        {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} := by
      ext x
      simp [faceMap_mem_edgeSet_iff_of_isBoundaryEdge hb]
    rw [this]
    exact isClosed_side k
  · have : {x : idealTriangle | T.faceMap g x ∈ T.edgeSet (T.side f k)} = ∅ := by
      ext x
      simp [faceMap_mem_edgeSet_iff_of_isBoundaryEdge hb, hg]
    rw [this]
    exact isClosed_empty

/-- Every edge is a preconnected subset of the surface. -/
theorem isPreconnected_edgeSet_of_isBoundaryEdge {e : E} (hb : T.IsBoundaryEdge e) :
    IsPreconnected (T.edgeSet e) := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  have : T.edgeSet (T.side f k) =
      T.faceMap f '' {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} := by
    ext s
    constructor
    · intro hs
      obtain ⟨g, x, rfl⟩ := T.exists_faceMap_eq s
      obtain ⟨rfl, hx⟩ := (faceMap_mem_edgeSet_iff_of_isBoundaryEdge hb).1 hs
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact T.faceMap_mem_edgeSet hx
  rw [this]
  exact (isPreconnected_side k).image _ (T.continuous_faceMap f).continuousOn

/-- The boundary of a triangulated surface is the union of its boundary edges: a point of the
surface is a boundary point of the manifold exactly when it lies on an edge that is a side of one
face only. -/
theorem mem_boundary_iff [ChartedSpace (EuclideanHalfSpace 2) S] {s : S} :
    s ∈ (𝓡∂ 2).boundary S ↔ ∃ e, T.IsBoundaryEdge e ∧ s ∈ T.edgeSet e := by
  have : Fact (SideLeTwo T.side) := ⟨T.sideLeTwo⟩
  rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.image_boundary T.toHomeomorph,
    TopManifold.boundary_eq_modelBoundary, IdealRealization.boundary_eq]
  constructor
  · rintro ⟨z, ⟨g, x, j, rfl, hj, hb⟩, rfl⟩
    exact ⟨T.side g j, ⟨(g, j), rfl, fun p hp => hb p hp⟩, T.faceMap_mem_edgeSet hj⟩
  · rintro ⟨e, ⟨p₀, -, huniq⟩, f, k, x, he, hx, rfl⟩
    exact ⟨_, ⟨f, x, k, rfl, hx,
      fun p hp => (huniq p (hp.trans he)).trans (huniq (f, k) he).symm⟩, rfl⟩

/-- A boundary edge lies in the boundary of the surface. -/
theorem edgeSet_subset_boundary [ChartedSpace (EuclideanHalfSpace 2) S] {e : E}
    (hb : T.IsBoundaryEdge e) : T.edgeSet e ⊆ (𝓡∂ 2).boundary S :=
  fun _ hs => mem_boundary_iff.2 ⟨e, hb, hs⟩

/-- The boundary components of a triangulated surface are its boundary edges: the connected
component of the boundary through a point of a boundary edge is that edge. -/
theorem connectedComponentIn_boundary_eq [ChartedSpace (EuclideanHalfSpace 2) S] {e : E}
    (hb : T.IsBoundaryEdge e) {s : S} (hs : s ∈ T.edgeSet e) :
    connectedComponentIn ((𝓡∂ 2).boundary S) s = T.edgeSet e := by
  have hsub := edgeSet_subset_boundary hb
  refine Subset.antisymm ?_
    ((isPreconnected_edgeSet_of_isBoundaryEdge hb).subset_connectedComponentIn hs hsub)
  have := T.finite_edges
  set R : Set S := ⋃ e' : {e' : E // T.IsBoundaryEdge e' ∧ e' ≠ e}, T.edgeSet e'.1 with hR
  have hRc : IsClosed R :=
    isClosed_iUnion_of_finite fun e' => isClosed_edgeSet_of_isBoundaryEdge e'.2.1
  have hdisj : T.edgeSet e ∩ R = ∅ := by
    rw [← disjoint_iff_inter_eq_empty, hR, disjoint_iUnion_right]
    exact fun e' => T.edgeSet_disjoint (Ne.symm e'.2.2)
  have hcover : connectedComponentIn ((𝓡∂ 2).boundary S) s ⊆ T.edgeSet e ∪ R := by
    intro y hy
    obtain ⟨e', hb', hy'⟩ := mem_boundary_iff.1 (connectedComponentIn_subset _ _ hy)
    by_cases he : e' = e
    · exact Or.inl (he ▸ hy')
    · exact Or.inr (mem_iUnion.2 ⟨⟨e', hb', he⟩, hy'⟩)
  intro y hy
  by_contra hye
  have hyR : y ∈ R := (hcover hy).resolve_left hye
  have := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _
    (isClosed_edgeSet_of_isBoundaryEdge hb) hRc hcover
    ⟨s, mem_connectedComponentIn (hsub hs), hs⟩ ⟨y, hy, hyR⟩
  rw [hdisj, inter_empty] at this
  exact this.ne_empty rfl

/-! ### Inclusions of triangulated surfaces -/

/-- The affine map of the ideal triangle that carries the side `k` onto the side `l` with the
direction reversed: it permutes the barycentric coordinates. -/
theorem _root_.Surface.exists_sideSwap (k l : Fin 3) :
    ∃ σ : idealTriangle → idealTriangle, Continuous σ ∧ ∀ x : idealTriangle,
      (σ x : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1) ∧
      (σ x : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k ∧
      (σ x : Fin 3 → ℝ) (l + 2) = (x : Fin 3 → ℝ) (k + 2) := by
  let π : Fin 3 → Fin 3 := fun i => if i = l then k + 1 else if i = l + 1 then k else k + 2
  have hmem : ∀ x : idealTriangle, (fun i => (x : Fin 3 → ℝ) (π i)) ∈ idealTriangle := by
    intro x
    obtain ⟨h0, hsum, h1⟩ := mem_idealTriangle_iff.1 x.2
    refine mem_idealTriangle_iff.2 ⟨fun i => h0 _, ?_, fun i => h1 _⟩
    fin_cases k <;> fin_cases l <;> simp [π] <;> linarith
  refine ⟨fun x => ⟨_, hmem x⟩, ?_, fun x => ⟨?_, ?_, ?_⟩⟩
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply (π i)).comp' continuous_subtype_val
  · simp [π]
  · have : l + 1 ≠ l := by fin_cases l <;> decide
    simp [π, this]
  · have h1 : l + 2 ≠ l := by fin_cases l <;> decide
    have h2 : l + 2 ≠ l + 1 := by fin_cases l <;> decide
    simp [π, h1, h2]

section Inclusion

variable {S₁ : Type*} [TopologicalSpace S₁] {F₁ E₁ : Type*} {T₁ : IdealTriangulation S₁ F₁ E₁}
  {φ : F₁ → F} {ψ : E₁ → E} {j : S₁ → S}

/-- A map of triangulated surfaces that carries faces to faces, keeping barycentric coordinates,
is continuous. -/
theorem continuous_of_faceMap (hj : ∀ f x, j (T₁.faceMap f x) = T.faceMap (φ f) x) :
    Continuous j := by
  refine T₁.isQuotientMap_faceMap.continuous_iff.2 ?_
  have : (j ∘ fun p : (_ : F₁) × idealTriangle => T₁.faceMap p.1 p.2) =
      fun p : (_ : F₁) × idealTriangle => T.faceMap (φ p.1) p.2 := funext fun p => hj p.1 p.2
  rw [this]
  exact continuous_sigma fun f => T.continuous_faceMap (φ f)

/-- Two points of the faces of a subcomplex are glued in the big surface exactly when they are
glued in the subcomplex, if the maps of faces and of edges are injective. -/
theorem sideGlued_map_iff (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hside : ∀ f k, T.side (φ f) k = ψ (T₁.side f k)) {f g : F₁} {x y : idealTriangle} :
    SideGlued T.side ⟨φ f, x⟩ ⟨φ g, y⟩ ↔ SideGlued T₁.side ⟨f, x⟩ ⟨g, y⟩ := by
  constructor
  · rintro ⟨k, l, hne, hs, rest⟩
    refine ⟨k, l, fun h => hne ?_, hψ ?_, rest⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
    · rw [← hside, ← hside]
      exact hs
  · exact fun h => h.map φ hφ ψ hside

/-- A map of triangulated surfaces that carries faces to faces, keeping barycentric coordinates,
is injective, if the maps of faces and of edges are injective. -/
theorem injective_of_faceMap (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hside : ∀ f k, T.side (φ f) k = ψ (T₁.side f k))
    (hj : ∀ f x, j (T₁.faceMap f x) = T.faceMap (φ f) x) : Function.Injective j := by
  intro a b hab
  obtain ⟨f, x, rfl⟩ := T₁.exists_faceMap_eq a
  obtain ⟨g, y, rfl⟩ := T₁.exists_faceMap_eq b
  rw [hj, hj, T.faceMap_eq_faceMap_iff] at hab
  rw [T₁.faceMap_eq_faceMap_iff]
  rcases hab with ⟨h, rfl⟩ | h
  · exact Or.inl ⟨hφ h, rfl⟩
  · exact Or.inr ((sideGlued_map_iff hφ hψ hside).1 h)

/-- **A subcomplex is closed.**  A map of triangulated surfaces that carries faces to faces,
keeping barycentric coordinates, with injective maps of faces and of edges, is a closed
embedding. -/
theorem isClosedEmbedding_of_faceMap (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hside : ∀ f k, T.side (φ f) k = ψ (T₁.side f k))
    (hj : ∀ f x, j (T₁.faceMap f x) = T.faceMap (φ f) x) : IsClosedEmbedding j := by
  have hinj := injective_of_faceMap hφ hψ hside hj
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_of_faceMap hj) hinj ?_
  intro C hC
  rw [T.isClosed_iff]
  intro f
  by_cases hf : ∃ f₁, φ f₁ = f
  · obtain ⟨f₁, rfl⟩ := hf
    have : {x : idealTriangle | T.faceMap (φ f₁) x ∈ j '' C} =
        {x : idealTriangle | T₁.faceMap f₁ x ∈ C} := by
      ext x
      simp only [mem_ofPred_eq, ← hj]
      exact hinj.mem_set_image
    rw [this]
    exact hC.preimage (T₁.continuous_faceMap f₁)
  · have := T₁.finite_faces
    have : {x : idealTriangle | T.faceMap f x ∈ j '' C} =
        ⋃ q : Fin 3 × F₁ × Fin 3, {x : idealTriangle | T.side f q.1 = T.side (φ q.2.1) q.2.2 ∧
          (x : Fin 3 → ℝ) (q.1 + 2) = 0 ∧
          T₁.faceMap q.2.1 ((exists_sideSwap q.1 q.2.2).choose x) ∈ C} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨c, hc, hcx⟩
        obtain ⟨g, y, rfl⟩ := T₁.exists_faceMap_eq c
        rw [hj, T.faceMap_eq_faceMap_iff] at hcx
        rcases hcx with ⟨h, -⟩ | ⟨l, k, -, hs, hy, hx, h1, h2⟩
        · exact absurd ⟨g, h⟩ hf
        · refine ⟨(k, g, l), hs.symm, hx, ?_⟩
          obtain ⟨-, hσ⟩ := (exists_sideSwap k l).choose_spec
          obtain ⟨e0, e1, e2⟩ := hσ x
          have : (exists_sideSwap k l).choose x = y := by
            refine Subtype.ext (fin3_ext_cyclic l ?_ ?_ ?_)
            · exact e0.trans h2
            · exact e1.trans h1
            · exact e2.trans (hx.trans hy.symm)
          rw [this]
          exact hc
      · rintro ⟨⟨k, g, l⟩, hs, hx, hc⟩
        obtain ⟨-, hσ⟩ := (exists_sideSwap k l).choose_spec
        obtain ⟨e0, e1, e2⟩ := hσ x
        refine ⟨_, hc, ?_⟩
        rw [hj, T.faceMap_eq_faceMap_iff]
        refine Or.inr ⟨l, k, fun h => hf ⟨g, (Prod.mk.inj h).1⟩, hs.symm, ?_, hx, ?_, ?_⟩
        · exact e2.trans hx
        · exact e1.symm
        · exact e0.symm
    rw [this]
    refine isClosed_iUnion_of_finite fun q => ?_
    by_cases hs : T.side f q.1 = T.side (φ q.2.1) q.2.2
    · simp only [hs, true_and]
      exact (isClosed_side q.1).inter
        (hC.preimage ((T₁.continuous_faceMap _).comp (exists_sideSwap q.1 q.2.2).choose_spec.1))
    · simp only [hs, false_and, ofPred_false]
      exact isClosed_empty

end Inclusion

end IdealTriangulation

end Surface

/-!
## Gluings of triangulated surfaces glue their boundary components
-/

universe u v w

namespace Surface

namespace IdealTriangulation

namespace Gluing

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type w} {T₁ : IdealTriangulation S₁ F₁ E₁}
  {T₂ : IdealTriangulation S₂ F₂ E₂} {T : IdealTriangulation S F E} (G : Gluing T₁ T₂ T)

include G

/-- The first surface is a closed subset of the glued surface. -/
theorem isClosedEmbedding_map₁ : IsClosedEmbedding G.map₁ :=
  isClosedEmbedding_of_faceMap G.faceMap₁_injective G.edgeMap₁_injective G.side_faceMap₁
    G.map₁_faceMap

/-- The second surface is a closed subset of the glued surface. -/
theorem isClosedEmbedding_map₂ : IsClosedEmbedding G.map₂ :=
  isClosedEmbedding_of_faceMap G.faceMap₂_injective G.edgeMap₂_injective G.side_faceMap₂
    G.map₂_faceMap

/-- The points of the boundary edges of the first surface other than the glued one are boundary
points of the glued surface. -/
theorem map₁_mem_boundary [ChartedSpace (EuclideanHalfSpace 2) S] {e : E₁}
    (he : T₁.IsBoundaryEdge e) (hne : e ≠ G.edge₁) {x : S₁} (hx : x ∈ T₁.edgeSet e) :
    G.map₁ x ∈ (𝓡∂ 2).boundary S :=
  mem_boundary_iff.2 ⟨_, (G.isBoundaryEdge_edgeMap₁_iff e).2 ⟨he, hne⟩,
    G.image_edgeSet₁ e ▸ mem_image_of_mem _ hx⟩

/-- The points of the boundary edges of the second surface other than the glued one are boundary
points of the glued surface. -/
theorem map₂_mem_boundary [ChartedSpace (EuclideanHalfSpace 2) S] {e : E₂}
    (he : T₂.IsBoundaryEdge e) (hne : e ≠ G.edge₂) {x : S₂} (hx : x ∈ T₂.edgeSet e) :
    G.map₂ x ∈ (𝓡∂ 2).boundary S :=
  mem_boundary_iff.2 ⟨_, (G.isBoundaryEdge_edgeMap₂_iff e).2 ⟨he, hne⟩,
    G.image_edgeSet₂ e ▸ mem_image_of_mem _ hx⟩

/-- The points of the glued edge are interior points of the glued surface. -/
theorem map₁_notMem_boundary [ChartedSpace (EuclideanHalfSpace 2) S] {x : S₁}
    (hx : x ∈ T₁.edgeSet G.edge₁) : G.map₁ x ∉ (𝓡∂ 2).boundary S := by
  intro hb
  obtain ⟨e, he, hxe⟩ := mem_boundary_iff.1 hb
  have hmem : G.map₁ x ∈ T.edgeSet (G.edgeMap₁ G.edge₁) :=
    G.image_edgeSet₁ G.edge₁ ▸ mem_image_of_mem _ hx
  by_cases h : e = G.edgeMap₁ G.edge₁
  · exact G.not_isBoundaryEdge_glued (h ▸ he)
  · exact Set.disjoint_left.1 (T.edgeSet_disjoint h) hxe hmem

/-- **A gluing of triangulated surfaces glues a boundary component of each.**  The two maps into
the glued surface are closed embeddings, their images cover it, and they meet exactly along the
image of one connected component of the boundary of each of the two surfaces: the glued edges. -/
theorem boundaryGluing [ChartedSpace (EuclideanHalfSpace 2) S₁]
    [ChartedSpace (EuclideanHalfSpace 2) S₂] :
    IsClosedEmbedding G.map₁ ∧ IsClosedEmbedding G.map₂ ∧
      range G.map₁ ∪ range G.map₂ = univ ∧
      ∃ x₁ ∈ (𝓡∂ 2).boundary S₁, ∃ x₂ ∈ (𝓡∂ 2).boundary S₂,
        range G.map₁ ∩ range G.map₂ =
          G.map₁ '' connectedComponentIn ((𝓡∂ 2).boundary S₁) x₁ ∧
        range G.map₁ ∩ range G.map₂ =
          G.map₂ '' connectedComponentIn ((𝓡∂ 2).boundary S₂) x₂ := by
  obtain ⟨x₁, hx₁⟩ := T₁.edgeSet_nonempty G.edge₁
  obtain ⟨x₂, hx₂⟩ := T₂.edgeSet_nonempty G.edge₂
  refine ⟨G.isClosedEmbedding_map₁, G.isClosedEmbedding_map₂, G.range_map₁_union_range_map₂,
    x₁, edgeSet_subset_boundary G.isBoundaryEdge₁ hx₁,
    x₂, edgeSet_subset_boundary G.isBoundaryEdge₂ hx₂, ?_, ?_⟩
  · rw [connectedComponentIn_boundary_eq G.isBoundaryEdge₁ hx₁, G.image_edgeSet₁]
    exact G.range_map₁_inter_range_map₂
  · rw [connectedComponentIn_boundary_eq G.isBoundaryEdge₂ hx₂, G.image_edgeSet₂,
      ← G.edgeMap₁_edge₁]
    exact G.range_map₁_inter_range_map₂

end Gluing

namespace SelfGluing

variable {S₁ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S] {F₁ F : Type v}
  {E₁ E : Type w} {T₁ : IdealTriangulation S₁ F₁ E₁} {T : IdealTriangulation S F E}
  (G : SelfGluing T₁ T)

include G

/-- Two different points of the surface become the same point of the glued surface only if one
lies on the first glued edge and the other one on the second. -/
theorem eq_or_mem_of_map_eq {a b : S₁} (h : G.map a = G.map b) :
    a = b ∨ (a ∈ T₁.edgeSet G.edge₁ ∧ b ∈ T₁.edgeSet G.edge₂) ∨
      (a ∈ T₁.edgeSet G.edge₂ ∧ b ∈ T₁.edgeSet G.edge₁) := by
  rcases (G.map_eq_map_iff a b).1 h with h |
    ⟨f, k, g, l, x, y, e₁, e₂, rfl, rfl, hx, hy, -, -⟩ |
    ⟨f, k, g, l, x, y, e₁, e₂, rfl, rfl, hx, hy, -, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨⟨f, k, x, e₁, hx, rfl⟩, ⟨g, l, y, e₂, hy, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨⟨g, l, y, e₂, hy, rfl⟩, ⟨f, k, x, e₁, hx, rfl⟩⟩)

/-- The points of the boundary edges other than the two glued ones are boundary points of the
glued surface. -/
theorem map_mem_boundary [ChartedSpace (EuclideanHalfSpace 2) S] {e : E₁}
    (he : T₁.IsBoundaryEdge e) (h₁ : e ≠ G.edge₁) (h₂ : e ≠ G.edge₂) {x : S₁}
    (hx : x ∈ T₁.edgeSet e) : G.map x ∈ (𝓡∂ 2).boundary S :=
  mem_boundary_iff.2 ⟨_, (G.isBoundaryEdge_edgeMap_iff e).2 ⟨he, h₁, h₂⟩,
    G.image_edgeSet e ▸ mem_image_of_mem _ hx⟩

/-- The points of the two glued edges are interior points of the glued surface. -/
theorem map_notMem_boundary [ChartedSpace (EuclideanHalfSpace 2) S] {x : S₁}
    (hx : x ∈ T₁.edgeSet G.edge₁ ∪ T₁.edgeSet G.edge₂) : G.map x ∉ (𝓡∂ 2).boundary S := by
  intro hb
  obtain ⟨e, he, hxe⟩ := mem_boundary_iff.1 hb
  have hmem : G.map x ∈ T.edgeSet (G.edgeMap G.edge₁) := by
    rcases hx with hx | hx
    · exact G.image_edgeSet G.edge₁ ▸ mem_image_of_mem _ hx
    · rw [G.edgeMap_edge₁]
      exact G.image_edgeSet G.edge₂ ▸ mem_image_of_mem _ hx
  by_cases h : e = G.edgeMap G.edge₁
  · exact G.not_isBoundaryEdge_glued (h ▸ he)
  · exact Set.disjoint_left.1 (T.edgeSet_disjoint h) hxe hmem

/-- **A self-gluing of a triangulated surface glues two of its boundary components.**  The map
into the glued surface is a quotient map, the two glued edges are two different connected
components of the boundary with the same image, and two different points have the same image only
if one lies on the first of these components and the other one on the second. -/
theorem boundarySelfGluing [ChartedSpace (EuclideanHalfSpace 2) S₁] :
    IsQuotientMap G.map ∧
      ∃ x₁ ∈ (𝓡∂ 2).boundary S₁, ∃ x₂ ∈ (𝓡∂ 2).boundary S₁,
        x₂ ∉ connectedComponentIn ((𝓡∂ 2).boundary S₁) x₁ ∧
        G.map '' connectedComponentIn ((𝓡∂ 2).boundary S₁) x₁ =
          G.map '' connectedComponentIn ((𝓡∂ 2).boundary S₁) x₂ ∧
        ∀ x y, G.map x = G.map y → x = y ∨
          (x ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x₁ ∧
            y ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x₂) ∨
          (x ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x₂ ∧
            y ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) x₁) := by
  obtain ⟨x₁, hx₁⟩ := T₁.edgeSet_nonempty G.edge₁
  obtain ⟨x₂, hx₂⟩ := T₁.edgeSet_nonempty G.edge₂
  have h₁ := connectedComponentIn_boundary_eq G.isBoundaryEdge₁ hx₁
  have h₂ := connectedComponentIn_boundary_eq G.isBoundaryEdge₂ hx₂
  refine ⟨G.isQuotientMap_map, x₁, edgeSet_subset_boundary G.isBoundaryEdge₁ hx₁,
    x₂, edgeSet_subset_boundary G.isBoundaryEdge₂ hx₂, ?_, ?_, ?_⟩
  · rw [h₁]
    exact fun h => Set.disjoint_left.1 (T₁.edgeSet_disjoint G.edge_ne) h hx₂
  · rw [h₁, h₂, G.image_edgeSet, G.image_edgeSet, G.edgeMap_edge₁]
  · rw [h₁, h₂]
    exact fun x y h => G.eq_or_mem_of_map_eq h

end SelfGluing

end IdealTriangulation

end Surface
