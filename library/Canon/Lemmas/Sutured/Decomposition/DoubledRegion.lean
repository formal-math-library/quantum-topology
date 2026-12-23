/-
The Riemann surface of a decomposed surface diagram: a surface with a region doubled.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.Manifold.OpenGluing

/-!
# Doubling a region of a surface

Let a closed region of a surface have its frontier in two disjoint closed sets of edges, `A` and
`B`.  Taking two copies of the region, the first glued to the outside along `A` and the second
along `B`, gives the surface of the decomposed diagram of a surface diagram.  It is the union of
the open pieces `S ∖ B` and `S ∖ A`, glued along the outside of the region, and it projects to
`S` by a local biholomorphism.

## Main definitions and results

* `Sutured.SurfaceCut`: the region and its edges.
* `Sutured.SurfaceCut.Decomposed`: the glued surface, a Riemann surface.
* `Sutured.SurfaceCut.proj`: its projection, with `existsUnique_proj_eq` and
  `preimage_proj_interior` for the fibres.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Sutured

/-- A closed region of a space whose frontier lies in two disjoint closed sets of edges in it,
and which is not the whole space. -/
structure SurfaceCut (S : Type*) [TopologicalSpace S] where
  /-- The region. -/
  region : Set S
  /-- The edges along which the first copy is glued. -/
  edgeA : Set S
  /-- The edges along which the second copy is glued. -/
  edgeB : Set S
  /-- The region is closed. -/
  isClosed_region : IsClosed region
  /-- The first edges are closed. -/
  isClosed_edgeA : IsClosed edgeA
  /-- The second edges are closed. -/
  isClosed_edgeB : IsClosed edgeB
  /-- The first edges lie in the region. -/
  edgeA_subset : edgeA ⊆ region
  /-- The second edges lie in the region. -/
  edgeB_subset : edgeB ⊆ region
  /-- The two kinds of edges are disjoint. -/
  disjoint_edges : Disjoint edgeA edgeB
  /-- The frontier of the region lies in the edges. -/
  frontier_subset : frontier region ⊆ edgeA ∪ edgeB
  /-- The region is not everything. -/
  nonempty_outside : regionᶜ.Nonempty

namespace SurfaceCut

variable {S : Type} [TopologicalSpace S] (C : SurfaceCut S)

/-- The piece of the first copy: everything but the second edges. -/
def pieceA : TopologicalSpace.Opens S := ⟨C.edgeBᶜ, C.isClosed_edgeB.isOpen_compl⟩

/-- The piece of the second copy: everything but the first edges. -/
def pieceB : TopologicalSpace.Opens S := ⟨C.edgeAᶜ, C.isClosed_edgeA.isOpen_compl⟩

open Classical in
/-- A point of the surface as a point of the first piece, where it lies outside the region. -/
def intoPieceA (p : S) : C.pieceA :=
  if h : p ∉ C.region then ⟨p, fun hB => h (C.edgeB_subset hB)⟩
  else ⟨C.nonempty_outside.choose, fun hB => C.nonempty_outside.choose_spec (C.edgeB_subset hB)⟩

open Classical in
/-- A point of the surface as a point of the second piece, where it lies outside the region. -/
def intoPieceB (p : S) : C.pieceB :=
  if h : p ∉ C.region then ⟨p, fun hA => h (C.edgeA_subset hA)⟩
  else ⟨C.nonempty_outside.choose, fun hA => C.nonempty_outside.choose_spec (C.edgeA_subset hA)⟩

theorem coe_intoPieceA {p : S} (h : p ∉ C.region) : (C.intoPieceA p : S) = p := by
  rw [intoPieceA, dif_pos h]

theorem coe_intoPieceB {p : S} (h : p ∉ C.region) : (C.intoPieceB p : S) = p := by
  rw [intoPieceB, dif_pos h]

/-- The two pieces, to be glued along the outside of the region. -/
def gluing : Manifold.OpenGluing C.pieceA C.pieceB where
  U := ⟨Subtype.val ⁻¹' C.regionᶜ,
    C.isClosed_region.isOpen_compl.preimage continuous_subtype_val⟩
  V := ⟨Subtype.val ⁻¹' C.regionᶜ,
    C.isClosed_region.isOpen_compl.preimage continuous_subtype_val⟩
  σ x := C.intoPieceB x
  τ y := C.intoPieceA y
  σ_mem x hx := show (C.intoPieceB x : S) ∉ C.region by rwa [C.coe_intoPieceB hx]
  τ_mem y hy := show (C.intoPieceA y : S) ∉ C.region by rwa [C.coe_intoPieceA hy]
  τ_σ x hx := Subtype.ext <| by
    have := C.coe_intoPieceB hx
    rw [this, C.coe_intoPieceA hx]
  σ_τ y hy := Subtype.ext <| by
    have := C.coe_intoPieceA hy
    rw [this, C.coe_intoPieceB hy]
  continuousOn_σ := IsInducing.subtypeVal.continuousOn_iff.2
    (continuous_subtype_val.continuousOn.congr fun _ hx => C.coe_intoPieceB hx)
  continuousOn_τ := IsInducing.subtypeVal.continuousOn_iff.2
    (continuous_subtype_val.continuousOn.congr fun _ hy => C.coe_intoPieceA hy)

/-- The surface with the region doubled. -/
abbrev Decomposed : Type := C.gluing.Space

/-- The lift to the first piece. -/
abbrev liftA : C.pieceA → C.Decomposed := C.gluing.inl

/-- The lift to the second piece. -/
abbrev liftB : C.pieceB → C.Decomposed := C.gluing.inr

/-- The projection to the surface. -/
def proj (z : C.Decomposed) : S :=
  Sum.elim (fun x : C.pieceA => (x : S)) (fun y => (y.1 : S)) z.val

@[simp]
theorem proj_liftA (x : C.pieceA) : C.proj (C.liftA x) = x := rfl

@[simp]
theorem proj_liftB (y : C.pieceB) : C.proj (C.liftB y) = y := by
  by_cases hy : y ∈ C.gluing.V
  · rw [liftB, C.gluing.inr_of_mem hy]
    exact C.coe_intoPieceA hy
  · rw [liftB, C.gluing.inr_of_notMem hy]
    rfl

/-- The projection on the disjoint union of the pieces is the inclusion. -/
theorem proj_comp_glue :
    C.proj ∘ C.gluing.proj = Sum.elim (fun x : C.pieceA => (x : S)) fun y : C.pieceB => (y : S) := by
  funext z
  rcases z with x | y
  · rfl
  · exact C.proj_liftB y

theorem continuous_proj : Continuous C.proj :=
  continuous_coinduced_dom.2 (by
    rw [proj_comp_glue]
    exact continuous_subtype_val.sumElim continuous_subtype_val)

/-- A lift to the first piece and one to the second agree exactly over the outside. -/
theorem liftA_eq_liftB_iff {x : C.pieceA} {y : C.pieceB} :
    C.liftA x = C.liftB y ↔ (x : S) = y ∧ (x : S) ∉ C.region := by
  rw [C.gluing.inl_eq_inr_iff]
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨(C.coe_intoPieceB hx).symm, hx⟩
  · rintro ⟨he, hx⟩
    exact ⟨hx, Subtype.ext ((C.coe_intoPieceB hx).trans he)⟩

/-- Every point is a lift to one of the pieces. -/
theorem exists_lift (z : C.Decomposed) : (∃ x, C.liftA x = z) ∨ ∃ y, C.liftB y = z := by
  obtain ⟨x | y, rfl⟩ := C.gluing.surjective_proj z
  exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨y, rfl⟩]

/-- Off the interior of the region a point has one lift. -/
theorem existsUnique_proj_eq {p : S} (hp : p ∉ interior C.region) : ∃! z, C.proj z = p := by
  have hedge : p ∈ C.region → p ∈ C.edgeA ∪ C.edgeB := fun h =>
    C.frontier_subset ⟨subset_closure h, hp⟩
  by_cases hB : p ∈ C.edgeB
  · have hA : p ∉ C.edgeA := fun h => Set.disjoint_left.1 C.disjoint_edges h hB
    refine ⟨C.liftB ⟨p, hA⟩, C.proj_liftB _, fun z hz => ?_⟩
    rcases C.exists_lift z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact absurd (by rwa [proj_liftA] at hz : (x : S) = p) fun e => x.2 (e ▸ hB)
    · rw [proj_liftB] at hz
      exact congrArg C.liftB (Subtype.ext hz)
  · refine ⟨C.liftA ⟨p, hB⟩, C.proj_liftA _, fun z hz => ?_⟩
    rcases C.exists_lift z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [proj_liftA] at hz
      exact congrArg C.liftA (Subtype.ext hz)
    · rw [proj_liftB] at hz
      refine (C.liftA_eq_liftB_iff.2 ⟨hz.symm, fun h => ?_⟩).symm
      rcases hedge h with hA | hB'
      exacts [y.2 (hz.symm ▸ hA), hB hB']

/-- Over the interior of the region there are the two copies. -/
theorem preimage_proj_interior {p : S} (hp : p ∈ interior C.region) (hA : p ∉ C.edgeA)
    (hB : p ∉ C.edgeB) :
    C.proj ⁻¹' {p} = {C.liftA ⟨p, hB⟩, C.liftB ⟨p, hA⟩} ∧
      C.liftA ⟨p, hB⟩ ≠ C.liftB ⟨p, hA⟩ := by
  refine ⟨?_, fun h => (C.liftA_eq_liftB_iff.1 h).2 (interior_subset hp)⟩
  ext z
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · rcases C.exists_lift z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [proj_liftA] at hz; exact Or.inl (congrArg C.liftA (Subtype.ext hz))
    · rw [proj_liftB] at hz; exact Or.inr (congrArg C.liftB (Subtype.ext hz))
  · rcases hz with rfl | rfl
    exacts [C.proj_liftA _, C.proj_liftB _]

/-- The projection is a local homeomorphism. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph C.proj := by
  have h : IsLocalHomeomorph (C.proj ∘ C.gluing.proj) := by
    rw [proj_comp_glue]
    exact Manifold.isLocalHomeomorph_sumElim
      C.pieceA.isOpenEmbedding'.isLocalHomeomorph C.pieceB.isOpenEmbedding'.isLocalHomeomorph
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] at h ⊢
  have h' := IsLocalHomeomorphOn.of_comp_right h
    (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 C.gluing.isLocalHomeomorph_proj)
  rwa [image_univ, C.gluing.surjective_proj.range_eq] at h'

instance : Nonempty C.Decomposed :=
  ⟨C.liftA (C.intoPieceA C.nonempty_outside.choose)⟩

instance [T2Space S] : T2Space C.Decomposed := by
  refine C.gluing.t2Space fun x y hx hy => ?_
  replace hx : (x : S) ∈ C.region := not_not.1 hx
  replace hy : (y : S) ∈ C.region := not_not.1 hy
  by_cases hxy : (x : S) = y
  · have hi : (x : S) ∈ interior C.region := by
      by_contra hn
      rcases C.frontier_subset ⟨subset_closure hx, hn⟩ with hA | hB
      exacts [y.2 (hxy ▸ hA), x.2 hB]
    refine ⟨Subtype.val ⁻¹' interior C.region, univ,
      isOpen_interior.preimage continuous_subtype_val, isOpen_univ, hi, trivial, ?_⟩
    exact fun x' hx' hU => absurd (interior_subset hx') hU
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hxy
    refine ⟨Subtype.val ⁻¹' u, Subtype.val ⁻¹' v, hu.preimage continuous_subtype_val,
      hv.preimage continuous_subtype_val, hxu, hyv, fun x' hx' hU hv' => ?_⟩
    rw [mem_preimage] at hv'
    exact Set.disjoint_left.1 huv hx' (C.coe_intoPieceB hU ▸ hv')

section Complex

variable [ChartedSpace ℂ S]

/-- A map into an open subset is as smooth as its composite with the inclusion. -/
theorem contMDiffAt_into_opens {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {U : TopologicalSpace.Opens S} {f : X → U} {g : X → S} {x : X}
    (hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω g x) (hfg : ∀ᶠ z in 𝓝 x, (f z : S) = g z) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x := by
  have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val ∘ f) x := hg.congr_of_eventuallyEq hfg
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1 h

variable [RiemannSurface S]

omit [RiemannSurface S] in
/-- The two pieces are glued by holomorphic identifications. -/
theorem hasContMDiffTransitions_glue :
    Manifold.HasContMDiffTransitions 𝓘(ℂ) ω C.gluing.proj := by
  refine Manifold.hasContMDiffTransitions_sumElim
    (Manifold.hasContMDiffTransitions_of_injective C.gluing.inl_injective)
    (Manifold.hasContMDiffTransitions_of_injective C.gluing.inr_injective) ?_ ?_
  · intro a b hab
    obtain ⟨ha, rfl⟩ := C.gluing.inl_eq_inr_iff.1 hab
    refine ⟨C.gluing.σ, contMDiffAt_into_opens (contMDiff_subtype_val.contMDiffAt) ?_, rfl,
      C.gluing.inr_σ_eventuallyEq ha⟩
    filter_upwards [C.gluing.U.isOpen.mem_nhds ha] with z hz using C.coe_intoPieceB hz
  · intro b a hab
    obtain ⟨ha, rfl⟩ := C.gluing.inl_eq_inr_iff.1 hab.symm
    have hb := C.gluing.σ_mem a ha
    refine ⟨C.gluing.τ, contMDiffAt_into_opens (contMDiff_subtype_val.contMDiffAt) ?_,
      C.gluing.τ_σ a ha, C.gluing.inl_τ_eventuallyEq hb⟩
    filter_upwards [C.gluing.V.isOpen.mem_nhds hb] with z hz using C.coe_intoPieceA hz

instance : RiemannSurface C.Decomposed where
  toIsManifold := Manifold.isManifold_chartedSpace C.gluing.isLocalHomeomorph_proj
    C.gluing.surjective_proj C.hasContMDiffTransitions_glue
  toT2Space := inferInstance

/-- The map from the pieces is a local biholomorphism. -/
theorem isLocalDiffeomorph_glue : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω C.gluing.proj :=
  Manifold.isLocalDiffeomorph_chartedSpace C.gluing.isLocalHomeomorph_proj
    C.gluing.surjective_proj C.hasContMDiffTransitions_glue

/-- The lifts to the first piece are holomorphic. -/
theorem contMDiff_liftA : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω C.liftA :=
  C.isLocalDiffeomorph_glue.contMDiff.comp ContMDiff.inl

/-- The lifts to the second piece are holomorphic. -/
theorem contMDiff_liftB : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω C.liftB :=
  C.isLocalDiffeomorph_glue.contMDiff.comp ContMDiff.inr

/-- The projection is holomorphic. -/
theorem contMDiff_proj : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω C.proj := by
  refine (C.isLocalDiffeomorph_glue.contMDiff_comp_iff C.gluing.surjective_proj).1 ?_
  rw [proj_comp_glue]
  exact contMDiff_subtype_val.sumElim contMDiff_subtype_val

end Complex

end SurfaceCut

end Sutured
