/-
The order of coupons along a ribbon is an invariant of coloured ribbon diagrams over the square:
stacking is not commutative up to isomorphism.
-/
import Canon.Lemmas.RibbonGraph.LegDirection
import Canon.Lemmas.RibbonGraph.StackIsotopy

/-!
# The order of two coupons on a ribbon

A point of the bottom of a diagram is joined to a coupon when a connected set of points of
ribbons contains the point and meets the coupon.  Isotopies fix the bottom and carry ribbons to
ribbons and coupons to coupons with the same colours, so the colours of the coupons joined to a
point of the bottom are the same for isomorphic diagrams.

For two different endomorphisms `f` and `g` of an object, the stack of the diagram of `f` below
the diagram of `g` joins the point of its bottom to a coupon coloured by `f`, and the stack in
the other order does not.  Hence the two stacks are not isomorphic.

* `RibbonGraphB.Figure.IsJoined`: a point is joined along ribbons to a coupon of a given colour.
* `RibbonGraphB.Diagram.Isomorphic.isJoined_iff`: isomorphic diagrams join a point of the
  boundary to coupons of the same colours.
* `RibbonGraphB.Diagram.not_isomorphic_of_isStack_elementary`: the stacks of the diagrams of two
  different endomorphisms in the two orders are not isomorphic.
-/

open CategoryTheory MonoidalCategory Set FurtherNotions.CouponTurn
open scoped Topology ContDiff

universe v u

namespace RibbonGraphB

section Figure

variable {C : Type u} [Category.{v} C]

/-- In the figure `T` the point `p` is joined along ribbons to a square coloured by `φ`: a
connected set of points of ribbons contains `p` and meets a square coloured by `φ`. -/
def Figure.IsJoined (T : Figure C) (p : ℝ × ℝ × ℝ) (φ : Arrow C) : Prop :=
  ∃ w ∈ T.2, w.2 = φ ∧ ∃ S ⊆ Prod.fst '' T.1, IsPreconnected S ∧ p ∈ S ∧ (S ∩ range w.1).Nonempty

/-- Whether a point is joined to a square of a figure does not depend on the parameters of the
squares. -/
theorem Figure.isJoined_forgetParameters_iff {T : Figure C} {p : ℝ × ℝ × ℝ} {φ : Arrow C} :
    Figure.IsJoined (forgetParameters T) p φ ↔ T.IsJoined p φ := by
  constructor
  · rintro ⟨w, ⟨ρ, -, hw⟩, hφ, h⟩
    exact ⟨_, hw, hφ, by rwa [ρ.surjective.range_comp]⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨w, ⟨_, keepsBases_refl, hw⟩, h⟩

/-- A continuous map of space carries a point joined to a square of a figure to a point joined
to a square of the same colour of the image of the figure. -/
theorem Figure.IsJoined.map {T : Figure C} {p : ℝ × ℝ × ℝ} {φ : Arrow C}
    {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : Continuous h) (hT : T.IsJoined p φ) :
    (T.map h).IsJoined (h p) φ := by
  obtain ⟨w, hw, hφ, S, hS, hSc, hp, q, hq, x, hx⟩ := hT
  refine ⟨(h ∘ w.1, w.2), ⟨w, hw, rfl⟩, hφ, h '' S, ?_, hSc.image h hh.continuousOn,
    mem_image_of_mem h hp, h q, mem_image_of_mem h hq, x, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hS hs
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  · simp [hx]

/-- If a continuous map of space is injective on a compact set that contains a figure and a
point, and the image of the point is joined to a square of the image of the figure, then the
point is joined to a square of the same colour of the figure. -/
theorem Figure.IsJoined.of_map {T : Figure C} {p : ℝ × ℝ × ℝ} {φ : Arrow C}
    {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : Set (ℝ × ℝ × ℝ)} (hX : IsCompact X) (hh : Continuous h)
    (hinj : InjOn h X) (hT₁ : Prod.fst '' T.1 ⊆ X) (hT₂ : ∀ w ∈ T.2, range w.1 ⊆ X) (hp : p ∈ X)
    (hJ : (T.map h).IsJoined (h p) φ) : T.IsJoined p φ := by
  obtain ⟨_, ⟨w, hw, rfl⟩, hφ, S', hS', hSc, hp', y, hy, x, hx⟩ := hJ
  have hsub : S' ⊆ h '' (Prod.fst '' T.1) := by
    intro s hs
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hS' hs
    exact ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  have hemb : Topology.IsClosedEmbedding (X.domRestrict h) :=
    (hh.comp continuous_subtype_val).isClosedEmbedding (injOn_iff_injective.mp hinj)
  have himg : X.domRestrict h '' (X.domRestrict h ⁻¹' S') = S' := by
    rw [image_preimage_eq_iff]
    intro s hs
    obtain ⟨q, hq, rfl⟩ := hsub hs
    exact ⟨⟨q, hT₁ hq⟩, rfl⟩
  have hpre : IsPreconnected (X.domRestrict h ⁻¹' S') := by
    rw [← hemb.isInducing.isPreconnected_image, himg]
    exact hSc
  refine ⟨w, hw, hφ, Subtype.val '' (X.domRestrict h ⁻¹' S'), ?_,
    hpre.image _ continuous_subtype_val.continuousOn, ⟨⟨p, hp⟩, hp', rfl⟩, ?_⟩
  · rintro _ ⟨⟨s, hsX⟩, hs, rfl⟩
    obtain ⟨q, hq, hqs⟩ := hsub hs
    have e : q = s := hinj (hT₁ hq) hsX hqs
    exact e ▸ hq
  · refine ⟨w.1 x, ⟨⟨w.1 x, hT₂ w hw ⟨x, rfl⟩⟩, ?_, rfl⟩, x, rfl⟩
    show h (w.1 x) ∈ S'
    have e : h (w.1 x) = y := hx
    exact e ▸ hy

end Figure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- A point of a ribbon of a diagram is joined to the coupons to which the ribbon is attached. -/
theorem isJoined_strand_iff (D : Diagram A B) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (φ : Arrow C) : D.figure.IsJoined (D.strand r s) φ ↔
      ∃ c top e, Arrow.mk (D.colouring.coupon c) = φ ∧ (r, e) ∈ D.graph.legs c top := by
  have hc : ∀ r, IsCompact (D.strand r '' Icc 0 1) := fun r =>
    isCompact_Icc.image (D.strand_contDiff r).continuous
  have hfig : ∀ r, D.strand r '' Icc 0 1 ⊆ Prod.fst '' D.figure.1 := by
    rintro r _ ⟨s, hs, rfl⟩
    exact ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, hφ, S, hS, hSc, hp, y, hy, q, hq⟩
    have hsub : S ⊆ D.strand r '' Icc 0 1 := by
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 hSc _
        (⋃ r' : {r' // r' ≠ r}, D.strand r' '' Icc 0 1) (hc r).isClosed
        (isClosed_iUnion_of_finite fun r' => (hc r').isClosed) ?_ ?_).resolve_right fun h => ?_
      · intro y hy
        obtain ⟨_, ⟨r', s', hs', -, -, -, -, -, rfl⟩, rfl⟩ := hS hy
        by_cases h : r' = r
        · exact Or.inl (h ▸ mem_image_of_mem _ hs')
        · exact Or.inr (mem_iUnion.2 ⟨⟨r', h⟩, mem_image_of_mem _ hs'⟩)
      · refine eq_empty_of_forall_notMem ?_
        rintro _ ⟨-, ⟨s₁, h₁, rfl⟩, h⟩
        obtain ⟨⟨r', hr'⟩, s₂, h₂, h⟩ := mem_iUnion.1 h
        exact hr' (D.strand_injective _ _ _ _ h₂ h₁ h).1
      · obtain ⟨⟨r', hr'⟩, s₂, h₂, h⟩ := mem_iUnion.1 (h hp)
        exact hr' (D.strand_injective _ _ _ _ h₂ hs h).1
    obtain ⟨s', hs', rfl⟩ := hsub hy
    obtain ⟨e, top, he, -⟩ := D.strand_plaque r c s' q hs' q.2 hq.symm
    exact ⟨c, top, e, hφ, he⟩
  · rintro ⟨c, top, e, hφ, he⟩
    obtain ⟨x, hx, h⟩ := D.exists_isLegAt he
    refine ⟨_, mem_range_self c, hφ, _, hfig r,
      isPreconnected_Icc.image _ (D.strand_contDiff r).continuous.continuousOn,
      mem_image_of_mem _ hs, _, mem_image_of_mem _ (level_mem_Icc e),
      ⟨(x, level top), Ioo_subset_Icc_self hx, level_mem_Icc top⟩, h.1.symm⟩

/-- The ends of a deformation join a point of the boundary to squares of the same colours. -/
theorem IsDeformationStep.isJoined_iff {D D' : Diagram A B} (h : D.IsDeformationStep D')
    (top : Bool) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (if top then B else A).pts)
    (φ : Arrow C) : D.figure.IsJoined (a.1.1, a.1.2, level top) φ ↔
      D'.figure.IsJoined (a.1.1, a.1.2, level top) φ := by
  obtain ⟨F, rfl, rfl⟩ := h.exists_family
  obtain ⟨b, hb, e⟩ := (F.diagram 0 (mem_univ 0)).boundary_covered top a ha
  have e' := (F.strand_free_eq isPreconnected_univ hb (mem_univ 1) (mem_univ 0)).trans e
  refine (e ▸ isJoined_strand_iff _ b.1 (level_mem_Icc b.2) φ).trans (Iff.symm ?_)
  rw [← e']
  exact isJoined_strand_iff (F.diagram 1 (mem_univ 1)) b.1 (level_mem_Icc b.2) φ

/-- Two diagrams related by an isotopy join a point of the boundary to squares of the same
colours. -/
theorem IsotopicB.isJoined_iff {D D' : Diagram A B} (h : D.IsotopicB D') (top : Bool)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (if top then B else A).pts) (φ : Arrow C) :
    D.figure.IsJoined (a.1.1, a.1.2, level top) φ ↔
      D'.figure.IsJoined (a.1.1, a.1.2, level top) φ := by
  obtain ⟨H, h⟩ | ⟨E, E', h₀, h, h₁⟩ := h
  swap
  · rw [← h₀, ← h₁]
    exact h.isJoined_iff top ha φ
  obtain ⟨E, ⟨hH, -, ⟨K, -, hK, hfix⟩, hinj, -⟩, h1, hE⟩ := exists_image_of_isIsotopy h
  rw [← Figure.isJoined_forgetParameters_iff (T := D'.figure), ← hE,
    Figure.isJoined_forgetParameters_iff]
  have hcont : Continuous (H 1) := (contDiff_slice hH 1).continuous
  have hp : H 1 (a.1.1, a.1.2, level top) = (a.1.1, a.1.2, level top) := by
    refine hfix 1 _ fun hmem => ?_
    have h3 := (interior_cube_subset_openCube (interior_mono hK hmem)).2
    cases top <;> simp [level] at h3
  rw [h1]
  constructor
  · intro hJ
    have := hJ.map hcont
    rwa [hp] at this
  · intro hJ
    rw [← hp] at hJ
    refine Figure.IsJoined.of_map D.isCompact_support hcont (hinj 1 ⟨zero_le_one, le_rfl⟩).1 ?_ ?_
      (D.pt_mem_support top ha) hJ
    · rintro _ ⟨z, hz, rfl⟩
      exact D.fst_mem_support_of_mem_figure hz
    · rintro w hw _ ⟨q, rfl⟩
      exact D.apply_mem_support_of_mem_figure hw q

/-- Isomorphic diagrams join a point of the boundary to squares of the same colours. -/
theorem Isomorphic.isJoined_iff {D D' : Diagram A B} (h : D.Isomorphic D') (top : Bool)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (if top then B else A).pts) (φ : Arrow C) :
    D.figure.IsJoined (a.1.1, a.1.2, level top) φ ↔
      D'.figure.IsJoined (a.1.1, a.1.2, level top) φ := by
  induction h with
  | rel _ _ h => exact h.isJoined_iff top ha φ
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### The diagrams of two endomorphisms, stacked in the two orders -/

/-- The heights of the points of the ribbons of the diagram of a morphism are at most `1 / 3`
or at least `2 / 3`. -/
theorem height_of_mem_elementary {X Y : C} (f : X ⟶ Y)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (elementary f).figure.1) :
    z.1.2.2 ∈ Icc (0 : ℝ) (1 / 3) ∪ Icc (2 / 3 : ℝ) 1 := by
  obtain ⟨r, s, hs, a, -, b, -, c, rfl⟩ := hz
  fin_cases r
  · left
    show (legStrand 0 s).2.2 ∈ Icc (0 : ℝ) (1 / 3)
    rw [legStrand_zero_apply]
    constructor <;> linarith [hs.1, hs.2]
  · right
    show (legStrand 1 s).2.2 ∈ Icc (2 / 3 : ℝ) 1
    rw [legStrand_one_apply]
    constructor <;> linarith [hs.1, hs.2]

/-- The points of the lower ribbon of the diagram of a morphism are points of its ribbons. -/
theorem legStrand_zero_mem_elementary {X Y : C} (f : X ⟶ Y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    legStrand 0 s ∈ Prod.fst '' (elementary f).figure.1 :=
  ⟨_, ⟨(0 : Fin 2), s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The diagram of a morphism has one coupon: the rectangle `RibbonGraphB.midPlaque`, coloured
by the morphism. -/
theorem elementary_figure_snd {X Y : C} (f : X ⟶ Y) :
    (elementary f).figure.2 = {(unitSquare.domRestrict midPlaque, Arrow.mk f)} := by
  show range (fun _ : Fin 1 => (unitSquare.domRestrict midPlaque, Arrow.mk f)) = _
  rw [range_const]

variable {X : C} {f g : X ⟶ X}
  {H : Diagram (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)
    (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)}

/-- In a stack of the diagram of `f` below the diagram of `g`, the point of the bottom is joined
to a coupon coloured by `f`. -/
theorem isJoined_of_isStack_elementary (h : (elementary f).IsStack (elementary g) H) :
    H.figure.IsJoined (1 / 2, 1 / 2, 0) (Arrow.mk f) := by
  refine ⟨(squeeze false ∘ unitSquare.domRestrict midPlaque, Arrow.mk f), ?_, rfl,
    squeeze false '' (legStrand 0 '' Icc 0 1), ?_, ?_, ?_, ?_⟩
  · rw [h.2]
    refine Or.inl ⟨(unitSquare.domRestrict midPlaque, Arrow.mk f), ?_, rfl⟩
    rw [elementary_figure_snd]
    rfl
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    obtain ⟨z, hz, hz1⟩ := legStrand_zero_mem_elementary f hs
    rw [h.1]
    exact ⟨_, Or.inl ⟨z, hz, rfl⟩, congrArg (squeeze false) hz1⟩
  · rw [legStrand_zero]
    exact (isPreconnected_Icc.image _ (contDiff_vsegment _ _ _).continuous.continuousOn).image _
      (contDiff_squeeze false).continuous.continuousOn
  · refine ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
    rw [legStrand_zero_apply]
    simp [squeeze, level]
  · refine ⟨squeeze false (legStrand 0 1), ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, rfl⟩,
      ⟨(1 / 2, 0), by simp [unitSquare]; norm_num⟩, ?_⟩
    show squeeze false (midPlaque (1 / 2, 0)) = squeeze false (legStrand 0 1)
    rw [legStrand_zero_apply, midPlaque_apply]
    norm_num

/-- In a stack of the diagram of `g` below the diagram of `f`, where `f` and `g` are different,
the point of the bottom is not joined to a coupon coloured by `f`. -/
theorem not_isJoined_of_isStack_elementary (hfg : f ≠ g)
    (h : (elementary g).IsStack (elementary f) H) :
    ¬ H.figure.IsJoined (1 / 2, 1 / 2, 0) (Arrow.mk f) := by
  rintro ⟨w, hw, hφ, S, hS, hSc, hp, y, hy, x, hx⟩
  -- the coupon coloured by `f` lies above the height `2 / 3`
  have hy2 : 2 / 3 ≤ y.2.2 := by
    rw [h.2] at hw
    rcases hw with ⟨w₀, hw₀, rfl⟩ | ⟨w₀, hw₀, rfl⟩
    · rw [elementary_figure_snd, mem_singleton_iff] at hw₀
      subst hw₀
      exact absurd ((Arrow.mk_inj X X).1 hφ).symm hfg
    · rw [elementary_figure_snd, mem_singleton_iff] at hw₀
      subst hw₀
      rw [← hx]
      show 2 / 3 ≤ (squeeze true (midPlaque x.1)).2.2
      rw [midPlaque_apply]
      simp only [squeeze, level, if_true]
      linarith [x.2.2.1]
  -- no point of a ribbon has the height `1 / 4`
  have hgap : ∀ q ∈ S, q.2.2 ≠ 1 / 4 := by
    intro q hq hq4
    obtain ⟨z, hz, rfl⟩ := hS hq
    rw [h.1] at hz
    rcases hz with ⟨z₀, hz₀, rfl⟩ | ⟨z₀, hz₀, rfl⟩
    · have h4 : (level false + z₀.1.2.2) / 2 = 1 / 4 := hq4
      simp only [level, Bool.false_eq_true, if_false] at h4
      rcases height_of_mem_elementary g hz₀ with h5 | h5
      · linarith [h5.2]
      · linarith [h5.1]
    · have h4 : (level true + z₀.1.2.2) / 2 = 1 / 4 := hq4
      simp only [level, if_true] at h4
      rcases height_of_mem_elementary f hz₀ with h5 | h5
      · linarith [h5.1]
      · linarith [h5.1]
  -- the heights of a connected set that contains the heights `0` and `y.2.2` fill an interval
  have hpre : IsPreconnected ((fun q : ℝ × ℝ × ℝ => q.2.2) '' S) :=
    hSc.image _ continuous_snd.snd.continuousOn
  have hsub := hpre.Icc_subset (mem_image_of_mem _ hp) (mem_image_of_mem _ hy)
  obtain ⟨q, hq, hq4⟩ := hsub (show (1 / 4 : ℝ) ∈ Icc (0 : ℝ) y.2.2 from
    ⟨by norm_num, by linarith⟩)
  exact hgap q hq hq4

/-- Stacking is not commutative up to isomorphism: for two different endomorphisms `f` and `g`
of an object, a stack of the diagram of `f` below the diagram of `g` is not isomorphic to a
stack of the diagram of `g` below the diagram of `f`. -/
theorem not_isomorphic_of_isStack_elementary (hfg : f ≠ g)
    {H' : Diagram (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)
      (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)}
    (h : (elementary f).IsStack (elementary g) H)
    (h' : (elementary g).IsStack (elementary f) H') : ¬ H.Isomorphic H' := fun hiso =>
  not_isJoined_of_isStack_elementary hfg h'
    ((hiso.isJoined_iff false (a := ((1 / 2, 1 / 2), (1, 0), X, true)) rfl (Arrow.mk f)).1
      (isJoined_of_isStack_elementary h))

end Diagram

end RibbonGraphB
