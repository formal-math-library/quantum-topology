/-
The points of a glued coloured graph.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tips
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertedCoupon
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Basic

/-!
# The points of a glued graph

The graph of a coloured cobordism that is composed of two consists of the images of both graphs and
of the coupons that are inserted at the marked points of the surface between them: what is cut off
from an arc is covered by the inserted coupon.  The graph of a disjoint union consists of the images
of both graphs.

## Main results

* `Supplements.GraphHQFT.GluedStrata.support_eq`: glued graphs.
* `Supplements.GraphHQFT.support_composite`: composites.
* `Supplements.GraphHQFT.support_disjointUnion`: disjoint unions.
-/

open Set Topology CategoryTheory TensorCat RibbonGraphB HQFT FurtherTheory.GraphHQFT
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Supplements.GraphHQFT

/-- A connected part of an embedded interval contains the points between any two of its points. -/
theorem image_uIcc_subset {Y : Type*} [TopologicalSpace Y] {l : I → Y} (hl : IsClosedEmbedding l)
    {K : Set Y} (hK : _root_.IsPreconnected K) (hKl : K ⊆ range l) {t t' : I} (h : l t ∈ K)
    (h' : l t' ∈ K) : l '' uIcc t t' ⊆ K := by
  have hp : _root_.IsPreconnected (l ⁻¹' K) := hl.isInducing.isPreconnected_image.1
    (by rwa [image_preimage_eq_of_subset hKl])
  exact image_subset_iff.2 (hp.ordConnected.uIcc_subset h h')

section IsCarried

variable {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {Δ : RibbonGraph W} {j : V.W → W.W}
  {arc : Fin Γ.arcs → Fin Δ.arcs} {coupon : Fin Γ.coupons → Fin Δ.coupons}
  (F : IsCarried Γ Δ j arc coupon)

include F

/-- The image of an arc consists of images of points of the graph. -/
theorem arc_subset_image (r : Fin Γ.arcs) :
    Δ.arc (arc r) '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) ⊆ j '' Γ.support := by
  rintro _ ⟨⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩
  obtain ⟨t', ht', h, -⟩ := F.2.2 r (1 / 2, t, 0) ⟨by norm_num, ht, by norm_num⟩
  exact ⟨_, .inr (mem_iUnion.2 ⟨r, (1 / 2, t', 0), ⟨rfl, ht', rfl⟩, rfl⟩), h.symm⟩

/-- The image of a coupon consists of images of points of the graph. -/
theorem coupon_subset_image (c : Fin Γ.coupons) :
    Δ.coupon (coupon c) '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) ⊆ j '' Γ.support := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨_, .inl (mem_iUnion.2 ⟨c, q, hq, rfl⟩), (F.2.1 c (RibbonGraph.square_subset hq)).symm⟩

/-- The image of an arc consists of the shortened arc and of what covers that which is cut off at
the ends that become inner. -/
theorem image_arc_subset (hj : IsClosedEmbedding j) {A : Set W.W} {r : Fin Γ.arcs}
    (hA : Δ.arc (arc r) '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) ⊆ A)
    (H : ∀ e, Γ.tip (r, e) ∈ (𝓡∂ (2 + 1)).boundary V.W →
      j (Γ.tip (r, e)) ∈ (𝓡∂ (2 + 1)).interior W.W →
        ∃ K ⊆ A, _root_.IsPreconnected K ∧
          K ⊆ j '' (Γ.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})) ∧ j (Γ.tip (r, e)) ∈ K ∧
            Δ.tip (arc r, e) ∈ K) :
    j '' (Γ.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})) ⊆ A := by
  rintro _ ⟨_, ⟨⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht : t ∈ Icc (0 : ℝ) 1, rfl : z = 0⟩, rfl⟩, rfl⟩
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ box := fun t ht =>
    ⟨by norm_num, ht, by norm_num⟩
  let l : I → W.W := fun t => j (Γ.arc r (1 / 2, t, 0))
  have hl : IsClosedEmbedding l := by
    refine Continuous.isClosedEmbedding (hj.continuous.comp
      ((Γ.continuousOn_thick (.inl r)).comp_continuous (by fun_prop) fun t => hb t t.2))
        fun t t' h => Subtype.ext ?_
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
      (Γ.injOn_thick (.inl r) (hb t t.2) (hb t' t'.2) (hj.injective h))
  have hlr : j '' (Γ.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})) ⊆ range l := by
    rintro _ ⟨_, ⟨⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  -- the shortened arc
  let K : Set W.W := (fun t => Δ.arc (arc r) (1 / 2, t, 0)) '' Icc 0 1
  have hK : _root_.IsPreconnected K := isPreconnected_Icc.image _
    ((Δ.continuousOn_thick (.inl (arc r))).comp (by fun_prop) hb)
  have hKs : K ⊆ A := by
    rintro _ ⟨t, ht, rfl⟩
    exact hA ⟨(1 / 2, t, 0), ⟨rfl, ht, rfl⟩, rfl⟩
  have hKl : K ⊆ range l := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨t', ht', h, -⟩ := F.2.2 r _ (hb t ht)
    exact ⟨⟨t', ht'⟩, h.symm⟩
  have hm : Δ.arc (arc r) (1 / 2, 1 / 2, 0) = l ⟨1 / 2, by norm_num⟩ := by
    obtain ⟨t, -, h, rfl | ⟨e, -, -, he, -⟩⟩ := F.2.2 r _ (hb (1 / 2) (by norm_num))
    · exact h
    · cases e <;> norm_num [level, abs_lt] at he
  have key (e : Bool) : l '' uIcc ⟨1 / 2, by norm_num⟩ ⟨level e, RibbonGraph.level_mem e⟩ ⊆ A := by
    obtain ⟨t₀, ht₀, h₀, h₁⟩ := F.2.2 r _ (hb (level e) (RibbonGraph.level_mem e))
    have h₂ : l '' uIcc ⟨1 / 2, by norm_num⟩ ⟨t₀, ht₀⟩ ⊆ K := image_uIcc_subset hl hK hKl
      ⟨1 / 2, by norm_num, hm⟩ ⟨level e, RibbonGraph.level_mem e, h₀⟩
    obtain rfl | ⟨e', hb', hi, he, -⟩ := h₁
    · exact h₂.trans hKs
    obtain rfl : e' = e := by
      cases e <;> cases e' <;> first | rfl | norm_num [level, abs_lt] at he
    obtain ⟨K', hKs', hK', hKl', h₃, h₄⟩ := H e' hb' hi
    refine (image_mono (uIcc_subset_uIcc_union_uIcc (b := ⟨t₀, ht₀⟩))).trans ?_
    rw [image_union]
    have h₅ : l ⟨t₀, ht₀⟩ ∈ K' := (congrArg (· ∈ K') h₀).mp h₄
    have h₆ : l ⟨level e', RibbonGraph.level_mem e'⟩ ∈ K' := h₃
    exact union_subset (h₂.trans hKs) ((image_uIcc_subset hl hK' (hKl'.trans hlr) h₅ h₆).trans hKs')
  rcases le_total t (1 / 2) with h | h
  · exact key false ⟨⟨t, ht⟩, Icc_subset_uIcc' ⟨ht.1, h⟩, rfl⟩
  · exact key true ⟨⟨t, ht⟩, Icc_subset_uIcc ⟨h, ht.2⟩, rfl⟩

/-- A graph is carried into another one, if its arcs are. -/
theorem image_support_subset
    (H : ∀ r, j '' (Γ.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})) ⊆ Δ.support) :
    j '' Γ.support ⊆ Δ.support := by
  rintro _ ⟨w, hw | hw, rfl⟩ <;> obtain ⟨r, p, hp, rfl⟩ := mem_iUnion.1 hw
  · exact .inl (mem_iUnion.2 ⟨coupon r, p, hp, F.2.1 r (RibbonGraph.square_subset hp)⟩)
  · exact H r ⟨_, ⟨p, hp, rfl⟩, rfl⟩

end IsCarried

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type*} [Field k]
  {C : Type*} [Category C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {L M N : ColouredSurface S φ} {P : ColouredCobordism L M}
  {R : ColouredCobordism M N}

/-- The points of the middle line of a coupon are in the graph. -/
theorem coupon_mem_support {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (c : Fin Γ.coupons)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Γ.coupon c (1 / 2, t, 0) ∈ Γ.support :=
  .inl (mem_iUnion.2 ⟨c, (1 / 2, t, 0), ⟨by norm_num, ht, rfl⟩, rfl⟩)

namespace GluedStrata

variable (D : GluedStrata P R)

/-- An arc of the first graph consists of one of the glued graph and of parts of the middle lines of
the inserted coupons. -/
theorem image_arc_subset₀ (r : Fin P.graph.arcs) :
    D.gluing.j₀ '' (P.graph.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})) ⊆
      D.graph.arc (D.arc₀ r) '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) ∪
        ⋃ a, (fun t => D.graph.coupon (D.inserted a) (1 / 2, t, 0)) '' Icc 0 (1 / 2) := by
  refine image_arc_subset D.isCarried₀ D.gluing.isClosedEmbedding₀ subset_union_left
    fun e ha hi => ?_
  obtain ⟨m, hm⟩ : P.graph.tip (r, e) ∈ range P.target.toFun := by
    refine (P.range_union.ge ha).resolve_left fun ⟨m, hm⟩ => ?_
    exact disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hi
      (hm ▸ D.bare.range_union.subset (.inl ⟨_, (D.gluing.incl₀_comp _).symm⟩))
  obtain ⟨a, h⟩ := P.target.exists_tip_eq hm
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  refine ⟨_, subset_union_of_subset_right (subset_iUnion _ a) _, isPreconnected_Icc.image _
    ((D.graph.continuousOn_thick (.inr (D.inserted a))).comp (by fun_prop) fun t ht =>
      ⟨by norm_num, Icc_subset_Icc_right (by norm_num) ht, by norm_num⟩), ?_,
    ⟨1 / 2, by norm_num, ?_⟩, ⟨0, by norm_num, ?_⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨t', ht', h, -⟩ := (D.isInserted a).bottom_eq t ht
    exact ⟨_, ⟨(1 / 2, t', 0), ⟨rfl, ht', rfl⟩, rfl⟩, h.symm⟩
  · exact (D.isInserted a).coupon_mid.trans (congrArg D.gluing.j₀ (P.target.apply_mark a))
  · exact (D.graph.end_eq_coupon (D.isInserted a).legs_bottom (by norm_num)).symm

/-- An arc of the second graph consists of one of the glued graph and of parts of the middle lines
of the inserted coupons. -/
theorem image_arc_subset₁ (r : Fin R.graph.arcs) :
    D.gluing.j₁ '' (R.graph.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})) ⊆
      D.graph.arc (D.arc₁ r) '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) ∪
        ⋃ a, (fun t => D.graph.coupon (D.inserted a) (1 / 2, t, 0)) '' Icc (1 / 2) 1 := by
  refine image_arc_subset D.isCarried₁ D.gluing.isClosedEmbedding₁ subset_union_left
    fun e ha hi => ?_
  obtain ⟨m, hm⟩ : R.graph.tip (r, e) ∈ range R.source.toFun := by
    refine (R.range_union.ge ha).resolve_right fun ⟨m, hm⟩ => ?_
    exact disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hi
      (hm ▸ D.bare.range_union.subset (.inr ⟨_, (D.gluing.incl₁_comp _).symm⟩))
  obtain ⟨a, h⟩ := R.source.exists_tip_eq hm
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  refine ⟨_, subset_union_of_subset_right (subset_iUnion _ a) _, isPreconnected_Icc.image _
    ((D.graph.continuousOn_thick (.inr (D.inserted a))).comp (by fun_prop) fun t ht =>
      ⟨by norm_num, Icc_subset_Icc_left (by norm_num) ht, by norm_num⟩), ?_,
    ⟨1 / 2, by norm_num, ?_⟩, ⟨1, by norm_num, ?_⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨t', ht', h, -⟩ := (D.isInserted a).top_eq t ht
    exact ⟨_, ⟨(1 / 2, t', 0), ⟨rfl, ht', rfl⟩, rfl⟩, h.symm⟩
  · exact (D.isInserted a).coupon_mid.trans ((glue_target D.gluing a).trans
      (congrArg D.gluing.j₁ (R.source.apply_mark a)))
  · exact (D.graph.end_eq_coupon (D.isInserted a).legs_top (by norm_num)).symm

/-- The first graph lies in the glued graph. -/
theorem image_support_subset₀ : D.gluing.j₀ '' P.graph.support ⊆ D.graph.support := by
  refine image_support_subset D.isCarried₀ fun r => (D.image_arc_subset₀ r).trans (union_subset
    (subset_union_of_subset_right (subset_iUnion (fun i => D.graph.arc i '' _) _) _)
      (iUnion_subset fun a => ?_))
  rintro _ ⟨t, ht, rfl⟩
  exact coupon_mem_support _ (Icc_subset_Icc_right (by norm_num) ht)

/-- The second graph lies in the glued graph. -/
theorem image_support_subset₁ : D.gluing.j₁ '' R.graph.support ⊆ D.graph.support := by
  refine image_support_subset D.isCarried₁ fun r => (D.image_arc_subset₁ r).trans (union_subset
    (subset_union_of_subset_right (subset_iUnion (fun i => D.graph.arc i '' _) _) _)
      (iUnion_subset fun a => ?_))
  rintro _ ⟨t, ht, rfl⟩
  exact coupon_mem_support _ (Icc_subset_Icc_left (by norm_num) ht)

/-- **The points of a glued graph**: those of both graphs and of the inserted coupons. -/
theorem support_eq : D.graph.support =
    D.gluing.j₀ '' P.graph.support ∪ D.gluing.j₁ '' R.graph.support ∪
      ⋃ a, D.graph.coupon (D.inserted a) '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) := by
  refine subset_antisymm ?_ (union_subset (union_subset D.image_support_subset₀
    D.image_support_subset₁) (iUnion_subset fun a => subset_union_of_subset_left
      (subset_iUnion (fun c => D.graph.coupon c '' _) _) _))
  rintro w (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
  · obtain ⟨a | c | c, rfl⟩ := D.bijective_coupon.2 i
    exacts [.inr (mem_iUnion.2 ⟨a, hi⟩), .inl (.inl (coupon_subset_image D.isCarried₀ c hi)),
      .inl (.inr (coupon_subset_image D.isCarried₁ c hi))]
  · obtain ⟨r | r, rfl⟩ := D.bijective_arc.2 i
    exacts [.inl (.inl (arc_subset_image D.isCarried₀ r hi)),
      .inl (.inr (arc_subset_image D.isCarried₁ r hi))]

end GluedStrata

section Composite

variable {Q : ColouredCobordism L N} (F : P.Composite R Q)

/-- An arc of the first cobordism consists of one of the composite and of parts of the middle lines
of the inserted coupons. -/
theorem image_arc_subset₀ (r : Fin P.graph.arcs) :
    F.j₀ '' (P.graph.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})) ⊆
      Q.graph.arc (F.part₀.arc r) '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) ∪
        ⋃ a, (fun t => Q.graph.coupon (F.junction a).coupon (1 / 2, t, 0)) '' Icc 0 (1 / 2) :=
  F.strata.image_arc_subset₀ r

/-- An arc of the second cobordism consists of one of the composite and of parts of the middle lines
of the inserted coupons. -/
theorem image_arc_subset₁ (r : Fin R.graph.arcs) :
    F.j₁ '' (R.graph.arc r '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0})) ⊆
      Q.graph.arc (F.part₁.arc r) '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) ∪
        ⋃ a, (fun t => Q.graph.coupon (F.junction a).coupon (1 / 2, t, 0)) '' Icc (1 / 2) 1 :=
  F.strata.image_arc_subset₁ r

/-- The graph of the first cobordism lies in that of a composite. -/
theorem image_support_subset₀ : F.j₀ '' P.graph.support ⊆ Q.graph.support :=
  F.strata.image_support_subset₀

/-- The graph of the second cobordism lies in that of a composite. -/
theorem image_support_subset₁ : F.j₁ '' R.graph.support ⊆ Q.graph.support :=
  F.strata.image_support_subset₁

/-- **The points of a composite**: those of both graphs and of the inserted coupons. -/
theorem support_composite : Q.graph.support =
    F.j₀ '' P.graph.support ∪ F.j₁ '' R.graph.support ∪
      ⋃ a, Q.graph.coupon (F.junction a).coupon '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) :=
  F.strata.support_eq

end Composite

variable {L' M' L'' M'' : ColouredSurface S φ} {D₀ : L.DisjointUnion L' L''}
  {D₁ : M.DisjointUnion M' M''} {P : ColouredCobordism L M}
  {P' : ColouredCobordism L' M'} {Q' : ColouredCobordism L'' M''}

/-- **The points of a disjoint union**: those of both graphs. -/
theorem support_disjointUnion (D : ColouredCobordism.DisjointUnion D₀ D₁ P P' Q') :
    Q'.graph.support = D.i '' P.graph.support ∪ D.j '' P'.graph.support := by
  refine subset_antisymm ?_ (union_subset ?_ ?_)
  · rintro w (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · obtain ⟨c | c, rfl⟩ := D.bijective_coupon.2 i
      exacts [.inl (coupon_subset_image D.part₀.isPart.isCarried c hi),
        .inr (coupon_subset_image D.part₁.isPart.isCarried c hi)]
    · obtain ⟨r | r, rfl⟩ := D.bijective_arc.2 i
      exacts [.inl (arc_subset_image D.part₀.isPart.isCarried r hi),
        .inr (arc_subset_image D.part₁.isPart.isCarried r hi)]
  · have F := D.part₀.isPart.isCarried
    refine image_support_subset F fun r => image_arc_subset F D.part₀.isClosedEmbedding
      (subset_union_of_subset_right (subset_iUnion (fun i => Q'.graph.arc i '' _) _) _)
        fun e ha hi => (disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hi ?_).elim
    obtain ⟨m, hm⟩ | ⟨m, hm⟩ := P.space.range_union.ge ha
    exacts [hm ▸ Q'.space.range_union.subset (.inl ⟨_, (D.incl₀_i m).symm⟩),
      hm ▸ Q'.space.range_union.subset (.inr ⟨_, (D.incl₁_i m).symm⟩)]
  · have F := D.part₁.isPart.isCarried
    refine image_support_subset F fun r => image_arc_subset F D.part₁.isClosedEmbedding
      (subset_union_of_subset_right (subset_iUnion (fun i => Q'.graph.arc i '' _) _) _)
        fun e ha hi => (disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hi ?_).elim
    obtain ⟨m, hm⟩ | ⟨m, hm⟩ := P'.space.range_union.ge ha
    exacts [hm ▸ Q'.space.range_union.subset (.inl ⟨_, (D.incl₀_j m).symm⟩),
      hm ▸ Q'.space.range_union.subset (.inr ⟨_, (D.incl₁_j m).symm⟩)]

end Supplements.GraphHQFT
