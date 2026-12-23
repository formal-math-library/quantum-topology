/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.CouponMoves
import Canon.Lemmas.Supplements.GraphHQFT.Unique.CouponThread
import Canon.Lemmas.Supplements.GraphHQFT.Unique.FramedMatch
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Strata

/-!
# Matching the inserted coupons of two composites

A diffeomorphism that matches two composites of the same coloured cobordisms with their framed arcs
carries each inserted coupon to one with the same middle, which runs along the same framed arcs.  An
isotopy that keeps these arcs carries it to the inserted coupon of the other composite.

## Main results

* `Supplements.GraphHQFT.FramedMatch.exists_isotopy`: the isotopy.
-/

open Set Topology Filter Function Manifold HQFT Clasper CategoryTheory MonoidalCategory TensorCat
open FurtherTheory.GraphHQFT FurtherTheorems.GraphHQFT
open scoped unitInterval Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The coupons of a part and the points above the middles of its strata are on no other coupon. -/
theorem disjoint_posts {P Q : GGraph X x} {g : P.mapClass.Rep} {h : Q.mapClass.Rep}
    {j : P.space.W → Q.space.W} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
    {coupon : Fin P.graph.coupons → Fin Q.graph.coupons} (F : GGraph.IsPart g h j arc coupon)
    {c : Fin Q.graph.coupons} (hc : ∀ c', coupon c' ≠ c) :
    Disjoint (j '' posts P) (Q.graph.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) := by
  rw [disjoint_left]
  rintro _ ⟨v, hv | hv, rfl⟩ ⟨⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, h⟩
  · obtain ⟨e, z, hz, rfl⟩ := mem_iUnion.1 hv
    rw [← F.rise_mid e ⟨by linarith [hz.1], hz.2⟩] at h
    rcases hz.1.eq_or_lt with rfl | hz₀
    · have := Q.graph.eq_of_rise_eq (e := .inr c) (p := (s, t)) ⟨hs, ht⟩
        (Q.graph.centre_mem_face _) (by norm_num) h
      cases e with
      | inl r => cases this
      | inr c' => exact hc c' (Sum.inr_injective this).symm
    · exact Q.graph.thick_notMem _ (p := (1 / 2, 1 / 2, z)) ⟨by norm_num, by norm_num,
        by linarith, hz.2⟩ hz₀.ne' (mem_of_eq_of_mem h.symm
          (.inl (mem_iUnion.2 ⟨c, _, ⟨hs, ht, rfl⟩, rfl⟩)))
  · obtain ⟨c', q, hq, rfl⟩ := mem_iUnion.1 hv
    have hq := RibbonGraph.square_subset hq
    exact (Q.graph.coupon_disjoint _ _ (hc c')).ne_of_mem (mem_image_of_mem _ hq)
      (mem_image_of_mem _ (RibbonGraph.square_subset ⟨hs, ht, rfl⟩)) ((F.2.1 c' hq).trans h.symm)

/-- Close to the middle of a coupon the framed lines are on its middle line. -/
theorem eventually_exists_coupon_eq {V : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V}
    {B : Set (Fin Γ.coupons)} {c : Fin Γ.coupons} (hc : ∀ top, (Γ.legs c top).length = 1) :
    ∀ᶠ w in 𝓝 (Γ.coupon c (1 / 2, 1 / 2, 0)), (threading Γ B w).Nonempty →
      ∃ t ∈ Icc (0 : ℝ) 1, Γ.coupon c (1 / 2, t, 0) = w := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  let E : Set V.W := ⋃ e ∈ ({.inr c}ᶜ : Set Γ.Stratum), (Γ.rise e · 0) '' Γ.face e
  have hE : IsClosed E := (toFinite _).isClosed_biUnion fun e _ => by
    have hf : IsCompact (Γ.face e) := by
      cases e
      exacts [isCompact_singleton.prod isCompact_Icc, isCompact_Icc.prod isCompact_Icc]
    exact (hf.image_of_continuousOn ((Γ.continuousOn_thick e).comp (by fun_prop)
      fun p hp => Γ.face_subset e hp h0)).isClosed
  have hm : Γ.coupon c (1 / 2, 1 / 2, 0) ∉ E := fun h => by
    obtain ⟨e, he, p, hp, h⟩ := mem_iUnion₂.1 h
    exact he (Γ.eq_of_rise_eq hp (Γ.centre_mem_face (.inr c)) (by norm_num) h)
  filter_upwards [hE.isOpen_compl.mem_nhds hm] with w hw h
  obtain ⟨e, p, hp, rfl⟩ := Γ.mem_support_iff.1 (mem_support_of_threading h)
  obtain rfl : e = .inr c := not_not.1 fun he => hw (mem_iUnion₂.2 ⟨e, he, p, hp, rfl⟩)
  obtain ⟨t, ht, h⟩ := exists_eq_of_mem_threads hc (p := (p.1, p.2, 0)) ⟨hp.1, hp.2, h0⟩
    (mem_threads h)
  exact ⟨t, ht, congrArg (Γ.coupon c) h.symm⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q Q' : ColouredCobordism L N}

section Still

variable (K : P.Composite R Q) {E : Set Q.space.W}

/-- The points of a composite that the isotopy fixes, with some points `E` off the graph. -/
def still (E : Set Q.space.W) : Set Q.space.W :=
  E ∪ (K.j₀ '' posts P.toXGraph ∪ K.j₁ '' posts R.toXGraph)

theorem isClosed_still (hE : E.Finite) : IsClosed (still K E) :=
  hE.isClosed.union ((K.isClosedEmbedding₀.isClosedMap _ (isClosed_posts _)).union
    (K.isClosedEmbedding₁.isClosedMap _ (isClosed_posts _)))

theorem disjoint_still (hE : Disjoint E Q.graph.support) (a : M.marks) : Disjoint (still K E)
    (Q.graph.coupon (K.junction a).coupon '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) := by
  refine disjoint_union_left.2 ⟨hE.mono_right fun w h => .inl (mem_iUnion.2 ⟨_, h⟩),
    disjoint_union_left.2 ⟨disjoint_posts K.part₀.isPart fun c h => ?_,
      disjoint_posts K.part₁.isPart fun c h => ?_⟩⟩
  · cases K.bijective_coupon.1 (a₁ := .inr (.inl c)) (a₂ := .inl a) h
  · cases K.bijective_coupon.1 (a₁ := .inr (.inr c)) (a₂ := .inl a) h

/-- The coupons that are inserted at different marked points are disjoint. -/
theorem disjoint_junction : Pairwise fun a b => Disjoint
    (Q.graph.coupon (K.junction a).coupon '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}))
    (Q.graph.coupon (K.junction b).coupon '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) := fun a b hab =>
  (Q.graph.coupon_disjoint _ _ fun h => hab (Sum.inl_injective (K.bijective_coupon.1
    (a₁ := .inl a) (a₂ := .inl b) h))).mono (image_mono RibbonGraph.square_subset)
      (image_mono RibbonGraph.square_subset)

end Still

namespace FramedMatch

variable {K : P.Composite R Q} {K' : P.Composite R Q'}
  {θ : Q.space.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q'.space.W} (H : FramedMatch K K' θ)

include H

theorem apply₀ {w : P.space.W} (hw : w ∈ anchors P.toXGraph ∪ range P.space.incl₀) :
    θ (K.j₀ w) = K'.j₀ w := by
  obtain ⟨T, hT⟩ := H.exists_isMove₀
  exact (hT.one w).symm.trans (hT.fixed 1 w hw)

theorem apply₁ {w : R.space.W} (hw : w ∈ anchors R.toXGraph ∪ range R.space.incl₁) :
    θ (K.j₁ w) = K'.j₁ w := by
  obtain ⟨T, hT⟩ := H.exists_isMove₁
  exact (hT.one w).symm.trans (hT.fixed 1 w hw)

theorem image_still (E : Set Q.space.W) : θ '' still K E = still K' (θ '' E) := by
  have h₀ : posts P.toXGraph ⊆ anchors P.toXGraph ∪ range P.space.incl₀ :=
    (subset_union_right.trans subset_union_left).trans subset_union_left
  have h₁ : posts R.toXGraph ⊆ anchors R.toXGraph ∪ range R.space.incl₁ :=
    (subset_union_right.trans subset_union_left).trans subset_union_left
  exact (image_union ..).trans (congrArg (_ ∪ ·) ((image_union ..).trans (congrArg₂ (· ∪ ·)
    ((image_image ..).trans (image_congr fun w hw => H.apply₀ (h₀ hw)))
    ((image_image ..).trans (image_congr fun w hw => H.apply₁ (h₁ hw))))))

/-- The middles of inserted coupons match. -/
theorem apply_mid (a : M.marks) : θ (Q.graph.coupon (K.junction a).coupon (1 / 2, 1 / 2, 0)) =
    Q'.graph.coupon (K'.junction a).coupon (1 / 2, 1 / 2, 0) := by
  refine (congrArg θ (K.junction a).coupon_mid).trans ((H.apply₀ (.inl (.inr ⟨?_, ?_⟩))).trans
    (K'.junction a).coupon_mid.symm)
  · exact (P.target.mem_marks a).2 a.2
  · exact P.target.mem_boundary a

/-- Above its middle, an inserted coupon is carried to the upper half of the other one. -/
theorem eventually_exists_upper (a : M.marks) : ∀ᶠ t in 𝓝[>] (1 / 2 : ℝ), ∃ t' ∈ Ioc (1 / 2 : ℝ) 1,
    θ (Q.graph.coupon (K.junction a).coupon (1 / 2, t, 0)) =
      Q'.graph.coupon (K'.junction a).coupon (1 / 2, t', 0) := by
  let c : ℝ → Q.space.W := fun t => Q.graph.coupon (K.junction a).coupon (1 / 2, t, 0)
  have hI : Icc (0 : ℝ) 1 ∈ 𝓝 (1 / 2) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hc : ContinuousAt (θ ∘ c) (1 / 2) := θ.continuous.continuousAt.comp
    (((Q.graph.continuousOn_thick (.inr (K.junction a).coupon)).comp (by fun_prop)
      fun t ht => mem_box ht).continuousAt hI)
  have hi : InjOn (θ ∘ c) (Icc 0 1) := θ.injective.comp_injOn fun t ht t' ht' h => congrArg
    (fun p : ℝ × ℝ × ℝ => p.2.1) (Q.graph.injOn_thick (.inr _) (mem_box ht) (mem_box ht') h)
  have hA : {t ∈ Icc (0 : ℝ) 1 | θ (c t) ∈ (K'.j₀ ∘ P.target.toFun) '' M.marks}.Finite :=
    .of_injOn (fun t ht => ht.2) (hi.mono fun t ht => ht.1) (M.finite_marks.image _)
  have hn := (nhdsNE_le_cofinite (1 / 2 : ℝ) hA.compl_mem_cofinite :)
  have hE := hc.tendsto.eventually ((H.apply_mid a).symm ▸ eventually_exists_coupon_eq
    (B := inserted K') (length_legs_inserted K' (mem_range_self a)))
  filter_upwards [nhdsWithin_mono _ (fun t ht => ne_of_gt ht) hn, self_mem_nhdsWithin,
    nhdsWithin_le_nhds hI, nhdsWithin_le_nhds hE] with t hn ht htI hE
  have h₁ := (H.carries (c t)).nonempty_iff.2
    ⟨_, velocity_mem_threading_coupon (mem_range_self a) htI⟩
  obtain ⟨t', ht', h⟩ := hE h₁
  refine ⟨t', ⟨lt_of_not_ge fun hle => ?_, ht'.2⟩, h.symm⟩
  obtain ⟨s, hs, hb, -⟩ := (K'.junction a).bottom_eq t' ⟨ht'.1, hle⟩
  obtain ⟨s', hs', hb', -⟩ := (K.junction a).top_eq t ⟨le_of_lt ht, htI.2⟩
  obtain ⟨w, hw⟩ := H.mem_range _ (.inr (mem_iUnion.2 ⟨_, (1 / 2, s', 0), ⟨rfl, hs', rfl⟩, rfl⟩))
    (mem_of_eq_of_mem (congrArg θ hb').symm (mem_support_of_threading h₁))
  obtain ⟨m, hm, -⟩ := exists_toFun_eq K' (hb.symm.trans (h.trans ((congrArg θ hb').trans hw.symm)))
  refine hn ⟨htI, m, (P.target.mem_marks m).1 (mem_of_eq_of_mem hm
    (.inr (mem_iUnion.2 ⟨_, (1 / 2, s, 0), ⟨rfl, hs, rfl⟩, rfl⟩))), ?_⟩
  exact (congrArg K'.j₀ hm).trans (hb.symm.trans h)

/-- **The inserted coupons** are carried to each other by an isotopy that keeps the framed arcs. -/
theorem exists_isotopy {E : Set Q.space.W} (hE : E.Finite) (hs : Disjoint E Q.graph.support)
    (hs' : Disjoint (θ '' E) Q'.graph.support) :
    ∃ Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) Q'.space.W, Disjoint (still K' (θ '' E)) Ψ.support ∧
      KeepsFraming (threading Q'.graph (inserted K')) Ψ ∧
      ∀ a, ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}),
        Ψ.toFun 1 (θ (Q.graph.coupon (K.junction a).coupon p)) =
          Q'.graph.coupon (K'.junction a).coupon p := by
  have : Finite M.marks := M.finite_marks
  refine exists_isotopy_matches (c := fun a => θ ∘ Q.graph.coupon (K.junction a).coupon)
    (fun a => isThick_diffeomorph_comp θ H.isPreserving (Q.graph.isThick_coupon _))
    (fun a => Q'.graph.isThick_coupon _) (fun a => (isFramedBy_threading
      (fun c hc => length_legs_inserted K hc) (mem_range_self a)).comp_diffeomorph
        (Q.graph.isThick_coupon _) H.carries)
    (fun a => isFramedBy_threading (fun c hc => length_legs_inserted K' hc) (mem_range_self a))
    H.apply_mid H.eventually_exists_upper (fun a b hab => ?_) (disjoint_junction K')
    (isClosed_still K' (hE.image θ)) (fun a => ?_) (disjoint_still K' hs')
  · beta_reduce
    rw [image_comp, image_comp]
    exact (disjoint_image_iff θ.injective).2 (disjoint_junction K hab)
  · rw [image_comp, ← H.image_still]
    exact (disjoint_image_iff θ.injective).2 (disjoint_still K hs a)

end FramedMatch

end Supplements.GraphHQFT
