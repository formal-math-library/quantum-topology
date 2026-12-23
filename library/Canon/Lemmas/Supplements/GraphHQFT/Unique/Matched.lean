/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.Slide
import Canon.Lemmas.Supplements.GraphHQFT.Unique.InsertedCoupons
import Canon.Lemmas.Supplements.GraphHQFT.Unique.MatchesGraph

/-!
# Composites with the same base points

Two coloured cobordisms are composed of the same two, and the base points of their closed components
are the same.  Then they represent the same morphism.

## Main results

* `Supplements.GraphHQFT.sameMorphism_of_points_eq`: both represent the same morphism.
-/

open Set Topology Filter Function Manifold HQFT Clasper CategoryTheory MonoidalCategory TensorCat
open FurtherTheory.GraphHQFT FurtherTheorems.GraphHQFT RibbonGraphB
open scoped unitInterval Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The direction in which a coupon is thickened is kept by an isotopy off the coupon. -/
theorem velocity_toFun {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {θ : V.W → W.W}
    (hθ : Continuous θ) (Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) W.W) {c : Fin Γ.coupons} {p : ℝ × ℝ}
    (hp : p ∈ Γ.face (.inr c)) (h : θ (Γ.rise (.inr c) p 0) ∉ Ψ.support) (u : ℝ) :
    (velocity fun z => Ψ.toFun u (θ (Γ.rise (.inr c) p z))) =
      velocity fun z => θ (Γ.rise (.inr c) p z) := by
  have h₁ : ContinuousAt (fun z => θ (Γ.rise (.inr c) p z)) 0 :=
    hθ.continuousAt.comp (Γ.mdifferentiableAt_rise _ hp).continuousAt
  have h₂ : (fun z => Ψ.toFun u (θ (Γ.rise (.inr c) p z))) =ᶠ[𝓝 0]
      fun z => θ (Γ.rise (.inr c) p z) :=
    (h₁.eventually (Ψ.isCompact_support.isClosed.isOpen_compl.mem_nhds h)).mono
      fun z hz => Ψ.fixed u _ hz
  exact congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => D 1) h₂.mfderiv_eq

section Part

variable {P Q Q' : GGraph X x} {g g' : P.mapClass.Rep} {h : Q.mapClass.Rep} {h' : Q'.mapClass.Rep}
  {j : P.space.W → Q.space.W} {j' : P.space.W → Q'.space.W}
  {arc : Fin P.graph.arcs → Fin Q.graph.arcs} {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}
  {arc' : Fin P.graph.arcs → Fin Q'.graph.arcs}
  {coupon' : Fin P.graph.coupons → Fin Q'.graph.coupons} (F : GGraph.IsPart g h j arc coupon)
  (F' : GGraph.IsPart g' h' j' arc' coupon')

include F

/-- An end of an arc of a part is kept if it is on the boundary. -/
theorem tip_eq_of_mem_boundary (hj : IsPiece j) {r : Fin P.graph.arcs} {e : Bool}
    (hb : Q.graph.tip (arc r, e) ∈ (𝓡∂ (2 + 1)).boundary Q.space.W ∨
      j (P.graph.tip (r, e)) ∈ (𝓡∂ (2 + 1)).boundary Q.space.W) :
    Q.graph.tip (arc r, e) = j (P.graph.tip (r, e)) := by
  obtain ⟨t, ht, h, rfl | ⟨e', hP, hQ, he, he'⟩⟩ :=
    F.2.2.1 r (1 / 2, level e, 0) (mem_box (RibbonGraph.level_mem e))
  · exact h
  obtain rfl : e' = e := by cases e <;> cases e' <;> first | rfl | norm_num [level, abs_lt] at he
  obtain hb | hb := hb
  · obtain ⟨e'', -, rfl : t = level e''⟩ := RibbonGraph.level_of_mem_boundary (mem_box ht)
      ((hj.mem_boundary_iff _).2 (.inl (mem_of_eq_of_mem h.symm hb)))
    obtain rfl : e'' = e' := by
      cases e'' <;> cases e' <;> first | rfl | norm_num [level, abs_lt] at he'
    exact h
  · exact (disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hQ hb).elim

include F'

/-- The free ends of the arcs of a part match. -/
theorem tip_eq_of_isPart (hj : IsPiece j) (hj' : IsPiece j')
    {θ : Q.space.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q'.space.W} (hθ : ∀ w ∈ anchors P, θ (j w) = j' w)
    {r : Fin P.graph.arcs} {e : Bool}
    (hb : Q.graph.tip (arc r, e) ∈ (𝓡∂ (2 + 1)).boundary Q.space.W) :
    θ (Q.graph.tip (arc r, e)) = Q'.graph.tip (arc' r, e) := by
  have h₁ := tip_eq_of_mem_boundary F hj (.inl hb)
  have h₂ : θ (j (P.graph.tip (r, e))) = j' (P.graph.tip (r, e)) := hθ _ (.inr
    ⟨.inr (mem_iUnion.2 ⟨r, (1 / 2, level e, 0), ⟨rfl, RibbonGraph.level_mem e, rfl⟩, rfl⟩),
      (hj.mem_boundary_iff _).2 (.inl (h₁ ▸ hb))⟩)
  rw [h₁] at hb ⊢
  exact h₂.trans (tip_eq_of_mem_boundary F' hj' (.inr
    (h₂ ▸ (θ.isLocalDiffeomorph.preimage_boundary (by simp)).ge hb))).symm

/-- The middles of the arcs of a part match. -/
theorem mid_eq_of_isPart {f : Q.space.W → Q'.space.W} (hf : ∀ w ∈ posts P, f (j w) = j' w)
    (r : Fin P.graph.arcs) :
    f (Q.graph.arc (arc r) (1 / 2, 1 / 2, 0)) = Q'.graph.arc (arc' r) (1 / 2, 1 / 2, 0) :=
  (congrArg f (F.rise_mid (.inl r) (by norm_num))).trans ((hf _ (.inl (mem_iUnion.2
    ⟨.inl r, 0, by norm_num, rfl⟩))).trans (F'.rise_mid (.inl r) (by norm_num)).symm)

/-- The coupons of a part match, and an isotopy off them keeps this. -/
theorem coupon_eq_of_isPart {θ : Q.space.W → Q'.space.W} (hθ : Continuous θ)
    (hf : ∀ w ∈ posts P, θ (j w) = j' w) {Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) Q'.space.W}
    (hs : Disjoint (j' '' posts P) Ψ.support) {c : Fin P.graph.coupons} {p : ℝ × ℝ}
    (hp : p ∈ P.graph.face (.inr c))
    (hr : SameRay ℝ (velocity fun z => θ (Q.graph.rise (.inr (coupon c)) p z))
      (velocity (Q'.graph.rise (.inr (coupon' c)) p))) (u : ℝ) :
    Ψ.toFun u (θ (Q.graph.rise (.inr (coupon c)) p 0)) = Q'.graph.rise (.inr (coupon' c)) p 0 ∧
      SameRay ℝ (velocity fun z => Ψ.toFun u (θ (Q.graph.rise (.inr (coupon c)) p z)))
        (velocity (Q'.graph.rise (.inr (coupon' c)) p)) := by
  have hq : (p.1, p.2, 0) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} := ⟨hp.1, hp.2, rfl⟩
  have hw : P.graph.coupon c (p.1, p.2, 0) ∈ posts P := .inr (mem_iUnion.2 ⟨c, _, hq, rfl⟩)
  have h₁ : θ (Q.graph.rise (.inr (coupon c)) p 0) = j' (P.graph.coupon c (p.1, p.2, 0)) :=
    (congrArg θ (F.2.1 c (RibbonGraph.square_subset hq))).trans (hf _ hw)
  have h₂ := disjoint_left.1 hs (mem_of_eq_of_mem h₁ (mem_image_of_mem _ hw))
  exact ⟨(Ψ.fixed u _ h₂).trans (h₁.trans (F'.2.1 c (RibbonGraph.square_subset hq)).symm),
    (velocity_toFun hθ Ψ hp h₂ u).symm ▸ hr⟩

end Part

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q Q' : ColouredCobordism L N}

/-- The points of the graphs of both parts are on framed lines or on the coupons of the parts. -/
theorem threading_nonempty_or (K : P.Composite R Q) {w : Q.space.W} (hw : w ∈ bothGraphs K) :
    (threading Q.graph (inserted K) w).Nonempty ∨
      w ∈ K.j₀ '' posts P.toXGraph ∪ K.j₁ '' posts R.toXGraph := by
  obtain ⟨v, hv | hv, rfl⟩ | ⟨v, hv | hv, rfl⟩ := hw
  · exact .inr (.inl ⟨v, .inr hv, rfl⟩)
  · obtain ⟨r, hv⟩ := mem_iUnion.1 hv
    obtain ⟨⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, h⟩ | h :=
      image_arc_subset₀ K r ⟨v, hv, rfl⟩
    · exact .inl (h ▸ ⟨_, velocity_mem_threading_arc ht⟩)
    · obtain ⟨a, t, ht, h⟩ := mem_iUnion.1 h
      exact .inl (h ▸ ⟨_, velocity_mem_threading_coupon (mem_range_self a)
        (Icc_subset_Icc_right (by norm_num) ht)⟩)
  · exact .inr (.inr ⟨v, .inr hv, rfl⟩)
  · obtain ⟨r, hv⟩ := mem_iUnion.1 hv
    obtain ⟨⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, h⟩ | h :=
      image_arc_subset₁ K r ⟨v, hv, rfl⟩
    · exact .inl (h ▸ ⟨_, velocity_mem_threading_arc ht⟩)
    · obtain ⟨a, t, ht, h⟩ := mem_iUnion.1 h
      exact .inl (h ▸ ⟨_, velocity_mem_threading_coupon (mem_range_self a)
        (Icc_subset_Icc_left (by norm_num) ht)⟩)

/-- The framed lines consist of points of the graphs of both parts. -/
theorem mem_bothGraphs_of_threading (K : P.Composite R Q) {w : Q.space.W}
    (h : (threading Q.graph (inserted K) w).Nonempty) : w ∈ bothGraphs K := by
  obtain ⟨p, hp, h⟩ | ⟨q, hq, h⟩ := exists_framing_of_threading K h
  · exact .inl ⟨p, mem_support_of_threading (B := ∅) (h.mono subset_union_left), hp⟩
  · exact .inr ⟨q, mem_support_of_threading (B := ∅) (h.mono subset_union_left), hq⟩

variable {K : P.Composite R Q} {K' : P.Composite R Q'}
  {θ : Q.space.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q'.space.W}
  {Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) Q'.space.W}

namespace FramedMatch

variable {E : Set Q'.space.W} (H : FramedMatch K K' θ) (hs : Disjoint (still K' E) Ψ.support)

include H hs

/-- The points that the isotopy fixes match. -/
theorem toFun_apply₀ {w : P.space.W} (hw : w ∈ posts P.toXGraph ∪ range P.space.incl₀) (u : ℝ) :
    Ψ.toFun u (θ (K.j₀ w)) = K'.j₀ w := by
  refine (congrArg (Ψ.toFun u) (H.apply₀ (hw.imp (fun h => .inl (.inr h)) id))).trans ?_
  obtain hw | ⟨y, rfl⟩ := hw
  · exact Ψ.fixed u _ (disjoint_left.1 hs (.inr (.inl ⟨w, hw, rfl⟩)))
  · exact Ψ.fixed_of_mem_boundary u (Q'.space.range_union.subset (.inl ⟨_, (K'.incl₀_comp y).symm⟩))

theorem toFun_apply₁ {w : R.space.W} (hw : w ∈ posts R.toXGraph ∪ range R.space.incl₁) (u : ℝ) :
    Ψ.toFun u (θ (K.j₁ w)) = K'.j₁ w := by
  refine (congrArg (Ψ.toFun u) (H.apply₁ (hw.imp (fun h => .inl (.inr h)) id))).trans ?_
  obtain hw | ⟨y, rfl⟩ := hw
  · exact Ψ.fixed u _ (disjoint_left.1 hs (.inr (.inr ⟨w, hw, rfl⟩)))
  · exact Ψ.fixed_of_mem_boundary u (Q'.space.range_union.subset (.inr ⟨_, (K'.incl₁_comp y).symm⟩))

/-- The isotopy keeps off the graphs of both parts. -/
theorem toFun_notMem_bothGraphs (hF : KeepsFraming (threading Q'.graph (inserted K')) Ψ) (u : ℝ)
    {w : Q.space.W} (hw : w ∉ bothGraphs K) : Ψ.toFun u (θ w) ∉ bothGraphs K' := fun h => hw <| by
  obtain h₁ | ⟨v, hv, hw'⟩ | ⟨v, hv, hw'⟩ := threading_nonempty_or K' h
  · exact mem_bothGraphs_of_threading K
      ((H.carries w).nonempty_iff.1 ((hF.carriesAt u (θ w)).nonempty_iff.1 h₁))
  · have h₁ := H.toFun_apply₀ hs (.inl hv) u
    rw [← hw'] at h
    have h₂ := (mem_bothGraphs_iff₀ K' v).1 h
    exact .inl ⟨v, h₂, θ.injective ((Ψ.diffeo u).injective (h₁.trans hw'))⟩
  · have h₁ := H.toFun_apply₁ hs (.inl hv) u
    rw [← hw'] at h
    have h₂ := (mem_bothGraphs_iff₁ K' v).1 h
    exact .inr ⟨v, h₂, θ.injective ((Ψ.diffeo u).injective (h₁.trans hw'))⟩

/-- **The graphs match** when the isotopy carries the inserted coupons to each other. -/
theorem matchesGraph (hF : KeepsFraming (threading Q'.graph (inserted K')) Ψ)
    (hc : ∀ a, ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}),
      Ψ.toFun 1 (θ (Q.graph.coupon (K.junction a).coupon p)) =
        Q'.graph.coupon (K'.junction a).coupon p) :
    MatchesGraph Q.graph Q'.graph (θ.trans (Ψ.diffeo 1)) (arcEquiv K K') (couponEquiv K K')
      (inserted K) where
  legs_eq := legs_couponEquiv K K'
  coupon_eq c p hp := by
    have key : ∀ c', couponEquiv K K' c = c' →
        (Ψ.toFun 1 (θ (Q.graph.rise (.inr c) p 0)) = Q'.graph.rise (.inr c') p 0 ∧
          SameRay ℝ (velocity fun z => Ψ.toFun 1 (θ (Q.graph.rise (.inr c) p z)))
            (velocity (Q'.graph.rise (.inr c') p))) →
        θ.trans (Ψ.diffeo 1) (Q.graph.rise (.inr c) p 0) =
          Q'.graph.rise (.inr (couponEquiv K K' c)) p 0 ∧
        SameRay ℝ (velocity fun z => θ.trans (Ψ.diffeo 1) (Q.graph.rise (.inr c) p z))
          (velocity (Q'.graph.rise (.inr (couponEquiv K K' c)) p)) := by
      rintro _ rfl h
      exact h
    obtain ⟨a | c | c, rfl⟩ := K.bijective_coupon.2 c
    · refine key _ (couponEquiv_junction K K' a) ?_
      have h : (fun z => Ψ.toFun 1 (θ (Q.graph.coupon (K.junction a).coupon (p.1, p.2, z)))) =ᶠ[𝓝 0]
          fun z => Q'.graph.coupon (K'.junction a).coupon (p.1, p.2, z) :=
        (by fun_prop : Continuous fun z : ℝ => (p.1, p.2, z)).tendsto 0 |>.eventually
          (eventually_nhdsSet_iff_forall.1 (hc a) _ ⟨hp.1, hp.2, rfl⟩)
      have hv : (velocity fun z => Ψ.toFun 1 (θ (Q.graph.coupon (K.junction a).coupon
          (p.1, p.2, z)))) = velocity (Q'.graph.rise (.inr (K'.junction a).coupon) p) :=
        congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => D 1) h.mfderiv_eq
      exact ⟨h.eq_of_nhds, hv ▸ .refl _⟩
    · exact key _ (couponEquiv_part₀ K K' c) (coupon_eq_of_isPart K.part₀.isPart K'.part₀.isPart
        θ.continuous (fun w hw => H.apply₀ (.inl (.inl (.inr hw)))) (hs.mono_left
          (subset_union_left.trans subset_union_right)) hp (H.sameRay₀ c p hp) 1)
    · exact key _ (couponEquiv_part₁ K K' c) (coupon_eq_of_isPart K.part₁.isPart K'.part₁.isPart
        θ.continuous (fun w hw => H.apply₁ (.inl (.inl (.inr hw)))) (hs.mono_left
          (subset_union_right.trans subset_union_right)) hp (H.sameRay₁ c p hp) 1)
  carries w := by
    rw [image_inserted]
    exact CarriesAt.comp (f := θ) (h := Ψ.diffeo 1) (hF.carriesAt 1 _) (H.carries w)
      (θ.mdifferentiable (by simp) w) ((Ψ.diffeo 1).mdifferentiable (by simp) _)
  mid_eq r := by
    obtain ⟨r | r, rfl⟩ := K.bijective_arc.2 r
    · exact (mid_eq_of_isPart K.part₀.isPart K'.part₀.isPart (f := Ψ.toFun 1 ∘ θ)
        (fun w hw => H.toFun_apply₀ hs (.inl hw) 1) r).trans
          (congrArg (fun r => Q'.graph.arc r _) (arcEquiv_part₀ K K' r).symm)
    · exact (mid_eq_of_isPart K.part₁.isPart K'.part₁.isPart (f := Ψ.toFun 1 ∘ θ)
        (fun w hw => H.toFun_apply₁ hs (.inl hw) 1) r).trans
          (congrArg (fun r => Q'.graph.arc r _) (arcEquiv_part₁ K K' r).symm)
  tip_eq r e hr := by
    have hb := Q.graph.end_mem_boundary hr (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
    refine (Ψ.fixed_of_mem_boundary 1
      ((θ.isLocalDiffeomorph.preimage_boundary (by simp)).ge hb)).trans ?_
    obtain ⟨r | r, rfl⟩ := K.bijective_arc.2 r
    · exact (tip_eq_of_isPart K.part₀.isPart K'.part₀.isPart (isPiece_left K.toManifoldGluing)
        (isPiece_left K'.toManifoldGluing) (fun w hw => H.apply₀ (.inl hw)) hb).trans
          (congrArg (fun r => Q'.graph.tip (r, e)) (arcEquiv_part₀ K K' r).symm)
    · exact (tip_eq_of_isPart K.part₁.isPart K'.part₁.isPart (isPiece_right K.toManifoldGluing)
        (isPiece_right K'.toManifoldGluing) (fun w hw => H.apply₁ (.inl hw)) hb).trans
          (congrArg (fun r => Q'.graph.tip (r, e)) (arcEquiv_part₁ K K' r).symm)

/-- The isotopy as a homotopy off the graphs. -/
theorem isMove (hF : KeepsFraming (threading Q'.graph (inserted K')) Ψ)
    (hE : ∀ w ∈ Q.points, θ w ∈ E) :
    ∃ T, IsMove (bothGraphs K) (bothGraphs K') (basePoints Q.toXGraph ∪
      (K.j₀ '' copies P.toXGraph ∪ K.j₁ '' copies R.toXGraph)) θ (θ.trans (Ψ.diffeo 1)) T := by
  have hc : Continuous fun p : I × Q.space.W => Ψ.toFun p.1 (θ p.2) :=
    Ψ.contMDiff_toFun.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (θ.continuous.comp continuous_snd))
  have hm : ∀ P : GGraph X x, copies P ⊆ posts P := by
    rintro P _ ⟨e, rfl⟩
    exact .inl (mem_iUnion.2 ⟨e, 1, by norm_num, rfl⟩)
  refine ⟨⟨_, hc⟩, fun w => Ψ.map_zero _, fun w => rfl,
    fun t w hw => H.toFun_notMem_bothGraphs hs hF t hw, fun t w hw => ?_⟩
  obtain (hw | hw) | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ := hw
  · exact Ψ.fixed_of_mem_boundary (t : ℝ) ((θ.isLocalDiffeomorph.preimage_boundary (by simp)).ge
      (boundaryPoints_subset _ hw))
  · exact Ψ.fixed t _ (disjoint_left.1 hs (.inl (hE w hw)))
  · exact (H.toFun_apply₀ hs (.inl (hm _ hv)) t).trans
      (H.apply₀ (.inl (.inl (.inr (hm _ hv))))).symm
  · exact (H.toFun_apply₁ hs (.inl (hm _ hv)) t).trans
      (H.apply₁ (.inl (.inl (.inr (hm _ hv))))).symm

omit hs in
/-- The base points of the closed components match. -/
theorem image_points {B : Set M.M} (hB : B ⊆ M.basepoints) :
    θ '' (K.j₀ '' P.points ∪ K.j₁ '' R.points ∪ (K.j₀ ∘ P.target.toFun) '' B) =
      K'.j₀ '' P.points ∪ K'.j₁ '' R.points ∪ (K'.j₀ ∘ P.target.toFun) '' B := by
  have e₀ : θ '' (K.j₀ '' P.points) = K'.j₀ '' P.points := (image_image ..).trans
    (image_congr fun w hw => H.apply₀ (.inl (.inl (.inl (.inr hw)))))
  have e₁ : θ '' (K.j₁ '' R.points) = K'.j₁ '' R.points := (image_image ..).trans
    (image_congr fun w hw => H.apply₁ (.inl (.inl (.inl (.inr hw)))))
  have e₂ : θ '' ((K.j₀ ∘ P.target.toFun) '' B) = (K'.j₀ ∘ P.target.toFun) '' B :=
    (image_image ..).trans (image_congr fun m hm => H.apply₀ (.inl (.inl (.inl (.inl (.inr
      ⟨_, P.target.image_basepoints.subset ⟨m, hB hm, rfl⟩, rfl⟩))))))
  exact (image_union ..).trans (congrArg₂ (· ∪ ·) ((image_union ..).trans
    (congrArg₂ (· ∪ ·) e₀ e₁)) e₂)

omit hs in
/-- The base points of the boundary match. -/
theorem image_boundaryPoints : θ '' boundaryPoints Q.space = boundaryPoints Q'.space := by
  have hb : ∀ w, θ w ∈ (𝓡∂ (2 + 1)).boundary Q'.space.W ↔ w ∈ (𝓡∂ (2 + 1)).boundary Q.space.W :=
    fun w => Set.ext_iff.1 (θ.isLocalDiffeomorph.preimage_boundary (by simp)) w
  have h₀ : ∀ p ∈ boundaryPoints P.space, θ (K.j₀ p) = K'.j₀ p ∧
      (K.j₀ p ∈ boundaryPoints Q.space ↔ K'.j₀ p ∈ boundaryPoints Q'.space) := fun p hp => by
    have h := H.apply₀ (.inl (.inl (.inl (.inl hp))))
    exact ⟨h, fun hq => (K'.part₀.keepsBoundary p (h ▸ (hb _).2
      (boundaryPoints_subset _ hq))).2.2 hp, fun hq => (K.part₀.keepsBoundary p ((hb _).1
        (mem_of_eq_of_mem h (boundaryPoints_subset _ hq)))).2.2 hp⟩
  have h₁ : ∀ p ∈ boundaryPoints R.space, θ (K.j₁ p) = K'.j₁ p ∧
      (K.j₁ p ∈ boundaryPoints Q.space ↔ K'.j₁ p ∈ boundaryPoints Q'.space) := fun p hp => by
    have h := H.apply₁ (.inl (.inl (.inl (.inl hp))))
    exact ⟨h, fun hq => (K'.part₁.keepsBoundary p (h ▸ (hb _).2
      (boundaryPoints_subset _ hq))).2.2 hp, fun hq => (K.part₁.keepsBoundary p ((hb _).1
        (mem_of_eq_of_mem h (boundaryPoints_subset _ hq)))).2.2 hp⟩
  refine subset_antisymm ?_ fun w hw => ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ :=
      ColouredXGraph.boundaryPoints_subset_of_gluing K.toManifoldGluing hw
    · exact mem_of_eq_of_mem (h₀ p hp).1 ((h₀ p hp).2.1 hw)
    · exact mem_of_eq_of_mem (h₁ p hp).1 ((h₁ p hp).2.1 hw)
  · obtain ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ :=
      ColouredXGraph.boundaryPoints_subset_of_gluing K'.toManifoldGluing hw
    · exact ⟨_, (h₀ p hp).2.2 hw, (h₀ p hp).1⟩
    · exact ⟨_, (h₁ p hp).2.2 hw, (h₁ p hp).1⟩

end FramedMatch

/-- **Composites with the same base points** represent the same morphism. -/
theorem sameMorphism_of_points_eq (hX : IsEilenbergMacLaneOneB G X) (K : P.Composite R Q)
    (K' : P.Composite R Q') {B : Set M.M} (hB : B ⊆ M.basepoints)
    (h : Q.points = K.j₀ '' P.points ∪ K.j₁ '' R.points ∪ (K.j₀ ∘ P.target.toFun) '' B)
    (h' : Q'.points = K'.j₀ '' P.points ∪ K'.j₁ '' R.points ∪ (K'.j₀ ∘ P.target.toFun) '' B) :
    Q.SameMorphism Q' := by
  obtain ⟨θ, H⟩ := exists_framedMatch K K'
  have hp : θ '' Q.points = Q'.points :=
    (congrArg (θ '' ·) h).trans ((H.image_points hB).trans h'.symm)
  have hd : ∀ Q : ColouredCobordism L N, Disjoint Q.points Q.graph.support := fun Q =>
    disjoint_left.2 fun w hw => (Q.point_mem w hw).1
  obtain ⟨Ψ, hs, hF, hc⟩ := H.exists_isotopy Q.finite_points (hd Q) (hp ▸ hd Q')
  rw [hp] at hs
  have HM := H.matchesGraph hs hF hc
  obtain ⟨T, hT⟩ := H.isMove hs hF fun w hw => hp.subset (mem_image_of_mem θ hw)
  obtain ⟨T₀, hT₀⟩ := H.exists_isMove₀
  obtain ⟨T₁, hT₁⟩ := H.exists_isMove₁
  have key : ∀ {A A'}, θ '' A = A' → (∀ w ∈ A', Ψ.toFun 1 w = w) → θ.trans (Ψ.diffeo 1) '' A = A' :=
    fun {A A'} h hA => (image_comp (Ψ.toFun 1) θ A).trans
      ((congrArg _ h).trans ((image_congr hA).trans (image_id' A')))
  have hb : θ.trans (Ψ.diffeo 1) '' boundaryPoints Q.space = boundaryPoints Q'.space :=
    key H.image_boundaryPoints fun w hw => Ψ.fixed_of_mem_boundary 1 (boundaryPoints_subset _ hw)
  have hp' : θ.trans (Ψ.diffeo 1) '' Q.points = Q'.points :=
    key hp fun w hw => Ψ.fixed 1 w (disjoint_left.1 hs (.inl hw))
  have hm : ∀ P : GGraph X x, copies P ⊆ posts P := by
    rintro P _ ⟨e, rfl⟩
    exact .inl (mem_iUnion.2 ⟨e, 1, by norm_num, rfl⟩)
  have ha : ∀ (P : GGraph X x) (A : Set P.space.W), basePoints P ∪ copies P ⊆ anchors P ∪ A :=
    fun P A => (union_subset_union_right _ (hm P)).trans
      (subset_union_left.trans subset_union_left)
  let f : Q.toXGraph.Iso Q'.toXGraph :=
    { toDiffeomorph := θ.trans (Ψ.diffeo 1)
      isPreserving := (isPreserving_diffeo Ψ 1).comp H.isPreserving
        ((Ψ.diffeo 1).mdifferentiable (by simp)) (θ.mdifferentiable (by simp))
      image_boundaryPoints := hb
      image_points := hp'
      arc := arcEquiv K K'
      coupon := couponEquiv K K'
      legs_eq := HM.legs_eq
      image_face := HM.image_face
      framing_eq := fun e p hp q hq h => HM.framing_eq e hp hq h
      mapClass_eq := exists_rep_of_isMove hX K K' (f := (θ.trans (Ψ.diffeo 1)).toHomeomorph)
        (hT₀.mono (subset_union_left.trans (ha _ _))) (hT₁.mono (subset_union_left.trans (ha _ _)))
        (hT.mono subset_union_left) HM.image_support
        ((image_union ..).trans (congrArg₂ (· ∪ ·) hb hp')) }
  obtain ⟨h₀, h₁⟩ := keepsElements_of_isMove hX K K' f (hT₀.mono (ha _ _)) (hT₁.mono (ha _ _)) hT
    (fun s z hz => H.toFun_apply₀ hs (.inl (.inl (mem_iUnion.2 ⟨s, z, hz, rfl⟩))) 1)
    fun s z hz => H.toFun_apply₁ hs (.inl (.inl (mem_iUnion.2 ⟨s, z, hz, rfl⟩))) 1
  refine sameMorphism_of_keepsElements K K' f (arcEquiv_part₀ K K') (arcEquiv_part₁ K K')
    (couponEquiv_part₀ K K') (couponEquiv_part₁ K K') (couponEquiv_junction K K')
    (fun m => ?_) (fun m => ?_) h₀ h₁
  · exact (K'.source_eq.1 m).trans ((H.toFun_apply₀ hs (.inr ⟨_, rfl⟩) 1).symm.trans
      (congrArg f.toDiffeomorph (K.source_eq.1 m).symm))
  · exact (K'.target_eq.1 m).trans ((H.toFun_apply₁ hs (.inr ⟨_, rfl⟩) 1).symm.trans
      (congrArg f.toDiffeomorph (K.target_eq.1 m).symm))

end Supplements.GraphHQFT
