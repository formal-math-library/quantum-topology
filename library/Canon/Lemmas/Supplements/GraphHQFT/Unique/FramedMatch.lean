/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Anchors
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Between

/-!
# Composites of the same coloured cobordisms match with their framing

Two coloured cobordisms are composed of the same two.  A diffeomorphism carries the framed arcs of
the one to those of the other, with the parts of the middle lines of inserted coupons between them.

## Main definitions

* `Supplements.GraphHQFT.FramedMatch`: what the diffeomorphism is to satisfy.

## Main results

* `Supplements.GraphHQFT.exists_framedMatch`: the diffeomorphism.
-/

open Set Topology Filter Function Manifold HQFT Clasper CategoryTheory MonoidalCategory TensorCat
open FurtherTheory.GraphHQFT
open scoped unitInterval Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- An isotopy that fixes the graph, the points above the middles of its strata and the base points
off the graph fixes the points of a part that are to be fixed. -/
theorem apply_anchor {P Q : GGraph X x} {g : P.mapClass.Rep} {h : Q.mapClass.Rep}
    {j : P.space.W → Q.space.W} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
    {coupon : Fin P.graph.coupons → Fin Q.graph.coupons} (F : GGraph.IsPart g h j arc coupon)
    (hs : j '' P.graph.support ⊆ Q.graph.support) {E : Set Q.space.W} (hE : j '' basePoints P ⊆ E)
    {D : SupportedIsotopy (𝓡∂ (2 + 1)) Q.space.W} (hDO : D.support ⊆ (E \ Q.graph.support)ᶜ)
    (hDs : ∀ u, ∀ w ∈ Q.graph.support, D.toFun u w = w) (hDm : ∀ u e, ∀ z ∈ Icc (0 : ℝ) 1,
      D.toFun u (Q.graph.rise e (1 / 2, 1 / 2) z) = Q.graph.rise e (1 / 2, 1 / 2) z)
    (u : ℝ) {w : P.space.W} (hw : w ∈ anchors P) : D.toFun u (j w) = j w := by
  obtain (hw | hw | hw) | hw := hw
  · by_cases h : j w ∈ Q.graph.support
    · exact hDs u _ h
    · exact D.fixed u _ fun h' => hDO h' ⟨hE ⟨w, hw, rfl⟩, h⟩
  · obtain ⟨s, z, hz, rfl⟩ := mem_iUnion.1 hw
    rw [← F.rise_mid s ⟨by linarith [hz.1], hz.2⟩]
    exact hDm u _ z hz
  · exact hDs u _ (hs ⟨w, .inl hw, rfl⟩)
  · exact hDs u _ (hs ⟨w, hw.1, rfl⟩)

/-- The direction in which a coupon of a part is thickened is kept. -/
theorem sameRay_coupon {P Q Q' : GGraph X x} {g g' : P.mapClass.Rep} {h : Q.mapClass.Rep}
    {h' : Q'.mapClass.Rep} {j : P.space.W → Q.space.W} {j' : P.space.W → Q'.space.W}
    {arc : Fin P.graph.arcs → Fin Q.graph.arcs} {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}
    {arc' : Fin P.graph.arcs → Fin Q'.graph.arcs}
    {coupon' : Fin P.graph.coupons → Fin Q'.graph.coupons} (F : GGraph.IsPart g h j arc coupon)
    (F' : GGraph.IsPart g' h' j' arc' coupon')
    {Ψ : Q.space.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q'.space.W}
    {D : SupportedIsotopy (𝓡∂ (2 + 1)) Q.space.W} {D' : SupportedIsotopy (𝓡∂ (2 + 1)) Q'.space.W}
    {c : Fin P.graph.coupons} (hΨ : ∀ w ∈ P.graph.coupon c '' box, Ψ (j w) = j' w)
    {p : ℝ × ℝ} (hp : p ∈ P.graph.face (.inr c))
    (hD : ∀ w ∈ Q.graph.support, D.toFun 1 w = w) (hD' : ∀ w ∈ Q'.graph.support, D'.toFun 1 w = w)
    (hv : SameRay ℝ (velocity (Q.graph.rise (.inr (coupon c)) p))
      (velocity fun z => D.toFun 1 (Q.graph.rise (.inr (coupon c)) p z)))
    (hv' : SameRay ℝ (velocity (Q'.graph.rise (.inr (coupon' c)) p))
      (velocity fun z => D'.toFun 1 (Q'.graph.rise (.inr (coupon' c)) p z))) :
    SameRay ℝ (velocity fun z => between D Ψ D' (Q.graph.rise (.inr (coupon c)) p z))
      (velocity (Q'.graph.rise (.inr (coupon' c)) p)) := by
  refine sameRay_between ?_ (Q.graph.mdifferentiableAt_rise _ hp)
    (Q'.graph.mdifferentiableAt_rise _ hp)
    (Q'.graph.velocity_rise_ne_zero _ hp) ?_ ?_ hv hv'
  · filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with z hz
    have hz : (p.1, p.2, z) ∈ box := ⟨hp.1, hp.2, hz⟩
    exact (congrArg Ψ (F.2.1 c hz)).trans ((hΨ _ ⟨_, hz, rfl⟩).trans (F'.2.1 c hz).symm)
  · exact hD _ (.inl (mem_iUnion.2 ⟨_, (p.1, p.2, 0), ⟨hp.1, hp.2, rfl⟩, rfl⟩))
  · exact hD' _ (.inl (mem_iUnion.2 ⟨_, (p.1, p.2, 0), ⟨hp.1, hp.2, rfl⟩, rfl⟩))

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q Q' : ColouredCobordism L N}

theorem finite_bothPoints (K : P.Composite R Q) : (bothPoints K).Finite := by
  have h : ∀ W : HQFT.Cobordism.{0} 2, (boundaryPoints W).Finite := fun W =>
    ((HQFTExterior.finite_basepoints W.base₀).image _).union
      ((HQFTExterior.finite_basepoints W.base₁).image _)
  exact (((h _).union P.finite_points).image _).union
    (((h _).union R.finite_points).image _)

/-- The diffeomorphism `θ` matches two composites of the same coloured cobordisms: it carries the
framed arcs, with the parts of the middle lines of inserted coupons between them, and the framing of
the coupons, and it arises from the identity of both parts by homotopies that keep off the
graphs. -/
structure FramedMatch (K : P.Composite R Q) (K' : P.Composite R Q')
    (θ : Q.space.W ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q'.space.W) : Prop where
  isPreserving : Q.space.orientation.IsPreserving Q'.space.orientation θ
  carries : ∀ w, CarriesAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (threading Q.graph (inserted K))
    (threading Q'.graph (inserted K')) θ w
  exists_isMove₀ : ∃ T, IsMove P.graph.support (bothGraphs K')
    (anchors P.toXGraph ∪ range P.space.incl₀) K'.j₀ (θ ∘ K.j₀) T
  exists_isMove₁ : ∃ T, IsMove R.graph.support (bothGraphs K')
    (anchors R.toXGraph ∪ range R.space.incl₁) K'.j₁ (θ ∘ K.j₁) T
  sameRay₀ : ∀ c, ∀ p ∈ P.graph.face (.inr c), SameRay ℝ
    (velocity fun z => θ (Q.graph.rise (.inr (K.part₀.coupon c)) p z))
    (velocity (Q'.graph.rise (.inr (K'.part₀.coupon c)) p))
  sameRay₁ : ∀ c, ∀ p ∈ R.graph.face (.inr c), SameRay ℝ
    (velocity fun z => θ (Q.graph.rise (.inr (K.part₁.coupon c)) p z))
    (velocity (Q'.graph.rise (.inr (K'.part₁.coupon c)) p))
  mem_range : ∀ w ∈ R.graph.support, θ (K.j₁ w) ∈ Q'.graph.support → θ (K.j₁ w) ∈ range K'.j₁

/-- **Two composites of the same coloured cobordisms match with their framing.** -/
theorem exists_framedMatch (K : P.Composite R Q) (K' : P.Composite R Q') :
    ∃ θ, FramedMatch K K' θ := by
  obtain ⟨Ψ, T₀, T₁, ho, hk₀, hk₁, hΨ₀, hΨ₁⟩ := exists_partsMatch K K'
    (A₀ := core P.toXGraph ∪ range P.space.incl₀) (A₁ := core R.toXGraph ∪ range R.space.incl₁)
    ((isClosed_core _).union P.space.isClosedEmbedding₀.isClosed_range)
    ((isClosed_core _).union R.space.isClosedEmbedding₁.isClosed_range)
    (fun y h => h.elim
      (fun h => core_notMem_boundary _ h (P.space.range_union.subset (.inr ⟨y, rfl⟩)))
      fun h => disjoint_left.1 P.space.disjoint_range h ⟨y, rfl⟩)
    (fun y h => h.elim
      (fun h => core_notMem_boundary _ h (R.space.range_union.subset (.inl ⟨y, rfl⟩)))
      fun h => disjoint_right.1 R.space.disjoint_range h ⟨y, rfl⟩)
  have hO : ∀ {Q : ColouredCobordism L N} (K : P.Composite R Q),
      IsOpen (bothPoints K \ Q.graph.support)ᶜ := fun K =>
    ((finite_bothPoints K).subset sdiff_subset).isClosed.isOpen_compl
  obtain ⟨D, hDO, hDs, hDm, hDc, hD₀, hD₁⟩ := exists_straightParts K (hO K) fun w hw h => h.2 hw
  obtain ⟨D', hDO', hDs', hDm', hDc', hD₀', hD₁'⟩ := exists_straightParts K' (hO K')
    fun w hw h => h.2 hw
  have hsq : ∀ (P : GGraph X x) c, P.graph.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) ⊆ core P :=
    fun P c => subset_union_of_subset_right (subset_iUnion_of_subset c
      (image_mono RibbonGraph.square_subset)) _
  have hs₀ : ∀ t, ∀ w ∉ P.graph.support, T₀ (t, w) ∉ P.graph.support := fun t w =>
    hk₀.notMem_support (fun c => subset_union_of_subset_left (subset_union_of_subset_left
      (hsq P.toXGraph c) _) _) t
  have hs₁ : ∀ t, ∀ w ∉ R.graph.support, T₁ (t, w) ∉ R.graph.support := fun t w =>
    hk₁.notMem_support (fun c => subset_union_of_subset_left (subset_union_of_subset_left
      (hsq R.toXGraph c) _) _) t
  have hΨB : ∀ w, Ψ w ∈ bothGraphs K' → w ∈ bothGraphs K := fun w h => by
    rcases (K.range_union.symm ▸ mem_univ w : w ∈ range K.j₀ ∪ range K.j₁) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · have h' := (mem_bothGraphs_iff₀ K' _).1 (mem_of_eq_of_mem (hΨ₀ w).symm h)
      exact (mem_bothGraphs_iff₀ K w).2 (not_not.1 fun hw => hs₀ 1 w hw h')
    · have h' := (mem_bothGraphs_iff₁ K' _).1 (mem_of_eq_of_mem (hΨ₁ w).symm h)
      exact (mem_bothGraphs_iff₁ K w).2 (not_not.1 fun hw => hs₁ 1 w hw h')
  refine ⟨between D Ψ D', isPreserving_between ho, fun w => ?_, ?_, ?_, fun c p hp => ?_,
    fun c p hp => ?_, fun w hw h => ?_⟩
  · rcases (K.range_union.symm ▸ mem_univ _ : D.toFun 1 w ∈ range K.j₀ ∪ range K.j₁) with h | h
    · exact carriesAt_between hk₀ (K.contMDiff₀.mdifferentiable (by simp))
        (K'.contMDiff₀.mdifferentiable (by simp)) hΨ₀ hD₀ hD₀' h
    · exact carriesAt_between hk₁ (K.contMDiff₁.mdifferentiable (by simp))
        (K'.contMDiff₁.mdifferentiable (by simp)) hΨ₁ hD₁ hD₁' h
  · refine exists_isMove_between K.contMDiff₀.continuous K'.contMDiff₀.continuous hk₀ hΨ₀ hs₀
      (fun w => (mem_bothGraphs_iff₀ K w).1) (fun w => (mem_bothGraphs_iff₀ K' w).1) hΨB
      (fun u w hw => hDs u w (bothGraphs_subset K hw))
      (fun u w hw => hDs' u w (bothGraphs_subset K' hw))
      (union_subset ((anchors_subset _).trans (union_subset (subset_union_left.trans
        subset_union_left) ?_)) (subset_union_right.trans subset_union_left))
      (fun u w hw => hw.elim (apply_anchor K.part₀.isPart (image_support_subset₀ K)
        subset_union_left hDO hDs hDm u) fun ⟨y, hy⟩ => hy ▸ D.fixed_of_mem_boundary u ?_)
      (fun u w hw => hw.elim (apply_anchor K'.part₀.isPart (image_support_subset₀ K')
        subset_union_left hDO' hDs' hDm' u) fun ⟨y, hy⟩ => hy ▸ D'.fixed_of_mem_boundary u ?_)
    · exact P.space.range_union.symm.subset.trans
        (union_subset_union_left _ subset_union_right)
    · exact Q.space.range_union.subset (.inl ⟨_, (K.incl₀_comp y).symm⟩)
    · exact Q'.space.range_union.subset (.inl ⟨_, (K'.incl₀_comp y).symm⟩)
  · refine exists_isMove_between K.contMDiff₁.continuous K'.contMDiff₁.continuous hk₁ hΨ₁ hs₁
      (fun w => (mem_bothGraphs_iff₁ K w).1) (fun w => (mem_bothGraphs_iff₁ K' w).1) hΨB
      (fun u w hw => hDs u w (bothGraphs_subset K hw))
      (fun u w hw => hDs' u w (bothGraphs_subset K' hw))
      (union_subset ((anchors_subset _).trans (union_subset (subset_union_left.trans
        subset_union_left) ?_)) (subset_union_right.trans subset_union_left))
      (fun u w hw => hw.elim (apply_anchor K.part₁.isPart (image_support_subset₁ K)
        subset_union_right hDO hDs hDm u) fun ⟨y, hy⟩ => hy ▸ D.fixed_of_mem_boundary u ?_)
      (fun u w hw => hw.elim (apply_anchor K'.part₁.isPart (image_support_subset₁ K')
        subset_union_right hDO' hDs' hDm' u) fun ⟨y, hy⟩ => hy ▸ D'.fixed_of_mem_boundary u ?_)
    · exact R.space.range_union.symm.subset.trans
        (union_subset subset_union_right (subset_union_right.trans subset_union_left))
    · exact Q.space.range_union.subset (.inr ⟨_, (K.incl₁_comp y).symm⟩)
    · exact Q'.space.range_union.subset (.inr ⟨_, (K'.incl₁_comp y).symm⟩)
  · exact sameRay_coupon K.part₀.isPart K'.part₀.isPart (fun w hw => (hΨ₀ w).trans (congrArg K'.j₀
      (hk₀.fixed 1 w (.inl (.inl (.inr (mem_iUnion.2 ⟨c, hw⟩))))))) hp (hDs 1) (hDs' 1)
      (hDc _ p hp) (hDc' _ p hp)
  · exact sameRay_coupon K.part₁.isPart K'.part₁.isPart (fun w hw => (hΨ₁ w).trans (congrArg K'.j₁
      (hk₁.fixed 1 w (.inl (.inl (.inr (mem_iUnion.2 ⟨c, hw⟩))))))) hp (hDs 1) (hDs' 1)
      (hDc _ p hp) (hDc' _ p hp)
  · have h₁ : D.toFun 1 (K.j₁ w) = K.j₁ w := hDs 1 _ (image_support_subset₁ K ⟨w, hw, rfl⟩)
    have h₂ : D'.toFun 1 (between D Ψ D' (K.j₁ w)) = Ψ (D.toFun 1 (K.j₁ w)) := D'.right_inv 1 _
    exact ⟨T₁ (1, w), (hΨ₁ w).symm.trans ((congrArg Ψ h₁).symm.trans
      (h₂.symm.trans (hDs' 1 _ h)))⟩

end Supplements.GraphHQFT
