/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Cores
import Canon.Lemmas.Supplements.GraphHQFT.Identity.CylinderPart
import Canon.Lemmas.Supplements.GraphHQFT.Identity.GluedMap
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Stubs

/-!
# The parts of a coloured cobordism with coupons in a collar

Coupons are inserted where the arcs of a coloured `G`-cobordism leave a collar of a surface.  Then
the graph consists of the graph of the cobordism, pushed off the collar, of the cylinder over the
surface, and of the new coupons.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.Collar.Push.exists_slide`: the complement of the
  graph slides along the lines of the collar.
* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.Beaded.follows_core`, `follows_stub`: the slide
  follows the arcs of both parts.
* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.Beaded.isPart_core`, `isPart_stub`: both graphs
  are carried along.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB Manifold
open FurtherTheorems.GraphHQFT (inward inward_mem)
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

variable {M N N' : ColouredSurface S φ} {P : ColouredCobordism N N'}

/-- An arc is a piece of the arc that it meets. -/
theorem ColouredCobordism.Refined.arc_eq {Γ : RibbonGraph P.space} (F : P.Refined Γ)
    {i : Fin Γ.arcs} {b : Fin P.graph.arcs} {p : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (h : Γ.arc i (1 / 2, 1 / 2, 1) = P.graph.arc b p) : F.map.arc i = b := by
  obtain ⟨q, hq⟩ := F.map.map_copyPoint i RibbonGraph.centre
  have h₁ : P.graph.arc (F.map.arc i) (q.1.1, q.1.2, 1) = P.graph.arc b p :=
    (congrArg Subtype.val hq).symm.trans ((F.coe_map _).trans h)
  by_contra hb
  exact (P.graph.arc_disjoint _ _ hb).ne_of_mem
    (mem_image_of_mem _ ⟨q.2.1, q.2.2, by norm_num⟩) (mem_image_of_mem _ hp) h₁

namespace ColouredSurface.EndIso

variable {o : Bool} {f : M.EndIso P.toColouredXGraph o} {T : M.marks → ℝ × ℝ → M.M}

/-- The complement of the graph with inserted coupons slides along the lines of a collar. -/
theorem Collar.Push.exists_slide {c : f.Collar T} (D : c.Push) {Γ : RibbonGraph P.space}
    (F : P.Refined Γ) (g : P.mapClass.Rep) : ∃ (h : F.toFiner.graph.mapClass.Rep)
      (H : GGraph.Slide F.map g h), ∀ s w, (H.toFun (s, w) : P.space.W) = D.slide (σ s, w) := by
  obtain ⟨h, hh⟩ := D.exists_glued F.support_subset g
  have key : ∀ {A : Set ↥Γ.supportᶜ} {u u' : C(↥Γ.supportᶜ, ↥P.graph.supportᶜ)} (_ : u = u')
      (hu : MapsTo u A _) (hu' : MapsTo u' A _),
      P.mapClass.comap u hu = P.mapClass.comap u' hu' := by
    rintro _ u _ rfl _ _
    rfl
  refine ⟨⟨h.1, h.2.trans ((key (ContinuousMap.ext fun w =>
    Subtype.ext (F.coe_map w).symm) _ _).trans F.mapClass_eq.symm)⟩, {
      toFun := ⟨fun p => ⟨D.slide (σ p.1, p.2), D.slide_notMem_support _ fun hw =>
        p.2.2 (F.support_subset hw)⟩, (D.continuous_slide.comp (by fun_prop)).subtype_mk _⟩
      apply_zero := fun w => Subtype.ext ?_
      apply_point := fun q s => Subtype.ext ((D.slide_of_mem_points _ q.2).trans (F.coe_map _).symm)
      map_eq := fun w => hh w _ ?_ }, fun _ _ => rfl⟩
  · show D.slide (σ 0, w) = _
    rw [unitInterval.symm_zero, D.slide_one, F.coe_map]
  · show D.slide (σ 1, w) = _
    rw [unitInterval.symm_one]

/-- The middles of the arcs are not in the collar. -/
theorem Collar.copy_notMem (c : f.Collar T) (b : Fin P.graph.arcs) :
    (P.graph.copy (.inl b) : P.space.W) ∉ range c.map := by
  rintro ⟨⟨t, m⟩, h⟩
  obtain ⟨a, -, -, h⟩ := c.exists_of_map_eq t m b (1 / 2, 1 / 2, 1)
    ⟨by norm_num, by norm_num, by norm_num⟩ h
  have h₁ := c.height_lt (halfLineCoord t)
  cases h₂ : (f.tip a).2 <;> simp only [h₂, inward, cond_false, cond_true] at h <;> linarith

variable {r : M.marks → ℝ} {hr : M.AreSizes fun a => 3 * r a} {c : f.Collar fun a => M.tile a (r a)}
  {A : Finset M.marks} (B : Beaded hr c A)

/-- The middles of the old arcs are kept. -/
theorem Beaded.height_half (b : Fin P.graph.arcs) : B.height b (1 / 2) = 1 / 2 := by
  have hi : ∀ e, inward e (1 / 2) = 1 / 2 := fun e => by cases e <;> norm_num [inward]
  by_cases h : ∀ a ∈ A, f.tip a ≠ (b, false)
  · exact B.height_of_notMem b false h _ (hi _).le
  push Not at h
  obtain ⟨a, ha, h⟩ := h
  have h₁ := B.height_of_mem a ha (1 / 2) (hi _).le
  rw [h, hi, c.coreHeight_of_ge le_rfl] at h₁
  exact h₁

variable {F : P.Refined B.graph}

/-- The coupons of `P` are known by their boxes. -/
theorem Beaded.old_eq (F : P.Refined B.graph) : F.old = B.old := by
  funext d
  by_contra h
  have hp : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  exact (B.graph.coupon_disjoint _ _ h).ne_of_mem (mem_image_of_mem _ hp) (mem_image_of_mem _ hp)
    ((F.coupon_old d hp).trans (congrFun (B.coupon_old d) _).symm)

variable {D : c.Push} {g : P.mapClass.Rep} {h : F.toFiner.graph.mapClass.Rep}
  {H : GGraph.Slide F.map g h} (hH : ∀ s w, (H.toFun (s, w) : P.space.W) = D.slide (σ s, w))

include hH in
/-- The slide does not move the middles of the arcs. -/
theorem Beaded.slide_copy (b : Fin P.graph.arcs) (s : I) :
    H.toFun (s, B.graph.copy (.inl (B.core b))) = P.graph.copy (.inl b) := by
  have h₁ : (B.graph.copy (.inl (B.core b)) : P.space.W) = P.graph.copy (.inl b) :=
    (B.arc_core b _).trans (congrArg (fun t => P.graph.arc b (1 / 2, t, 1)) (B.height_half b))
  refine Subtype.ext ((hH _ _).trans ?_)
  rw [h₁]
  exact D.slide_of_notMem _ _ (c.copy_notMem b)

/-- The rest of an arc of `P` is a piece of this arc. -/
theorem Beaded.map_core (F : P.Refined B.graph) (b : Fin P.graph.arcs) : F.map.arc (B.core b) = b :=
  F.arc_eq (B.core_mem (p := (1 / 2, 1 / 2, 1)) ⟨by norm_num, by norm_num, by norm_num⟩ b)
    (B.arc_core b _)

include hH in
/-- The slide takes the arcs of `P` to themselves. -/
theorem Beaded.follows_core :
    H.Follows (R := P.toColouredXGraph) (.refl P.toXGraph) g B.core where
  map_eq _ := rfl
  arc_eq := B.map_core F
  exists_eq b s := ⟨RibbonGraph.centre, (B.slide_copy hH b s).trans
    (congrArg (fun b => P.graph.copy (.inl b)) (B.map_core F b).symm)⟩
  apply_one b := B.slide_copy hH b 1

variable (hr' : M.AreSizes r) (hf : f.EndsIn fun a => M.tile a (r a)) {n : ℕ}
  (e : M.marks ≃ Fin n)

/-- A map in the class of `P` gives one in the class of the cylinder. -/
theorem exists_cylinderRep (g : P.mapClass.Rep) : ∃ g' : (M.cylinderGraph hr' e).mapClass.Rep,
    ∀ w, g'.1.1 w = g.1.1 ((f.cylinderMap hr' hf e).map w) := by
  let g' := BasedMap.HomotopyClass.Rep.comap (f.cylinderMap hr' hf e).map
    (fun w hw => (f.cylinderMap hr' hf e).map_mem ⟨w, hw⟩) g
  exact ⟨⟨g'.1, g'.2.trans ((comap_comap _ _ _ _ _).symm.trans (congrArg
    (BasedMap.HomotopyClass.comap (MarkedSurface.postProj hr' e) fun w hw =>
      MarkedSurface.postProj_mem hr' e w hw) f.comap_mapClass))⟩, fun _ => rfl⟩

variable {stub : Fin n → Fin B.graph.arcs} (hs : ∀ i p, B.graph.arc (stub i) p =
  P.graph.arc (f.tip (e.symm i)).1
    (p.1, fromTip (f.tip (e.symm i)).2 (c.height ∘ stubHeight) p.2.1, p.2.2))

include hs in
/-- The short arc at a marked point is a piece of the arc that ends there. -/
theorem Beaded.map_stub (F : P.Refined B.graph) (i : Fin n) :
    F.map.arc (stub i) = (f.tip (e.symm i)).1 :=
  F.arc_eq (stub_mem c (e.symm i) (p := (1 / 2, 1 / 2, 1)) ⟨by norm_num, by norm_num, by norm_num⟩)
    (hs i _)

include hs in
/-- The middle of the short arc at a marked point is in the collar. -/
theorem Beaded.copy_stub (i : Fin n) : (B.graph.copy (.inl (stub i)) : P.space.W) =
    c.map (halfLineMk (1 / 2), M.tile (e.symm i) (r (e.symm i)) (1 / 2, 1)) := by
  have hi : ∀ e, inward e (1 / 2) = 1 / 2 := fun e => by cases e <;> norm_num [inward]
  rw [map_tile c _ (by norm_num) (by norm_num) (by norm_num)]
  refine (hs i _).trans (congrArg (fun t => P.graph.arc _ (1 / 2, t, 1)) ?_)
  show inward _ (c.height (stubHeight (inward _ (1 / 2)))) = _
  rw [hi, stubHeight_of_le le_rfl]

include hH hs in
/-- The slide takes the short arcs to the ends of the arcs of `P`. -/
theorem Beaded.follows_stub {g' : (M.cylinderGraph hr' e).mapClass.Rep}
    (hg' : ∀ w, g'.1.1 w = g.1.1 ((f.cylinderMap hr' hf e).map w)) :
    H.Follows (f.cylinderMap hr' hf e) g' stub where
  map_eq := hg'
  arc_eq := B.map_stub e hs F
  exists_eq i s := by
    have h₁ : ((1 / 2, 1) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨t', -, h₂⟩ := D.slide_map (σ s) (halfLineMk (1 / 2))
      (M.tile (e.symm i) (r (e.symm i)) (1 / 2, 1))
    have h₃ := (hH s _).trans ((congrArg (fun w => D.slide (σ s, w)) (B.copy_stub e hs i)).trans
      (h₂.trans (c.map_square _ _ h₁ t')))
    let q : unitSquare := ⟨(1 / 2, inward (f.tip (e.symm i)).2 _), by norm_num,
      inward_mem (c.height_mem t')⟩
    have h₄ : H.toFun (s, B.graph.copy (.inl (stub i))) =
      P.graph.copyPoint (.inl (f.tip (e.symm i)).1) q := Subtype.ext h₃
    exact ⟨q, h₄.trans
      (congrArg (fun b => P.graph.copyPoint (.inl b) q) (B.map_stub e hs F i).symm)⟩
  apply_one i := by
    refine Subtype.ext ((hH 1 _).trans ((congrArg (fun w => D.slide (σ 1, w))
      (B.copy_stub e hs i)).trans ?_))
    rw [unitInterval.symm_one, D.slide_low _ _ ((halfLineCoord_mk_of_nonneg (by norm_num)).trans_le
      (by norm_num))]
    rfl

include hH in
/-- The graph of `P` is carried along by the push. -/
theorem Beaded.isPart_core (hA : ∀ a, a ∈ A) {j : P.space.W → P.space.W} (hj : j = D.toFun) :
    GGraph.IsPart (P := P.toXGraph) (Q := F.toFiner.graph) g h j B.core F.old := by
  subst hj
  refine ⟨fun d top => ?_, fun d p hp => (F.coupon_old d hp).trans (D.toFun_coupon d hp).symm,
    fun b p hp => B.exists_core_eq hr D hA b hp, fun w w' hw => ?_⟩
  · rw [B.old_eq F]
    exact B.legs_old d top
  · refine (H.map_eq w').trans (congrArg g.1.1 (Subtype.ext ((hH 1 w').trans ?_)))
    rw [unitInterval.symm_one, hw, D.slide_toFun]

variable {j : M.bare.cylinderCobordism.W → P.space.W}
  (hj : ∀ t m, j (M.bare.slice t m) = c.map (halfLineMk (inward o t), m))

include hH hj hs in
/-- The segments in the cylinder are carried along. -/
theorem Beaded.isPart_stub {g' : (M.cylinderGraph hr' e).mapClass.Rep}
    (hg' : ∀ w, g'.1.1 w = g.1.1 ((f.cylinderMap hr' hf e).map w))
    (coupon : Fin (M.cylinderGraph hr' e).graph.coupons → Fin B.graph.coupons) :
    GGraph.IsPart (P := (M.cylinderGraph hr' e).toXGraph) (Q := F.toFiner.graph) g' h j stub
      coupon := by
  refine ⟨fun d => d.elim0, fun d => d.elim0, fun i p hp => ?_, fun w w' hw => ?_⟩
  · obtain ⟨t, ht, h₁, h₂⟩ := exists_stub_eq e hr' hj i hp
    exact ⟨t, ht, (hs i p).trans h₁, h₂⟩
  · let q := pair (M := M.bare) w.1
    have h₁ : j w.1 = c.map (halfLineMk (inward o q.1), q.2) := hj q.1 q.2
    refine (H.map_eq w').trans ((congrArg g.1.1
      (Subtype.ext ((hH 1 w').trans ?_))).trans (hg' w).symm)
    have h₂ := inward_mem (e := o) q.1.2
    rw [unitInterval.symm_one, hw, h₁]
    exact D.slide_low _ _ ((halfLineCoord_mk_of_nonneg h₂.1).trans_le h₂.2)

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT

end
