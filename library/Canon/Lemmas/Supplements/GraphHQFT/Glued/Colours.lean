/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Colours

/-!
# The colours of the arcs of a glued graph

The arcs of a `G`-graph are those of two coloured ones that are parts of it.  Then its arcs have
colours that restrict to those of both parts.

## Main definitions

* `Supplements.GraphHQFT.Restricts`: the colours of a graph restrict to those of a part.

## Main results

* `Supplements.GraphHQFT.exists_restricts`: the colours of the arcs of a glued graph.
-/

open CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}

section Arcs

variable {P Q : GGraph X x}

/-- The precolouring `v` of `Q` **restricts** to the precolouring `u` of `P`, whose arcs are mapped
to arcs of `Q`: if tracks `γ'` and `γ` of an arc differ by the element `a`, then the colour of `γ'`
is `T_a u_γ`. -/
structure Restricts (v : Precolouring S φ Q) (u : Precolouring S φ P) (h : Q.mapClass.Rep)
    (g : P.mapClass.Rep) (arc : Fin P.graph.arcs → Fin Q.graph.arcs) where
  /-- The isomorphism of the colours. -/
  iso {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) {p : P.Point}
    {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (hr : r' = arc r) (a : G)
    (ha : GGraph.DiffersBy φ h g γ' γ a) : v.colour γ' ≅ (S.action.F a).obj (u.colour γ)
  iso_left {q q' : Q.Point} {r' : Fin Q.graph.arcs} (β : Q.Detour q' q) (γ' : Q.Track q (.inl r'))
    (γ'' : Q.Track q' (.inl r')) (hγ : β.trans γ' = γ'') {p : P.Point} {r : Fin P.graph.arcs}
    (γ : P.Track p (.inl r)) (hr : r' = arc r) {a b c : G} (hb : GGraph.elem φ β = b) (ha hc)
    (h : b * a = c) :
    S.action.compIso h (v.iso β γ' γ'' hγ b hb) (iso γ' γ hr a ha) = iso γ'' γ hr c hc
  iso_right {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) {p p' : P.Point}
    {r : Fin P.graph.arcs} (β : P.Detour p' p) (γ : P.Track p (.inl r)) (γ'' : P.Track p' (.inl r))
    (hγ : β.trans γ = γ'') (hr : r' = arc r) {a b c : G} (hb : GGraph.elem φ β = b) (ha hc)
    (h : a * b = c) :
    S.action.compIso h (iso γ' γ'' hr a ha) (u.iso β γ γ'' hγ b hb) = iso γ' γ hr c hc

end Arcs

section Frames

variable {P Q : MappedGraph X x} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
  (hm : ∀ r, Q.map (Q.graph.copy (.inl (arc r))) = P.map (P.graph.copy (.inl r)))
  {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))} {U : Fin P.graph.arcs → C}
  {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U' : Fin Q.graph.arcs → C}
  (hτ : ∀ r, τ' (arc r) = (τ r).cast rfl (hm r)) (κ : ∀ r, U' (arc r) ≅ U r)
  {u : Precolouring S φ P.toGGraph} {v : Precolouring S φ Q.toGGraph} (f : u.Frame τ U)
  (f' : v.Frame τ' U')

include hτ in
theorem mul_quot_frame {q : Q.Point} {p : P.Point} {r : Fin P.graph.arcs}
    {γ' : Q.Track q (.inl (arc r))} {γ : P.Track p (.inl r)} {a : G}
    (ha : MappedGraph.DiffersBy φ γ' γ a) :
    a * quot φ (MappedGraph.image γ) (τ r) = quot φ (MappedGraph.image γ') (τ' (arc r)) := by
  rw [ha.mul_quot (hm r), hτ]

/-- The comparison of the colours along corresponding tracks. -/
def frameIso {q : Q.Point} {p : P.Point} {r : Fin P.graph.arcs} (γ' : Q.Track q (.inl (arc r)))
    (γ : P.Track p (.inl r)) (a : G) (ha : MappedGraph.DiffersBy φ γ' γ a) :
    v.colour γ' ≅ (S.action.F a).obj (u.colour γ) :=
  S.action.rightDivIso (mul_quot_frame hm hτ ha)
    (transIso (Functor.leftUnitor _) (F' := 𝟭 C) (f'.iso γ' _ rfl) (κ r)) (f.iso γ _ rfl)

theorem compIso_frameIso {q : Q.Point} {p : P.Point} {r : Fin P.graph.arcs}
    (γ' : Q.Track q (.inl (arc r))) (γ : P.Track p (.inl r)) (a : G)
    (ha : MappedGraph.DiffersBy φ γ' γ a) (h) :
    S.action.compIso h (frameIso hm hτ κ f f' γ' γ a ha) (f.iso γ _ rfl) =
      transIso (Functor.leftUnitor _) (F' := 𝟭 C) (f'.iso γ' _ rfl) (κ r) :=
  S.action.compIso_rightDivIso _ _ _

/-- Precolourings with the same colours along systems of tracks restrict to each other. -/
def Restricts.ofFrames : Restricts v u Q.rep P.rep arc where
  iso γ' _ _ γ hr a ha := by
    subst hr
    exact frameIso hm hτ κ f f' γ' γ a ha
  iso_left {q q' r'} β γ' γ'' hγ p r γ hr a b c hb ha hc h := by
    subst hr h
    have h₁ := mul_quot_frame hm hτ ha
    have h₂ := mul_quot_frame hm hτ hc
    refine S.action.compIso_left_inj h₂ (f.iso γ _ rfl) ?_
    rw [compIso_frameIso, S.action.compIso_assoc _ _ _ rfl h₂ h₁ (by rw [← h₁, ← mul_assoc, h₂]),
      compIso_frameIso, S.action.compIso_transIso, f'.compIso_iso]
  iso_right {q r'} γ' {p p' r} β γ γ'' hγ hr a b c hb ha hc h := by
    subst hr h
    have h₁ : b * quot φ (MappedGraph.image γ) (τ r) = quot φ (MappedGraph.image γ'') (τ r) := by
      rw [← hb, MappedGraph.elem_mul_quot, hγ]
    have h₂ := mul_quot_frame hm hτ hc
    refine S.action.compIso_left_inj h₂ (f.iso γ _ rfl) ?_
    rw [compIso_frameIso, S.action.compIso_assoc _ _ _ rfl h₂ h₁ (by rw [← h₁, ← mul_assoc, h₂]),
      f.compIso_iso _ _ _ _ _ _ _ _ _ rfl, compIso_frameIso]

end Frames

section Exists

variable {P Q : MappedGraph X x} {j : P.space.W → Q.space.W}
  {arc : Fin P.graph.arcs → Fin Q.graph.arcs} {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}

section

variable (F : GGraph.IsPart P.rep Q.rep j arc coupon)

include F

/-- The meridians of an arc and of its image have the same image in the target. -/
theorem map_meridian (r : Fin P.graph.arcs) (s : unitInterval) :
    Q.map (Q.graph.meridian (arc r) s) = P.map (P.graph.meridian r s) := by
  obtain ⟨t, -, ht, rfl | ⟨e, -, -, he, -⟩⟩ := F.2.2.1 r _ (RibbonGraph.meridian_mem_box s)
  · exact F.2.2.2 _ _ ht
  · cases e <;> norm_num [level, abs_lt] at he

/-- The middles of an arc and of its image have the same image in the target. -/
theorem map_copy (r : Fin P.graph.arcs) :
    Q.map (Q.graph.copy (.inl (arc r))) = P.map (P.graph.copy (.inl r)) := by
  simpa using map_meridian F r 0

/-- Corresponding tracks in the target give the same degrees. -/
theorem imageDegree_cast (r : Fin P.graph.arcs)
    (τ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))) :
    MappedGraph.imageDegree φ (τ.cast rfl (map_copy F r)) = MappedGraph.imageDegree φ τ :=
  (congrArg (quot φ · _) (cast_trans _ _ _ ((P.graph.meridian r).map P.map.continuous)
    ((Q.graph.meridian (arc r)).map Q.map.continuous) (map_meridian F r))).trans
      (quot_cast (map_copy F r) _ _)

/-- The colour of a track has the degree of the corresponding track in the target. -/
theorem component_cast (u : Precolouring S φ P.toGGraph) {r : Fin P.graph.arcs} {p : P.Point}
    (t : P.Track p (.inl r)) : S.grading.component
      (MappedGraph.imageDegree φ ((MappedGraph.image t).cast rfl (map_copy F r))) (u.colour t) := by
  rw [imageDegree_cast F, MappedGraph.imageDegree_image]
  exact u.colour_mem _

end

/-- **The colours of the arcs** of a graph whose arcs are those of two parts. -/
theorem exists_restricts {R : MappedGraph X x} {j' : R.space.W → Q.space.W}
    {arc' : Fin R.graph.arcs → Fin Q.graph.arcs}
    {coupon' : Fin R.graph.coupons → Fin Q.graph.coupons}
    (F : GGraph.IsPart P.rep Q.rep j arc coupon) (F' : GGraph.IsPart R.rep Q.rep j' arc' coupon')
    (ha : Function.Bijective (Sum.elim arc arc')) (u : Precolouring S φ P.toGGraph)
    (u' : Precolouring S φ R.toGGraph) :
    ∃ v : Precolouring S φ Q.toGGraph, Nonempty (Restricts v u Q.rep P.rep arc) ∧
      Nonempty (Restricts v u' Q.rep R.rep arc') := by
  choose p t using fun r => P.exists_track (.inl r)
  replace t := fun r => (t r).some
  choose p' t' using fun r => R.exists_track (.inl r)
  replace t' := fun r => (t' r).some
  let A (r : Fin Q.graph.arcs) : Type _ := {a : Path.Homotopic.Quotient x
    (Q.map (Q.graph.copy (.inl r))) × C // S.grading.component (MappedGraph.imageDegree φ a.1) a.2}
  let e := Equiv.ofBijective _ ha
  let D : ∀ r, A r := Equiv.piCongrLeft A e fun
    | .inl r => ⟨((MappedGraph.image (t r)).cast rfl (map_copy F r), u.colour (t r)),
        component_cast F u (t r)⟩
    | .inr r => ⟨((MappedGraph.image (t' r)).cast rfl (map_copy F' r), u'.colour (t' r)),
        component_cast F' u' (t' r)⟩
  have h (r) : D (arc r) = _ := Equiv.piCongrLeft_apply_apply A e _ (.inl r)
  have h' (r) : D (arc' r) = _ := Equiv.piCongrLeft_apply_apply A e _ (.inr r)
  have f := Precolouring.frameOfSystem φ S (fun r => (D r).1.1) (fun r => (D r).1.2)
    fun r => (D r).2
  exact ⟨_, ⟨.ofFrames (map_copy F) (fun r => congrArg (·.1.1) (h r))
    (fun r => eqToIso (congrArg (·.1.2) (h r))) (u.frameOfTracks t) f⟩,
    ⟨.ofFrames (map_copy F') (fun r => congrArg (·.1.1) (h' r))
    (fun r => eqToIso (congrArg (·.1.2) (h' r))) (u'.frameOfTracks t') f⟩⟩

end Exists

end Supplements.GraphHQFT

end
