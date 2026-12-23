/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Unique
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.UnionUnique
import Canon.Lemmas.Supplements.GraphHQFT.Union.Tracks

/-!
# Ends of a union

If coloured `G`-graphs make up a larger one, then the unions of their ends are its ends.

## Main results

* `Supplements.GraphHQFT.exists_endIso`: the end of a union of a family.
* `Supplements.GraphHQFT.exists_endIso_pair`: the end of a union of two.
-/

open Set Function Filter Topology HQFT RibbonGraphB CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT
open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The class of maps of a surface is determined by the restrictions to complementary parts. -/
theorem eq_mapClass_of_parts {M N L : MarkedSurface X x} {U V : Set L.M} (i : M.IsoOnto L U)
    (j : N.IsoOnto L V) (hU : IsCompl U V)
    {c : BasedMap.HomotopyClass X x ↥L.marksᶜ (Subtype.val ⁻¹' L.basepoints)}
    (hi : c.comap i.offMarks (fun m hm => (i.mem_basepoints m.1).2 hm) = M.mapClass)
    (hj : c.comap j.offMarks (fun m hm => (j.mem_basepoints m.1).2 hm) = N.mapClass) :
    c = L.mapClass := by
  let L' : MarkedSurface X x := { L with mapClass := c }
  let i' : M.IsoOnto L' U := { i with mapClass_comp := hi }
  let j' : N.IsoOnto L' V := { j with mapClass_comp := hj }
  exact (i'.sumElim j' hU).symm.mapClass_comp.symm.trans (i.sumElim j hU).symm.mapClass_comp

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {o : Bool}

section Part

variable {P Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
  (F : P.Part Q h j) (hj : IsInclusion j) {N L : ColouredSurface S φ} {U : Set L.M}
  (e : N.IsoOnto L U) (r : N.EndIso P o) (D : EndMap L.toPointedClosedManifold Q.space o)
  (hD : ∀ m, D.toFun (e.toFun m) = j (r.toFun m))

include hj in
/-- The line along the framing through the end of an arc. -/
theorem rise_arc (a : N.marks) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Q.graph.rise (.inl (F.arc (r.tip a).1)) (1 / 2, level (r.tip a).2) z =
      j (P.graph.rise (.inl (r.tip a).1) (1 / 2, level (r.tip a).2) z) :=
  (embeddingOfPart F hj).arc_eq _ _ ⟨by norm_num, RibbonGraph.level_mem _, hz⟩

include hj hD in
/-- The direction of a marked point is that of the framing of the arc there. -/
theorem sameRay_direction (a : N.marks) : SameRay ℝ
    (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) D.toFun (e.mark a : L.M) (L.direction (e.mark a)).someVector)
    (velocity (Q.graph.rise (.inl (F.arc (r.tip a).1)) (1 / 2, level (r.tip a).2))) := by
  let c : ℝ → P.space.W := P.graph.rise (.inl (r.tip a).1) (1 / 2, level (r.tip a).2)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) r.toFun (a : N.M)
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) e.toFun (a : N.M)
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) D.toFun (e.toFun a)
  let E : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (r.toFun a)
  have h₁ : E (velocity c) = velocity
      (Q.graph.rise (.inl (F.arc (r.tip a).1)) (1 / 2, level (r.tip a).2)) := by
    have h₁ := hj.mfderiv_velocity (c := c) (P.graph.velocity_end_ne_zero (r.tip_notMem a))
    rw [show c 0 = r.toFun a from (r.apply_mark a).symm] at h₁
    exact h₁.trans (velocity_congr fun z hz => (rise_arc F hj r a hz).symm)
  have h₂ : J.comp B = E.comp A := by
    have h₁ := mfderiv_comp (a : N.M) (hj.isLocalDiffeomorph.mdifferentiable (by simp) _)
      (r.contMDiff.mdifferentiable (by simp) (a : N.M))
    have h₂ := mfderiv_comp (a : N.M) (D.contMDiff.mdifferentiable (by simp) _)
      (e.isLocalDiffeomorph.mdifferentiable (by simp) (a : N.M))
    rw [show D.toFun ∘ e.toFun = j ∘ r.toFun from funext hD] at h₂
    exact h₂.symm.trans h₁
  have hE : Function.Injective E := by
    have := hj.isLocalDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) (r.toFun a)
    rw [show E = _ from this.symm]
    exact (hj.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (r.toFun a)).injective
  have h₃ : J (B (N.direction a).someVector) = E (A (N.direction a).someVector) :=
    congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) =>
      A (N.direction a).someVector) h₂
  refine SameRay.trans (y := E (A (N.direction a).someVector))
    (h₃ ▸ (e.direction_eq a).symm.map J.toLinearMap) (h₁ ▸ (r.direction_eq a).map E.toLinearMap)
      fun h₀ => absurd (r.injective_mfderiv _ ((hE (h₀.trans (map_zero E).symm)).trans
        (map_zero A).symm)) (N.direction a).someVector_ne_zero

end Part

section Union

variable {Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {L : ColouredSurface S φ}
  {P : Bool → ColouredXGraph S φ} {j : ∀ b, (P b).space.W → Q.space.W}
  (F : ∀ b, (P b).Part Q h (j b)) (hj : ∀ b, IsInclusion (j b))
  {N : Bool → ColouredSurface S φ} {U : Bool → Set L.M} (e : ∀ b, (N b).IsoOnto L (U b))
  (r : ∀ b, (N b).EndIso (P b) o) {D : L.M → Q.space.W}
  (hD : ∀ b m, D ((e b).toFun m) = j b ((r b).toFun m))

/-- The isomorphism of colours for a marked point of the union. -/
def endIsoAt (y : Σ b, (N b).marks) {c : L.marks} (hc : (e y.1).mark y.2 = c) {p : L.Point}
    {γ : L.Track p c} {q : Q.Point} {b : Fin Q.graph.arcs}
    (hb : b = (F y.1).arc ((r y.1).tip y.2).1) {τ : Q.Track q (.inl b)}
    (H : MarkedSurface.MapsTrack D γ τ) (t : Σ p₀, (N y.1).Track p₀ y.2) :
    L.colour γ ≅ Q.colouring.colour τ := by
  subst hc
  exact endIso (F y.1) (hj y.1) (e y.1) (r y.1) (hD y.1) hb H t.2

theorem endIsoAt_comp (y : Σ b, (N b).marks) {c : L.marks} (hc : (e y.1).mark y.2 = c)
    {p : L.Point} {γ γ' : L.Track p c} {q : Q.Point} {b : Fin Q.graph.arcs}
    (hb : b = (F y.1).arc ((r y.1).tip y.2).1) {τ τ' : Q.Track q (.inl b)}
    (H : MarkedSurface.MapsTrack D γ τ) (H' : MarkedSurface.MapsTrack D γ' τ')
    (t : Σ p₀, (N y.1).Track p₀ y.2) (β : L.Loop p) (β' : Q.Detour q q) (hγ : γ.comp β = γ')
    (hτ : β'.trans τ = τ') (g : G) (hg : MarkedSurface.elem φ β = g)
    (hg' : GGraph.elem φ β' = g) :
    endIsoAt F hj e r hD y hc hb H' t ≪≫ Q.colouring.iso β' τ τ' hτ g hg' =
      L.iso β γ γ' hγ g hg ≪≫ (S.action.F g).mapIso (endIsoAt F hj e r hD y hc hb H t) := by
  subst hc
  exact endIso_comp (F y.1) (hj y.1) (e y.1) (r y.1) (hD y.1) hb H H' t.2 β β' hγ hτ g hg hg'

end Union

/-- **The ends of a union** are the unions of the ends. -/
theorem exists_endIso {Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {L : ColouredSurface S φ}
    {P : Bool → ColouredXGraph S φ} {j : ∀ b, (P b).space.W → Q.space.W}
    (F : ∀ b, (P b).Part Q h (j b)) (hj : ∀ b, IsInclusion (j b))
    (hs : ∀ b w, j b w ∈ Q.graph.support ↔ w ∈ (P b).graph.support)
    {N : Bool → ColouredSurface S φ} {U : Bool → Set L.M} (e : ∀ b, (N b).IsoOnto L (U b))
    (hU : IsCompl (U false) (U true)) (r : ∀ b, (N b).EndIso (P b) o)
    (D : EndMap L.toPointedClosedManifold Q.space o)
    (hD : ∀ b m, D.toFun ((e b).toFun m) = j b ((r b).toFun m)) :
    ∃ s : L.EndIso Q o, s.toDiffeomorph = D.toDiffeomorph ∧
      ∀ b, (r b).Carries s (e b) (j b) (F b).Keeps := by
  have hd : ∀ b b', b ≠ b' → Disjoint (range (e b).toFun) (range (e b').toFun) := by
    simp_rw [(e _).range_eq]
    rintro (_ | _) (_ | _) h
    exacts [(h rfl).elim, hU.disjoint, hU.disjoint.symm, (h rfl).elim]
  have hc : ∀ m : L.M, ∃ b n, (e b).toFun n = m := fun m => by
    obtain hm | hm : m ∈ U false ∪ U true := hU.sup_eq_top.ge (mem_univ m)
    exacts [⟨false, (e false).range_eq.ge hm⟩, ⟨true, (e true).range_eq.ge hm⟩]
  have hm : ∀ m, D.toFun m ∈ Q.graph.support ↔ m ∈ L.marks := fun m => by
    obtain ⟨b, n, rfl⟩ := hc m
    rw [hD, hs, (e b).mem_marks]
    exact (r b).mem_marks n
  have hx : ∀ c : L.marks, ∃ y : Σ b, (N b).marks, (e y.1).mark y.2 = c := fun c => by
    obtain ⟨b, n, hn⟩ := hc c
    exact ⟨⟨b, n, ((e b).mem_marks n).1 (hn ▸ c.2)⟩, Subtype.ext hn⟩
  choose y hy using hx
  have hy' : ∀ b a, y ((e b).mark a) = ⟨b, a⟩ := fun b a => by
    have hc := congrArg Subtype.val (hy ((e b).mark a))
    generalize y ((e b).mark a) = z at hc
    obtain ⟨b', a'⟩ := z
    obtain rfl : b' = b := by
      by_contra hb
      exact (hd _ _ hb).ne_of_mem (mem_range_self _) (mem_range_self _) hc
    exact congrArg _ (Subtype.ext ((e b').injective hc))
  choose p t using fun b => (N b).exists_track
  let T (y : Σ b, (N b).marks) : Σ p₀, (N y.1).Track p₀ y.2 := ⟨p y.1 y.2, (t y.1 y.2).some⟩
  let f : C(↥L.marksᶜ, ↥Q.graph.supportᶜ) := ⟨fun m => ⟨D.toFun m, fun h => m.2 ((hm m).1 h)⟩,
    (D.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (Subtype.val ⁻¹' L.basepoints)
      (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.points)) := fun m hm => by
    have h := D.image_basepoints.subset (mem_image_of_mem _ hm)
    cases o
    exacts [.inl (.inl ⟨_, h, rfl⟩), .inl (.inr ⟨_, h, rfl⟩)]
  have hg : ∀ b, (BasedMap.HomotopyClass.mk (h.1.comap f hf)).comap (e b).offMarks
      (fun m hm => ((e b).mem_basepoints m.1).2 hm) = (N b).mapClass := fun b => by
    rw [← (r b).comap_mapClass, ← (F b).map.2]
    exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext fun m =>
      (F b).isPart.2.2.2 _ _ (hD b m)))
  let s : L.EndIso Q o :=
    { toDiffeomorph := D.toDiffeomorph
      isPreserving := D.isPreserving
      image_basepoints := D.image_basepoints
      mem_marks := hm
      tip := fun c => ((F (y c).1).arc ((r (y c).1).tip (y c).2).1, ((r (y c).1).tip (y c).2).2)
      apply_mark := fun c => by
        have key : ∀ z : Σ b, (N b).marks, (e z.1).mark z.2 = c → D.toFun c = Q.graph.rise
            (.inl ((F z.1).arc ((r z.1).tip z.2).1)) (1 / 2, level ((r z.1).tip z.2).2) 0 := by
          rintro ⟨b, a⟩ rfl
          rw [rise_arc (F b) (hj b) (r b) a (by norm_num)]
          exact (hD b a).trans (congrArg (j b) ((r b).apply_mark a))
        exact key _ (hy c)
      direction_eq := fun c => by
        have key : ∀ z : Σ b, (N b).marks, (e z.1).mark z.2 = c → SameRay ℝ
            (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) D.toFun (c : L.M) (L.direction c).someVector)
            (velocity (Q.graph.rise (.inl ((F z.1).arc ((r z.1).tip z.2).1))
              (1 / 2, level ((r z.1).tip z.2).2))) := by
          rintro ⟨b, a⟩ rfl
          exact sameRay_direction (F b) (hj b) (e b) (r b) D (hD b) a
        exact key _ (hy c)
      sign_eq := fun c => (congrArg L.sign (hy c)).symm.trans
        (((e (y c).1).sign_eq _).trans ((r (y c).1).sign_eq _))
      mapClass_eq := ⟨⟨h.1.comap f hf, eq_mapClass_of_parts (e false).toMarkedIso
        (e true).toMarkedIso hU (hg false) (hg true)⟩, h,
          fun m w hw => congrArg h.1.1 (Subtype.ext hw.symm)⟩
      colourIso := fun {p q c} γ τ H => endIsoAt F hj e r hD (y c) (hy c) rfl H (T (y c))
      colourIso_comp := fun {p q c} β β' hβ γ γ' τ τ' hγ hτ H H' g hg hg' =>
        endIsoAt_comp F hj e r hD (y c) (hy c) rfl H H' (T (y c)) β β' hγ hτ g hg hg' }
  refine ⟨s, rfl, fun b => ⟨hD b, fun {m a} γ {p q} τ hτ τ' hτ' g => ?_⟩⟩
  rintro ⟨hr, ha, hg⟩
  obtain rfl := (r b).eq_point hτ
  obtain rfl := (r b).mapsTrack_iff.1 hτ
  have key : ∀ (z : Σ b, (N b).marks) (hz : (e z.1).mark z.2 = (e b).mark a)
      (hb : (s.tip ((e b).mark a)).1 = (F z.1).arc ((r z.1).tip z.2).1), z = ⟨b, a⟩ →
      (e b).colourIso γ _ rfl ≪≫ endIsoAt F hj e r hD z hz hb hτ' (T z) =
        (r b).colourIso γ _ hτ ≪≫ g := by
    rintro _ hz hb rfl
    have h₁ := colourIso_endIso (F b) (hj b) (e b) (r b) (hD b) hb (T ⟨b, a⟩).2 γ hτ' ha
    rwa [hg] at h₁
  exact key _ (hy _) rfl (hy' b a)

/-- The union of two ends is an end. -/
theorem exists_endIso_pair {P P' Q : ColouredXGraph S φ} {h : Q.mapClass.Rep}
    {i : P.space.W → Q.space.W} {j : P'.space.W → Q.space.W} (F : P.Part Q h i) (F' : P'.Part Q h j)
    (hi : IsInclusion i) (hj : IsInclusion j)
    (hs : ∀ w, i w ∈ Q.graph.support ↔ w ∈ P.graph.support)
    (hs' : ∀ w, j w ∈ Q.graph.support ↔ w ∈ P'.graph.support) {L L' L'' : ColouredSurface S φ}
    (E : L.DisjointUnion L' L'') (r : L.EndIso P o) (r' : L'.EndIso P' o)
    (D : EndMap L''.toPointedClosedManifold Q.space o)
    (hD : ∀ m, D.toFun (E.i.toFun m) = i (r.toFun m))
    (hD' : ∀ m, D.toFun (E.j.toFun m) = j (r'.toFun m)) :
    ∃ s : L''.EndIso Q o, s.toDiffeomorph = D.toDiffeomorph ∧ r.Carries s E.i i F.Keeps ∧
      r'.Carries s E.j j F'.Keeps := by
  obtain ⟨s, hs, H⟩ := exists_endIso (P := fun b => cond b P' P)
    (j := fun b => match b with | false => i | true => j)
    (fun b => match b with | false => F | true => F') (fun b => by cases b; exacts [hi, hj])
    (fun b => by cases b; exacts [hs, hs']) (N := fun b => cond b L' L)
    (U := fun b => cond b E.V E.U) (fun b => match b with | false => E.i | true => E.j) E.isCompl
    (fun b => match b with | false => r | true => r') D (fun b => by cases b; exacts [hD, hD'])
  exact ⟨s, hs, H false, H true⟩

end Supplements.GraphHQFT
