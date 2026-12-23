/-
Coloured cobordisms with one other base point.
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.Composite
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.Interior
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.Isotopy
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.Push

/-!
# Coloured cobordisms with one other base point

## Main results

* `Supplements.GraphHQFT.exists_keepsEnd`: a coloured cobordism with another base point in one
  closed component represents the same morphism.
-/

open Set Topology TopologicalSpace CategoryTheory MonoidalCategory TensorCat RibbonGraphB Clasper
  FundamentalGroup
open FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : Concat X x ≃* G}

/-- A component has at most one base point off the boundary. -/
theorem eq_of_mem_points {P : GGraph X x} {p q : P.space.W} (hp : p ∈ P.points) (hq : q ∈ P.points)
    (h : q ∈ connectedComponent p) : q = p := by
  obtain ⟨-, hb, w, hw, hs⟩ := P.point_mem p hp
  have hc := connectedComponent_eq hw
  exact (P.existsUnique_point w hs (hc ▸ hb)).unique ⟨hq, hc ▸ h⟩ ⟨hp, hc ▸ mem_connectedComponent⟩

section Ends

open ColouredSurface.EndIso (pieces)

variable {Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {B : Basing Q.toXGraph h}
  {v : Colouring S φ B.graph.toGGraph} (s : Shift Q B v) (κ : G)

theorem pieceColour_symm {b : Bool} (hb : false = b) {p : Q.Point} {q : B.graph.Point}
    {r r' : Fin Q.graph.arcs} (γ : Q.Track p (.inl r)) (γ' : B.graph.Track q (.inl r'))
    (hr : r' = r) (ha) (ha')
    (e : (pieces κ Q false).colour (p := p) γ = (pieces κ Q b).colour (p := p) γ) :
    s.iso γ' γ hr 1 ha ≪≫ S.action.unitIso.app _ =
      (eqToIso e ≪≫ pieceColour κ b γ ≪≫ (s.iso γ' γ hr (pieceWeight φ κ b) ha').symm).symm := by
  subst hb
  exact (congrArg Iso.symm (Iso.refl_trans
    ((S.action.unitIso.app (Q.colouring.colour γ)).symm ≪≫ (s.iso γ' γ hr 1 ha).symm))).symm

variable {M : ColouredSurface S φ} {o : Bool} {r : M.EndIso Q o}
  {D : Clopens Q.space.W} (hD : Disjoint (D : Set Q.space.W) ((𝓡∂ (2 + 1)).boundary Q.space.W))
  {ψ : SupportedIsotopy (𝓡∂ (2 + 1)) Q.space.W} (hψ : Disjoint ψ.support Q.graph.support)
  (hp : ψ.toFun 1 '' Q.points = B.points)
  (hm : ∃ g : (Q.conjugateOn κ D).mapClass.Rep, ∀ w, g.1.1 w = h.1.1 (slideAt hψ 1 w))
  (hw : ∀ p : Q.Point, GGraph.DiffersBy φ B.graph.rep h (.refl (slidePoint hψ hp p).1)
    (way hψ hp p) (weight κ D p))

/-- The push of base points keeps the ends. -/
theorem keepsEnd_of_carries {r' : M.EndIso ⟨B.graph.toGGraph, v⟩ o}
    (H : (r.conjugateOn κ hD).Carries r' (.refl M rfl) (pushIso κ D s hψ hp hm hw).toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = (pushIso κ D s hψ hp hm hw).colourIso hr τ τ' h) :
    s.KeepsEnd r r' := by
  rw [ColouredSurface.EndIso.carries_iff] at H
  obtain ⟨h₁, H⟩ := H
  refine ⟨fun m => (h₁ m).trans (ψ.fixed_of_mem_boundary 1 (r.mem_boundary _)), fun {p a} γ => ?_⟩
  have hs : GGraph.side D (r.point p) = false :=
    ColouredSurface.EndIso.side_eq_false hD (r.mem_boundary _)
  have ht := (r.conjugateOn κ hD).mapsTrack_track r' (pushIso κ D s hψ hp hm hw).toGraphIso h₁ γ
  have hr : (r'.tip a).1 = (r.tip a).1 := congrArg Prod.fst
    ((r.conjugateOn κ hD).tip_eq_map r' (pushIso κ D s hψ hp hm hw).toGraphIso h₁ a)
  have ha := differsBy_of_mapsTrack (p := r.point p) hψ hp hm (congrArg Sum.inl hr) ht (hw _)
  have ha' : GGraph.DiffersBy φ B.graph.rep h (r'.track γ) (r.track γ) 1 := by
    have h₁ : weight (φ := φ) κ D (r.point p) = 1 := by rw [weight, hs]; rfl
    exact h₁ ▸ ha
  refine ⟨_, ⟨hr, ha', pieceColour_symm s κ hs.symm (r.track γ) (r'.track γ) hr ha' ha
    (Colouring.piecewise_colour (pieces κ Q) (b := false) hs _)⟩, ?_⟩
  exact (H γ hr ht).trans (Iso.trans_assoc _ _ _)

end Ends

variable {L N : ColouredSurface S φ} {Q : ColouredCobordism L N} {h : Q.mapClass.Rep}
  {B : Basing Q.toXGraph h} {v : Colouring S φ B.graph.toGGraph} (s : Shift Q.toColouredXGraph B v)

/-- **The base point of one component can be changed.** -/
theorem exists_keepsEnd (hφ : HasPushes φ) {p p' : Q.space.W} (hp : p ∈ Q.points)
    (hp' : p' ∈ B.points) (hpp : p' ∈ connectedComponent p)
    (hB : B.points = Q.points \ {p} ∪ {p'}) :
    ∃ e₀ e₁, s.KeepsEnd Q.source e₀ ∧ s.KeepsEnd Q.target e₁ ∧
      Q.SameMorphism ⟨⟨B.graph.toGGraph, v⟩, e₀, e₁⟩ := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace (2 + 1)) Q.space.W
  obtain ⟨hpΓ, hpb, w, hw, hwΓ⟩ := Q.point_mem p hp
  let D : Clopens Q.space.W := ⟨connectedComponent p, isClosed_connectedComponent,
    isOpen_connectedComponent⟩
  have hD : ∀ q ∈ Q.points, q ∈ D → q = p := fun q hq => eq_of_mem_points hp hq
  have hi : (D : Set Q.space.W) ⊆ (𝓡∂ (2 + 1)).interior Q.space.W := fun q hq => by
    rw [← ModelWithCorners.compl_boundary]
    exact disjoint_left.1 hpb hq
  have hc : IsPreconnected (connectedComponent p \ Q.graph.support) :=
    isPreconnected_of_forall_pair fun a ha b hb => by
      have hab : b ∈ connectedComponent a := connectedComponent_eq ha.1 ▸ hb.1
      obtain ⟨γ, hγ⟩ := Q.graph.joinedIn_compl ha.2 hb.2 hab
      refine ⟨range γ, range_subset_iff.2 fun t => ⟨?_, hγ t⟩, ⟨0, γ.source⟩, ⟨1, γ.target⟩,
        isPreconnected_range γ.continuous⟩
      exact connectedComponent_eq ha.1 ▸
        (isPreconnected_range γ.continuous).subset_connectedComponent ⟨0, γ.source⟩ ⟨t, rfl⟩
  obtain ⟨ψ, hψ, hψp⟩ := exists_isotopy_apply_eq (I := 𝓡∂ (2 + 1))
    (isOpen_connectedComponent.sdiff Q.graph.isClosed_support) (sdiff_subset.trans hi) hc
    ⟨mem_connectedComponent, hpΓ⟩ ⟨hpp, (B.point_mem p' hp').1⟩
  have hψΓ : Disjoint ψ.support Q.graph.support := disjoint_left.2 fun q hq => (hψ hq).2
  have hpts : ψ.toFun 1 '' Q.points = B.points := by
    have h₁ : ψ.toFun 1 '' (Q.points \ {p}) = Q.points \ {p} :=
      (image_congr fun q hq => ψ.fixed 1 q fun h => hq.2 (hD q hq.1 (hψ h).1)).trans (image_id _)
    rw [hB, union_singleton, ← h₁, ← hψp, ← image_insert_eq, insert_sdiff_self_of_mem hp]
  let q : Q.Point := ⟨⟨p, hpΓ⟩, .inr hp⟩
  have hq : ∀ q' : Q.Point, (q' : Q.space.W) ∈ D ↔ q' = q := fun q' =>
    ⟨fun h => Subtype.ext (Subtype.ext (q'.2.elim
      (fun h₁ => (disjoint_left.1 hpb h (boundaryPoints_subset _ h₁)).elim) fun h₁ => hD _ h₁ h)),
      fun h => h ▸ mem_connectedComponent⟩
  have hc : IsCollapsible q.1 := isCollapsible_of_isInteriorPoint (𝓡∂ (2 + 1))
    (U := ⟨Q.graph.supportᶜ, Q.graph.isClosed_support.isOpen_compl⟩) q.1 (hi mem_connectedComponent)
  let κ := φ (Concat.mk (slideLoop hψΓ hpts q))
  let F := pushIso κ D s hψΓ hpts (exists_rep_conjugateOn hψΓ hpts hφ (hψ.trans sdiff_subset) hq hc)
    (differsBy_weight hψΓ hpts hφ (hψ.trans sdiff_subset) hq)
  obtain ⟨e₀, e₁, he⟩ := (Q.conjugateOn κ hpb).exists_carriesEnds F (fun o => .refl _ _ _)
    (fun o => HQFT.ManifoldOrientation.isPreserving_id _) (fun o => image_id _)
    fun o m => (ψ.fixed_of_mem_boundary 1 (endIncl_mem _ o m)).symm
  refine ⟨e₀, e₁, keepsEnd_of_carries s κ hpb hψΓ hpts _ _ he.1,
    keepsEnd_of_carries s κ hpb hψΓ hpts _ _ he.2,
    .trans _ _ _ (ColouredCobordism.SameMorphism.conjugation κ D _ _
      ⟨w, hwΓ, connectedComponent_eq hw⟩ hpb ⟨Q.source.carries_conjugateOn κ hpb,
        Q.target.carries_conjugateOn κ hpb⟩)
      (ColouredCobordism.SameMorphism.isomorphism (P := Q.conjugateOn κ hpb) F he)⟩

end Supplements.GraphHQFT

end
