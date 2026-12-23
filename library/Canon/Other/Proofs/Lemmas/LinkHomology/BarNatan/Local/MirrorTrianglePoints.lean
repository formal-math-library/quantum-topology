import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.TrianglePoints
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorMoveFrame

/-!
# The points of a switched triangle in a piece

If the mirror images of two diagrams differ by a third move, then the maps of points of that move,
read between the diagrams, follow the slide of the switched triangle of a piece.

## Main results

* `Canon.BarNatan.Cut.followsPoints_mirror_bigonPoint`;
* `Canon.BarNatan.Cut.followsPoints_mirror_isotopyPoint`.
-/

noncomputable section

namespace Canon.LinkHomology

open Sum

variable {D D' : LinkDiagram}

/-- A map between the points of two mirror images, read between the diagrams. -/
def mirrorPointMap
    (ψ : MarkedPoint D.mirror.toUnorientedDiagram → MarkedPoint D'.mirror.toUnorientedDiagram) :
    MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram :=
  mirrorPoint D' ∘ ψ ∘ Sum.map (D.rotateSlots (mirrorShift D)).symm id

theorem mirrorPointMap_mirrorPoint
    (ψ : MarkedPoint D.mirror.toUnorientedDiagram → MarkedPoint D'.mirror.toUnorientedDiagram)
    (p : MarkedPoint D.mirror.toUnorientedDiagram) :
    mirrorPointMap ψ (mirrorPoint D p) = mirrorPoint D' (ψ p) := by
  rcases p with x | j
  · exact congrArg (fun y => mirrorPoint D' (ψ (inl y)))
      ((D.rotateSlots (mirrorShift D)).symm_apply_apply x)
  · rfl

end Canon.LinkHomology

namespace Canon.BarNatan.Cut

open Sum UnorientedVirtualTangleDiagram VirtualTangleDiagram ArcCode LinkHomology
open UnorientedVirtualTangleDiagram.Triangle (Slot IsOut exit Joined corners partner reverse)
open ReidemeisterThreeData (modelSlot)

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
  (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D'))
  (hT : ∀ i, (T i).IsPlanar) (hT' : ∀ i, (T' i).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) {i₀ : Fin d}
  (hsame : ∀ i, i ≠ i₀ → T i = T' i) (M : ReidemeisterThreeData D.mirror D'.mirror) {O : Type}
  [Fintype O] [IsEmpty O] {o : O ↪ Fin (T i₀).numCrossings} {o' : O ↪ Fin (T' i₀).numCrossings}
  {v : Fin 3 ↪ Fin (T i₀).numCrossings} {v' : Fin 3 ↪ Fin (T' i₀).numCrossings}
  {F : (T i₀).Place ≃ (T' i₀).Place}
  (hF : IsTriangleSlide (!M.clockwise) o o' v M.mirrorBase v' M.mirrorSlidBase F)
  (hcorner : ∀ j, c.crossing ⟨i₀, v j⟩ = M.mirrorCornerEmb j)
  (hcorner' : ∀ j, c'.crossing ⟨i₀, v' j⟩ = M.mirrorSlidCornerEmb j)
  (hold : ∀ i (h : i ≠ i₀) x, M.samePlace (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
    finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)
  {σ : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
  (hσ₀ : σ i₀ = Sum.map F.symm (Fin.cast hF.numFreeCircles_eq.symm))
  (hσ : ∀ i (h : i ≠ i₀), σ i = castSpot (hsame i h))

include hT' hD' hcorner hcorner' hold hσ₀ hσ

/-- A map of the slots at the corners of the mirror image that keeps them on their paths in the
switched triangle, read at the ways out of the slid one, follows the slide of the piece read so. -/
theorem followsPoints_mirror_localPoint {B : ∀ i, Finset (Fin (T i).numCrossings)}
    (hfollow : c.FollowsPoints c' hT B σ (mirrorPointMap M.slidPoint)) {S S' : Fin 3 → Bool}
    (hS : ReadsState v M.mirrorBase (B i₀) S)
    {π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
    (hπ₀ : π i₀ = triangleSpot (!M.clockwise) v' M.mirrorSlidBase S' F hF.numFreeCircles_eq)
    (hπ : ∀ i (h : i ≠ i₀), π i = castSpot (hsame i h))
    {ψ : Fin 3 × Fin 4 → Fin 3 × Fin 4}
    (hψ : ∀ s, ∃ t, modelSlot (reverse t) = ψ (modelSlot (reverse s)) ∧ Joined S (exit S s)
      (UnorientedVirtualTangleDiagram.Triangle.slide
        (exit S' (UnorientedVirtualTangleDiagram.Triangle.slide t)))) :
    c.FollowsPoints c' hT B π (mirrorPointMap (M.slidPoint ∘ M.localPoint ψ)) := by
  refine c.followsPoints_of_corners c' hT hT' hD' hsame hF hσ₀ hσ hS hπ₀ hπ (fun s => ?_)
    (fun i h w r => ?_) fun j => ⟨⟨_, rfl⟩, hfollow (inr j)⟩
  · obtain ⟨t, ht, hj⟩ := hψ s
    refine ⟨t, ?_, hj⟩
    have hs : (inl (c.crossing ⟨i₀, v s.1⟩, M.mirrorBase s.1 + orientSlot (!M.clockwise) s.2) :
        MarkedPoint D.toUnorientedDiagram) =
        mirrorPoint D (inl (M.localSlot (modelSlot (reverse s)))) := by
      refine congrArg inl ?_
      refine ((Prod.ext (hcorner s.1) rfl :
        (c.crossing ⟨i₀, v s.1⟩, M.mirrorBase s.1 + orientSlot (!M.clockwise) s.2) =
          (M.mirrorCornerEmb s.1, M.mirrorBase s.1 + orientSlot (!M.clockwise) s.2)).trans
        (inl_injective (M.mirror_cornerPlace s))).trans ?_
      exact congrArg (D.rotateSlots (mirrorShift D))
        (inl_injective (M.cornerPlace_eq (reverse s)))
    refine (congrArg (mirrorPointMap _) hs).trans ((mirrorPointMap_mirrorPoint _ _).trans ?_)
    have e := M.isTriangleMove.slide.map_corner (reverse t)
    rw [M.cornerPlace_eq, ht, UnorientedVirtualTangleDiagram.Triangle.slide_reverse] at e
    rw [Function.comp_apply, ReidemeisterThreeData.localPoint, Sum.map_inl,
      extendLocal_apply M.localSlot_injective, M.slidPoint_inl]
    refine congrArg inl ((congrArg (D'.rotateSlots (mirrorShift D')) (inl_injective e)).trans ?_)
    exact (inl_injective (M.mirror_slidCornerPlace
      (UnorientedVirtualTangleDiagram.Triangle.slide t))).symm.trans
        (Prod.ext (hcorner' _).symm rfl)
  · have hne : ∀ j, M.corner j ≠ c.crossing ⟨i, w⟩ := fun j e =>
      h (congrArg Sigma.fst (c.crossing.injective (e.symm.trans
        ((congrArg M.corner (Equiv.swap_apply_self 0 1 j)).symm.trans
          (hcorner (Equiv.swap 0 1 j)).symm))))
    have hp := M.isTriangleMove_mirror.slide.map_outer (inl (⟨c.crossing ⟨i, w⟩, hne⟩, r))
    refine Eq.trans ?_ (congrArg
      (fun z => (inl (z, r) : MarkedPoint D'.toUnorientedDiagram)) (hold i h w))
    refine Eq.trans ?_ (congrArg inl (inl_injective hp))
    refine (congrArg (fun y => mirrorPoint D' (M.slidPoint (inl y)))
      (extendLocal_of_not (ι := M.localSlot) ψ
        (x := (D.rotateSlots (mirrorShift D)).symm (c.crossing ⟨i, w⟩, r))
        fun l hl => hne l.1 (congrArg Prod.fst hl))).trans ?_
    exact congrArg (mirrorPoint D') (M.slidPoint_inl _)

/-- At a middle state the points follow the slide of the piece along the map of the bigon. -/
theorem followsPoints_mirror_bigonPoint {B : ∀ i, Finset (Fin (T i).numCrossings)}
    (hfollow : c.FollowsPoints c' hT B σ (mirrorPointMap M.slidPoint))
    (hS : ReadsState v M.mirrorBase (B i₀) (corners false (true, false)))
    {π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
    (hπ₀ : π i₀ = triangleSpot (!M.clockwise) v' M.mirrorSlidBase (corners false (true, false)) F
      hF.numFreeCircles_eq)
    (hπ : ∀ i (h : i ≠ i₀), π i = castSpot (hsame i h)) :
    c.FollowsPoints c' hT B π (mirrorPointMap M.bigonPoint) :=
  M.bigonPoint_eq ▸ c.followsPoints_mirror_localPoint c' hT hT' hD' hsame M hF hcorner hcorner'
    hold hσ₀ hσ hfollow hS hπ₀ hπ (by decide +kernel)

/-- At a state of the layer the points follow the slide of the piece along the map of the
isotopy. -/
theorem followsPoints_mirror_isotopyPoint {B : ∀ i, Finset (Fin (T i).numCrossings)}
    (hfollow : c.FollowsPoints c' hT B σ (mirrorPointMap M.slidPoint)) (q : Bool × Bool)
    (hS : ReadsState v M.mirrorBase (B i₀) (corners true q))
    {π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
    (hπ₀ : π i₀ = triangleSpot (!M.clockwise) v' M.mirrorSlidBase (corners true q.swap) F
      hF.numFreeCircles_eq)
    (hπ : ∀ i (h : i ≠ i₀), π i = castSpot (hsame i h)) :
    c.FollowsPoints c' hT B π (mirrorPointMap M.isotopyPoint) :=
  M.isotopyPoint_eq ▸ c.followsPoints_mirror_localPoint c' hT hT' hD' hsame M hF hcorner hcorner'
    hold hσ₀ hσ hfollow hS hπ₀ hπ
    ((by decide +kernel : ∀ q : Bool × Bool, ∀ s : Slot, ∃ t : Slot,
      modelSlot (reverse t) = LinkHomology.Triangle.isotopy (modelSlot (reverse s)) ∧
        Joined (corners true q) (exit (corners true q) s)
          (UnorientedVirtualTangleDiagram.Triangle.slide (exit (corners true q.swap)
            (UnorientedVirtualTangleDiagram.Triangle.slide t)))) q)

end Canon.BarNatan.Cut

end
