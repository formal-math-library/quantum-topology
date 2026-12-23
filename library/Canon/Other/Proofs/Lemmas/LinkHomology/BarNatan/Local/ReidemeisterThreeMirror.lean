import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MirrorTrianglePoints
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ReidemeisterThree
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SlotColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorRightColumns

/-!
# A third move in the second configuration through cuts

Two diagrams whose mirror images differ by a third move are cut along one arc diagram into pieces
that agree outside one hole, where a switched triangle is slid. There the links of the move,
turned upside down, are the columns of the triangle piece, so the maps of the two cuts given by
its homotopy equivalence are formal maps of the move and of its inverse.

## Main results

* `Canon.BarNatan.Cut.exists_isFormalMoveMap_mirrorThree`.
-/

noncomputable section

namespace Canon.LinkHomology

variable {D D' : LinkDiagram}

/-- Linking each point of a mirror image with itself links each point with itself. -/
theorem exists_mirrorPoint_eq_iff (p q : MarkedPoint D.toUnorientedDiagram) :
    (∃ q' p', q' = p' ∧ mirrorPoint D q' = q ∧ mirrorPoint D p' = p) ↔ p = q := by
  constructor
  · rintro ⟨q', p', rfl, rfl, rfl⟩
    rfl
  · rintro rfl
    obtain ⟨p', rfl⟩ := mirrorPoint_surjective D p
    exact ⟨p', p', rfl, rfl, rfl⟩

/-- An entry between mirror images with a link, upside down, as a surface with a sign. -/
theorem mirrorEntry_some_eq {R : Type*} [CommRing R]
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    {B : Finset (Fin D.numCrossings)} {J : Finset (Fin D'.numCrossings)}
    {l : Option (MarkedPoint D'.mirror.toUnorientedDiagram →
      MarkedPoint D.mirror.toUnorientedDiagram → Prop)}
    {Rel : MarkedPoint D'.mirror.toUnorientedDiagram →
      MarkedPoint D.mirror.toUnorientedDiagram → Prop}
    {Rel' : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop} {m : ℕ}
    (hl : l = some Rel)
    (hm : Even ((∑ x ∈ Bᶜ, (x : ℕ)) + ∑ x ∈ Jᶜ, (x : ℕ)) ↔ Even m)
    (hR : pointSurface R hD hD' B J
        (fun p q => ∃ q' p', Rel q' p' ∧ mirrorPoint D' q' = q ∧ mirrorPoint D p' = p) =
      pointSurface R hD hD' B J Rel') :
    mirrorEntry R hD hD' B J l = ((-1) ^ m : R) • pointSurface R hD hD' B J Rel' := by
  subst hl
  exact congrArg₂ (· • ·) (neg_one_pow_congr hm) hR

/-- Points linked across two states of the mirror image of `D'`, read between the diagrams. -/
theorem exists_mirrorPoint_across_iff
    (ψ : MarkedPoint D.mirror.toUnorientedDiagram → MarkedPoint D'.mirror.toUnorientedDiagram)
    {X Y : Finset (Fin D'.numCrossings)} {X' Y' : Finset (Fin D'.mirror.numCrossings)}
    (hX : X' = (Xᶜ : Finset (Fin D'.numCrossings))) (hY : Y' = (Yᶜ : Finset (Fin D'.numCrossings)))
    (z : MarkedPoint D'.mirror.toUnorientedDiagram) (p : MarkedPoint D'.toUnorientedDiagram)
    (q : MarkedPoint D.toUnorientedDiagram) :
    (∃ q' p', (markedCircle (ψ q') X' = markedCircle p' X' ∧
          markedCircle p' Y' ≠ markedCircle z Y') ∧
        mirrorPoint D q' = q ∧ mirrorPoint D' p' = p) ↔
      markedCircle (mirrorPointMap ψ q) X = markedCircle p X ∧
        markedCircle p Y ≠ markedCircle (mirrorPoint D' z) Y := by
  subst hX hY
  constructor
  · rintro ⟨q', p', ⟨h₁, h₂⟩, rfl, rfl⟩
    rw [mirrorPointMap_mirrorPoint, ReidemeisterOneData.markedCircle_mirrorPoint_iff, ne_eq,
      ReidemeisterOneData.markedCircle_mirrorPoint_iff]
    exact ⟨h₁, h₂⟩
  · intro h
    obtain ⟨q', rfl⟩ := mirrorPoint_surjective D q
    obtain ⟨p', rfl⟩ := mirrorPoint_surjective D' p
    rw [mirrorPointMap_mirrorPoint, ReidemeisterOneData.markedCircle_mirrorPoint_iff, ne_eq,
      ReidemeisterOneData.markedCircle_mirrorPoint_iff] at h
    exact ⟨q', p', h, rfl, rfl⟩

end Canon.LinkHomology

namespace Canon.BarNatan.Cut

open CategoryTheory UnorientedVirtualTangleDiagram VirtualTangleDiagram LinkHomology Sum Smoothing
open ReidemeisterThreeData (leftLink rightLink)
open UnorientedVirtualTangleDiagram.Triangle (IsOut corners isOut_exit opened_corners matches_layer
  matches_middle reverse)
open IsTriangleMove (capSaddleExponent)

section States

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T : ∀ i, VirtualTangleDiagram (k i)}
  {D : VirtualTangleDiagram 0} (c : Cut A T D) {i₀ : Fin d}

/-- Two crossings at the hole are out of order if the pieces number the later one first. -/
theorem holePairs_pair {x y : Fin (T i₀).numCrossings}
    (h : c.crossing ⟨i₀, x⟩ < c.crossing ⟨i₀, y⟩) :
    c.holePairs i₀ {x, y} = (({y} : Finset _).filter fun l => l < x).card := by
  have hxy : x ≠ y := by
    rintro rfl
    exact lt_irrefl _ h
  rw [holePairs, Finset.sum_pair hxy, Finset.sum_pair hxy, Finset.sum_pair hxy,
    Finset.filter_singleton]
  by_cases hyx : y < x <;> simp [hyx, h, h.not_gt]

end States

/-- Exchanging two elements of a state exchanges them in its complement. -/
theorem compl_insert_erase {α : Type*} [Fintype α] [DecidableEq α] {S : Finset α} {a b : α}
    (h : a ≠ b) : (insert a (S.erase b))ᶜ = insert b (Sᶜ.erase a) := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase]
  by_cases hx : x = b
  · simp [hx, Ne.symm h]
  · simp [hx]

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} {R : Type} [CommRing R]
  (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
  (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D'))
  {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) {i₀ : Fin d}
  (hsame : ∀ i, i ≠ i₀ → T i = T' i) (M : ReidemeisterThreeData D.mirror D'.mirror) {O : Type}
  [Fintype O] [LinearOrder O] [IsEmpty O] {o : O ↪ Fin (T i₀).numCrossings}
  {o' : O ↪ Fin (T' i₀).numCrossings} {v : Fin 3 ↪ Fin (T i₀).numCrossings}
  {v' : Fin 3 ↪ Fin (T' i₀).numCrossings} {F : (T i₀).Place ≃ (T' i₀).Place}
  {ρ : Fin (T i₀).numCrossings ≃ Fin (T' i₀).numCrossings}
  (hm : IsTriangleMove (D := (T i₀).toUnorientedVirtualTangleDiagram)
    (D' := (T' i₀).toUnorientedVirtualTangleDiagram) (!M.clockwise) o o' v M.mirrorBase v'
      M.mirrorSlidBase F ρ)
  (hcorner : ∀ j, c.crossing ⟨i₀, v j⟩ = M.mirrorCornerEmb j)
  (hcorner' : ∀ j, c'.crossing ⟨i₀, v' j⟩ = M.mirrorSlidCornerEmb j)
  (hold : ∀ i (h : i ≠ i₀) x, M.samePlace (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
    finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)

include hcorner in
omit [Fintype O] [LinearOrder O] [IsEmpty O] in
/-- The corners at the hole are the crossings `b`, `a`, `c` of the mirror image. -/
theorem crossing_corners_mirror :
    c.crossing ⟨i₀, v 0⟩ = M.crossingB ∧ c.crossing ⟨i₀, v 1⟩ = M.crossingA ∧
      c.crossing ⟨i₀, v 2⟩ = M.crossingC :=
  ⟨(hcorner 0).trans (congrArg M.corner (by decide : Equiv.swap (0 : Fin 3) 1 0 = 1)),
    (hcorner 1).trans (congrArg M.corner (by decide : Equiv.swap (0 : Fin 3) 1 1 = 0)),
    (hcorner 2).trans (congrArg M.corner (by decide : Equiv.swap (0 : Fin 3) 1 2 = 2))⟩

omit [Fintype O] [LinearOrder O] in
include hm hcorner hcorner' in
/-- At the hole crossings in the same place go along the renumbering. -/
theorem samePlace_crossing_hole_mirror (x : Fin (T i₀).numCrossings) :
    M.samePlace (c.crossing ⟨i₀, x⟩) = c'.crossing ⟨i₀, ρ x⟩ := by
  obtain ⟨j, rfl⟩ := hm.slide.frame.exists_corner x
  rw [hm.map_corner, hcorner, hcorner']
  have hs : ∀ j, M.slidCornerEmb j = M.samePlace (M.corner (Equiv.swap 0 1 j)) := fun j =>
    congrArg (Fin.cast M.numCrossings_eq) (M.corner_injective.swap_apply 0 1 j)
  refine Eq.trans ?_ (hs (Equiv.swap 0 1 _)).symm
  refine congrArg (fun j => M.samePlace (M.corner j)) ?_
  revert j
  decide

omit [Fintype O] [LinearOrder O] in
include hm hcorner in
/-- The crossings at the hole come last. -/
theorem crossing_lt_hole_mirror (i : Fin d) (hi : i ≠ i₀) (x : Fin (T i).numCrossings)
    (z : Fin (T i₀).numCrossings) : c.crossing ⟨i, x⟩ < c.crossing ⟨i₀, z⟩ := by
  obtain ⟨j, rfl⟩ := hm.slide.frame.exists_corner z
  rw [hcorner]
  exact M.lt_corner (fun l e => hi (congrArg Sigma.fst (c.crossing.injective (e.symm.trans
    ((congrArg M.corner (Equiv.swap_apply_self 0 1 l)).symm.trans
      (hcorner (Equiv.swap 0 1 l)).symm))))) _

omit [Fintype O] [LinearOrder O] in
include hm hcorner hcorner' hold in
/-- The crossings with the `1`-smoothing in the mirror image at corresponding states. -/
theorem compl_image_state_mirror {B : ∀ i, Finset (Fin (T i).numCrossings)}
    {B' : ∀ i, Finset (Fin (T' i).numCrossings)}
    (hB : ∀ i (h : i ≠ i₀), B' i = castState (hsame i h) (B i))
    (hB₀ : B' i₀ = (B i₀).map ρ.toEmbedding) :
    ((c.state B)ᶜ : Finset (Fin D.numCrossings)).image M.samePlace =
      ((c'.state B')ᶜ : Finset (Fin D'.numCrossings)) := by
  have h : (c.state B).image M.samePlace = c'.state B' := by
    refine (c.image_state_eq_moveState c' hsame hold
      (c.samePlace_crossing_hole_mirror c' M hm hcorner hcorner') B).trans
        (congrArg c'.state (funext fun i => ?_))
    rcases eq_or_ne i i₀ with rfl | h
    · rw [moveState_self, hB₀]
    · rw [moveState_of_ne hsame _ _ h, hB i h]
  rw [← h]
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, M.samePlace x = y := ⟨Fin.cast M.numCrossings_eq.symm y, rfl⟩
  exact M.samePlace_injective.mem_finset_image.trans ((Finset.mem_compl.trans
    (not_congr M.samePlace_injective.mem_finset_image.symm)).trans Finset.mem_compl.symm)

variable (hneg : (T' i₀).numNegative = (T i₀).numNegative)
  (hfree : (T i₀).numFreeCircles = 0)
  (hrim : ∀ x, IsOut x → ∃ i, (T i₀).edge (cornerPlace (!M.clockwise) v M.mirrorBase x) = inr i)
  (hrim' : ∀ x, IsOut x →
    ∃ i, (T' i₀).edge (cornerPlace (!M.clockwise) v' M.mirrorSlidBase x) = inr i)
  {σ : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
  (hσ₀ : σ i₀ = Sum.map F.symm (Fin.cast hm.slide.numFreeCircles_eq.symm))
  (hσ : ∀ i (h : i ≠ i₀), σ i = castSpot (hsame i h))
  (hfollow : ∀ B, c.FollowsPoints c' hT B σ (mirrorPointMap M.slidPoint))

include hm hcorner hcorner' hold hneg hfree hrim hrim' hσ₀ hσ hfollow hT hT' hD hD'

/-- The links into a state of the layer, upside down, are the signed entries of the columns of the
renamings. -/
theorem mirrorEntry_layer (B : ∀ i, Finset (Fin (T i).numCrossings)) (q : Bool × Bool)
    (hq : B i₀ = triangleState v M.mirrorBase true q)
    {ℓ : ∀ G, (⟨stateSmoothing (hT i₀) G⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT i₀) (B i₀)⟩}
    {ℓ' : ∀ G, (⟨stateSmoothing (hT' i₀) G⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT i₀) (B i₀)⟩}
    (hℓ : ∀ G, (G = B i₀ → ∀ θ hθ, ℓ G = (UndottedCob.relabelIso θ hθ).inv) ∧
      (G ≠ B i₀ → ℓ G = 0))
    (hℓ' : ∀ G, (G = triangleState v' M.mirrorSlidBase true q.swap → ∀ θ hθ, ℓ' G =
        ((-1) ^ invertedPairs ρ (triangleState v M.mirrorBase true q) : R) •
          (UndottedCob.relabelIso θ hθ).inv) ∧
      (G ≠ triangleState v' M.mirrorSlidBase true q.swap → ℓ' G = 0)) :
    (∀ Bz : ∀ i, Finset (Fin (T i).numCrossings),
      ((∀ i, i ≠ i₀ → Bz i = B i) → mirrorEntry R hD hD (c.state Bz) (c.state B)
          (M.leftLink ((c.state B)ᶜ : Finset (Fin D.numCrossings))
            ((c.state Bz)ᶜ : Finset (Fin D.numCrossings))) =
        ((-1) ^ (c.exponent Bz + c.exponent B) : R) •
          c.slotEntry c hD hD Bz B (ℓ (Bz i₀))) ∧
      (¬(∀ i, i ≠ i₀ → Bz i = B i) → mirrorEntry R hD hD (c.state Bz) (c.state B)
          (M.leftLink ((c.state B)ᶜ : Finset (Fin D.numCrossings))
            ((c.state Bz)ᶜ : Finset (Fin D.numCrossings))) = 0)) ∧
    ∀ Bz : ∀ i, Finset (Fin (T' i).numCrossings),
      ((∀ i (h : i ≠ i₀), Bz i = castState (hsame i h) (B i)) →
        mirrorEntry R hD' hD (c'.state Bz) (c.state B)
            (M.rightLink ((c.state B)ᶜ : Finset (Fin D.numCrossings))
              ((c'.state Bz)ᶜ : Finset (Fin D'.numCrossings))) =
          ((-1) ^ (c'.exponent Bz + c.exponent B) : R) •
            c'.slotEntry c hD' hD Bz B (ℓ' (Bz i₀))) ∧
      (¬(∀ i (h : i ≠ i₀), Bz i = castState (hsame i h) (B i)) →
        mirrorEntry R hD' hD (c'.state Bz) (c.state B)
            (M.rightLink ((c.state B)ᶜ : Finset (Fin D.numCrossings))
              ((c'.state Bz)ᶜ : Finset (Fin D'.numCrossings))) = 0) := by
  classical
  have hS : ReadsState v M.mirrorBase (B i₀) (corners true q) :=
    hq ▸ readsState_triangleState _ _
  have hfree' : (T' i₀).numFreeCircles = 0 := hm.slide.numFreeCircles_eq.symm.trans hfree
  obtain ⟨-, -, hc⟩ := c.crossing_corners_mirror M hcorner
  have hC : M.crossingC ∈ ((c.state B)ᶜ : Finset (Fin D.numCrossings)) := by
    refine Finset.mem_compl.2 fun h => ?_
    rw [← hc] at h
    have h' := c.crossing_mem_state.1 h
    rw [hq, hm.mem_iff.2.2] at h'
    simp [M.mirrorBase_two] at h'
  have := hm.slide.frame.isEmpty_circle hrim hfree (hT i₀) hS (isOut_exit _ ⟨2, rfl⟩)
  refine ⟨fun Bz => ?_, fun Bz => ?_⟩
  · by_cases h : Bz = B
    · subst h
      refine ⟨fun _ => ?_, fun hn => absurd (fun i _ => rfl) hn⟩
      rw [(hℓ _).1 rfl (Equiv.refl _) rfl,
        c.slotEntry_relabel_inv_eq_pointSurface c hD hD (i₀ := i₀) (fun i _ => rfl)
          (fun i _ => (castState_self _).symm) (π := fun _ => id) (fun i _ => rfl)
          (c.followsPoints_id hT Bz) _ _ fun q => map_refl_component _ _]
      exact mirrorEntry_some_eq hD hD (if_pos rfl) (iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩)
        (congrArg (pointSurface R hD hD _ _)
          (funext fun p => funext fun q => propext (exists_mirrorPoint_eq_iff p q)))
    · have hnone : mirrorEntry R hD hD (c.state Bz) (c.state B)
          (M.leftLink ((c.state B)ᶜ : Finset (Fin D.numCrossings))
            ((c.state Bz)ᶜ : Finset (Fin D.numCrossings))) = 0 := by
        refine (congrArg (mirrorEntry R hD hD _ _) ((if_neg fun e =>
          h (c.state_injective (compl_injective e))).trans (if_neg fun e => e.1 hC))).trans ?_
        exact smul_zero _
      refine ⟨fun hag => hnone.trans ?_, fun _ => hnone⟩
      have hne : Bz i₀ ≠ B i₀ := fun e => h (funext fun i => by
        rcases eq_or_ne i i₀ with rfl | hi
        exacts [e, hag i hi])
      rw [(hℓ _).2 hne, slotEntry_zero, smul_zero]
  · obtain ⟨B', hB', hB'₀⟩ : ∃ B' : ∀ i, Finset (Fin (T' i).numCrossings),
        (∀ i (h : i ≠ i₀), B' i = castState (hsame i h) (B i)) ∧
          B' i₀ = (B i₀).map ρ.toEmbedding :=
      ⟨_, fun i h => moveState_of_ne hsame _ _ h, moveState_self hsame _ _⟩
    have himage := c.compl_image_state_mirror c' hsame M hm hcorner hcorner' hold hB' hB'₀
    have htri : B' i₀ = triangleState v' M.mirrorSlidBase true q.swap := by
      rw [hB'₀, hq, hm.map_triangleState]
    by_cases h : Bz = B'
    · subst h
      refine ⟨fun _ => ?_, fun hn => absurd hB' hn⟩
      have hmatch : (stateSmoothing (hT' i₀) (Bz i₀)).matching =
          (stateSmoothing (hT i₀) (B i₀)).matching := by
        rw [htri, hq]
        exact layer_matching_eq hm (hT i₀) (hT' i₀) q
      have := hm.slide.frame'.isEmpty_circle hrim' hfree' (hT' i₀) (B := Bz i₀)
        (htri ▸ readsState_triangleState _ _) (isOut_exit _ ⟨2, rfl⟩)
      let θ := Equiv.equivOfIsEmpty (stateSmoothing (hT i₀) (B i₀)).Circle
        (stateSmoothing (hT' i₀) (Bz i₀)).Circle
      obtain ⟨π, hπ, hπ₀⟩ : ∃ π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot,
          (∀ i (h : i ≠ i₀), π i = castSpot (hsame i h)) ∧ π i₀ =
            triangleSpot (!M.clockwise) v' M.mirrorSlidBase (corners true q.swap) F
              hm.slide.numFreeCircles_eq :=
        ⟨_, fun i h => (Function.update_of_ne h _ _).trans (hσ i h),
          Function.update_self (β := fun i => (c'.pieces i).Spot → (c.pieces i).Spot) i₀ _ σ⟩
      have hπcomp : ∀ w, Component.map θ hmatch (stateComponent (hT i₀) (B i₀) (π i₀ w)) =
          stateComponent (hT' i₀) (Bz i₀) w := fun w => by
        rw [hπ₀]
        exact hm.slide.map_stateComponent hrim' hfree' hS
          (htri ▸ readsState_triangleState _ _) (matches_layer q) (hT i₀) (hT' i₀) θ hmatch w
      have hev := hq ▸ c.even_exponent_renumber c' hsame (fun a b h => h) hold
        (c.samePlace_crossing_hole_mirror c' M hm hcorner hcorner')
        (c.crossing_lt_hole_mirror M hm hcorner) hneg hB' hB'₀
      have hsum : Even ((∑ x ∈ ((c'.state Bz)ᶜ : Finset (Fin D'.numCrossings)), (x : ℕ)) +
          ∑ x ∈ ((c.state B)ᶜ : Finset (Fin D.numCrossings)), (x : ℕ)) := by
        refine ⟨∑ x ∈ ((c.state B)ᶜ : Finset (Fin D.numCrossings)), (x : ℕ),
          congrArg (· + _) ?_⟩
        rw [← himage]
        exact M.sum_image_samePlace
      rw [(hℓ' _).1 htri θ hmatch, slotEntry_neg_one_pow_smul, smul_smul, ← pow_add,
        c.slotEntry_relabel_inv_eq_pointSurface c' hD hD' hsame hB' hπ
          (c.followsPoints_mirror_isotopyPoint c' hT hT' hD' hsame M hm.slide hcorner hcorner'
            hold hσ₀ hσ (hfollow B) q hS hπ₀ hπ) θ hmatch hπcomp]
      refine mirrorEntry_some_eq hD' hD ((if_pos hC).trans (if_pos himage.symm))
        (iff_of_true hsum (by simp only [Nat.even_iff] at hev ⊢; omega)) ?_
      exact congrArg (pointSurface R hD' hD _ _)
        (mirrorPoint_links_eq _)
    · have hnone : mirrorEntry R hD' hD (c'.state Bz) (c.state B)
          (M.rightLink ((c.state B)ᶜ : Finset (Fin D.numCrossings))
            ((c'.state Bz)ᶜ : Finset (Fin D'.numCrossings))) = 0 := by
        refine (congrArg (mirrorEntry R hD' hD _ _) ((if_pos hC).trans (if_neg fun e =>
          h (c'.state_injective (compl_injective (e.trans himage)))))).trans ?_
        exact smul_zero _
      refine ⟨fun hag => hnone.trans ?_, fun _ => hnone⟩
      have hne : Bz i₀ ≠ B' i₀ := fun e => h (funext fun i => by
        rcases eq_or_ne i i₀ with rfl | hi
        exacts [e, (hag i hi).trans (hB' i hi).symm])
      rw [(hℓ' _).2 (htri ▸ hne), slotEntry_zero, smul_zero]

/-- The links into a middle state, upside down, are the signed entries of the columns of the
renamings and the saddles beside a cap. -/
theorem mirrorEntry_middle (B : ∀ i, Finset (Fin (T i).numCrossings))
    (hq : B i₀ = triangleState v M.mirrorBase false (true, false))
    {ℓ : ∀ G, (⟨stateSmoothing (hT i₀) G⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT i₀) (B i₀)⟩}
    {ℓ' : ∀ G, (⟨stateSmoothing (hT' i₀) G⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT i₀) (B i₀)⟩}
    (hℓ : ∀ G, (G = B i₀ → ∀ θ hθ, ℓ G = (UndottedCob.relabelIso θ hθ).inv) ∧
      (G = triangleState v M.mirrorBase false (false, true) →
        ∃ u, IsSaddleCaps (hT i₀) (B i₀) (triangleState v M.mirrorBase false (false, false)) u ∧
          ℓ G = ((-1) ^ capSaddleExponent v : R) • u) ∧
      (G ≠ B i₀ → G ≠ triangleState v M.mirrorBase false (false, true) → ℓ G = 0))
    (hℓ' : ∀ G, (G = triangleState v' M.mirrorSlidBase false (true, false) →
        ∀ θ hθ, ℓ' G = ((-1) ^ ((({v 0} : Finset _).filter fun l => l < v 2).card +
            (({v' 2} : Finset _).filter fun l => l < v' 0).card) : R) •
          (UndottedCob.relabelIso θ hθ).inv) ∧
      (G = triangleState v' M.mirrorSlidBase false (false, true) →
        ∃ u, IsSaddleCaps (hT' i₀) (triangleState v' M.mirrorSlidBase false (true, false))
            (triangleState v' M.mirrorSlidBase false (false, false)) u ∧
          ℓ' G = ((-1) ^ (capSaddleExponent v' +
            ((({v 0} : Finset _).filter fun l => l < v 2).card +
              (({v' 2} : Finset _).filter fun l => l < v' 0).card)) : R) • u) ∧
      (G ≠ triangleState v' M.mirrorSlidBase false (true, false) →
        G ≠ triangleState v' M.mirrorSlidBase false (false, true) → ℓ' G = 0)) :
    (∀ Bz : ∀ i, Finset (Fin (T i).numCrossings),
      ((∀ i, i ≠ i₀ → Bz i = B i) → mirrorEntry R hD hD (c.state Bz) (c.state B)
          (M.leftLink ((c.state B)ᶜ : Finset (Fin D.numCrossings))
            ((c.state Bz)ᶜ : Finset (Fin D.numCrossings))) =
        ((-1) ^ (c.exponent Bz + c.exponent B) : R) •
          c.slotEntry c hD hD Bz B (ℓ (Bz i₀))) ∧
      (¬(∀ i, i ≠ i₀ → Bz i = B i) → mirrorEntry R hD hD (c.state Bz) (c.state B)
          (M.leftLink ((c.state B)ᶜ : Finset (Fin D.numCrossings))
            ((c.state Bz)ᶜ : Finset (Fin D.numCrossings))) = 0)) ∧
    ∀ Bz : ∀ i, Finset (Fin (T' i).numCrossings),
      ((∀ i (h : i ≠ i₀), Bz i = castState (hsame i h) (B i)) →
        mirrorEntry R hD' hD (c'.state Bz) (c.state B)
            (M.rightLink ((c.state B)ᶜ : Finset (Fin D.numCrossings))
              ((c'.state Bz)ᶜ : Finset (Fin D'.numCrossings))) =
          ((-1) ^ (c'.exponent Bz + c.exponent B) : R) •
            c'.slotEntry c hD' hD Bz B (ℓ' (Bz i₀))) ∧
      (¬(∀ i (h : i ≠ i₀), Bz i = castState (hsame i h) (B i)) →
        mirrorEntry R hD' hD (c'.state Bz) (c.state B)
            (M.rightLink ((c.state B)ᶜ : Finset (Fin D.numCrossings))
              ((c'.state Bz)ᶜ : Finset (Fin D'.numCrossings))) = 0) := by
  classical
  have hv := hm.slide.frame
  have hv' := hm.slide.frame'
  have hfree' : (T' i₀).numFreeCircles = 0 := hm.slide.numFreeCircles_eq.symm.trans hfree
  have h2 := M.mirrorBase_two
  have h2' := hm.third.trans h2
  have hne₂ : v 1 ≠ v 2 ∧ v 0 ≠ v 2 ∧ v' 1 ≠ v' 2 ∧ v' 0 ≠ v' 2 := by
    simp [v.injective.eq_iff, v'.injective.eq_iff]
  have hpair : triangleState v M.mirrorBase false (true, false) = {v 0, v 2} ∧
      triangleState v M.mirrorBase false (false, true) = {v 1, v 2} ∧
      triangleState v' M.mirrorSlidBase false (true, false) = {v' 0, v' 2} ∧
      triangleState v' M.mirrorSlidBase false (false, true) = {v' 1, v' 2} := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext x
      first
        | (obtain ⟨j, rfl⟩ := hv.exists_corner x
           fin_cases j <;> simp [hm.mem_iff, h2, v.injective.eq_iff])
        | (obtain ⟨j, rfl⟩ := hv'.exists_corner x
           fin_cases j <;> simp [hm.symm.mem_iff, h2', v'.injective.eq_iff])
  have hρ := c.samePlace_crossing_hole_mirror c' M hm hcorner hcorner'
  have hρv : ρ (v 0) = v' 1 ∧ ρ (v 1) = v' 0 ∧ ρ (v 2) = v' 2 :=
    ⟨hm.map_corner 0, hm.map_corner 1, hm.map_corner 2⟩
  have hlast := c.crossing_lt_hole_mirror M hm hcorner
  have hmono : StrictMono M.samePlace := fun a b h => h
  have hlast' := c.lt_hole_of_strictMono c' hsame hmono hold hρ hlast
  obtain ⟨hb, ha, hc⟩ := c.crossing_corners_mirror M hcorner
  have hab : c.crossing ⟨i₀, v 1⟩ < c.crossing ⟨i₀, v 0⟩ ∧
      c.crossing ⟨i₀, v 0⟩ < c.crossing ⟨i₀, v 2⟩ ∧
      c.crossing ⟨i₀, v 1⟩ < c.crossing ⟨i₀, v 2⟩ := by
    rw [ha, hb, hc]
    exact ⟨M.corner_lt_corner (j := 0) (k := 1) (by decide),
      M.corner_lt_corner (j := 1) (k := 2) (by decide),
      M.corner_lt_corner (j := 0) (k := 2) (by decide)⟩
  have hab' : c'.crossing ⟨i₀, v' 0⟩ < c'.crossing ⟨i₀, v' 1⟩ ∧
      c'.crossing ⟨i₀, v' 1⟩ < c'.crossing ⟨i₀, v' 2⟩ ∧
      c'.crossing ⟨i₀, v' 0⟩ < c'.crossing ⟨i₀, v' 2⟩ := by
    rw [← hρv.1, ← hρv.2.1, ← hρv.2.2, ← hρ, ← hρ, ← hρ]
    exact ⟨hmono hab.1, hmono hab.2.1, hmono hab.2.2⟩
  have hmemJ : M.crossingA ∈ ((c.state B)ᶜ : Finset (Fin D.numCrossings)) ∧
      M.crossingB ∉ ((c.state B)ᶜ : Finset (Fin D.numCrossings)) ∧
      M.crossingC ∉ ((c.state B)ᶜ : Finset (Fin D.numCrossings)) := by
    rw [← ha, ← hb, ← hc]
    refine ⟨Finset.mem_compl.2 fun h => ?_, fun h => Finset.mem_compl.1 h ?_,
      fun h => Finset.mem_compl.1 h ?_⟩
    · have h' := c.crossing_mem_state.1 h
      rw [hq, hm.mem_iff.2.1] at h'
      exact Bool.false_ne_true h'
    · exact c.crossing_mem_state.2 (by rw [hq, hm.mem_iff.1])
    · exact c.crossing_mem_state.2 (by rw [hq, hm.mem_iff.2.2]; simp [h2])
  have hdich : (({v 0} : Finset _).filter fun l => l < v 2).card +
      (({v 2} : Finset _).filter fun l => l < v 0).card = 1 := by
    rcases lt_or_gt_of_ne hne₂.2.1 with h | h <;>
      simp [Finset.filter_singleton, h, h.not_gt]
  have hS : ReadsState v M.mirrorBase (B i₀) (corners false (true, false)) :=
    hq ▸ readsState_triangleState _ _
  have hclosed : corners false (false, true) = fun _ => false := by decide
  have := hv.isEmpty_circle hrim hfree (hT i₀) hS (isOut_exit _ ⟨0, rfl⟩)
  refine ⟨fun Bz => ?_, fun Bz => ?_⟩
  · -- the projection from the first diagram
    obtain ⟨Bsm, hsm, hsm₀⟩ : ∃ X : ∀ i, Finset (Fin (T i).numCrossings),
        (∀ i, i ≠ i₀ → X i = B i) ∧
          X i₀ = triangleState v M.mirrorBase false (false, true) :=
      ⟨_, fun i h => Function.update_of_ne h _ _, Function.update_self i₀ _ B⟩
    have hstate : insert (M.crossingB : Fin D.numCrossings)
        (((c.state B)ᶜ : Finset (Fin D.numCrossings)).erase M.crossingA) =
        ((c.state Bsm)ᶜ : Finset (Fin D.numCrossings)) := by
      rw [← ha, ← hb]
      refine (compl_insert_erase (α := Fin D.numCrossings) hab.1.ne).symm.trans
        (congrArg (fun X : Finset (Fin D.numCrossings) => Xᶜ) ((c.insert_erase_state B _ _).trans
          (congrArg c.state (funext fun i => ?_))))
      rcases eq_or_ne i i₀ with rfl | h
      · rw [Function.update_self, hsm₀, hq, hpair.1, hpair.2.1,
          Finset.erase_insert (by simp [hne₂.2.1])]
      · rw [Function.update_of_ne h, hsm i h]
    by_cases h : Bz = B
    · subst h
      refine ⟨fun _ => ?_, fun hn => absurd (fun i _ => rfl) hn⟩
      rw [(hℓ _).1 rfl (Equiv.refl _) rfl,
        c.slotEntry_relabel_inv_eq_pointSurface c hD hD (i₀ := i₀) (fun i _ => rfl)
          (fun i _ => (castState_self _).symm) (π := fun _ => id) (fun i _ => rfl)
          (c.followsPoints_id hT Bz) _ _ fun q => map_refl_component _ _]
      exact mirrorEntry_some_eq hD hD (if_pos rfl) (iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩)
        (congrArg (pointSurface R hD hD _ _)
          (funext fun p => funext fun q => propext (exists_mirrorPoint_eq_iff p q)))
    by_cases h₁ : Bz = Bsm
    · subst h₁
      refine ⟨fun _ => ?_, fun hn => absurd hsm hn⟩
      obtain ⟨B₂, hB₂, hB₂₀⟩ : ∃ X : ∀ i, Finset (Fin (T i).numCrossings),
          (∀ i, i ≠ i₀ → X i = Bz i) ∧
            X i₀ = triangleState v M.mirrorBase false (false, false) :=
        ⟨_, fun i h => Function.update_of_ne h _ _, Function.update_self i₀ _ Bz⟩
      have hS' : ReadsState v M.mirrorBase (Bz i₀) fun _ => false := by
        rw [hsm₀, ← hclosed]
        exact readsState_triangleState _ _
      have hS₂ : ReadsState v M.mirrorBase (B₂ i₀) fun l => decide (l = 1) := by
        rw [hB₂₀, ← opened_corners.2.1]
        exact readsState_triangleState _ _
      have := hv.subsingleton_circle hrim hfree (hT i₀) hS'
      have := hv.isEmpty_circle hrim hfree (hT i₀) hS₂ (isOut_exit _ ⟨1, rfl⟩)
      obtain ⟨K, hK, -⟩ := hv.exists_smallCircle (hT i₀) hS'
      have hK' : stateComponent (hT i₀) (Bz i₀)
          (inl (cornerPlace (!M.clockwise) v M.mirrorBase (0, 1))) = circleComponent K :=
        (stateComponent_eq_of_stateSetoid (hT i₀) _
          (hv.state_small hS' (by decide : ¬IsOut ((0 : Fin 3), (1 : Fin 4))))).symm.trans hK
      have hcov : B₂ i₀ ⋖ B i₀ := by
        rw [hq, hB₂₀]
        exact (hm.covBys_odd h2).2.1.1
      obtain ⟨u, hu, hℓu⟩ := (hℓ _).2.1 hsm₀
      have hexp : Even (c.exponent Bz + c.exponent B +
          (({v 2} : Finset _).filter fun l => l < v 1).card +
            (({v 2} : Finset _).filter fun l => l < v 0).card) := by
        have e := c.exponent_add_holePairs c (i₀ := i₀) (B := B) (B' := Bz) (fun i _ => rfl) rfl
          (strictMono_id : StrictMono
            (id : Fin (VirtualTangleDiagram.ofLinkDiagram D).numCrossings → _))
          (fun i _ x => rfl) hlast hlast (fun i h => (hsm i h).trans (castState_self _).symm)
          (by rw [hq, hsm₀, hpair.1, hpair.2.1, Finset.card_pair hne₂.1,
            Finset.card_pair hne₂.2.1])
        rw [hq, hsm₀, hpair.1, hpair.2.1, c.holePairs_pair hab.2.2, c.holePairs_pair hab.2.1] at e
        simp only [Nat.even_iff]
        omega
      have hodd : Odd ((∑ x ∈ ((c.state Bz)ᶜ : Finset (Fin D.numCrossings)), (x : ℕ)) +
          ∑ x ∈ ((c.state B)ᶜ : Finset (Fin D.numCrossings)), (x : ℕ)) := by
        have e := (congrArg (fun X : Finset (Fin D.numCrossings) => ∑ x ∈ X, (x : ℕ))
          hstate).symm.trans (M.sum_exchange hmemJ.1 hmemJ.2.1)
        exact ⟨∑ x ∈ ((c.state B)ᶜ : Finset (Fin D.numCrossings)), (x : ℕ),
          (congrArg (· + _) e).trans
            ((Nat.add_right_comm _ 1 _).trans (congrArg (· + 1) (two_mul _).symm))⟩
      rw [hℓu, slotEntry_neg_one_pow_smul, smul_smul, ← pow_add]
      rw [c.slotEntry_saddleCaps_eq_pointSurface c hD hD (i₀ := i₀) (fun i _ => rfl)
        (fun i h => (hsm i h).trans (castState_self _).symm) (π := fun _ => id) (fun i _ => rfl)
        (c.followsPoints_id hT B) (Bₛ := B) (B₂ := B₂) (fun i h => (hsm i h).symm) hB₂ hcov
        (u := u) (by rw [hB₂₀]; exact hu) rfl (fun θ w => ?_)
        (by rw [hsm₀, hB₂₀]; exact small_matching_eq_second hm (hT i₀))
        (fun g w hw => hv.rename_of_arc hfree (hT i₀) hS' hS₂ g _ w hw)
        (fun g w => hv.exists_offCircle hrim hfree (hT i₀) hS' hS₂ g _ (by decide) hS w) hK']
      swap
      · obtain rfl : θ = Equiv.refl _ := Equiv.ext fun x => isEmptyElim x
        exact map_refl_component _ _
      have hpt : mirrorPoint D (inl (M.crossingB, M.t)) =
          inl (c.crossing ⟨i₀, v 0⟩, M.mirrorBase 0 + orientSlot (!M.clockwise) 1) := by
        refine Eq.symm ?_
        refine congrArg inl (((Prod.ext (hcorner 0) rfl :
          (c.crossing ⟨i₀, v 0⟩, M.mirrorBase 0 + orientSlot (!M.clockwise) 1) =
            (M.mirrorCornerEmb 0, M.mirrorBase 0 + orientSlot (!M.clockwise) 1)).trans
          (inl_injective (M.mirror_cornerPlace (0, 1)))).trans ?_)
        exact congrArg (D.rotateSlots (mirrorShift D)) (inl_injective
          ((M.cornerPlace_eq (reverse (0, 1))).trans (congrArg inl M.localSlot_eq.2.2.2.2.2.1)))
      refine mirrorEntry_some_eq hD hD ((if_neg fun e =>
        h (c.state_injective (compl_injective e))).trans (if_pos ⟨hmemJ.2.2, hstate.symm⟩)) ?_
          (pointSurface_congr R hD hD (fun p q h => ?_) fun p q h => ?_)
      · simp only [Nat.even_iff, Nat.odd_iff, capSaddleExponent] at hexp hodd ⊢
        omega
      · obtain ⟨q', p', ⟨rfl, h⟩, rfl, rfl⟩ := h
        exact ⟨_, _, ⟨rfl, fun e => h
          ((ReidemeisterOneData.markedCircle_mirrorPoint_iff D _ _ _).1
          (e.trans (congrArg (markedCircle · _) hpt.symm)))⟩, rfl, rfl⟩
      · obtain ⟨p', rfl⟩ := mirrorPoint_surjective D p
        exact ⟨_, _, ⟨p', p', ⟨rfl, fun e => h.2
          (((ReidemeisterOneData.markedCircle_mirrorPoint_iff D _ _ _).2 e).trans
            (congrArg (markedCircle · _) hpt))⟩, rfl, rfl⟩, rfl,
          (closedCircleOf_eq_iff hD _ q).2 h.1.symm⟩
    have hnone : mirrorEntry R hD hD (c.state Bz) (c.state B)
        (M.leftLink ((c.state B)ᶜ : Finset (Fin D.numCrossings))
          ((c.state Bz)ᶜ : Finset (Fin D.numCrossings))) = 0 := by
      refine (congrArg (mirrorEntry R hD hD _ _) ((if_neg fun e =>
        h (c.state_injective (compl_injective e))).trans (if_neg fun e =>
          h₁ (c.state_injective (compl_injective (e.2.trans hstate)))))).trans ?_
      exact smul_zero _
    refine ⟨fun hag => hnone.trans ?_, fun _ => hnone⟩
    rw [(hℓ _).2.2 (fun e => h (funext fun i => ?_)) (fun e => h₁ (funext fun i => ?_)),
      slotEntry_zero, smul_zero]
    all_goals rcases eq_or_ne i i₀ with rfl | hi
    exacts [e, hag i hi, e.trans hsm₀.symm, (hag i hi).trans (hsm i hi).symm]
  · -- the projection from the second diagram
    obtain ⟨Bs, hBs, hBs₀⟩ : ∃ X : ∀ i, Finset (Fin (T' i).numCrossings),
        (∀ i (h : i ≠ i₀), X i = castState (hsame i h) (B i)) ∧
          X i₀ = triangleState v' M.mirrorSlidBase false (false, true) :=
      ⟨_, fun i h => moveState_of_ne hsame B _ h, moveState_self hsame _ _⟩
    obtain ⟨Bb, hBb, hBb₀⟩ : ∃ X : ∀ i, Finset (Fin (T' i).numCrossings),
        (∀ i, i ≠ i₀ → X i = Bs i) ∧
          X i₀ = triangleState v' M.mirrorSlidBase false (true, false) :=
      ⟨_, fun i h => Function.update_of_ne h _ _, Function.update_self i₀ _ Bs⟩
    have himage := c.compl_image_state_mirror c' hsame M hm hcorner hcorner' hold hBs (by
      rw [hBs₀, hq, hpair.1, hpair.2.2.2, Finset.map_insert, Finset.map_singleton]
      simp [hρv.1, hρv.2.2])
    have hsab : M.samePlace M.crossingA = c'.crossing ⟨i₀, v' 0⟩ ∧
        M.samePlace M.crossingB = c'.crossing ⟨i₀, v' 1⟩ :=
      ⟨(congrArg M.samePlace ha).symm.trans ((hρ _).trans (by rw [hρv.2.1])),
        (congrArg M.samePlace hb).symm.trans ((hρ _).trans (by rw [hρv.1]))⟩
    have hbigon : insert (M.samePlace M.crossingB)
        (((c'.state Bs)ᶜ : Finset (Fin D'.numCrossings)).erase (M.samePlace M.crossingA)) =
        ((c'.state Bb)ᶜ : Finset (Fin D'.numCrossings)) := by
      rw [hsab.1, hsab.2]
      refine (compl_insert_erase (α := Fin D'.numCrossings) hab'.1.ne).symm.trans
        (congrArg (fun X : Finset (Fin D'.numCrossings) => Xᶜ)
          ((c'.insert_erase_state Bs _ _).trans (congrArg c'.state (funext fun i => ?_))))
      rcases eq_or_ne i i₀ with rfl | h
      · rw [Function.update_self, hBs₀, hBb₀, hpair.2.2.1, hpair.2.2.2,
          Finset.erase_insert (by simp [hne₂.2.2.1])]
      · rw [Function.update_of_ne h, hBb i h]
    have hbigon' : insert (M.samePlace M.crossingB)
        ((((c.state B)ᶜ : Finset (Fin D.numCrossings)).image M.samePlace).erase
          (M.samePlace M.crossingA)) = ((c'.state Bb)ᶜ : Finset (Fin D'.numCrossings)) :=
      (congrArg (fun X => insert (M.samePlace M.crossingB) (X.erase (M.samePlace M.crossingA)))
        himage).trans hbigon
    have hBb' : ∀ i (h : i ≠ i₀), Bb i = castState (hsame i h) (B i) := fun i h =>
      (hBb i h).trans (hBs i h)
    have hSb : ReadsState v' M.mirrorSlidBase (Bb i₀) (corners false (true, false)) :=
      hBb₀ ▸ readsState_triangleState _ _
    have := hv'.isEmpty_circle hrim' hfree' (hT' i₀) hSb (isOut_exit _ ⟨0, rfl⟩)
    have hmatch : (stateSmoothing (hT' i₀) (Bb i₀)).matching =
        (stateSmoothing (hT i₀) (B i₀)).matching := by
      rw [hBb₀, hq]
      exact middle_matching_eq hm (hT i₀) (hT' i₀)
    obtain ⟨π, hπ, hπ₀⟩ : ∃ π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot,
        (∀ i (h : i ≠ i₀), π i = castSpot (hsame i h)) ∧ π i₀ =
          triangleSpot (!M.clockwise) v' M.mirrorSlidBase (corners false (true, false)) F
            hm.slide.numFreeCircles_eq :=
      ⟨_, fun i h => (Function.update_of_ne h _ _).trans (hσ i h),
        Function.update_self (β := fun i => (c'.pieces i).Spot → (c.pieces i).Spot) i₀ _ σ⟩
    have hπcomp : ∀ θ w, Component.map θ hmatch (stateComponent (hT i₀) (B i₀) (π i₀ w)) =
        stateComponent (hT' i₀) (Bb i₀) w := fun θ w => by
      rw [hπ₀]
      exact hm.slide.map_stateComponent hrim' hfree' hS hSb matches_middle (hT i₀) (hT' i₀) θ
        hmatch w
    have hfol := c.followsPoints_mirror_bigonPoint c' hT hT' hD' hsame M hm.slide hcorner hcorner'
      hold hσ₀ hσ (hfollow B) hS hπ₀ hπ
    have hexp : ∀ (X : ∀ i, Finset (Fin (T' i).numCrossings)) (x : Fin (T' i₀).numCrossings),
        (∀ i (h : i ≠ i₀), X i = castState (hsame i h) (B i)) → X i₀ = {x, v' 2} → x ≠ v' 2 →
        c'.crossing ⟨i₀, x⟩ < c'.crossing ⟨i₀, v' 2⟩ →
        c'.exponent X + (({v 2} : Finset _).filter fun l => l < v 0).card =
          c.exponent B + (({v' 2} : Finset _).filter fun l => l < x).card := by
      intro X x hX hX₀ hx hlt
      have e := c.exponent_add_holePairs c' hsame hneg hmono hold hlast hlast' hX
        (by rw [hX₀, hq, hpair.1, Finset.card_pair hx, Finset.card_pair hne₂.2.1])
      rwa [hX₀, hq, hpair.1, c'.holePairs_pair hlt, c.holePairs_pair hab.2.1] at e
    have hsum : ∑ x ∈ ((c'.state Bs)ᶜ : Finset (Fin D'.numCrossings)), (x : ℕ) =
        ∑ x ∈ ((c.state B)ᶜ : Finset (Fin D.numCrossings)), (x : ℕ) := by
      rw [← himage]
      exact M.sum_image_samePlace
    by_cases h : Bz = Bb
    · subst h
      refine ⟨fun _ => ?_, fun hn => absurd hBb' hn⟩
      let θ := Equiv.equivOfIsEmpty (stateSmoothing (hT i₀) (B i₀)).Circle
        (stateSmoothing (hT' i₀) (Bz i₀)).Circle
      have hodd : Odd ((∑ x ∈ ((c'.state Bz)ᶜ : Finset (Fin D'.numCrossings)), (x : ℕ)) +
          ∑ x ∈ ((c.state B)ᶜ : Finset (Fin D.numCrossings)), (x : ℕ)) := by
        have e := (congrArg (fun X : Finset (Fin D'.numCrossings) => ∑ x ∈ X, (x : ℕ))
          hbigon').symm.trans (M.sum_exchange' hmemJ.1 hmemJ.2.1)
        exact ⟨∑ x ∈ ((c.state B)ᶜ : Finset (Fin D.numCrossings)), (x : ℕ),
          (congrArg (· + _) e).trans
            ((Nat.add_right_comm _ 1 _).trans (congrArg (· + 1) (two_mul _).symm))⟩
      rw [(hℓ' _).1 hBb₀ θ hmatch, slotEntry_neg_one_pow_smul, smul_smul, ← pow_add,
        c.slotEntry_relabel_inv_eq_pointSurface c' hD hD' hsame hBb' hπ hfol θ hmatch (hπcomp θ)]
      refine mirrorEntry_some_eq hD' hD ((if_neg hmemJ.2.2).trans (if_pos hbigon'.symm)) ?_
        (congrArg (pointSurface R hD' hD _ _)
          (mirrorPoint_links_eq _))
      have e := hexp Bz (v' 0) hBb' (hBb₀.trans hpair.2.2.1) hne₂.2.2.2 hab'.2.2
      simp only [Nat.even_iff, Nat.odd_iff] at hodd ⊢
      omega
    by_cases h₁ : Bz = Bs
    · subst h₁
      refine ⟨fun _ => ?_, fun hn => absurd hBs hn⟩
      obtain ⟨B₂, hB₂, hB₂₀⟩ : ∃ X : ∀ i, Finset (Fin (T' i).numCrossings),
          (∀ i, i ≠ i₀ → X i = Bz i) ∧
            X i₀ = triangleState v' M.mirrorSlidBase false (false, false) :=
        ⟨_, fun i h => Function.update_of_ne h _ _, Function.update_self i₀ _ Bz⟩
      have hS' : ReadsState v' M.mirrorSlidBase (Bz i₀) fun _ => false := by
        rw [hBs₀, ← hclosed]
        exact readsState_triangleState _ _
      have hS₂ : ReadsState v' M.mirrorSlidBase (B₂ i₀) fun l => decide (l = 1) := by
        rw [hB₂₀, ← opened_corners.2.1]
        exact readsState_triangleState _ _
      have := hv'.subsingleton_circle hrim' hfree' (hT' i₀) hS'
      have := hv'.isEmpty_circle hrim' hfree' (hT' i₀) hS₂ (isOut_exit _ ⟨1, rfl⟩)
      obtain ⟨K, -, hK⟩ := hv'.exists_smallCircle (hT' i₀) hS'
      have hcov : B₂ i₀ ⋖ Bb i₀ := by
        rw [hBb₀, hB₂₀]
        exact (hm.symm.covBys_odd h2').2.1.1
      obtain ⟨u, hu, hℓu⟩ := (hℓ' _).2.1 hBs₀
      rw [hℓu, slotEntry_neg_one_pow_smul, smul_smul, ← pow_add]
      rw [c.slotEntry_saddleCaps_eq_pointSurface c' hD hD' hsame hBs hπ hfol (Bₛ := Bb) (B₂ := B₂)
        hBb hB₂ hcov (u := u) (by rw [hBb₀, hB₂₀]; exact hu) hmatch hπcomp
        (by rw [hBs₀, hB₂₀]; exact small_matching_eq_second hm.symm (hT' i₀))
        (fun g w hw => hv'.rename_of_arc hfree' (hT' i₀) hS' hS₂ g _ w hw)
        (fun g w => hv'.exists_offCircle hrim' hfree' (hT' i₀) hS' hS₂ g _ (by decide) hSb w) hK]
      have hpt : mirrorPoint D' (M.slidPoint (inl (M.crossingB, M.t))) =
          inl (c'.crossing ⟨i₀, v' 1⟩, M.mirrorSlidBase 1 + orientSlot (!M.clockwise) 0) := by
        refine Eq.symm ?_
        refine Eq.trans (congrArg inl ((Prod.ext (hcorner' 1) rfl :
          (c'.crossing ⟨i₀, v' 1⟩, M.mirrorSlidBase 1 + orientSlot (!M.clockwise) 0) =
            (M.mirrorSlidCornerEmb 1, M.mirrorSlidBase 1 + orientSlot (!M.clockwise) 0)).trans
          (inl_injective (M.mirror_slidCornerPlace (1, 0))))) ?_
        have e := M.isTriangleMove.slide.map_corner (1, 0)
        rw [M.cornerPlace_eq] at e
        rw [M.slidPoint_inl, ← M.localSlot_eq.2.2.2.2.2.1]
        exact congrArg (fun y => inl (D'.rotateSlots (mirrorShift D') y)) (inl_injective e).symm
      refine mirrorEntry_some_eq hD' hD ((if_neg hmemJ.2.2).trans ((if_neg fun e =>
        h (c'.state_injective (compl_injective (e.trans hbigon')))).trans (if_pos himage.symm))) ?_
          (congrArg (pointSurface R hD' hD _ _) (funext fun p => funext fun q =>
            propext ((exists_mirrorPoint_across_iff _ hbigon' rfl _ p q).trans (and_congr_right'
              (iff_of_eq (congrArg (fun z => markedCircle p _ ≠ markedCircle z _) hpt))))))
      have e := hexp Bz (v' 1) hBs (hBs₀.trans hpair.2.2.2) hne₂.2.2.1 hab'.2.1
      simp only [Nat.even_iff, capSaddleExponent]
      omega
    have hnone : mirrorEntry R hD' hD (c'.state Bz) (c.state B)
        (M.rightLink ((c.state B)ᶜ : Finset (Fin D.numCrossings))
          ((c'.state Bz)ᶜ : Finset (Fin D'.numCrossings))) = 0 := by
      refine (congrArg (mirrorEntry R hD' hD _ _) ((if_neg hmemJ.2.2).trans
        ((if_neg fun e => h (c'.state_injective (compl_injective (e.trans hbigon')))).trans
          (if_neg fun e => h₁ (c'.state_injective (compl_injective (e.trans himage))))))).trans ?_
      exact smul_zero _
    refine ⟨fun hag => hnone.trans ?_, fun _ => hnone⟩
    rw [(hℓ' _).2.2 (fun e => h (funext fun i => ?_)) (fun e => h₁ (funext fun i => ?_)),
      slotEntry_zero, smul_zero]
    all_goals rcases eq_or_ne i i₀ with rfl | hi
    exacts [e.trans hBb₀.symm, (hag i hi).trans (hBb' i hi).symm, e.trans hBs₀.symm,
      (hag i hi).trans (hBs i hi).symm]

/-- **The other third move through cuts.** The maps of the two cuts given by a homotopy
equivalence of degree zero at the switched triangle are formal maps of the move and of its
inverse. -/
theorem exists_isFormalMoveMap_mirrorThree :
    ∃ E : HomotopyEquiv ((T i₀).bracket R (hT i₀)) ((T' i₀).bracket R (hT' i₀)),
      IsHomogeneousMap 0 E.hom ∧ IsHomogeneousMap 0 E.inv ∧
      (ReidemeisterMove.mirrorThree M).IsFormalMoveMap R hD hD'
        (c.map c' hD hD' (slotFamily i₀ E.hom)) ∧
      (ReidemeisterMove.mirrorThree M).IsFormalInverseMoveMap R hD hD'
        (c'.map c hD' hD (slotFamily i₀ E.inv)) := by
  classical
  obtain ⟨E, hE₁, hE₂, hlayer, hmiddle⟩ := exists_mirrorTrianglePiece_equiv (R := R) hm (hT i₀)
    (hT' i₀) hneg M.mirrorBase_two hfree hrim hrim'
  obtain ⟨hb, ha, hc⟩ := c.crossing_corners_mirror M hcorner
  have hcols : ∀ B : ∀ i, Finset (Fin (T i).numCrossings),
      M.InSummand ((c.state B)ᶜ : Finset (Fin D.numCrossings)) →
      ∃ (ℓ : ∀ G, (⟨stateSmoothing (hT i₀) G⟩ : UndottedCob R (k i₀)) ⟶
          ⟨stateSmoothing (hT i₀) (B i₀)⟩)
        (ℓ' : ∀ G, (⟨stateSmoothing (hT' i₀) G⟩ : UndottedCob R (k i₀)) ⟶
          ⟨stateSmoothing (hT i₀) (B i₀)⟩),
        (∀ r (a : (T i₀).Layer r), ∑ b : (T' i₀).Layer r, (E.hom.f r a b :
          (⟨stateSmoothing (hT i₀) a.1⟩ : UndottedCob R (k i₀)) ⟶
            ⟨stateSmoothing (hT' i₀) b.1⟩) ≫ ℓ' b.1 = ℓ a.1) ∧
        (∀ r (b : (T' i₀).Layer r), ∑ a : (T i₀).Layer r, (E.inv.f r b a :
          (⟨stateSmoothing (hT' i₀) b.1⟩ : UndottedCob R (k i₀)) ⟶
            ⟨stateSmoothing (hT i₀) a.1⟩) ≫ ℓ a.1 = ℓ' b.1) ∧
        (∀ Bz : ∀ i, Finset (Fin (T i).numCrossings),
          ((∀ i, i ≠ i₀ → Bz i = B i) → mirrorEntry R hD hD (c.state Bz) (c.state B)
              (M.leftLink ((c.state B)ᶜ : Finset (Fin D.numCrossings))
                ((c.state Bz)ᶜ : Finset (Fin D.numCrossings))) =
            ((-1) ^ (c.exponent Bz + c.exponent B) : R) •
              c.slotEntry c hD hD Bz B (ℓ (Bz i₀))) ∧
          (¬(∀ i, i ≠ i₀ → Bz i = B i) → mirrorEntry R hD hD (c.state Bz) (c.state B)
              (M.leftLink ((c.state B)ᶜ : Finset (Fin D.numCrossings))
                ((c.state Bz)ᶜ : Finset (Fin D.numCrossings))) = 0)) ∧
        ∀ Bz : ∀ i, Finset (Fin (T' i).numCrossings),
          ((∀ i (h : i ≠ i₀), Bz i = castState (hsame i h) (B i)) →
            mirrorEntry R hD' hD (c'.state Bz) (c.state B)
                (M.rightLink ((c.state B)ᶜ : Finset (Fin D.numCrossings))
                  ((c'.state Bz)ᶜ : Finset (Fin D'.numCrossings))) =
              ((-1) ^ (c'.exponent Bz + c.exponent B) : R) •
                c'.slotEntry c hD' hD Bz B (ℓ' (Bz i₀))) ∧
          (¬(∀ i (h : i ≠ i₀), Bz i = castState (hsame i h) (B i)) →
            mirrorEntry R hD' hD (c'.state Bz) (c.state B)
                (M.rightLink ((c.state B)ᶜ : Finset (Fin D.numCrossings))
                  ((c'.state Bz)ᶜ : Finset (Fin D'.numCrossings))) = 0) := by
    intro B hB
    have hext : ∀ i q, (v 0 ∈ B i₀ ↔ q.1 = true) → (v 1 ∈ B i₀ ↔ q.2 = true) →
        (v 2 ∈ B i₀ ↔ i = false) → B i₀ = triangleState v M.mirrorBase i q := by
      intro i q h₀ h₁ h₂
      ext x
      obtain ⟨j, rfl⟩ := hm.slide.frame.exists_corner x
      fin_cases j
      exacts [h₀.trans hm.mem_iff.1.symm, h₁.trans hm.mem_iff.2.1.symm,
        h₂.trans (hm.mem_iff.2.2.trans (by simp [M.mirrorBase_two])).symm]
    have hmem : ∀ x, c.crossing ⟨i₀, x⟩ ∈ ((c.state B)ᶜ : Finset (Fin D.numCrossings)) ↔
        x ∉ B i₀ := fun x => Finset.mem_compl.trans (not_congr c.crossing_mem_state)
    by_cases h₂ : v 2 ∈ B i₀
    · obtain ⟨hA, hB'⟩ := hB.resolve_left fun hC => (hmem _).1 (hc ▸ hC) h₂
      rw [← ha] at hA
      rw [← hb] at hB'
      have hq := hext false (true, false)
        (iff_of_true (not_not.1 (mt (hmem _).2 hB')) rfl)
        (iff_of_false ((hmem _).1 hA) Bool.false_ne_true) (iff_of_true h₂ rfl)
      obtain ⟨ℓ, ℓ', h, h', hl, hl'⟩ := hmiddle (B i₀) hq
      exact ⟨ℓ, ℓ', h, h', c.mirrorEntry_middle c' hD hD' hsame M hm hcorner hcorner' hold hneg
        hfree hrim hrim' hσ₀ hσ hfollow B hq hl hl'⟩
    · have hq := hext true (decide (v 0 ∈ B i₀), decide (v 1 ∈ B i₀)) (by simp) (by simp)
        (iff_of_false h₂ (by simp))
      obtain ⟨ℓ, ℓ', h, h', hl, hl'⟩ := hlayer _ (B i₀) hq
      exact ⟨ℓ, ℓ', h, h', c.mirrorEntry_layer c' hD hD' hsame M hm hcorner hcorner' hold hneg
        hfree hrim hrim' hσ₀ hσ hfollow B _ hq hl hl'⟩
  have hback : ∀ i (hi : i ≠ i₀) (X : Finset (Fin (T' i).numCrossings))
      (Y : Finset (Fin (T i).numCrossings)),
      castState (hsame i hi).symm X = Y ↔ X = castState (hsame i hi) Y := fun i hi X Y =>
    ⟨fun e => by rw [← e, castState_castState, castState_self],
      fun e => by rw [e, castState_castState, castState_self]⟩
  refine ⟨E, hE₁, hE₂, fun r X J hJ => ?_, fun r X J hJ => ?_⟩
  · obtain ⟨y, rfl⟩ := (c.layerEquiv (R := R) hT r).surjective J
    obtain ⟨ℓ, ℓ', h, -, hl, hl'⟩ := hcols (fun i => summandState (y.1 i)) hJ
    refine c.sum_slot_col c' c hD hD' hD hsame (fun i hi => (hsame i hi).symm) E.hom
      (fun i => summandState (y.1 i)) ℓ ℓ' h
      (fun A => mirrorEntry R hD hD A.1 (c.state fun i => summandState (y.1 i))
        (M.leftLink ((c.state fun i => summandState (y.1 i))ᶜ : Finset (Fin D.numCrossings))
          (A.1ᶜ : Finset (Fin D.numCrossings))))
      (fun A => mirrorEntry R hD' hD A.1 (c.state fun i => summandState (y.1 i))
        (M.rightLink ((c.state fun i => summandState (y.1 i))ᶜ : Finset (Fin D.numCrossings))
          (A.1ᶜ : Finset (Fin D'.numCrossings)))) (fun x => ?_) (fun z => ?_) X
    · exact ⟨fun e => (hl _).1 fun i hi => (castState_self _).symm.trans (e i hi),
        fun e => (hl _).2 fun e' => e fun i hi => (castState_self _).trans (e' i hi)⟩
    · exact ⟨fun e => (hl' _).1 fun i hi => (hback i hi _ _).1 (e i hi),
        fun e => (hl' _).2 fun e' => e fun i hi => (hback i hi _ _).2 (e' i hi)⟩
  · obtain ⟨y, rfl⟩ := (c.layerEquiv (R := R) hT r).surjective J
    obtain ⟨ℓ, ℓ', -, h, hl, hl'⟩ := hcols (fun i => summandState (y.1 i)) hJ
    refine c'.sum_slot_col c c hD' hD hD (fun i hi => (hsame i hi).symm) (fun _ _ => rfl) E.inv
      (fun i => summandState (y.1 i)) ℓ' ℓ h
      (fun A => mirrorEntry R hD' hD A.1 (c.state fun i => summandState (y.1 i))
        (M.rightLink ((c.state fun i => summandState (y.1 i))ᶜ : Finset (Fin D.numCrossings))
          (A.1ᶜ : Finset (Fin D'.numCrossings))))
      (fun A => mirrorEntry R hD hD A.1 (c.state fun i => summandState (y.1 i))
        (M.leftLink ((c.state fun i => summandState (y.1 i))ᶜ : Finset (Fin D.numCrossings))
          (A.1ᶜ : Finset (Fin D.numCrossings)))) (fun z => ?_) (fun x => ?_) X
    · exact ⟨fun e => (hl' _).1 fun i hi => (hback i hi _ _).1 (e i hi),
        fun e => (hl' _).2 fun e' => e fun i hi => (hback i hi _ _).2 (e' i hi)⟩
    · exact ⟨fun e => (hl _).1 fun i hi => (castState_self _).symm.trans (e i hi),
        fun e => (hl _).2 fun e' => e fun i hi => (castState_self _).trans (e' i hi)⟩

end Canon.BarNatan.Cut

end
