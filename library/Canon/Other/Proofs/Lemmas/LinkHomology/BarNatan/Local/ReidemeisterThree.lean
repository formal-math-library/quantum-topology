import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SlotRows
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelComposition
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.StepUniqueness

/-!
# A third move through cuts

Two diagrams that differ by a third move are cut along one arc diagram into pieces that agree
outside one hole, where a triangle is slid. There the links of the move are the rows of the
triangle piece, so the map of the two cuts given by its homotopy equivalence is a formal map of
the move.

## Main results

* `Canon.BarNatan.Cut.exists_isFormalMoveMap_three`.
-/

noncomputable section

namespace Canon.BarNatan.Cut

open CategoryTheory UnorientedVirtualTangleDiagram VirtualTangleDiagram LinkHomology Sum Smoothing
open ReidemeisterThreeData (leftLink rightLink)
open UnorientedVirtualTangleDiagram.Triangle (IsOut corners isOut_exit opened_corners matches_layer
  matches_middle)

section States

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : VirtualTangleDiagram 0} (c : Cut A T D) (c' : Cut A T' D') {i₀ : Fin d}

/-- The states of a cut diagram determine those of the pieces. -/
theorem state_injective : Function.Injective c.state := fun _ _ h =>
  A.joinedState_injective c.pieces (Finset.map_injective _ h)

/-- Exchanging a crossing of a state at a hole. -/
theorem insert_erase_state (B : ∀ i, Finset (Fin (T i).numCrossings))
    (a b : Fin (T i₀).numCrossings) :
    insert (c.crossing ⟨i₀, b⟩) ((c.state B).erase (c.crossing ⟨i₀, a⟩)) =
      c.state (Function.update B i₀ (insert b ((B i₀).erase a))) := by
  ext y
  obtain ⟨⟨i, w⟩, rfl⟩ := c.crossing.surjective y
  rw [Finset.mem_insert, Finset.mem_erase, c.crossing.injective.eq_iff, ne_eq,
    c.crossing.injective.eq_iff, c.crossing_mem_state, c.crossing_mem_state]
  rcases eq_or_ne i i₀ with rfl | h
  · simp
  · rw [Function.update_of_ne h]
    have : ∀ z, (⟨i, w⟩ : Σ j, Fin (T j).numCrossings) ≠ ⟨i₀, z⟩ := fun z e =>
      h (congrArg Sigma.fst e)
    simp [this]

/-- A state carried to the other diagram, with the crossings at the hole renumbered. -/
theorem image_state_eq_moveState (hsame : ∀ i, i ≠ i₀ → T i = T' i)
    {old : Fin D.numCrossings → Fin D'.numCrossings}
    (hold : ∀ i (h : i ≠ i₀) x, old (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
      finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)
    {ρ : Fin (T i₀).numCrossings ≃ Fin (T' i₀).numCrossings}
    (hρ : ∀ x, old (c.crossing ⟨i₀, x⟩) = c'.crossing ⟨i₀, ρ x⟩)
    (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    (c.state B).image old = c'.state (moveState hsame B ((B i₀).map ρ.toEmbedding)) := by
  ext y
  obtain ⟨⟨i, w⟩, rfl⟩ := c'.crossing.surjective y
  rw [c'.crossing_mem_state, Finset.mem_image]
  have key : ∀ {x : Fin (T i).numCrossings}, old (c.crossing ⟨i, x⟩) = c'.crossing ⟨i, w⟩ →
      ((∃ a ∈ c.state B, old a = c'.crossing ⟨i, w⟩) ↔ x ∈ B i) := by
    intro x hx
    refine ⟨fun ⟨a, ha, e⟩ => ?_, fun h => ⟨_, c.crossing_mem_state.2 h, hx⟩⟩
    obtain ⟨⟨j, z⟩, rfl⟩ := c.crossing.surjective a
    rw [← hx] at e
    suffices (⟨j, z⟩ : Σ j, Fin (T j).numCrossings) = ⟨i, x⟩ by
      obtain ⟨rfl, h⟩ := Sigma.mk.inj this
      exact eq_of_heq h ▸ c.crossing_mem_state.1 ha
    rcases eq_or_ne i i₀ with hi | hi <;> rcases eq_or_ne j i₀ with hj | hj
    · subst hi hj
      rw [hρ, hρ] at e
      exact congrArg _ (ρ.injective (eq_of_heq (Sigma.mk.inj (c'.crossing.injective e)).2))
    · subst hi
      rw [hρ, hold j hj] at e
      exact absurd (congrArg Sigma.fst (c'.crossing.injective e)) hj
    · subst hj
      rw [hρ, hold i hi] at e
      exact absurd (congrArg Sigma.fst (c'.crossing.injective e)).symm hi
    · rw [hold i hi, hold j hj] at e
      obtain ⟨rfl, h⟩ := Sigma.mk.inj (c'.crossing.injective e)
      exact congrArg _ ((finCongr _).injective (eq_of_heq h))
  rcases eq_or_ne i i₀ with rfl | h
  · obtain ⟨x, rfl⟩ := ρ.surjective w
    rw [key (hρ x), moveState_self]
    simp
  · obtain ⟨x, rfl⟩ := (finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings)
      (hsame i h))).surjective w
    rw [key (hold i h x), moveState_of_ne hsame _ _ h, mem_castState]

theorem holePairs_singleton (a : Fin (T i₀).numCrossings) : c.holePairs i₀ {a} = 0 := by
  simp [holePairs]

variable {ρ : Fin (T i₀).numCrossings ≃ Fin (T' i₀).numCrossings}
  {old : Fin D.numCrossings → Fin D'.numCrossings} (hsame : ∀ i, i ≠ i₀ → T i = T' i)
  (hmono : StrictMono old)
  (hold : ∀ i (h : i ≠ i₀) x, old (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
    finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)
  (hρ : ∀ x, old (c.crossing ⟨i₀, x⟩) = c'.crossing ⟨i₀, ρ x⟩)
  (hlast : ∀ i, i ≠ i₀ → ∀ x z, c.crossing ⟨i, x⟩ < c.crossing ⟨i₀, z⟩)

include hmono hold hρ hlast

/-- An increasing correspondence keeps the crossings at the hole last. -/
theorem lt_hole_of_strictMono (i : Fin d) (hi : i ≠ i₀) (x : Fin (T' i).numCrossings)
    (z : Fin (T' i₀).numCrossings) : c'.crossing ⟨i, x⟩ < c'.crossing ⟨i₀, z⟩ := by
  obtain ⟨x, rfl⟩ := (finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings)
    (hsame i hi))).surjective x
  obtain ⟨z, rfl⟩ := ρ.surjective z
  rw [← hold i hi, ← hρ]
  exact hmono (hlast i hi x z)

/-- Corresponding states have signs that differ by the inversions of the renumbering at the
hole. -/
theorem even_exponent_renumber {B : ∀ i, Finset (Fin (T i).numCrossings)}
    {B' : ∀ i, Finset (Fin (T' i).numCrossings)}
    (hneg : (T' i₀).numNegative = (T i₀).numNegative)
    (hB : ∀ i (h : i ≠ i₀), B' i = castState (hsame i h) (B i))
    (hB₀ : B' i₀ = (B i₀).map ρ.toEmbedding) :
    Even (c.exponent B + c'.exponent B' + invertedPairs ρ (B i₀)) := by
  have e := c.exponent_add_holePairs c' hsame hneg hmono hold hlast
    (c.lt_hole_of_strictMono c' hsame hmono hold hρ hlast) hB (by rw [hB₀, Finset.card_map])
  have hparity := even_inversionsOn_comp (f := ρ) (g := fun x => c'.crossing ⟨i₀, x⟩) ρ.injective
    (fun x y e => eq_of_heq (Sigma.mk.inj (c'.crossing.injective e)).2) (B i₀)
  have h₁ : inversionsOn ρ (B i₀) = invertedPairs ρ (B i₀) := by
    rw [invertedPairs, Finset.card_filter, Finset.sum_product]
    rfl
  have h₂ : inversionsOn (fun x => c'.crossing ⟨i₀, x⟩) ((B i₀).image ρ) =
      c'.holePairs i₀ (B' i₀) := by
    rw [hB₀, Finset.map_eq_image]
    rfl
  have h₃ : inversionsOn ((fun x => c'.crossing ⟨i₀, x⟩) ∘ ρ) (B i₀) =
      c.holePairs i₀ (B i₀) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => if_congr
      (and_congr Iff.rfl (by
        simp only [Function.comp_apply, ← hρ]
        exact hmono.lt_iff_lt)) rfl rfl
  rw [h₁, h₂, h₃] at hparity
  simp only [Nat.even_iff] at hparity ⊢
  omega

end States

/-- Renaming nothing keeps each component. -/
theorem map_refl_component {n : ℕ} {S : Smoothing n} (κ : S.Component)
    (hm : S.matching = S.matching) : Component.map (Equiv.refl S.Circle) hm κ = κ := by
  induction κ using Quot.ind with
  | mk z => rcases z with z | z <;> rfl

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} {R : Type} [CommRing R]
  (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
  (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D'))
  {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) {i₀ : Fin d}
  (hsame : ∀ i, i ≠ i₀ → T i = T' i) (M : ReidemeisterThreeData D D') {O : Type} [Fintype O]
  [LinearOrder O] [IsEmpty O] {o : O ↪ Fin (T i₀).numCrossings}
  {o' : O ↪ Fin (T' i₀).numCrossings} {v : Fin 3 ↪ Fin (T i₀).numCrossings}
  {v' : Fin 3 ↪ Fin (T' i₀).numCrossings} {F : (T i₀).Place ≃ (T' i₀).Place}
  {ρ : Fin (T i₀).numCrossings ≃ Fin (T' i₀).numCrossings}
  (hm : IsTriangleMove (D := (T i₀).toUnorientedVirtualTangleDiagram)
    (D' := (T' i₀).toUnorientedVirtualTangleDiagram) M.clockwise o o' v M.triangleBase v' M.slidBase
      F ρ)
  (hcorner : ∀ j, c.crossing ⟨i₀, v j⟩ = M.cornerEmb j)
  (hcorner' : ∀ j, c'.crossing ⟨i₀, v' j⟩ = M.slidCornerEmb j)
  (hold : ∀ i (h : i ≠ i₀) x, M.samePlace (c.crossing ⟨i, x⟩) = c'.crossing ⟨i,
    finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings) (hsame i h)) x⟩)

omit [Fintype O] [LinearOrder O] in
include hm hcorner hcorner' in
/-- At the hole crossings in the same place go along the renumbering. -/
theorem samePlace_crossing_hole (x : Fin (T i₀).numCrossings) :
    M.samePlace (c.crossing ⟨i₀, x⟩) = c'.crossing ⟨i₀, ρ x⟩ := by
  obtain ⟨j, rfl⟩ := hm.slide.frame.exists_corner x
  rw [hm.map_corner, hcorner, hcorner']
  have hs : ∀ j, M.slidCornerEmb j = M.samePlace (M.corner (Equiv.swap 0 1 j)) := fun j =>
    congrArg (Fin.cast M.numCrossings_eq) (M.corner_injective.swap_apply 0 1 j)
  refine Eq.trans ?_ (hs _).symm
  refine congrArg (fun j => M.samePlace (M.corner j)) ?_
  revert j
  decide

omit [Fintype O] [LinearOrder O] in
include hm hcorner in
/-- The crossings at the hole come last. -/
theorem crossing_lt_hole (i : Fin d) (hi : i ≠ i₀) (x : Fin (T i).numCrossings)
    (z : Fin (T i₀).numCrossings) : c.crossing ⟨i, x⟩ < c.crossing ⟨i₀, z⟩ := by
  obtain ⟨j, rfl⟩ := hm.slide.frame.exists_corner z
  rw [hcorner]
  exact M.lt_corner (fun l e => hi (congrArg Sigma.fst (c.crossing.injective
    (e.symm.trans (hcorner l).symm)))) j

omit [Fintype O] [LinearOrder O] in
include hm hcorner hcorner' hold in
/-- Corresponding states have signs that differ by the inversions of the renumbering. -/
theorem even_exponent_slide {B : ∀ i, Finset (Fin (T i).numCrossings)}
    {B' : ∀ i, Finset (Fin (T' i).numCrossings)}
    (hneg : (T' i₀).numNegative = (T i₀).numNegative)
    (hB : ∀ i (h : i ≠ i₀), B' i = castState (hsame i h) (B i)) :
    (B' i₀ = (B i₀).map ρ.toEmbedding →
        Even (c.exponent B + c'.exponent B' + invertedPairs ρ (B i₀))) ∧
      ((∃ a, B i₀ = {a}) → (∃ b, B' i₀ = {b}) → Even (c.exponent B + c'.exponent B')) := by
  have hρ := c.samePlace_crossing_hole c' M hm hcorner hcorner'
  have hmono : StrictMono M.samePlace := fun a b h => h
  have hlast := c.crossing_lt_hole M hm hcorner
  refine ⟨fun h => c.even_exponent_renumber c' hsame hmono hold hρ hlast hneg hB h,
    fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  have e := c.exponent_add_holePairs c' hsame hneg hmono hold hlast
    (c.lt_hole_of_strictMono c' hsame hmono hold hρ hlast) hB
    (by rw [ha, hb, Finset.card_singleton, Finset.card_singleton])
  rw [ha, hb, holePairs_singleton, holePairs_singleton, add_zero, add_zero] at e
  exact ⟨c.exponent B, by rw [e]⟩

variable (hneg : (T' i₀).numNegative = (T i₀).numNegative)
  (hfree : (T i₀).numFreeCircles = 0)
  (hrim : ∀ x, IsOut x → ∃ i, (T i₀).edge (cornerPlace M.clockwise v M.triangleBase x) = inr i)
  (hrim' : ∀ x, IsOut x → ∃ i, (T' i₀).edge (cornerPlace M.clockwise v' M.slidBase x) = inr i)
  {σ : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
  (hσ₀ : σ i₀ = Sum.map F.symm (Fin.cast hm.slide.numFreeCircles_eq.symm))
  (hσ : ∀ i (h : i ≠ i₀), σ i = castSpot (hsame i h))
  (hfollow : ∀ B, c.FollowsPoints c' hT B σ M.slidPoint)

include hm hcorner hcorner' hold hneg hfree hrim hrim' hσ₀ hσ hfollow hT hT' hD hD'

/-- The links at a state of the layer are the signed entries of the rows of the renamings. -/
theorem linkEntry_layer (B : ∀ i, Finset (Fin (T i).numCrossings)) (q : Bool × Bool)
    (hq : B i₀ = triangleState v M.triangleBase true q)
    {ℓ : ∀ G, (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT i₀) G⟩}
    {ℓ' : ∀ G, (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT' i₀) G⟩}
    (hℓ : ∀ G, (G = B i₀ → ∀ θ hθ, ℓ G = (UndottedCob.relabelIso θ hθ).hom) ∧
      (G ≠ B i₀ → ℓ G = 0))
    (hℓ' : ∀ G, (G = triangleState v' M.slidBase true q.swap → ∀ θ hθ, ℓ' G =
        ((-1) ^ invertedPairs ρ (triangleState v M.triangleBase true q) : R) •
          (UndottedCob.relabelIso θ hθ).hom) ∧
      (G ≠ triangleState v' M.slidBase true q.swap → ℓ' G = 0)) :
    (∀ Bz : ∀ i, Finset (Fin (T i).numCrossings),
      ((∀ i, i ≠ i₀ → Bz i = B i) → linkEntry R hD hD (c.state B) (c.state Bz)
          (M.leftLink (c.state B) (c.state Bz)) =
        ((-1) ^ (c.exponent B + c.exponent Bz) : R) •
          c.slotEntry c hD hD B Bz (ℓ (Bz i₀))) ∧
      (¬(∀ i, i ≠ i₀ → Bz i = B i) → linkEntry R hD hD (c.state B) (c.state Bz)
          (M.leftLink (c.state B) (c.state Bz)) = 0)) ∧
    ∀ Bz : ∀ i, Finset (Fin (T' i).numCrossings),
      ((∀ i (h : i ≠ i₀), Bz i = castState (hsame i h) (B i)) →
        linkEntry R hD hD' (c.state B) (c'.state Bz) (M.rightLink (c.state B) (c'.state Bz)) =
          ((-1) ^ (c.exponent B + c'.exponent Bz) : R) •
            c.slotEntry c' hD hD' B Bz (ℓ' (Bz i₀))) ∧
      (¬(∀ i (h : i ≠ i₀), Bz i = castState (hsame i h) (B i)) →
        linkEntry R hD hD' (c.state B) (c'.state Bz) (M.rightLink (c.state B) (c'.state Bz)) =
          0) := by
  classical
  have hS : ReadsState v M.triangleBase (B i₀) (corners true q) :=
    hq ▸ readsState_triangleState _ _
  have hC : M.crossingC ∈ c.state B := by
    show M.cornerEmb 2 ∈ c.state B
    rw [← hcorner, c.crossing_mem_state, hq, hm.mem_iff.2.2]
    simp [M.triangleBase_two]
  have := hm.slide.frame.isEmpty_circle hrim hfree (hT i₀) hS (isOut_exit _ ⟨2, rfl⟩)
  refine ⟨fun Bz => ?_, fun Bz => ?_⟩
  · by_cases h : Bz = B
    · subst h
      refine ⟨fun _ => ?_, fun hn => absurd (fun i _ => rfl) hn⟩
      refine (congrArg (linkEntry R hD hD _ _) (if_pos rfl)).trans ?_
      rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
        (hℓ _).1 rfl (Equiv.refl _) rfl,
        c.slotEntry_relabel_eq_pointSurface c hD hD (i₀ := i₀) (fun i _ => rfl)
          (fun i _ => (castState_self _).symm) (π := fun _ => id) (fun i _ => rfl)
          (c.followsPoints_id hT Bz) _ _ fun q => map_refl_component _ _]
      exact congrArg (pointSurface R hD hD _ _) (funext fun p => funext fun q => propext eq_comm)
    · have hnone : linkEntry R hD hD (c.state B) (c.state Bz)
          (M.leftLink (c.state B) (c.state Bz)) = 0 := by
        exact congrArg (linkEntry R hD hD _ _)
          ((if_neg fun e => h (c.state_injective e)).trans (if_neg fun e => e.1 hC))
      refine ⟨fun hag => hnone.trans ?_, fun _ => hnone⟩
      have hne : Bz i₀ ≠ B i₀ := fun e => h (funext fun i => by
        rcases eq_or_ne i i₀ with rfl | hi
        exacts [e, hag i hi])
      rw [(hℓ _).2 hne, slotEntry_zero, smul_zero]
  · have hsameState := c.image_state_eq_moveState c' hsame hold
      (c.samePlace_crossing_hole c' M hm hcorner hcorner') B
    obtain ⟨B', hB', hB'₀⟩ : ∃ B' : ∀ i, Finset (Fin (T' i).numCrossings),
        (∀ i (h : i ≠ i₀), B' i = castState (hsame i h) (B i)) ∧
          B' i₀ = (B i₀).map ρ.toEmbedding :=
      ⟨_, fun i h => moveState_of_ne hsame _ _ h, moveState_self hsame _ _⟩
    have himage : (c.state B).image M.samePlace = c'.state B' := by
      refine hsameState.trans (congrArg c'.state (funext fun i => ?_))
      rcases eq_or_ne i i₀ with rfl | h
      · rw [moveState_self, hB'₀]
      · rw [moveState_of_ne hsame _ _ h, hB' i h]
    have htri : B' i₀ = triangleState v' M.slidBase true q.swap := by
      rw [hB'₀, hq, hm.map_triangleState]
    by_cases h : Bz = B'
    · subst h
      refine ⟨fun _ => ?_, fun hn => absurd hB' hn⟩
      have hmatch : (stateSmoothing (hT' i₀) (Bz i₀)).matching =
          (stateSmoothing (hT i₀) (B i₀)).matching := by
        rw [htri, hq]
        exact layer_matching_eq hm (hT i₀) (hT' i₀) q
      have := hm.slide.frame'.isEmpty_circle hrim' (hm.slide.numFreeCircles_eq.symm.trans hfree)
        (hT' i₀) (B := Bz i₀) (htri ▸ readsState_triangleState _ _) (isOut_exit _ ⟨2, rfl⟩)
      let θ := Equiv.equivOfIsEmpty (stateSmoothing (hT i₀) (B i₀)).Circle
        (stateSmoothing (hT' i₀) (Bz i₀)).Circle
      let π := Function.update σ i₀ (triangleSpot M.clockwise v' M.slidBase (corners true q.swap) F
        hm.slide.numFreeCircles_eq)
      have hπ : ∀ i (hi : i ≠ i₀), π i = castSpot (hsame i hi) := fun i hi =>
        (Function.update_of_ne hi _ _).trans (hσ i hi)
      have hπ₀ := fun w => (congrArg (fun g => Component.map θ hmatch
          (stateComponent (hT i₀) (B i₀) (g w)))
          (Function.update_self (β := fun i => (c'.pieces i).Spot → (c.pieces i).Spot) i₀
            (triangleSpot M.clockwise v' M.slidBase (corners true q.swap) F
              hm.slide.numFreeCircles_eq) σ)).trans
        (hm.slide.map_stateComponent hrim' (hm.slide.numFreeCircles_eq.symm.trans hfree) hS
          (htri ▸ readsState_triangleState _ _) (matches_layer q) (hT i₀) (hT' i₀) θ hmatch w)
      have hev : Even (c.exponent B + c'.exponent Bz +
          invertedPairs ρ (triangleState v M.triangleBase true q)) :=
        hq ▸ (c.even_exponent_slide c' hsame M hm hcorner hcorner' hold hneg hB').1 hB'₀
      refine (congrArg (linkEntry R hD hD' _ _) ((if_pos hC).trans (if_pos himage.symm))).trans ?_
      rw [(hℓ' _).1 htri θ hmatch, slotEntry_neg_one_pow_smul, smul_smul, ← pow_add,
        hev.neg_one_pow,
        one_smul, c.slotEntry_relabel_eq_pointSurface c' hD hD' hsame hB' hπ
          (c.followsPoints_isotopyPoint c' hT hT' hD' hsame M hm.slide hcorner hcorner' hold hσ₀
            hσ (hfollow B) q hS (Function.update_self ..) hπ) θ hmatch hπ₀]
      rfl
    · have hnone : linkEntry R hD hD' (c.state B) (c'.state Bz)
          (M.rightLink (c.state B) (c'.state Bz)) = 0 := by
        exact congrArg (linkEntry R hD hD' _ _) ((if_pos hC).trans
          (if_neg fun e => h (c'.state_injective (e.trans himage))))
      refine ⟨fun hag => hnone.trans ?_, fun _ => hnone⟩
      have hne : Bz i₀ ≠ B' i₀ := fun e => h (funext fun i => by
        rcases eq_or_ne i i₀ with rfl | hi
        exacts [e, (hag i hi).trans (hB' i hi).symm])
      rw [(hℓ' _).2 (htri ▸ hne), slotEntry_zero, smul_zero]

/-- The links at a middle state are the signed entries of the rows of the renamings and the
saddles beside a disc. -/
theorem linkEntry_middle (B : ∀ i, Finset (Fin (T i).numCrossings))
    (hq : B i₀ = triangleState v M.triangleBase false (true, false))
    {ℓ : ∀ G, (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT i₀) G⟩}
    {ℓ' : ∀ G, (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
      ⟨stateSmoothing (hT' i₀) G⟩}
    (hℓ : ∀ G, (G = B i₀ → ∀ θ hθ, ℓ G = (UndottedCob.relabelIso θ hθ).hom) ∧
      (G = triangleState v M.triangleBase false (false, true) →
        IsSaddleDiscs (hT i₀) (B i₀) (triangleState v M.triangleBase false (true, true)) (ℓ G)) ∧
      (G ≠ B i₀ → G ≠ triangleState v M.triangleBase false (false, true) → ℓ G = 0))
    (hℓ' : ∀ G, (G = triangleState v' M.slidBase false (true, false) →
        ∀ θ hθ, ℓ' G = (UndottedCob.relabelIso θ hθ).hom) ∧
      (G = triangleState v' M.slidBase false (false, true) →
        IsSaddleDiscs (hT' i₀) (triangleState v' M.slidBase false (true, false))
          (triangleState v' M.slidBase false (true, true)) (ℓ' G)) ∧
      (G ≠ triangleState v' M.slidBase false (true, false) →
        G ≠ triangleState v' M.slidBase false (false, true) → ℓ' G = 0)) :
    (∀ Bz : ∀ i, Finset (Fin (T i).numCrossings),
      ((∀ i, i ≠ i₀ → Bz i = B i) → linkEntry R hD hD (c.state B) (c.state Bz)
          (M.leftLink (c.state B) (c.state Bz)) =
        ((-1) ^ (c.exponent B + c.exponent Bz) : R) •
          c.slotEntry c hD hD B Bz (ℓ (Bz i₀))) ∧
      (¬(∀ i, i ≠ i₀ → Bz i = B i) → linkEntry R hD hD (c.state B) (c.state Bz)
          (M.leftLink (c.state B) (c.state Bz)) = 0)) ∧
    ∀ Bz : ∀ i, Finset (Fin (T' i).numCrossings),
      ((∀ i (h : i ≠ i₀), Bz i = castState (hsame i h) (B i)) →
        linkEntry R hD hD' (c.state B) (c'.state Bz) (M.rightLink (c.state B) (c'.state Bz)) =
          ((-1) ^ (c.exponent B + c'.exponent Bz) : R) •
            c.slotEntry c' hD hD' B Bz (ℓ' (Bz i₀))) ∧
      (¬(∀ i (h : i ≠ i₀), Bz i = castState (hsame i h) (B i)) →
        linkEntry R hD hD' (c.state B) (c'.state Bz) (M.rightLink (c.state B) (c'.state Bz)) =
          0) := by
  classical
  have hv := hm.slide.frame
  have hv' := hm.slide.frame'
  have hfree' : (T' i₀).numFreeCircles = 0 := hm.slide.numFreeCircles_eq.symm.trans hfree
  have h2 := M.triangleBase_two
  have h2' := hm.third.trans h2
  have hsing : ∀ b : Bool, triangleState v M.triangleBase false (b, !b) = {v (if b then 0 else 1)} ∧
      triangleState v' M.slidBase false (b, !b) = {v' (if b then 0 else 1)} := fun b => by
    constructor <;>
    · ext x
      simp only [triangleState, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.exists_fin_succ, corners]
      cases b <;>
        simp [hm.first.1, hm.first.2, hm.second.1, hm.second.2, h2, h2', eq_comm]
  have hB : B i₀ = {v 0} := hq.trans (hsing true).1
  have hS : ReadsState v M.triangleBase (B i₀) (corners false (true, false)) :=
    hq ▸ readsState_triangleState _ _
  have hclosed : corners false (false, true) = fun _ => false := by decide
  have := hv.isEmpty_circle hrim hfree (hT i₀) hS (isOut_exit _ ⟨0, rfl⟩)
  have hC : M.crossingC ∉ c.state B := by
    show M.cornerEmb 2 ∉ c.state B
    rw [← hcorner, c.crossing_mem_state, hq, hm.mem_iff.2.2]
    simp [h2]
  have hA : ∀ x, c.crossing ⟨i₀, v x⟩ = M.corner x := hcorner
  have heven := fun (Bz : ∀ i, Finset (Fin (T' i).numCrossings))
      (hz : ∀ i (h : i ≠ i₀), Bz i = castState (hsame i h) (B i)) (b) (hb : Bz i₀ = {b}) =>
    ((c.even_exponent_slide c' hsame M hm hcorner hcorner' hold hneg hz).2 ⟨_, hB⟩ ⟨b, hb⟩)
  refine ⟨fun Bz => ?_, fun Bz => ?_⟩
  · -- the inclusion into the first diagram
    obtain ⟨Bsm, hsm, hsm₀⟩ : ∃ X : ∀ i, Finset (Fin (T i).numCrossings),
        (∀ i, i ≠ i₀ → X i = B i) ∧ X i₀ = {v 1} :=
      ⟨_, fun i h => Function.update_of_ne h _ _, Function.update_self i₀ _ B⟩
    have hstate : insert M.crossingB ((c.state B).erase M.crossingA) = c.state Bsm := by
      refine ((congrArg₂ (fun a b => insert b ((c.state B).erase a)) (hA 0).symm (hA 1).symm).trans
        (c.insert_erase_state B _ _)).trans (congrArg c.state (funext fun i => ?_))
      rcases eq_or_ne i i₀ with rfl | h
      · rw [Function.update_self, hsm₀, hB]
        simp
      · rw [Function.update_of_ne h, hsm i h]
    by_cases h : Bz = B
    · subst h
      refine ⟨fun _ => ?_, fun hn => absurd (fun i _ => rfl) hn⟩
      refine (congrArg (linkEntry R hD hD _ _) (if_pos rfl)).trans ?_
      rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
        (hℓ _).1 rfl (Equiv.refl _) rfl,
        c.slotEntry_relabel_eq_pointSurface c hD hD (i₀ := i₀) (fun i _ => rfl)
          (fun i _ => (castState_self _).symm) (π := fun _ => id) (fun i _ => rfl)
          (c.followsPoints_id hT Bz) _ _ fun q => map_refl_component _ _]
      exact congrArg (pointSurface R hD hD _ _) (funext fun p => funext fun q => propext eq_comm)
    by_cases h₁ : Bz = Bsm
    · subst h₁
      refine ⟨fun _ => ?_, fun hn => absurd hsm hn⟩
      obtain ⟨B₂, hB₂, hB₂₀⟩ : ∃ X : ∀ i, Finset (Fin (T i).numCrossings),
          (∀ i, i ≠ i₀ → X i = Bz i) ∧
            X i₀ = triangleState v M.triangleBase false (true, true) :=
        ⟨_, fun i h => Function.update_of_ne h _ _, Function.update_self i₀ _ Bz⟩
      have hsmall : Bz i₀ = triangleState v M.triangleBase false (false, true) :=
        hsm₀.trans (hsing false).1.symm
      have hS' : ReadsState v M.triangleBase (Bz i₀) fun _ => false := by
        rw [hsmall, ← hclosed]
        exact readsState_triangleState _ _
      have hS₂ : ReadsState v M.triangleBase (B₂ i₀) fun l => decide (l = 0) := by
        rw [hB₂₀, ← opened_corners.1]
        exact readsState_triangleState _ _
      have := hv.subsingleton_circle hrim hfree (hT i₀) hS'
      have := hv.isEmpty_circle hrim hfree (hT i₀) hS₂ (isOut_exit _ ⟨0, rfl⟩)
      obtain ⟨K, -, hK⟩ := hv.exists_smallCircle (hT i₀) hS'
      have hcov : B i₀ ⋖ B₂ i₀ := by
        rw [hq, hB₂₀]
        exact (hm.covBys_even h2).2.1.1
      have heq : (-1 : R) ^ (c.exponent B + c.exponent Bz) = 1 := by
        refine Even.neg_one_pow ?_
        have hmono :
            StrictMono (id : Fin (VirtualTangleDiagram.ofLinkDiagram D).numCrossings → _) :=
          fun a b h => h
        have hlast := c.crossing_lt_hole M hm hcorner
        have e := c.exponent_add_holePairs c (i₀ := i₀) (B := B) (B' := Bz) (fun i _ => rfl) rfl
          hmono (fun i _ x => rfl) hlast hlast (fun i h => (hsm i h).trans (castState_self _).symm)
          (by rw [hB, hsm₀, Finset.card_singleton, Finset.card_singleton])
        rw [hB, hsm₀, holePairs_singleton, holePairs_singleton, add_zero, add_zero] at e
        exact ⟨c.exponent B, by rw [e]⟩
      refine (congrArg (linkEntry R hD hD _ _)
        ((if_neg fun e => h (c.state_injective e)).trans (if_pos ⟨hC, hstate.symm⟩))).trans ?_
      rw [heq, one_smul, c.slotEntry_saddleDiscs_eq_pointSurface c hD hD (i₀ := i₀)
        (fun i _ => rfl) (fun i h => (hsm i h).trans (castState_self _).symm)
        (π := fun _ => id) (fun i _ => rfl) (c.followsPoints_id hT B) (Bₛ := B) (B₂ := B₂)
        (fun i h => (hsm i h).symm) hB₂ hcov (by rw [hB₂₀]; exact (hℓ _).2.1 hsmall) rfl
        (fun θ w => ?_) (by rw [hsmall, hB₂₀]; exact small_matching_eq hm (hT i₀))
        (fun g w hw => hv.rename_of_arc hfree (hT i₀) hS' hS₂ g _ w hw)
        (fun g w => hv.exists_offCircle hrim hfree (hT i₀) hS' hS₂ g _ (by decide) hS w) hK]
      · have hpt : (c.crossing ⟨i₀, v 1⟩, M.triangleBase 1 + orientSlot M.clockwise 0) =
            (M.crossingB, M.t) :=
          Eq.trans (Prod.ext (hcorner 1) rfl :
              (c.crossing ⟨i₀, v 1⟩, M.triangleBase 1 + orientSlot M.clockwise 0) =
                (M.cornerEmb 1, M.triangleBase 1 + orientSlot M.clockwise 0))
            (inl_injective ((M.cornerPlace_eq (1, 0)).trans
              (congrArg inl M.localSlot_eq.2.2.2.2.2.1)))
        rw [← hpt]
        refine pointSurface_congr R hD hD (fun p q h => ?_) fun p q h => ?_
        · obtain ⟨rfl, h⟩ := h
          exact ⟨q, q, ⟨rfl, h⟩, rfl, rfl⟩
        · exact ⟨q, q, ⟨rfl, h.2⟩, ((closedCircleOf_eq_iff hD p q).2 h.1).symm, rfl⟩
      · obtain rfl : θ = Equiv.refl _ := Equiv.ext fun x => isEmptyElim x
        exact map_refl_component _ _
    have hnone : linkEntry R hD hD (c.state B) (c.state Bz)
        (M.leftLink (c.state B) (c.state Bz)) = 0 := by
      exact congrArg (linkEntry R hD hD _ _) ((if_neg fun e => h (c.state_injective e)).trans
        (if_neg fun e => h₁ (c.state_injective (e.2.trans hstate))))
    refine ⟨fun hag => hnone.trans ?_, fun _ => hnone⟩
    rw [(hℓ _).2.2 (fun e => h (funext fun i => ?_)) (fun e => h₁ (funext fun i => ?_)),
      slotEntry_zero, smul_zero]
    all_goals rcases eq_or_ne i i₀ with rfl | hi
    exacts [e, hag i hi, e.trans ((hsing false).1.trans hsm₀.symm), (hag i hi).trans
        (hsm i hi).symm]
  · -- the inclusion into the second diagram
    obtain ⟨Bs, hBs, hBs₀⟩ : ∃ X : ∀ i, Finset (Fin (T' i).numCrossings),
        (∀ i (h : i ≠ i₀), X i = castState (hsame i h) (B i)) ∧ X i₀ = {v' 1} :=
      ⟨_, fun i h => moveState_of_ne hsame B {v' 1} h, moveState_self hsame _ _⟩
    obtain ⟨Bb, hBb, hBb₀⟩ : ∃ X : ∀ i, Finset (Fin (T' i).numCrossings),
        (∀ i, i ≠ i₀ → X i = Bs i) ∧ X i₀ = {v' 0} :=
      ⟨_, fun i h => Function.update_of_ne h _ _, Function.update_self i₀ _ Bs⟩
    have hρ := c.samePlace_crossing_hole c' M hm hcorner hcorner'
    have hρv : ρ (v 0) = v' 1 ∧ ρ (v 1) = v' 0 := ⟨hm.map_corner 0, hm.map_corner 1⟩
    have himage : (c.state B).image M.samePlace = c'.state Bs := by
      refine (c.image_state_eq_moveState c' hsame hold hρ B).trans
        (congrArg c'.state (funext fun i => ?_))
      rcases eq_or_ne i i₀ with rfl | h
      · rw [moveState_self, hB, Finset.map_singleton, hBs₀]
        exact congrArg _ hρv.1
      · rw [moveState_of_ne hsame _ _ h, hBs i h]
    have hbigon : insert (M.samePlace M.crossingB)
        ((c'.state Bs).erase (M.samePlace M.crossingA)) = c'.state Bb := by
      have hab : M.samePlace M.crossingA = c'.crossing ⟨i₀, v' 1⟩ ∧
          M.samePlace M.crossingB = c'.crossing ⟨i₀, v' 0⟩ :=
        ⟨(congrArg M.samePlace (hA 0)).symm.trans ((hρ _).trans (by rw [hρv.1])),
          (congrArg M.samePlace (hA 1)).symm.trans ((hρ _).trans (by rw [hρv.2]))⟩
      rw [hab.1, hab.2]
      refine (c'.insert_erase_state Bs _ _).trans (congrArg c'.state (funext fun i => ?_))
      rcases eq_or_ne i i₀ with rfl | h
      · rw [Function.update_self, hBb₀, hBs₀]
        simp
      · rw [Function.update_of_ne h, hBb i h]
    have hbigon' : insert (M.samePlace M.crossingB)
        (((c.state B).image M.samePlace).erase (M.samePlace M.crossingA)) = c'.state Bb :=
      (congrArg (fun X => insert (M.samePlace M.crossingB) (X.erase (M.samePlace M.crossingA)))
        himage).trans hbigon
    have hBb' : ∀ i (h : i ≠ i₀), Bb i = castState (hsame i h) (B i) := fun i h =>
      (hBb i h).trans (hBs i h)
    have hmid : Bb i₀ = triangleState v' M.slidBase false (true, false) :=
      hBb₀.trans (hsing true).2.symm
    have hsmall : Bs i₀ = triangleState v' M.slidBase false (false, true) :=
      hBs₀.trans (hsing false).2.symm
    have hSb : ReadsState v' M.slidBase (Bb i₀) (corners false (true, false)) :=
      hmid ▸ readsState_triangleState _ _
    have := hv'.isEmpty_circle hrim' hfree' (hT' i₀) hSb (isOut_exit _ ⟨0, rfl⟩)
    have hmatch : (stateSmoothing (hT' i₀) (Bb i₀)).matching =
        (stateSmoothing (hT i₀) (B i₀)).matching := by
      rw [hmid, hq]
      exact middle_matching_eq hm (hT i₀) (hT' i₀)
    obtain ⟨π, hπ, hπ₀⟩ : ∃ π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot,
        (∀ i (h : i ≠ i₀), π i = castSpot (hsame i h)) ∧ π i₀ =
          triangleSpot M.clockwise v' M.slidBase (corners false (true, false)) F
            hm.slide.numFreeCircles_eq :=
      ⟨_, fun i h => (Function.update_of_ne h _ _).trans (hσ i h),
        Function.update_self (β := fun i => (c'.pieces i).Spot → (c.pieces i).Spot) i₀ _ σ⟩
    have hπcomp : ∀ θ w, Component.map θ hmatch (stateComponent (hT i₀) (B i₀) (π i₀ w)) =
        stateComponent (hT' i₀) (Bb i₀) w := fun θ w => by
      rw [hπ₀]
      exact hm.slide.map_stateComponent hrim' hfree' hS hSb matches_middle (hT i₀) (hT' i₀) θ
        hmatch w
    have hfol := c.followsPoints_bigonPoint c' hT hT' hD' hsame M hm.slide hcorner hcorner' hold
      hσ₀ hσ (hfollow B) hS hπ₀ hπ
    by_cases h : Bz = Bb
    · subst h
      refine ⟨fun _ => ?_, fun hn => absurd hBb' hn⟩
      let θ := Equiv.equivOfIsEmpty (stateSmoothing (hT i₀) (B i₀)).Circle
        (stateSmoothing (hT' i₀) (Bz i₀)).Circle
      refine (congrArg (linkEntry R hD hD' _ _)
        ((if_neg hC).trans (if_pos hbigon'.symm))).trans ?_
      rw [(heven Bz hBb' _ hBb₀).neg_one_pow, one_smul, (hℓ' _).1 hmid θ hmatch,
        c.slotEntry_relabel_eq_pointSurface c' hD hD' hsame hBb' hπ hfol θ hmatch (hπcomp θ)]
      rfl
    by_cases h₁ : Bz = Bs
    · subst h₁
      refine ⟨fun _ => ?_, fun hn => absurd hBs hn⟩
      obtain ⟨B₂, hB₂, hB₂₀⟩ : ∃ X : ∀ i, Finset (Fin (T' i).numCrossings),
          (∀ i, i ≠ i₀ → X i = Bz i) ∧
            X i₀ = triangleState v' M.slidBase false (true, true) :=
        ⟨_, fun i h => Function.update_of_ne h _ _, Function.update_self i₀ _ Bz⟩
      have hS' : ReadsState v' M.slidBase (Bz i₀) fun _ => false := by
        rw [hsmall, ← hclosed]
        exact readsState_triangleState _ _
      have hS₂ : ReadsState v' M.slidBase (B₂ i₀) fun l => decide (l = 0) := by
        rw [hB₂₀, ← opened_corners.1]
        exact readsState_triangleState _ _
      have := hv'.subsingleton_circle hrim' hfree' (hT' i₀) hS'
      have := hv'.isEmpty_circle hrim' hfree' (hT' i₀) hS₂ (isOut_exit _ ⟨0, rfl⟩)
      obtain ⟨K, hK, -⟩ := hv'.exists_smallCircle (hT' i₀) hS'
      have hK' : stateComponent (hT' i₀) (Bz i₀)
          (inl (cornerPlace M.clockwise v' M.slidBase (0, 1))) = circleComponent K :=
        (stateComponent_eq_of_stateSetoid (hT' i₀) _
          (hv'.state_small hS' (by decide : ¬IsOut ((0 : Fin 3), (1 : Fin 4))))).symm.trans hK
      have hcov : Bb i₀ ⋖ B₂ i₀ := by
        rw [hmid, hB₂₀]
        exact (hm.symm.covBys_even h2').2.1.1
      refine (congrArg (linkEntry R hD hD' _ _) ((if_neg hC).trans ((if_neg fun e =>
        h (c'.state_injective (e.trans hbigon'))).trans (if_pos himage.symm)))).trans ?_
      rw [(heven Bz hBs _ hBs₀).neg_one_pow, one_smul,
        c.slotEntry_saddleDiscs_eq_pointSurface c' hD hD' hsame hBs hπ hfol (Bₛ := Bb) (B₂ := B₂)
        hBb hB₂ hcov (by rw [hmid, hB₂₀]; exact (hℓ' _).2.1 hsmall) hmatch hπcomp
        (by rw [hsmall, hB₂₀]; exact small_matching_eq hm.symm (hT' i₀))
        (fun g w hw => hv'.rename_of_arc hfree' (hT' i₀) hS' hS₂ g _ w hw)
        (fun g w => hv'.exists_offCircle hrim' hfree' (hT' i₀) hS' hS₂ g _ (by decide) hSb w) hK']
      have hpt : (inl (c'.crossing ⟨i₀, v' 0⟩, M.slidBase 0 + orientSlot M.clockwise 1) :
          MarkedPoint D'.toUnorientedDiagram) = M.slidPoint (inl (M.crossingB, M.t)) := by
        rw [M.slidPoint_inl]
        have e := M.isTriangleMove.slide.map_corner (1, 0)
        rw [M.cornerPlace_eq, show UnorientedVirtualTangleDiagram.Triangle.slide (1, 0) = (0, 1)
          from rfl] at e
        refine congrArg inl ((Prod.ext (hcorner' 0) rfl :
          (c'.crossing ⟨i₀, v' 0⟩, M.slidBase 0 + orientSlot M.clockwise 1) =
            (M.slidCornerEmb 0, M.slidBase 0 + orientSlot M.clockwise 1)).trans ?_)
        rw [← M.localSlot_eq.2.2.2.2.2.1]
        exact (inl_injective e).symm
      exact congrArg₂ (fun (X : Finset (Fin D'.numCrossings))
          (P : MarkedPoint D'.toUnorientedDiagram) =>
        pointSurface R hD hD' (c.state B) (c'.state Bz) fun p q =>
          markedCircle (M.bigonPoint p) X = markedCircle q X ∧
            markedCircle q (c'.state Bz) ≠ markedCircle P (c'.state Bz)) hbigon' hpt.symm
    have hnone : linkEntry R hD hD' (c.state B) (c'.state Bz)
        (M.rightLink (c.state B) (c'.state Bz)) = 0 :=
      congrArg (linkEntry R hD hD' _ _) ((if_neg hC).trans
        ((if_neg fun e => h (c'.state_injective (e.trans hbigon'))).trans
          (if_neg fun e => h₁ (c'.state_injective (e.trans himage)))))
    refine ⟨fun hag => hnone.trans ?_, fun _ => hnone⟩
    rw [(hℓ' _).2.2 (fun e => h (funext fun i => ?_)) (fun e => h₁ (funext fun i => ?_)),
      slotEntry_zero, smul_zero]
    all_goals rcases eq_or_ne i i₀ with rfl | hi
    exacts [e.trans hmid.symm, (hag i hi).trans (hBb' i hi).symm, e.trans hsmall.symm,
      (hag i hi).trans (hBs i hi).symm]

/-- **A third move through cuts.** The maps of the two cuts given by a homotopy equivalence of
degree zero at the triangle are formal maps of the move and of its inverse. -/
theorem exists_isFormalMoveMap_three :
    ∃ E : HomotopyEquiv ((T i₀).bracket R (hT i₀)) ((T' i₀).bracket R (hT' i₀)),
      IsHomogeneousMap 0 E.hom ∧ IsHomogeneousMap 0 E.inv ∧
      (ReidemeisterMove.three M).IsFormalMoveMap R hD hD'
        (c.map c' hD hD' (slotFamily i₀ E.hom)) ∧
      (ReidemeisterMove.three M).IsFormalInverseMoveMap R hD hD'
        (c'.map c hD' hD (slotFamily i₀ E.inv)) := by
  classical
  obtain ⟨E, hE₁, hE₂, hlayer, hmiddle⟩ := exists_trianglePiece_equiv (R := R) hm (hT i₀) (hT' i₀)
    hneg M.triangleBase_two hfree hrim hrim'
  have hrows : ∀ B : ∀ i, Finset (Fin (T i).numCrossings), M.InSummand (c.state B) →
      ∃ (ℓ : ∀ G, (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
          ⟨stateSmoothing (hT i₀) G⟩)
        (ℓ' : ∀ G, (⟨stateSmoothing (hT i₀) (B i₀)⟩ : UndottedCob R (k i₀)) ⟶
          ⟨stateSmoothing (hT' i₀) G⟩),
        (∀ r (b : (T' i₀).Layer r), ∑ a : (T i₀).Layer r, ℓ a.1 ≫ (E.hom.f r a b :
          (⟨stateSmoothing (hT i₀) a.1⟩ : UndottedCob R (k i₀)) ⟶
            ⟨stateSmoothing (hT' i₀) b.1⟩) = ℓ' b.1) ∧
        (∀ r (a : (T i₀).Layer r), ∑ b : (T' i₀).Layer r, ℓ' b.1 ≫ (E.inv.f r b a :
          (⟨stateSmoothing (hT' i₀) b.1⟩ : UndottedCob R (k i₀)) ⟶
            ⟨stateSmoothing (hT i₀) a.1⟩) = ℓ a.1) ∧
        (∀ Bz : ∀ i, Finset (Fin (T i).numCrossings),
          ((∀ i, i ≠ i₀ → Bz i = B i) → linkEntry R hD hD (c.state B) (c.state Bz)
              (M.leftLink (c.state B) (c.state Bz)) =
            ((-1) ^ (c.exponent B + c.exponent Bz) : R) •
              c.slotEntry c hD hD B Bz (ℓ (Bz i₀))) ∧
          (¬(∀ i, i ≠ i₀ → Bz i = B i) → linkEntry R hD hD (c.state B) (c.state Bz)
              (M.leftLink (c.state B) (c.state Bz)) = 0)) ∧
        ∀ Bz : ∀ i, Finset (Fin (T' i).numCrossings),
          ((∀ i (h : i ≠ i₀), Bz i = castState (hsame i h) (B i)) →
            linkEntry R hD hD' (c.state B) (c'.state Bz)
              (M.rightLink (c.state B) (c'.state Bz)) =
            ((-1) ^ (c.exponent B + c'.exponent Bz) : R) •
              c.slotEntry c' hD hD' B Bz (ℓ' (Bz i₀))) ∧
          (¬(∀ i (h : i ≠ i₀), Bz i = castState (hsame i h) (B i)) →
            linkEntry R hD hD' (c.state B) (c'.state Bz)
              (M.rightLink (c.state B) (c'.state Bz)) = 0) := by
    intro B hB
    have hext : ∀ i q, (v 0 ∈ B i₀ ↔ q.1 = true) → (v 1 ∈ B i₀ ↔ q.2 = true) →
        (v 2 ∈ B i₀ ↔ i = true) → B i₀ = triangleState v M.triangleBase i q := by
      intro i q h₀ h₁ h₂
      ext x
      obtain ⟨j, rfl⟩ := hm.slide.frame.exists_corner x
      fin_cases j
      exacts [h₀.trans hm.mem_iff.1.symm, h₁.trans hm.mem_iff.2.1.symm,
        h₂.trans (hm.mem_iff.2.2.trans (by simp [M.triangleBase_two])).symm]
    have hmem : ∀ j, M.corner j ∈ c.state B ↔ v j ∈ B i₀ := fun j => by
      rw [← c.crossing_mem_state, hcorner]
      rfl
    by_cases h₂ : v 2 ∈ B i₀
    · have hq := hext true (decide (v 0 ∈ B i₀), decide (v 1 ∈ B i₀)) (by simp) (by simp)
        (iff_of_true h₂ rfl)
      obtain ⟨ℓ, ℓ', h, h', hl, hl'⟩ := hlayer _ (B i₀) hq
      exact ⟨ℓ, ℓ', h, h', c.linkEntry_layer c' hD hD' hsame M hm hcorner hcorner' hold hneg hfree
        hrim hrim' hσ₀ hσ hfollow B _ hq hl hl'⟩
    · obtain ⟨ha, hb⟩ := hB.resolve_left fun hC => h₂ ((hmem 2).1 hC)
      have hq := hext false (true, false) (iff_of_true ((hmem 0).1 ha) rfl)
        (iff_of_false (fun h => hb ((hmem 1).2 h)) Bool.false_ne_true)
        (iff_of_false h₂ Bool.false_ne_true)
      obtain ⟨ℓ, ℓ', h, h', hl, hl'⟩ := hmiddle (B i₀) hq
      exact ⟨ℓ, ℓ', h, h', c.linkEntry_middle c' hD hD' hsame M hm hcorner hcorner' hold hneg
        hfree hrim hrim' hσ₀ hσ hfollow B hq hl hl'⟩
  refine ⟨E, hE₁, hE₂, fun r x A' hx => ?_, fun r x A' hx => ?_⟩
  · obtain ⟨x, rfl⟩ := (c.layerEquiv (R := R) hT r).surjective x
    obtain ⟨ℓ, ℓ', h, -, hl, hl'⟩ := hrows (fun i => summandState (x.1 i)) hx
    refine c.sum_slot_row c c' hD hD hD' (fun _ _ => rfl) hsame E.hom
      (fun i => summandState (x.1 i)) ℓ ℓ' h
      (fun A => linkEntry R hD hD (c.state fun i => summandState (x.1 i)) A.1
        (M.leftLink (c.state fun i => summandState (x.1 i)) A.1))
      (fun A => linkEntry R hD hD' (c.state fun i => summandState (x.1 i)) A.1
        (M.rightLink (c.state fun i => summandState (x.1 i)) A.1)) (fun z => ?_)
      (fun y => hl' _) A'
    exact ⟨fun e => (hl _).1 fun i hi => (e i hi).trans (castState_self _),
      fun e => (hl _).2 fun e' => e fun i hi => (e' i hi).trans (castState_self _).symm⟩
  · obtain ⟨x, rfl⟩ := (c.layerEquiv (R := R) hT r).surjective x
    obtain ⟨ℓ, ℓ', -, h, hl, hl'⟩ := hrows (fun i => summandState (x.1 i)) hx
    refine c.sum_slot_row c' c hD hD' hD hsame (fun i hi => (hsame i hi).symm) E.inv
      (fun i => summandState (x.1 i)) ℓ' ℓ h
      (fun A => linkEntry R hD hD' (c.state fun i => summandState (x.1 i)) A.1
        (M.rightLink (c.state fun i => summandState (x.1 i)) A.1))
      (fun A => linkEntry R hD hD (c.state fun i => summandState (x.1 i)) A.1
        (M.leftLink (c.state fun i => summandState (x.1 i)) A.1)) (fun z => hl' _)
      (fun y => ?_) A'
    exact ⟨fun e => (hl _).1 fun i hi => (e i hi).trans (castState_self _),
      fun e => (hl _).2 fun e' => e fun i hi => (e' i hi).trans (castState_self _).symm⟩

end Canon.BarNatan.Cut

end
