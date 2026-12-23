import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.CrossingWeights
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.VerticalWeights
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.TriangleColours

/-!
# Points that cover a slid triangle

If each slot of a corner reaches a way out in one step along an arc, or a side and an arc, then
every circle at that end passes a point that is joined across the slide. So the surfaces of such a
pair are spanned from below. Colourings that agree at these points agree at the corners, place by
place.

## Main results

* `ClarkMorrisonWalker.IsFramedPair.spansFromBelow`,
  `ClarkMorrisonWalker.IsFramedPair.exists_liesOn_upper`;
* `ClarkMorrisonWalker.IsFramedPair.colour_cornerSlot_eq`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open LinkHomology UnorientedVirtualTangleDiagram UnorientedVirtualTangleDiagram.Triangle
open Function Sum Relation DisorientedSurface

variable {D D' : LinkDiagram} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)} {F : Frame} {π : Pair}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}
  {e : Fin D.numCrossings ≃ Fin D'.numCrossings}
  {G : Fin D.numCrossings × Fin 4 ≃ Fin D'.numCrossings × Fin 4}

/-- Each slot reaches a way out in one step along an arc, or a side and an arc. -/
abbrev ReachesOut (S : Fin 3 → Bool) : Prop :=
  ∀ x : Slot, IsOut x ∨ IsOut (partner S x) ∨ IsOut (partner S (side x))

/-- Each slot of such a corner is on the circle of a way out. -/
theorem IsFramedEnd.exists_isOut {h : Bool} (hE : IsFramedEnd D B F π h v base)
    (hnear : ReachesOut (π.state h)) (w : Slot) :
    ∃ y, IsOut y ∧ EqvGen (fun u u' => u' = D.edge u ∨ u' = D.smoothPartner B u)
      (cornerSlot F.clockwise v base w) (cornerSlot F.clockwise v base y) := by
  by_cases hw : IsOut w
  · exact ⟨w, hw, .refl _⟩
  rcases (hnear w).resolve_left hw with h' | h'
  · exact ⟨_, h', .rel _ _ (.inr (hE.smoothPartner_eq w).symm)⟩
  · exact ⟨_, h', .trans _ _ _ (.rel _ _ (.inl (hE.edge_eq w hw).symm))
      (.rel _ _ (.inr (hE.smoothPartner_eq _).symm))⟩

/-- A circle without marks contains what its slots reach. -/
theorem mem_unmarkedCircle_of_eqvGen {S : Finset (Fin D.numCrossings × Fin 4)}
    (hS : S ∈ unmarkedCircles D B) {x y : Fin D.numCrossings × Fin 4}
    (h : EqvGen (fun u u' => u' = D.edge u ∨ u' = D.smoothPartner B u) x y) :
    x ∈ S ↔ y ∈ S := by
  have closed : ∀ u u', StrandStep D B u u' → u ∈ S → u' ∈ S := fun u u' hu hm => by
    rw [(eq_closure_of_mem_unmarkedCircle hS hm).1]
    exact mem_closure_of_strandStep (.rel _ _ hu)
  induction h with
  | rel u u' h =>
    rcases h with rfl | rfl
    · exact ⟨closed _ _ (.inl rfl), fun hm => by
        simpa [D.edge_edge] using closed _ _ (.inl rfl) hm⟩
    · refine ⟨fun hm => closed _ _ (.inr ?_) hm, fun hm => closed _ _ (.inr ?_) hm⟩
      · exact if_neg (eq_closure_of_mem_unmarkedCircle hS hm).2
      · exact (if_neg (eq_closure_of_mem_unmarkedCircle hS hm).2).trans
          (D.smoothPartner_involutive B u)
  | refl u => exact Iff.rfl
  | symm u u' _ ih => exact ih.symm
  | trans u u' w _ _ ih ih' => exact ih.trans ih'

namespace IsFramedPair

variable (hP : IsFramedPair D D' B B' F π v base v' base' e G)
  (φ : Fin D.numFreeCircles ≃ Fin D'.numFreeCircles)

include hP

/-- Every slot after the slide is on the circle of a joined point. -/
theorem exists_joined_upper (hslid : π.slid = true) (hnear : ReachesOut π.upper)
    (x : Fin D'.numCrossings × Fin 4) :
    ∃ P y, hP.joinedPoints φ false (inl P) (inr (inl y)) ∧
      EqvGen (fun u u' => u' = D'.edge u ∨ u' = D'.smoothPartner B' u) x y := by
  by_cases hc : ∃ k, v' k = x.1
  · obtain ⟨k, hk⟩ := hc
    obtain ⟨w, rfl⟩ := exists_cornerSlot_eq F.clockwise v' base' hk
    obtain ⟨y, hy, hwy⟩ := hP.upper.exists_isOut hnear w
    obtain ⟨y₀, hy₀, rfl⟩ :=
      (by decide : ∀ x : Slot, IsOut x → ∃ y, IsOut y ∧ slide y = x) y hy
    refine ⟨inl (cornerSlot F.clockwise v base y₀), _,
      ⟨_, isJoinedPoint_of_isOut hy₀, rfl, ?_⟩, hwy⟩
    show _ = inr (inl (G _))
    rw [hP.map_corner, Pair.across, if_pos hslid]
  · obtain ⟨z, rfl⟩ := G.surjective x
    refine ⟨inl z, G z, ⟨_, .inr fun u _ he => hc ⟨(π.across u).1, ?_⟩, rfl, rfl⟩, .refl _⟩
    rw [Sum.inl.inj he, hP.map_corner]
    rfl

/-- Every slot before the slide is on the circle of a joined point. -/
theorem exists_joined_lower (hnear : ReachesOut π.lower) (x : Fin D.numCrossings × Fin 4) :
    ∃ y Q, hP.joinedPoints φ false (inl (inl y)) (inr Q) ∧
      EqvGen (fun u u' => u' = D.edge u ∨ u' = D.smoothPartner B u) x y := by
  by_cases hc : ∃ k, v k = x.1
  · obtain ⟨k, hk⟩ := hc
    obtain ⟨w, rfl⟩ := exists_cornerSlot_eq F.clockwise v base hk
    obtain ⟨y, hy, hwy⟩ := hP.lower.exists_isOut hnear w
    exact ⟨_, _, ⟨_, isJoinedPoint_of_isOut hy, rfl, rfl⟩, hwy⟩
  · exact ⟨x, _, ⟨_, .inr fun u _ he => hc ⟨u.1, (congrArg Prod.fst (Sum.inl.inj he)).symm⟩,
      rfl, rfl⟩, .refl _⟩

variable {join : EndPoint D D' → EndPoint D D' → Prop}
  (hjoin : ∀ z z', join z z' ↔ hP.joinedPoints φ false z z')
include hjoin

/-- The surfaces of such a pair are spanned from below. -/
theorem spansFromBelow (hslid : π.slid = true) (hnear : ReachesOut π.upper)
    {mate : StateMark D B ⊕ StateMark D' B' → StateMark D B ⊕ StateMark D' B'}
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing D' B') mate) :
    (stateSurface h join).SpansFromBelow :=
  spansFromBelow_stateSurface h
    (fun x => by
      obtain ⟨P, y, hPy, hxy⟩ := hP.exists_joined_upper φ hslid hnear x
      exact ⟨P, y, (hjoin _ _).2 hPy, hxy⟩)
    fun i => ⟨inr (φ.symm i), (hjoin _ _).2 ⟨_, .inr (fun x _ => Sum.inr_ne_inl), rfl, by simp⟩⟩

/-- Every circle after the slide has a joined point. -/
theorem exists_liesOn_upper (hslid : π.slid = true) (hnear : ReachesOut π.upper)
    (s : (disorientedSmoothing D' B').Circle) :
    ∃ p q, join (inl p) (inr q) ∧ LiesOn D' B' q (inl s) := by
  rcases s with ⟨S, hS⟩ | i
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hS).1
    obtain ⟨P, y, hPy, hxy⟩ := hP.exists_joined_upper φ hslid hnear z
    exact ⟨P, inl y, (hjoin _ _).2 hPy,
      y, (mem_unmarkedCircle_of_eqvGen hS hxy).1 (mem_closure_of_strandStep (.refl z)), rfl⟩
  · exact ⟨inr (φ.symm i), inr i,
      (hjoin _ _).2 ⟨_, .inr (fun x _ => Sum.inr_ne_inl), rfl, by simp⟩, rfl⟩

/-- Every circle before the slide has a joined point. -/
theorem exists_liesOn_lower (hnear : ReachesOut π.lower)
    (s : (disorientedSmoothing D B).Circle) :
    ∃ p q, join (inl p) (inr q) ∧ LiesOn D B p (inl s) := by
  rcases s with ⟨S, hS⟩ | i
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hS).1
    obtain ⟨y, Q, hyQ, hxy⟩ := hP.exists_joined_lower φ hnear z
    exact ⟨inl y, Q, (hjoin _ _).2 hyQ,
      y, (mem_unmarkedCircle_of_eqvGen hS hxy).1 (mem_closure_of_strandStep (.refl z)), rfl⟩
  · exact ⟨inr i, inr (φ i),
      (hjoin _ _).2 ⟨_, .inr (fun x _ => Sum.inr_ne_inl), rfl, rfl⟩, rfl⟩

omit hjoin

/-- Colourings that agree at the joined points agree at the corners, place by place. -/
theorem colour_cornerSlot_eq {k : PointColouring D} {k' : PointColouring D'}
    (hk : IsCanonicalColour D (Finset.univ.filter fun c => D.isPositive c = false) k)
    (hk' : IsCanonicalColour D' (Finset.univ.filter fun c => D'.isPositive c = false) k')
    (hkk : ∀ P, IsJoinedPoint false F v base P → k' (Sum.map G φ P) = k P) (x : Slot) :
    k' (inl (cornerSlot F.clockwise v' base' x)) = k (inl (cornerSlot F.clockwise v base x)) := by
  obtain ⟨c, hc⟩ := hP.lower.exists_colour_cornerSlot hk
  obtain ⟨c', hc'⟩ := hP.upper.exists_colour_cornerSlot hk'
  have hy : IsOut ((0, 2) : Slot) := by decide
  have h := hkk _ (isJoinedPoint_of_isOut hy)
  simp only [Sum.map_inl, hP.map_corner, hc, hc', colour_across hy, Bool.xor_left_inj] at h
  rw [hc, hc', h]
  exact congrArg _ ((by decide +kernel : ∀ (F : Frame) (s : Bool) (x : Slot),
    F.colour ⟨s, fun _ => false, fun _ => false⟩ (true, x) =
      F.colour ⟨s, fun _ => false, fun _ => false⟩ (false, x)) F π.slid x)

end IsFramedPair

end Canon.ClarkMorrisonWalker

end
