/-
The part of an end ball and the colours on it exist.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Competitor
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.DiscInLakes
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Disc
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.PartAgree
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.SideFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.ColourPotential
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.CutSpherical

/-!
# The part of an end ball exists

The pushed end ball gives each vertex of the cut complex a parity. Corrected by one at the corners
without an edge of the band it is constant on the parts of the cut complex with the quads unglued,
and tells the lower copy of the ball from the rest of the new lakes. So the part through the lower
copy holds no other new lake and of the unglued regions only the quads. When some point of the
ball is glued inside it, the pushed ball is a disc, and its trivial side, which leaves out the new
lakes, is inside this part and inside the band.

## Main results

* `PatternedComplex.Pattern.IsEndBall.exists_endPart`: the part, and the colours on it.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}

/-- A dart at a corner with an edge of the band. -/
private def HasBandCorner (P : C.Pattern) (s : Point P.count → Bool) (b : Bool)
    (K : Finset (Fin C.size)) (U : Point P.count → Prop) (d : Fin (C.cut P).size) : Prop :=
  P.capBand s b K U d ∨ P.capBand s b K U ((C.cut P).rot d) ∨
    P.capBand s b K U ((C.cut P).rot ((C.cut P).rot d))

open Classical in
/-- A value at the vertices, changed by one at the corners without an edge of the band. -/
private noncomputable def sideValue (P : C.Pattern) (s : Point P.count → Bool) (b : Bool)
    (K : Finset (Fin C.size)) (U : Point P.count → Prop) (g : Fin (C.cut P).size → ZMod 2)
    (d : Fin (C.cut P).size) : ZMod 2 :=
  g d + if P.HasBandCorner s b K U d then 0 else 1

/-- The three darts of a corner share it. -/
private theorem hasBandCorner_rot (d : Fin (C.cut P).size) :
    P.HasBandCorner s b K U ((C.cut P).rot d) ↔ P.HasBandCorner s b K U d := by
  simp only [HasBandCorner, (C.cut P).rot_rot_rot]
  tauto

namespace IsEndBall

variable (h : P.IsEndBall s K b U) (hS : C.HasSteadyBridges) (hcap : C.HasSeparateCaps)
  (hs : P.IsCoorientation s)
include h hs

/-- The corner at a new lake has an edge of the band exactly at the lower points. -/
private theorem corner_beside_iff (p : Point P.count) :
    P.HasBandCorner s b K U (cutEquiv P (.beside p)) ↔
      P.IsLowerPoint s b U p := by
  rw [HasBandCorner, capBand_cutEquiv]
  refine ⟨fun hh => ?_, Or.inl⟩
  by_contra hp
  have hnb : ¬ P.IsEndBand s b K U (.beside p) := hp
  have hnt : ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
      (P.capBand s b K U) (cutEquiv P (.beside p)) := by
    rw [h.bandEndTail_capBand_iff hs]
    rintro ⟨-, ⟨q, hq, -⟩ | ⟨d, hd, -⟩⟩
    · cases hq
    · cases hd
  rcases hh with hh | hh
  · exact hp hh
  · exact hnt ⟨by rwa [capBand_cutEquiv], hh⟩

include hS hcap

omit hcap in
/-- **The lower copy is in one part.** -/
private theorem componentSetoid_lower {p q : Point P.count} (hp : P.IsLowerPoint s b U p)
    (hq : P.IsLowerPoint s b U q) :
    ((C.cut P).unglue h.isUngluable_frontierRegions).componentSetoid (cutEquiv P (.beside p))
      (cutEquiv P (.beside q)) := by
  refine componentSetoid_of_boundarySetoid
    (Setoid.eqvGen_le (s := h.opened.boundarySetoid) (fun x y hxy => ?_)
      (h.faceSetoid_beside hS hs hp hq))
  exact Relation.EqvGen.rel _ _ ⟨hxy.1, hxy.2.1, hxy.2.2.imp_right And.right⟩

omit hS hcap hs in
/-- A point near the tail is off the band at a corner with an edge of it. -/
private theorem bandEndTail_iff_hasBandCorner (d : Fin (C.cut P).size) :
    bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U) d ↔
      ¬ P.capBand s b K U d ∧ P.HasBandCorner s b K U d :=
  and_congr_right fun hn => ⟨Or.inr, fun hh => hh.resolve_left hn⟩

open Classical in
/-- The numbers of points by the corners. -/
private theorem count_pushed_eq_corners (d : Fin (C.cut P).size) :
    (h.pushed hS hcap hs).count d = if P.capBand s b K U d then 0 else
      (if P.HasBandCorner s b K U d then 1 else 0) +
        (if P.HasBandCorner s b K U ((C.cut P).flip d) then 1 else 0) := by
  have hflip := (h.isEdgeBand_capBand hS hcap hs).flip d
  change P.capBand s b K U ((C.cut P).flip d) ↔ _ at hflip
  have e₁ := h.bandEndTail_iff_hasBandCorner d
  have e₂ : bandEndHead (C := (C.cut P).unglue h.isUngluable_frontierRegions)
      (P.capBand s b K U) d ↔
      ¬ P.capBand s b K U ((C.cut P).flip d) ∧
        P.HasBandCorner s b K U ((C.cut P).flip d) :=
    h.bandEndTail_iff_hasBandCorner _
  rw [h.count_pushed hS hcap hs]
  simp only [markCount, e₁, e₂, hflip]
  by_cases hd : P.capBand s b K U d <;> simp [hd]

/-- At glued regions that stay glued the corners share an edge of the band. -/
private theorem hasBandCorner_flip_glue {d : Fin (C.cut P).size}
    (hW : d ∉ P.frontierRegions K U) (hk : (C.cut P).kind d = .glued) :
    P.HasBandCorner s b K U ((C.cut P).flip ((C.cut P).glue d)) ↔ P.HasBandCorner s b K U d := by
  let X₁ := (C.cut P).unglue h.isUngluable_frontierRegions
  have hcorner : ∀ x, ¬ P.HasBandCorner s b K U x ↔
      ¬ P.capBand s b K U x ∧ ¬ bandEndTail (C := X₁) (P.capBand s b K U) x := fun x =>
    (not_or.trans (and_congr_right' not_or)).trans (not_mem_not_bandEndTail_iff (C := X₁)).symm
  have := (h.isEdgeBand_capBand hS hcap hs).not_bandEndTail_next_glue_iff (x := d)
    ((kind_unglue_of_not_mem _ hW).trans hk)
  rw [glue_unglue, if_neg hW] at this
  change (¬ P.capBand s b K U d ∧ ¬ bandEndTail (C := X₁) (P.capBand s b K U) d) ↔
    ¬ P.capBand s b K U ((C.cut P).next ((C.cut P).glue d)) ∧
      ¬ bandEndTail (C := X₁) (P.capBand s b K U) ((C.cut P).next ((C.cut P).glue d)) at this
  rw [← hcorner, ← hcorner, next_apply, not_iff_not] at this
  exact (hasBandCorner_rot _).symm.trans this.symm

open Classical in
/-- **The corrected parity is constant on the parts.** -/
private theorem sideValue_eq {g : Fin (C.cut P).size → ZMod 2}
    (hgv : ∀ d e, (C.cut P).vertexSetoid d e → g d = g e)
    (hgn : ∀ d, g ((C.cut P).next d) = g d + (h.pushed hS hcap hs).count d)
    {d e : Fin (C.cut P).size}
    (hde : ((C.cut P).unglue h.isUngluable_frontierRegions).componentSetoid d e) :
    P.sideValue s b K U g d = P.sideValue s b K U g e := by
  have hgrot : ∀ d, g ((C.cut P).rot d) = g d := fun d =>
    (hgv _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm
  have hrot : ∀ d, P.sideValue s b K U g ((C.cut P).rot d) = P.sideValue s b K U g d := fun d => by
    simp only [sideValue, hgrot, hasBandCorner_rot]
  have hflip : ∀ d, P.sideValue s b K U g ((C.cut P).flip d) = P.sideValue s b K U g d := by
    intro d
    have hb : P.capBand s b K U ((C.cut P).flip d) ↔ P.capBand s b K U d :=
      (h.isEdgeBand_capBand hS hcap hs).flip d
    rw [sideValue, sideValue, ← hgrot ((C.cut P).flip d), ← next_apply, hgn,
      h.count_pushed_eq_corners hS hcap hs]
    generalize g d = v
    by_cases hd : P.capBand s b K U d
    · have c₁ : P.HasBandCorner s b K U ((C.cut P).flip d) :=
        Or.inl (hb.2 hd)
      have c₂ : P.HasBandCorner s b K U d := Or.inl hd
      rw [if_pos hd, if_pos c₁, if_pos c₂, Nat.cast_zero, add_zero]
    · rw [if_neg hd]
      by_cases h₁ : P.HasBandCorner s b K U d <;>
        by_cases h₂ : P.HasBandCorner s b K U ((C.cut P).flip d) <;>
        simp only [h₁, h₂, if_true, if_false, Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;>
        revert v <;> decide
  have hglue : ∀ d, d ∉ P.frontierRegions K U → (C.cut P).kind d = .glued →
      P.sideValue s b K U g ((C.cut P).glue d) = P.sideValue s b K U g d := by
    intro d hW hk
    have e : g ((C.cut P).flip ((C.cut P).glue d)) = g d := by
      rw [← hgrot, ← next_apply]
      exact (hgv _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hk, rfl⟩))).symm
    rw [← hflip, sideValue, sideValue, e]
    simp only [h.hasBandCorner_flip_glue hS hcap hs hW hk]
  induction hde with
  | rel x y hxy =>
    rcases hxy with rfl | rfl | rfl
    · exact (hrot x).symm
    · exact (hflip x).symm
    · rw [glue_unglue]
      split_ifs with hW
      · rfl
      · by_cases hk : (C.cut P).kind x = .glued
        · exact (hglue x hW hk).symm
        · rw [(C.cut P).glue_eq_self hk]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **The pushed end ball has no point when all sides are at the frontier.** -/
private theorem count_pushed_eq_zero (hdeg : ∀ p, U p → ¬ U (P.gluePoint p))
    (u : Fin (C.cut P).size) : (h.pushed hS hcap hs).count u = 0 := by
  suffices key : ∀ u, ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions)
      (P.capBand s b K U) u from
    (h.count_pushed hS hcap hs u).trans (markCount_eq_zero (key u) (key _))
  have hexit : ∀ p, P.IsLowerPoint s b U p →
      ∃ e, P.IsExit K U e ∧ ∃ a : 0 < P.count (C.rot e), p = ⟨C.rot e, ⟨0, a⟩⟩ :=
    fun p hp => h.isExit_of_isFrontier hs ⟨hp.1, hdeg p hp.1⟩ hp.2
  intro u hu
  rcases h.exists_of_bandEndTail hs hu with ⟨p, hp, hn, -⟩ | ⟨v, d, hv, hd, hn, -⟩
  · obtain ⟨e, he, a, rfl⟩ := hexit p hp
    exact hn ⟨rfl, (isExitVertical_rot he).1⟩
  · obtain ⟨a, hl⟩ := h.isLowerPoint_of_exitVertical hs hv
    obtain ⟨e, he, a', hp⟩ := hexit _ hl
    obtain rfl : v = C.rot e := congrArg Sigma.fst hp
    refine hn ?_
    rcases hd with rfl | rfl
    swap
    · rw [C.rot_rot_rot]
      exact Or.inr (Or.inl he)
    -- the exit at the edge before
    obtain ⟨x, hx⟩ : ∃ x, x = C.flip (C.rot (C.rot e)) := ⟨_, rfl⟩
    have hnx : C.next x = e := by rw [hx, next_apply, C.flip_flip, C.rot_rot_rot]
    have hxK : x ∈ K := h.isEndLakes.mem_of_sameRegion he.1
      (show C.SameRegion x e from hnx ▸ (Perm.SameCycle.refl C.next x).apply_right).symm
    have hlx := h.isLowerPoint_endPoint (b := b) hxK (h.count_rot_pos hxK)
    obtain ⟨e', he', a'', hp'⟩ := hexit _ hlx
    obtain rfl : x = e' := C.rot.injective (congrArg Sigma.fst hp')
    exact Or.inr (Or.inr (by rwa [← hx]))

/-- **A parity of the vertices that is one value on the new lakes of each component.** -/
private theorem exists_parity (hG : C.IsGoodStage) (hconn : P.IsConnected)
    (hclass : ¬ C.IsNull (P.signedCount s)) :
    ∃ g : Fin (C.cut P).size → ZMod 2, (∀ d e, (C.cut P).vertexSetoid d e → g d = g e) ∧
      (∀ d, g ((C.cut P).next d) = g d + (h.pushed hS hcap hs).count d) ∧
      (∀ p q, (C.cut P).componentSetoid (cutEquiv P (.beside p)) (cutEquiv P (.beside q)) →
        g (cutEquiv P (.beside p)) = g (cutEquiv P (.beside q))) ∧
      ((∃ p, U p ∧ U (P.gluePoint p)) → ∃ col, (h.pushed hS hcap hs).IsTrivialSide col ∧
        (∀ p i, col ⟨cutEquiv P (.beside p), i⟩ = false) ∧
        ∀ d p, (C.cut P).kind d = .lake →
          (C.cut P).componentSetoid d (cutEquiv P (.beside p)) →
          g d + (col ⟨d, 0⟩).toNat = g (cutEquiv P (.beside p))) := by
  by_cases hnd : ∃ p, U p ∧ U (P.gluePoint p)
  swap
  · push Not at hnd
    exact ⟨fun _ => 0, fun _ _ _ => rfl,
      fun d => by rw [h.count_pushed_eq_zero hS hcap hs hnd]; simp, fun _ _ _ => rfl,
      fun ⟨p, hp, hg⟩ => absurd hg (hnd p hp)⟩
  obtain ⟨col, hcol, hfalse⟩ := hG.exists_trivialSide_cut hs hconn hclass
    (h.isOnSegments_pushed hS hcap hs) (h.isDisc_pushed hS hcap hs hnd)
    (h.crossings_pushed_le hS hcap hs hG.marksOnSeams)
  obtain ⟨q, hq⟩ := exists_lake_point_of_not_isNull hG hconn hs hclass
  have hst := hG.steady.cut P
  have hsep := hG.separateCaps.cut hG.steady P
  obtain ⟨g, hgv, hgn, hgc⟩ := hcol.isColouring.exists_vertexParity
    (hG.exact.cut hG.spherical P) (hG.spherical.cut (P := P)) hsep
    (hst.hasRegularVertices (hG.capped.cut P))
    (hasConnectedBoundary_cut hG.spherical hG.exact hG.connectedBoundary
      (hst.hasRegularVertices (hG.capped.cut P)) hsep fun p => ⟨q, hq, hconn p q⟩)
  have hk : ∀ p, (C.cut P).kind (cutEquiv P (.beside p)) = .lake := fun p => cut_kind P _
  refine ⟨g, hgv, hgn, fun p r hpr => ?_, fun _ => ⟨col, hcol, hfalse, fun d p hd hdp => ?_⟩⟩
  · have e := hgc _ _ (hk p) (hk r) hpr
    rwa [hfalse, hfalse, add_left_inj] at e
  · have e := hgc _ _ hd (hk p) hdp
    rwa [hfalse p, show (((false : Bool).toNat : ℕ) : ZMod 2) = 0 from Nat.cast_zero,
      add_zero] at e

open Classical in
/-- **The part through a lower point** holds no other new lake and of the quads' partners none. -/
private theorem exists_part {g : Fin (C.cut P).size → ZMod 2}
    (hgv : ∀ d e, (C.cut P).vertexSetoid d e → g d = g e)
    (hgn : ∀ d, g ((C.cut P).next d) = g d + (h.pushed hS hcap hs).count d)
    (hgb : ∀ p q, (C.cut P).componentSetoid (cutEquiv P (.beside p)) (cutEquiv P (.beside q)) →
      g (cutEquiv P (.beside p)) = g (cutEquiv P (.beside q))) :
    ∃ N, P.IsEndPart h N ∧ ∃ p₀, P.IsLowerPoint s b U p₀ ∧ ∀ d ∈ N,
      (C.cut P).componentSetoid d (cutEquiv P (.beside p₀)) ∧
        P.sideValue s b K U g d = g (cutEquiv P (.beside p₀)) := by
  let X₁ := (C.cut P).unglue h.isUngluable_frontierRegions
  obtain ⟨p₀, hp₀⟩ : ∃ p, P.IsLowerPoint s b U p := by
    obtain ⟨p, hp, -⟩ := h.exists_frontier
    exact (h.exists_lower hs p hp).imp fun q hq => hq.1
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = cutEquiv P (.beside p₀) := ⟨_, rfl⟩
  have hle : ∀ {d e}, X₁.componentSetoid d e → (C.cut P).componentSetoid d e := fun {d e} hde =>
    Setoid.eqvGen_le (s := (C.cut P).componentSetoid) (fun x y hxy => by
      rcases hxy with rfl | rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
      · rw [glue_unglue]
        split_ifs
        · exact Setoid.refl' _ _
        · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))) hde
  let N : Finset (Fin (C.cut P).size) := Finset.univ.filter fun d => X₁.componentSetoid d₀ d
  have hN : ∀ d, d ∈ N ↔ X₁.componentSetoid d₀ d := fun d => by simp [N]
  have hv₀ : P.sideValue s b K U g d₀ = g (cutEquiv P (.beside p₀)) := by
    rw [sideValue, hd₀, if_pos ((h.corner_beside_iff hs p₀).2 hp₀), add_zero]
  have hval : ∀ d ∈ N, (C.cut P).componentSetoid d (cutEquiv P (.beside p₀)) ∧
      P.sideValue s b K U g d = g (cutEquiv P (.beside p₀)) := fun d hd => by
    have hd' := (hN d).1 hd
    refine ⟨Setoid.symm' _ (hd₀ ▸ hle hd'), ?_⟩
    rw [← h.sideValue_eq hS hcap hs hgv hgn hd', hv₀]
  have hmove : ∀ d e, (e = (C.cut P).rot d ∨ e = (C.cut P).flip d ∨ e = X₁.glue d) →
      (e ∈ N ↔ d ∈ N) := fun d e hde => by
    rw [hN, hN]
    exact ⟨fun a => Setoid.trans' _ a (Setoid.symm' _ (Relation.EqvGen.rel _ _ hde)),
      fun a => Setoid.trans' _ a (Relation.EqvGen.rel _ _ hde)⟩
  have hnext : ∀ d, (C.cut P).next d ∈ N ↔ d ∈ N := fun d => by
    rw [next_apply, hmove _ _ (Or.inl rfl), hmove _ _ (Or.inr (Or.inl rfl))]
  have hlow : ∀ p, cutEquiv P (.beside p) ∈ N ↔ P.IsLowerPoint s b U p := by
    refine fun p => ⟨fun hp => ?_,
      fun hp => (hN _).2 (hd₀ ▸ h.componentSetoid_lower hS hs hp₀ hp)⟩
    by_contra hn
    obtain ⟨hc, e⟩ := hval _ hp
    rw [sideValue, if_neg (mt (h.corner_beside_iff hs p).1 hn), hgb p p₀ hc] at e
    exact one_ne_zero (add_eq_left.1 e)
  have halong : ∀ p, cutEquiv P (.along p) ∈ N ↔ P.IsLowerPoint s b U p := fun p => by
    rw [← hlow, ← hmove _ ((C.cut P).flip (cutEquiv P (.along p))) (Or.inr (Or.inl rfl)), cut_flip]
    rfl
  refine ⟨N, ⟨fun d => hmove _ _ (Or.inl rfl), fun d => hmove _ _ (Or.inr (Or.inl rfl)),
    fun d => hmove _ _ (Or.inr (Or.inr rfl)), hlow, fun u hu => ?_, fun d hd e he =>
      Setoid.trans' _ (Setoid.symm' _ ((hN d).1 hd)) ((hN e).1 he)⟩, p₀, hp₀, hval⟩
  have hcn : ∀ w, cutEquiv P (P.cutNext w) ∈ N ↔ cutEquiv P w ∈ N := fun w => by
    rw [← cut_next, hnext]
  refine ⟨fun hm => (mem_frontierRegions.1 hu).resolve_right ?_, ?_⟩
  · -- no region glued to a quad is in the part
    rintro ⟨e, he, a, hq⟩
    obtain ⟨q₁, q₂, q₃, -⟩ := h.cutNext_quad he.1 a
    have hquad : ∀ w, P.IsEndQuadDart K U w → P.cutKind w = .glued := fun w hw =>
      h.cutKind_of_isEndQuadDart hw
    have hback : ∀ w, P.IsEndQuadDart K U w →
        (cutEquiv P (P.cutGlue (P.cutNext w)) ∈ N ↔ cutEquiv P (P.cutGlue w) ∈ N) :=
      fun w hw => by
        rw [← hcn, P.cutNext_cutGlue_cutNext w (hquad w hw)]
    set w₀ : P.CutDart := .seg ⟨C.flip e, 0⟩
    have hw₀ : P.IsEndQuadDart K U w₀ := ⟨e, he, a, Or.inl rfl⟩
    have hw₁ := (h.isEndQuadDart_cutNext_iff w₀).2 hw₀
    have hw₂ := (h.isEndQuadDart_cutNext_iff _).2 hw₁
    have e₁ := hback w₀ hw₀
    have e₂ := hback _ hw₁
    have e₃ := hback _ hw₂
    rw [q₁] at e₁ hw₁ hw₂ e₂ e₃
    rw [q₂] at e₂ hw₂ e₃
    rw [q₃] at e₃
    rw [← P.cutGlue_cutGlue u] at hm
    have hm' : cutEquiv P (P.cutGlue (.along ⟨C.rot e, ⟨0, a⟩⟩)) ∈ N := by
      rcases hq with hq | hq | hq | hq <;> rw [hq] at hm <;> tauto
    have hk : C.kind (C.rot e) = .glued := hquad _ hw₂
    have hnot := h.not_of_along_cutGlue (p := P.gluePoint (P.arc ⟨C.rot e, ⟨0, a⟩⟩)) (by
      have e' : P.cutGlue (.along ⟨C.rot e, ⟨0, a⟩⟩) =
          .along (P.gluePoint (P.arc ⟨C.rot e, ⟨0, a⟩⟩)) := if_pos hk
      rw [← e', P.cutGlue_cutGlue]
      exact hw₂)
    rw [cutGlue, if_pos hk, halong] at hm'
    exact hnot hm'.1
  · rintro ⟨e, he, a, hq⟩
    obtain ⟨q₁, q₂, q₃, -⟩ := h.cutNext_quad he.1 a
    have key := (halong _).2 (h.isLowerPoint_endPoint he.1 a)
    have k₁ := hcn (.seg (⟨C.flip e, 0⟩ : Place P.count))
    have k₂ := hcn (.seg (⟨C.rot e, 0⟩ : Place P.count))
    have k₃ := hcn (.along ⟨C.rot e, ⟨0, a⟩⟩)
    rw [q₁] at k₁
    rw [q₂] at k₂
    rw [q₃] at k₃
    rcases hq with rfl | rfl | rfl | rfl <;> tauto

variable {N : Finset (Fin (C.cut P).size)} {col : Place (h.pushed hS hcap hs).count → Bool}

open Classical in
/-- One gap of each old lake dart off the band is on the side, when the gap at the corner is on it
exactly at the darts with no point at the tail. -/
private theorem apply_middle (hcol : (h.pushed hS hcap hs).IsColouring col)
    (x : Place (h.pushed hS hcap hs).count) (hk : (C.cut P).kind x.1 = .lake)
    (hz : col ⟨x.1, 0⟩ = true ↔ ¬ P.capBand s b K U x.1 ∧
      ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)
        x.1) :
    col x = true ↔ ¬ P.capBand s b K U x.1 ∧ (x.2 : ℕ) =
      if bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U) x.1
        then 1 else 0 := by
  obtain ⟨d, i, hi⟩ := x
  have hc := h.count_pushed_eq_corners hS hcap hs d
  have hcol' := hcol.colour_eq_zero_add hk i hi
  rw [h.bandEndTail_iff_hasBandCorner] at hz
  simp only [h.bandEndTail_iff_hasBandCorner]
  by_cases hb : P.capBand s b K U d
  · rw [if_pos hb] at hc
    obtain rfl : i = 0 := by omega
    simp only [hb, not_true_eq_false, false_and, iff_false, Bool.not_eq_true] at hz ⊢
    exact hz
  · rw [if_neg hb] at hc
    simp only [hb, not_false_eq_true, true_and] at hz ⊢
    by_cases hT : P.HasBandCorner s b K U d
    · simp only [hT, not_true_eq_false, iff_false, Bool.not_eq_true] at hz
      rw [if_pos hT] at hc ⊢
      rw [hz] at hcol'
      have hi2 : i ≤ 2 := by split_ifs at hc <;> omega
      revert hcol'
      generalize col ⟨d, ⟨i, hi⟩⟩ = c
      intro hcol'
      interval_cases i <;> cases c <;> first
        | exact absurd hcol' (by decide)
        | simp
    · simp only [hT, not_false_eq_true, iff_true] at hz
      rw [if_neg hT] at hc ⊢
      rw [hz] at hcol'
      have hi2 : i ≤ 1 := by split_ifs at hc <;> omega
      revert hcol'
      generalize col ⟨d, ⟨i, hi⟩⟩ = c
      intro hcol'
      interval_cases i <;> cases c <;> first
        | exact absurd hcol' (by decide)
        | simp

open Classical in
/-- **The side does not leave the part.** -/
private theorem mem_of_colour (hN : P.IsEndPart h N)
    (hnd : ∃ p, U p ∧ U (P.gluePoint p)) (htriv : (h.pushed hS hcap hs).IsTrivialSide col)
    (hmid : ∀ x : Place (h.pushed hS hcap hs).count, x.1 ∈ N → (C.cut P).kind x.1 = .lake →
      (col x = true ↔ ¬ P.capBand s b K U x.1 ∧ (x.2 : ℕ) =
        if bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)
          x.1 then 1 else 0))
    (x : Place (h.pushed hS hcap hs).count) (hk : (C.cut P).kind x.1 = .lake) (hx : col x = true) :
    x.1 ∈ N := by
  let X₁ := (C.cut P).unglue h.isUngluable_frontierRegions
  let Q := h.pushed hS hcap hs
  have hB := h.isEdgeBand_capBand hS hcap hs
  -- the unglued darts in the part are band
  have hquad : ∀ w ∈ P.frontierRegions K U, w ∈ N → P.capBand s b K U w := fun w hw hwN =>
    by_contra fun hn => hN.notMem_frontierRegions hwN hn hw
  have hseg : ∀ y z, Q.gapSetoid y z →
      ((y.1 ∈ N ∧ ¬ P.capBand s b K U y.1) ↔ (z.1 ∈ N ∧ ¬ P.capBand s b K U z.1)) := by
    intro y z hyz
    induction hyz with
    | rel y z hyz =>
      rcases hyz with rfl | ⟨-, rfl⟩
      · exact (and_congr (hN.flip_mem _) (not_congr (hB.flip _))).symm
      · by_cases hy : y.1 ∈ P.frontierRegions K U
        · exact iff_of_false (fun a => a.2 (hquad _ hy a.1))
            fun a => a.2 (hquad _ (h.isUngluable_frontierRegions.glue_mem _ hy) a.1)
        · have e : (C.cut P).glue y.1 = X₁.glue y.1 := by rw [glue_unglue, if_neg hy]
          show _ ↔ (C.cut P).glue y.1 ∈ N ∧ ¬ P.capBand s b K U ((C.cut P).glue y.1)
          rw [e]
          exact (and_congr (hN.glue_mem _) (not_congr (hB.glue _))).symm
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hface : ∀ y z, Q.faceSetoid y z → (y.1 ∈ N ↔ z.1 ∈ N) := by
    have hreg : ∀ u v, (C.cut P).SameRegion u v → (u ∈ N ↔ v ∈ N) := fun u v huv => by
      obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq huv
      clear huv
      induction n with
      | zero => exact Iff.rfl
      | succ n ih => rw [pow_succ', Perm.mul_apply, hN.next_mem]; exact ih
    intro y z hyz
    induction hyz with
    | rel y z hyz =>
      subst hyz
      rw [nextGap]
      split_ifs with hy
      · exact hreg _ _ (Q.sameRegion_arc ⟨y.1, ⟨y.2.1, hy⟩⟩)
      · exact (hN.next_mem _).symm
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hstep : ∀ y z : Q.sideGaps col, Q.gapSetoid y.1 z.1 ∨ Q.faceSetoid y.1 z.1 →
      (y.1.1 ∈ N ↔ z.1.1 ∈ N) := fun y z hyz => by
    rcases hyz with hyz | hyz
    · have hb : ∀ w : Q.sideGaps col, w.1.1 ∈ N → ¬ P.capBand s b K U w.1.1 := fun w hw =>
        ((hmid w.1 hw w.2.1).1 w.2.2).1
      exact ⟨fun a => ((hseg _ _ hyz).1 ⟨a, hb y a⟩).1,
        fun a => ((hseg _ _ hyz).2 ⟨a, hb z a⟩).1⟩
    · exact hface _ _ hyz
  -- a gap of the side in the part
  obtain ⟨-, -, z, hz⟩ := h.isDisc_pushed hS hcap hs hnd
  have hzc : (z.2 : ℕ) < _ := lt_of_lt_of_eq z.2.2 (h.count_pushed_eq_corners hS hcap hs z.1)
  have hzb : ¬ P.capBand s b K U z.1 := fun hb => by rw [if_pos hb] at hzc; omega
  rw [if_neg hzb] at hzc
  have hzN : z.1 ∈ N := by
    by_contra hzN
    have hnc : ∀ w, w ∉ N → ¬ P.HasBandCorner s b K U w := fun w hw hh => by
      rcases hh with hh | hh | hh
      · exact hw (hN.mem_of_capBand hs hh)
      · exact hw ((hN.rot_mem w).1 (hN.mem_of_capBand hs hh))
      · exact hw ((hN.rot_mem w).1 ((hN.rot_mem _).1 (hN.mem_of_capBand hs hh)))
    rw [if_neg (hnc _ hzN), if_neg (hnc _ (mt (hN.flip_mem _).1 hzN))] at hzc
    omega
  obtain ⟨j, hj⟩ : ∃ j : Fin (Q.count z.1 + 1), col ⟨z.1, j⟩ = true := by
    refine ⟨⟨if bandEndTail (C := X₁) (P.capBand s b K U) z.1 then 1 else 0, ?_⟩,
      (hmid _ hzN hz).2 ⟨hzb, rfl⟩⟩
    have := z.2.2
    change _ < (h.pushed hS hcap hs).count z.1 + 1
    split_ifs <;> omega
  have hconn : ∀ y w : Q.sideGaps col, Relation.EqvGen
      (fun a c : Q.sideGaps col => Q.gapSetoid a.1 c.1 ∨ Q.faceSetoid a.1 c.1) y w →
      (y.1.1 ∈ N ↔ w.1.1 ∈ N) := fun y w hyw => by
    induction hyw with
    | rel y w hyw => exact hstep y w hyw
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (hconn _ _ (htriv.isDiscSide.1 ⟨x, hk, hx⟩ ⟨⟨z.1, j⟩, hz, hj⟩)).2 hzN

open Classical in
/-- **The part of an end ball exists**, with the colours on it when the pushed ball is a disc. -/
theorem exists_endPart (hG : C.IsGoodStage) (hconn : P.IsConnected)
    (hclass : ¬ C.IsNull (P.signedCount s)) :
    ∃ N, P.IsEndPart h N ∧
      ((∃ p, U p ∧ U (P.gluePoint p)) → ∃ col, P.IsEndColour h hS hcap hs N col) := by
  obtain ⟨g, hgv, hgn, hgb, hcol⟩ := h.exists_parity hS hcap hs hG hconn hclass
  obtain ⟨N, hN, p₀, hp₀, hval⟩ := h.exists_part hS hcap hs hgv hgn hgb
  refine ⟨N, hN, fun hnd => ?_⟩
  obtain ⟨col, htriv, hbeside, hlake⟩ := hcol hnd
  have hzero : ∀ d ∈ N, (C.cut P).kind d = .lake → (col ⟨d, 0⟩ = true ↔ ¬ P.capBand s b K U d ∧
      ¬ bandEndTail (C := (C.cut P).unglue h.isUngluable_frontierRegions) (P.capBand s b K U)
        d) := by
    intro d hd hk
    obtain ⟨hc, e⟩ := hval d hd
    have e' := hlake d p₀ hk hc
    rw [← e', sideValue, add_right_inj] at e
    rw [h.bandEndTail_iff_hasBandCorner]
    have hb : P.capBand s b K U d → P.HasBandCorner s b K U d := Or.inl
    cases hv : col ⟨d, 0⟩ <;> by_cases hT : P.HasBandCorner s b K U d <;>
      simp [hv, hT] at e ⊢
    exact fun a => hT (hb a)
  have hmid := fun (x : Place (h.pushed hS hcap hs).count) (hx : x.1 ∈ N)
    (hk : (C.cut P).kind x.1 = .lake) =>
      h.apply_middle hS hcap hs htriv.isColouring x hk (hzero x.1 hx hk)
  exact ⟨col, htriv, h.mem_of_colour hS hcap hs hN hnd htriv hmid, hbeside,
    fun d hd hd' => hzero d hd hd'.1, fun x hx hx' => hmid x hx hx'.1⟩

end IsEndBall

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
