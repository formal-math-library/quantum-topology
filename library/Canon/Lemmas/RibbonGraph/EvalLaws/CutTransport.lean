/-
Tails of the diagram with a coupon inserted at a cut, restricted to the diagram.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCouponMark
import Canon.Lemmas.RibbonGraph.EvalLaws.RelabelLegs
import Canon.Lemmas.RibbonGraph.EvalLaws.CutValue
import Canon.Lemmas.RibbonGraph.Tail.CutDiagram
import Canon.Lemmas.RibbonGraph.Tail.Transfer

/-!
# Transport of tails from the diagram with a coupon inserted at a cut

Let `x` be a cut of a ribbon diagram `D`, and `x.diagram` the diagram with a coupon, the mark,
inserted at the cut. The coupons of `x.diagram` are the mark and the coupons of `D`, with the
same squares and the same legs; its ribbons are the ribbons of `D` other than the ribbon of the
cut, and the pieces of the ribbon of the cut before and after the arc, each in its own
parameter. This file compares a system of tails of `x.diagram` with its restriction to the
coupons of `D`.

## Main definitions

* `RibbonGraphB.Diagram.Cut.ribbon`, `flipped`: the ribbon of `x.diagram` on which a piece
  lies, and whether it runs through the piece backwards.
* `RibbonGraphB.Diagram.Cut.old`, `baseMap`, `legOld`: the coupons, the bases of ribbons and
  the legs of `D` in `x.diagram`.
* `RibbonGraphB.Diagram.Cut.restrict`: the tails of the old coupons, as a system of tails of
  `D`.
* `RibbonGraphB.Diagram.Cut.rate`: the factor by which the time after the ribbon of a leg has
  reached its coupon is stretched: a piece of the ribbon of the cut is run, in `x.diagram`, at
  the speed of its length in the parameter of the ribbon.
* `RibbonGraphB.Diagram.Cut.legBot`, `legTop`: the two legs of the mark.
* `RibbonGraphB.Diagram.Cut.oldList`: the coupons of `D` in a list of coupons of `x.diagram`.

## Main results

* `RibbonGraphB.Diagram.Cut.strand_ribbon`, `strand_ribbon_inl`: the ribbons of `x.diagram`
  through those of `D`.
* `RibbonGraphB.Diagram.Cut.plaque_old`, `legPos_old`, `legEnd_legOld`, `legOf_baseMap`: the
  old coupons and their legs.
* `RibbonGraphB.Diagram.Cut.legPath_legOld`, `legSpeed_legOld`, `cont_legOld`, `lead_legOld`,
  `splice_legOld`: the ribbon of an old leg, its continuation and the spliced curve are those
  of `D` in the stretched time.
* `RibbonGraphB.Diagram.Cut.cutStrand_ribbon_inl`, `cutFraming_ribbon_inl`: the cut ribbons
  other than the ribbon of the cut are those of `D` along the restricted tails.
* `RibbonGraphB.Diagram.Cut.leg_cases`, `feet_eq`: the legs of `x.diagram` are the two legs of
  the mark and the legs of `D`, and the feet are those of the restricted tails and the two feet
  of the mark.
* `RibbonGraphB.Diagram.Cut.isClear_restrict`, `isFanClear_restrict`: the restricted tails of
  a clear system are clear, if their bands do not meet the arc of the cut.
* `RibbonGraphB.Diagram.Cut.isFootOrder_oldList`, `exists_order_eq`: the order of the feet of
  the old coupons, and the place of the mark in the order of the feet.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

open Chain

/-! ### Chains of one piece -/

namespace Matching

variable {P : Type*} [Finite P] (M : Matching P)

/-- A piece both of whose ends are unmatched is a chain by itself. -/
theorem len_eq_one_of_mate_eq {z : P × Bool} (hz : M.mate z = z)
    (hz' : M.mate (turn z) = turn z) : M.len (M.chainOf z) = 1 := by
  have hL := M.len_pos (M.chainOf z)
  have h1 := M.eq_piece_of_mate_eq hz
  have h2 := M.eq_piece_of_mate_eq hz'
  rw [M.chainOf_turn] at h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h2.trans h1.symm) (turn_ne z)
  · have h3 : (M.piece (M.chainOf z) (M.len (M.chainOf z) - 1)).1 =
        (M.piece (M.chainOf z) 0).1 := by
      rw [← h1]
      exact (congrArg Prod.fst h2).symm
    have := M.piece_fst_injective _ (by omega) hL h3
    omega
  · have h3 : (M.piece (M.chainOf z) (M.len (M.chainOf z) - 1)).1 =
        (M.piece (M.chainOf z) 0).1 := by
      rw [← h2]
      exact (congrArg Prod.fst h1).symm
    have := M.piece_fst_injective _ (by omega) hL h3
    omega
  · have h3 : turn z = z := by
      rw [h2]
      exact h1.symm
    exact absurd h3 (turn_ne z)

/-- The first piece of the chain of an end is the piece of that end, if the chain has one piece
only. -/
theorem piece_zero_fst_of_len_eq_one {z : P × Bool} (h : M.len (M.chainOf z) = 1) :
    (M.piece (M.chainOf z) 0).1 = z.1 := by
  obtain ⟨j, hj, h1 | h1⟩ := M.exists_piece z
  · obtain rfl : j = 0 := by omega
    exact (congrArg Prod.fst h1).symm
  · obtain rfl : j = 0 := by omega
    exact (congrArg Prod.fst h1).symm

variable {M}

/-- The curve of a path of one piece is the curve of the piece, at all times. -/
theorem merged_of_isPath_of_len_eq_one {E : Type*} (γ : P → ℝ → E) {R : M.Chain}
    (hp : M.IsPath R) (hL : M.len R = 1) (s : ℝ) : M.merged γ R s = trav γ (M.piece R 0) s := by
  simp [merged, ind, off, hp, hL]

/-- The curve of a cycle of one piece is the curve of the piece, repeated with period `1`. -/
theorem merged_of_not_isPath_of_len_eq_one {E : Type*} (γ : P → ℝ → E) {R : M.Chain}
    (hp : ¬M.IsPath R) (hL : M.len R = 1) (s : ℝ) :
    M.merged γ R s = trav γ (M.piece R 0) (s - ⌊s⌋) := by
  simp [merged, ind, off, hp, hL]

/-- A piece whose two ends are joined to each other is a chain by itself, and a cycle. -/
theorem len_eq_one_of_mate_eq_turn {z : P × Bool} (hz : M.mate z = turn z) :
    M.len (M.chainOf z) = 1 ∧ ¬M.IsPath (M.chainOf z) := by
  have hz' : M.mate (turn z) = z := by rw [← hz, M.mate_mate]
  have hL := M.len_pos (M.chainOf z)
  -- the chain of `z` stays on the piece of `z`
  have hstep : ∀ j, M.piece (M.chainOf z) j = z ∨ M.piece (M.chainOf z) j = turn z →
      M.piece (M.chainOf z) (j + 1) = M.piece (M.chainOf z) j := by
    intro j hj
    rw [M.piece_succ]
    rcases hj with hj | hj
    · rw [hj, hz']
    · rw [hj, turn_turn, hz]
  obtain ⟨j, hj, h1⟩ : ∃ j < M.len (M.chainOf z),
      M.piece (M.chainOf z) j = z ∨ M.piece (M.chainOf z) j = turn z := by
    obtain ⟨j, hj, h1 | h1⟩ := M.exists_piece z
    · exact ⟨j, hj, Or.inl h1.symm⟩
    · refine ⟨j, hj, Or.inr ?_⟩
      have := congrArg turn h1
      rw [turn_turn] at this
      exact this.symm
  have h3 := hstep j h1
  have hpath : ¬M.IsPath (M.chainOf z) := by
    intro hp
    by_cases hlast : j + 1 < M.len (M.chainOf z)
    · have := M.piece_fst_injective _ hlast hj (congrArg Prod.fst h3)
      omega
    · have h2 := M.mate_turn_piece_last hp
      have hj' : M.len (M.chainOf z) - 1 = j := by omega
      rw [hj'] at h2
      rcases h1 with h1 | h1
      · rw [h1, hz'] at h2
        exact turn_ne z h2.symm
      · rw [h1, turn_turn, hz] at h2
        exact turn_ne z h2
  refine ⟨?_, hpath⟩
  by_cases hlast : j + 1 < M.len (M.chainOf z)
  · have := M.piece_fst_injective _ hlast hj (congrArg Prod.fst h3)
    omega
  · have h4 := M.piece_add_len hpath 0
    rw [zero_add] at h4
    have hLj : M.len (M.chainOf z) = j + 1 := by omega
    rw [hLj] at h4
    have := M.piece_fst_injective _ hj hL (congrArg Prod.fst (h3.symm.trans h4))
    omega

end Matching

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The entries of a list with one entry. -/
theorem get_eq_of_eq_singleton {α : Type*} {a : α} {l : List α} (h : l = [a])
    (i : Fin l.length) : l.get i = a := by
  subst h
  match i with
  | ⟨0, _⟩ => rfl

/-- The parameter of a ribbon run the other way at a time after a base. -/
theorem flipParam_level_add (f e : Bool) (t : ℝ) :
    flipParam f (level (xor e f) + outward (xor e f) * t) = level e + outward e * t := by
  cases f <;> cases e <;> simp [flipParam, level, outward]

/-- The speed of a leg through the velocity of its ribbon in the time after it has reached the
coupon. -/
theorem Diagram.TailSystem.legSpeed_eq_deriv_legPath {A B : Boundary C} {D : Diagram A B}
    (τ : D.TailSystem) (ℓ : D.graph.Leg) :
    τ.legSpeed ℓ = -outward ℓ.top *
      det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0)) (deriv (D.legPath ℓ) 0)
        (τ.legNormal ℓ) /
      det3 (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (1, 0))
        (fderiv ℝ (τ ℓ.coupon).chart (D.legBase ℓ) (0, 1)) (τ.legNormal ℓ) := by
  rw [(D.hasDerivAt_legPath ℓ 0).deriv, mul_zero, add_zero]
  rfl

namespace Diagram

variable {A B : Boundary C}

namespace Cut

variable {D : Diagram A B} (x : D.Cut)

/-! ### The ribbons of the diagram with the mark -/

/-- Both bases of a piece of a ribbon that is not an annulus are joined to no piece. -/
theorem mate_of_not_annular {p : Piece D} (hp : D.graph.annular (x.rib p) = false) (e : Bool) :
    x.mate (p, e) = (p, e) := by
  rcases p with r' | u
  · have hp' : ¬D.graph.annular r' = true := by simpa using hp
    by_cases hr : r' = x.r
    · subst hr
      cases e
      · rw [mate_fore_false, if_neg hp']
      · exact x.mate_fore_true
    · rw [x.mate_inl_of_ne hr, if_neg hp']
  · have hp' : ¬D.graph.annular x.r = true := by simpa using hp
    cases e
    · exact x.mate_aft_false
    · rw [mate_aft_true, if_neg hp']

/-- The ribbon of the diagram with the mark on which a piece lies. -/
def ribbon (p : Piece D) : Fin x.diagram.graph.ribbons :=
  x.assembly.idx (x.assembly.M.chainOf (p, false))

/-- Whether the ribbon of the diagram with the mark runs through the piece `p` backwards: the
base at which the chain of `p` starts, if `p` is its first piece. -/
def flipped (p : Piece D) : Bool :=
  (x.assembly.M.piece (x.assembly.M.chainOf (p, false)) 0).2

/-- The chain of the ribbon of a piece is the chain of the piece. -/
theorem chain_ribbon (p : Piece D) :
    x.assembly.chain (x.ribbon p) = x.assembly.M.chainOf (p, false) :=
  x.assembly.chain_idx _

/-- The two bases of a piece lie on the same chain. -/
theorem chainOf_eq (p : Piece D) (e : Bool) :
    x.assembly.M.chainOf (p, e) = x.assembly.M.chainOf (p, false) := by
  cases e
  · rfl
  · exact x.assembly.M.chainOf_turn (p, false)

/-- A piece of a ribbon that is not an annulus is a chain by itself. -/
theorem len_chainOf {p : Piece D} (hp : D.graph.annular (x.rib p) = false) :
    x.assembly.M.len (x.assembly.M.chainOf (p, false)) = 1 :=
  x.assembly.M.len_eq_one_of_mate_eq (x.mate_of_not_annular hp false)
    (x.mate_of_not_annular hp true)

/-- The chain of a piece of a ribbon that is not an annulus is not closed. -/
theorem isPath_chainOf {p : Piece D} (hp : D.graph.annular (x.rib p) = false) :
    x.assembly.M.IsPath (x.assembly.M.chainOf (p, false)) :=
  x.assembly.M.isPath_of_mate_eq (x.mate_of_not_annular hp false)

/-- The chain of a piece that is a chain by itself starts with the piece. -/
theorem piece_zero_of_len {p : Piece D}
    (hL : x.assembly.M.len (x.assembly.M.chainOf (p, false)) = 1) :
    x.assembly.M.piece (x.assembly.M.chainOf (p, false)) 0 = (p, x.flipped p) :=
  Prod.ext (x.assembly.M.piece_zero_fst_of_len_eq_one hL) rfl

/-- The chain of a piece of a ribbon that is not an annulus starts with the piece. -/
theorem piece_zero {p : Piece D} (hp : D.graph.annular (x.rib p) = false) :
    x.assembly.M.piece (x.assembly.M.chainOf (p, false)) 0 = (p, x.flipped p) :=
  x.piece_zero_of_len (x.len_chainOf hp)

/-- The direction of the ribbon of a piece that is a chain by itself. -/
theorem dir_ribbon_of_len {p : Piece D}
    (hL : x.assembly.M.len (x.assembly.M.chainOf (p, false)) = 1) :
    x.diagram.graph.dir (x.ribbon p) = (D.graph.dir (x.rib p) == !x.flipped p) := by
  show x.assembly.fwd (x.assembly.M.piece (x.assembly.chain (x.ribbon p)) 0) = _
  rw [chain_ribbon, x.piece_zero_of_len hL]
  rfl

/-- The colour of the ribbon of a piece that is a chain by itself. -/
theorem colour_ribbon_of_len {p : Piece D}
    (hL : x.assembly.M.len (x.assembly.M.chainOf (p, false)) = 1) :
    x.diagram.colouring.ribbon (x.ribbon p) = D.colouring.ribbon (x.rib p) := by
  show x.assembly.col (x.assembly.M.piece (x.assembly.chain (x.ribbon p)) 0).1 = _
  rw [chain_ribbon, x.piece_zero_of_len hL]
  rfl

/-- **The ribbon of a piece.** A piece of a ribbon that is not an annulus is a ribbon of the
diagram with the mark, run forwards or backwards, at all parameters. -/
theorem strand_ribbon {p : Piece D} (hp : D.graph.annular (x.rib p) = false) (s : ℝ) :
    x.diagram.strand (x.ribbon p) s = x.curve p (flipParam (x.flipped p) s) := by
  show x.assembly.M.merged x.curve (x.assembly.chain (x.ribbon p)) s = _
  rw [chain_ribbon, Matching.merged_of_isPath_of_len_eq_one _ (x.isPath_chainOf hp)
    (x.len_chainOf hp), x.piece_zero hp]
  rfl

/-- The framing of the ribbon of a piece of a ribbon that is not an annulus. -/
theorem framing_ribbon {p : Piece D} (hp : D.graph.annular (x.rib p) = false) (s : ℝ) :
    x.diagram.framing (x.ribbon p) s = x.frame p (flipParam (x.flipped p) s) := by
  show x.assembly.M.merged x.frame (x.assembly.chain (x.ribbon p)) s = _
  rw [chain_ribbon, Matching.merged_of_isPath_of_len_eq_one _ (x.isPath_chainOf hp)
    (x.len_chainOf hp), x.piece_zero hp]
  rfl

/-- The base of the ribbon of the diagram with the mark at a base of a piece of a ribbon that
is not an annulus. -/
theorem endMap_of_not_annular {p : Piece D} (hp : D.graph.annular (x.rib p) = false)
    (e : Bool) : x.assembly.endMap (p, e) = (x.ribbon p, xor e (x.flipped p)) := by
  unfold Assembly.endMap
  rw [x.chainOf_eq p e, x.piece_zero hp]
  refine Prod.ext rfl ?_
  cases e <;> cases x.flipped p <;> simp

/-! ### The old coupons and the bases of the old ribbons -/

/-- The coupon of the diagram with the mark that is the coupon `c` of the diagram. -/
def old (c : Fin D.graph.coupons) : Fin x.diagram.graph.coupons :=
  (Finite.equivFin (Coupon D) (some c) : Fin (Nat.card (Coupon D)))

/-- An old coupon, as a coupon of the pieces. -/
theorem symm_old (c : Fin D.graph.coupons) :
    (Finite.equivFin (Coupon D)).symm (x.old c) = some c :=
  Equiv.symm_apply_apply _ _

/-- Different coupons of the diagram are different old coupons. -/
theorem old_injective : Function.Injective x.old := fun _ _ h =>
  Option.some_injective _ ((Finite.equivFin (Coupon D)).injective h)

/-- An old coupon is not the mark. -/
theorem old_ne_coupon (c : Fin D.graph.coupons) : x.old c ≠ x.coupon := fun h =>
  Option.some_ne_none c ((Finite.equivFin (Coupon D)).injective h)

/-- Every coupon of the diagram with the mark is the mark or a coupon of the diagram. -/
theorem eq_coupon_or_eq_old (c' : Fin x.diagram.graph.coupons) :
    c' = x.coupon ∨ ∃ c, c' = x.old c := by
  rcases h : (Finite.equivFin (Coupon D)).symm c' with _ | c
  · exact Or.inl ((Equiv.symm_apply_eq _).1 h)
  · exact Or.inr ⟨c, (Equiv.symm_apply_eq _).1 h⟩

/-- The square of an old coupon is its square in the diagram. -/
theorem plaque_old (c : Fin D.graph.coupons) : x.diagram.plaque (x.old c) = D.plaque c := by
  show x.plaque ((Finite.equivFin (Coupon D)).symm (x.old c)) = _
  rw [symm_old]
  rfl

/-- The base of a ribbon of the diagram with the mark that is the base `b` of a ribbon of the
diagram which is not an annulus. -/
def baseMap (b : Fin D.graph.ribbons × Bool) : Fin x.diagram.graph.ribbons × Bool :=
  x.assembly.endMap (x.legMap b)

/-- The bases attached to an old coupon are those attached to it in the diagram. -/
theorem legs_old (c : Fin D.graph.coupons) (top : Bool) :
    x.diagram.graph.legs (x.old c) top = (D.graph.legs c top).map x.baseMap := by
  show (x.legs ((Finite.equivFin (Coupon D)).symm (x.old c)) top).map _ = _
  rw [symm_old, legs_some, List.map_map]
  rfl

/-- The old base of a ribbon that is not an annulus, through the ribbon of its piece. -/
theorem baseMap_eq {b : Fin D.graph.ribbons × Bool} (hb : D.graph.annular b.1 = false) :
    x.baseMap b = (x.ribbon (x.legMap b).1, xor b.2 (x.flipped (x.legMap b).1)) := by
  have h := x.endMap_of_not_annular (p := (x.legMap b).1) (by rw [rib_legMap]; exact hb) b.2
  have e : x.legMap b = ((x.legMap b).1, b.2) := Prod.ext rfl (x.legMap_snd b)
  unfold baseMap
  conv_lhs => rw [e]
  exact h

/-- The ribbon of the diagram with the mark at the base that is a base of a ribbon of the
diagram ends where that ribbon does. -/
theorem strand_baseMap_level {b : Fin D.graph.ribbons × Bool}
    (hb : D.graph.annular b.1 = false) :
    x.diagram.strand (x.baseMap b).1 (level (x.baseMap b).2) = D.strand b.1 (level b.2) :=
  (x.assembly.strand_endMap (x.mate_legMap hb)).trans (x.curve_legMap_level hb)

/-- The ribbon of an old base is not an annulus. -/
theorem annular_baseMap {b : Fin D.graph.ribbons × Bool} (hb : D.graph.annular b.1 = false) :
    x.diagram.graph.annular (x.baseMap b).1 = false := by
  have h1 := x.assembly.M.isPath_of_mate_eq (x.mate_legMap hb)
  have h2 : ¬(x.assembly.graph.annular (x.assembly.idx (x.assembly.M.chainOf (x.legMap b))) =
      true) := by
    rw [x.assembly.annular_iff, x.assembly.chain_idx]
    exact not_not.2 h1
  exact Bool.eq_false_iff.2 h2

/-- **The legs of an old coupon sit at the same positions** as in the diagram. -/
theorem legPos_old (c : Fin D.graph.coupons) (top : Bool) :
    x.diagram.legPos (x.old c) top = D.legPos c top := by
  have h1 := x.diagram.forall₂_isBaseAt (x.old c) top
    (fun y hy => x.diagram.legPos_mem_Ioo _ top hy) (x.diagram.forall₂_legPos _ top)
  have h2 := D.forall₂_isBaseAt c top (fun y hy => D.legPos_mem_Ioo _ top hy)
    (D.forall₂_legPos _ top)
  have h3 : List.Forall₂ (x.diagram.IsBaseAt (x.old c) top) (x.diagram.graph.legs (x.old c) top)
      (D.legPos c top) := by
    rw [x.legs_old, List.forall₂_map_left_iff]
    refine h2.imp fun b y hb => ?_
    obtain ⟨ha, hy, hs⟩ := hb
    exact ⟨x.annular_baseMap ha, hy, by rw [x.strand_baseMap_level ha, x.plaque_old, hs]⟩
  exact List.right_unique_forall₂' (x.diagram.rightUnique_isBaseAt _ top) h1 h3

/-! ### The old legs -/

/-- An old coupon has as many legs on each base as in the diagram. -/
theorem length_legs_old (c : Fin D.graph.coupons) (top : Bool) :
    (x.diagram.graph.legs (x.old c) top).length = (D.graph.legs c top).length := by
  rw [legs_old, List.length_map]

/-- The leg of the diagram with the mark that is the leg `ℓ` of the diagram. -/
def legOld (ℓ : D.graph.Leg) : x.diagram.graph.Leg :=
  ⟨x.old ℓ.coupon, ℓ.top, Fin.cast (x.length_legs_old _ _).symm ℓ.idx⟩

/-- The coupon of an old leg. -/
@[simp]
theorem legOld_coupon (ℓ : D.graph.Leg) : (x.legOld ℓ).coupon = x.old ℓ.coupon :=
  rfl

/-- The base of the coupon to which an old leg is attached. -/
@[simp]
theorem legOld_top (ℓ : D.graph.Leg) : (x.legOld ℓ).top = ℓ.top :=
  rfl

/-- The place of an old leg along its base. -/
@[simp]
theorem legOld_idx (ℓ : D.graph.Leg) : ((x.legOld ℓ).idx : ℕ) = ℓ.idx :=
  rfl

/-- Every leg of an old coupon is a leg of the diagram. -/
theorem exists_legOld {ℓ' : x.diagram.graph.Leg} {c : Fin D.graph.coupons}
    (h : ℓ'.coupon = x.old c) : ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧ x.legOld ℓ = ℓ' :=
  ⟨⟨c, ℓ'.top, Fin.cast (by rw [h]; exact x.length_legs_old _ _) ℓ'.idx⟩, rfl,
    Leg.ext' h.symm rfl rfl⟩

/-- The base attached at an old leg. -/
theorem legEnd_legOld (ℓ : D.graph.Leg) :
    x.diagram.graph.legEnd (x.legOld ℓ) = x.baseMap (D.graph.legEnd ℓ) := by
  have h : ∀ (l : List (Fin x.diagram.graph.ribbons × Bool))
      (hl : l = (D.graph.legs ℓ.coupon ℓ.top).map x.baseMap) (i : Fin l.length),
      l.get i = x.baseMap ((D.graph.legs ℓ.coupon ℓ.top).get
        (Fin.cast (by rw [hl, List.length_map]) i)) := by
    rintro l rfl i
    simp
  exact h _ (x.legs_old ℓ.coupon ℓ.top) _

/-- The position of an old leg. -/
theorem legX_legOld (ℓ : D.graph.Leg) : x.diagram.legX (x.legOld ℓ) = D.legX ℓ := by
  show (x.diagram.legPos (x.old ℓ.coupon) ℓ.top).getD (ℓ.idx : ℕ) 0 = _
  rw [x.legPos_old]
  rfl

/-- The point of the unit square at which an old leg is attached. -/
theorem legBase_legOld (ℓ : D.graph.Leg) : x.diagram.legBase (x.legOld ℓ) = D.legBase ℓ := by
  unfold legBase
  rw [x.legX_legOld]
  rfl

/-! ### The tails of the old coupons -/

/-- A tail of an old coupon of the diagram with the mark is a tail of the coupon of the
diagram. -/
def restrictTail {c : Fin D.graph.coupons} (T : x.diagram.Tail (x.old c)) : D.Tail c where
  chart := T.chart
  column := T.column
  halfWidth := T.halfWidth
  depth := T.depth
  shift := T.shift
  margin := T.margin
  chart_contDiff := T.chart_contDiff
  margin_pos := T.margin_pos
  margin_lt := T.margin_lt
  halfWidth_pos := T.halfWidth_pos
  column_pos := T.column_pos
  lt_column := by
    rw [← x.legPos_old]
    exact T.lt_column
  column_lt := T.column_lt
  chart_eq := by
    rw [← x.plaque_old]
    exact T.chart_eq
  chart_foot := T.chart_foot
  foot_pos := T.foot_pos
  foot_lt := T.foot_lt
  chart_immersion := T.chart_immersion
  chart_mem_openCube := T.chart_mem_openCube

/-- The tails of the old coupons of the diagram with the mark, as a system of tails of the
diagram. -/
def restrict (τ : x.diagram.TailSystem) : D.TailSystem :=
  fun c => x.restrictTail (τ (x.old c))

variable (τ : x.diagram.TailSystem)

/-- The chart of a restricted tail. -/
@[simp]
theorem restrict_chart (c : Fin D.graph.coupons) :
    (x.restrict τ c).chart = (τ (x.old c)).chart :=
  rfl

/-- The column of a restricted tail. -/
@[simp]
theorem restrict_column (c : Fin D.graph.coupons) :
    (x.restrict τ c).column = (τ (x.old c)).column :=
  rfl

/-- The half width of a restricted tail. -/
@[simp]
theorem restrict_halfWidth (c : Fin D.graph.coupons) :
    (x.restrict τ c).halfWidth = (τ (x.old c)).halfWidth :=
  rfl

/-- The depth of a restricted tail. -/
@[simp]
theorem restrict_depth (c : Fin D.graph.coupons) :
    (x.restrict τ c).depth = (τ (x.old c)).depth :=
  rfl

/-- The shift of a restricted tail. -/
@[simp]
theorem restrict_shift (c : Fin D.graph.coupons) :
    (x.restrict τ c).shift = (τ (x.old c)).shift :=
  rfl

/-- The margin of a restricted tail. -/
@[simp]
theorem restrict_margin (c : Fin D.graph.coupons) :
    (x.restrict τ c).margin = (τ (x.old c)).margin :=
  rfl

/-- The band of a restricted tail. -/
@[simp]
theorem restrict_band (c : Fin D.graph.coupons) : (x.restrict τ c).band = (τ (x.old c)).band :=
  rfl

/-- The number of legs at the bottom base, for a restricted tail. -/
@[simp]
theorem restrict_numBottom (c : Fin D.graph.coupons) :
    (x.restrict τ c).numBottom = (τ (x.old c)).numBottom :=
  (x.length_legs_old c false).symm

/-- The number of legs, for a restricted tail. -/
@[simp]
theorem restrict_numLegs (c : Fin D.graph.coupons) :
    (x.restrict τ c).numLegs = (τ (x.old c)).numLegs :=
  (congrArg₂ (· + ·) (x.length_legs_old c false) (x.length_legs_old c true)).symm

/-- The columns of the cable of a restricted tail. -/
@[simp]
theorem restrict_cableColumn (c : Fin D.graph.coupons) (k : ℕ) :
    (x.restrict τ c).cableColumn k = (τ (x.old c)).cableColumn k := by
  simp only [Tail.cableColumn, restrict_numLegs, restrict_column, restrict_halfWidth]

/-- The size of the turns of a restricted tail. -/
@[simp]
theorem restrict_turnSize (c : Fin D.graph.coupons) :
    (x.restrict τ c).turnSize = (τ (x.old c)).turnSize := by
  simp only [Tail.turnSize, restrict_numBottom]

/-! ### The continuations of the old legs in the chart -/

/-- The place of an old leg in the cable of its coupon. -/
@[simp]
theorem legIndex_legOld (ℓ : D.graph.Leg) :
    τ.legIndex (x.legOld ℓ) = (x.restrict τ).legIndex ℓ := by
  show (if ℓ.top then (x.diagram.graph.legs (x.old ℓ.coupon) false).length + (ℓ.idx : ℕ)
    else (x.diagram.graph.legs (x.old ℓ.coupon) false).length - 1 - (ℓ.idx : ℕ)) = _
  rw [x.length_legs_old]
  rfl

/-- The column of an old leg. -/
@[simp]
theorem legColumn_legOld (ℓ : D.graph.Leg) :
    τ.legColumn (x.legOld ℓ) = (x.restrict τ).legColumn ℓ := by
  simp only [TailSystem.legColumn, restrict_cableColumn, legIndex_legOld, legOld_coupon]

/-- The height at which the continuation of an old leg turns. -/
@[simp]
theorem turnHeight_legOld (ℓ : D.graph.Leg) :
    τ.turnHeight (x.legOld ℓ) = (x.restrict τ).turnHeight ℓ := by
  show 2 * (τ (x.old ℓ.coupon)).turnSize *
    (((x.diagram.graph.legs (x.old ℓ.coupon) false).length : ℝ) - (ℓ.idx : ℕ)) = _
  rw [x.length_legs_old, ← restrict_turnSize]
  rfl

/-- The plane curve of the continuation of an old leg. -/
@[simp]
theorem legCurve_legOld (ℓ : D.graph.Leg) :
    τ.legCurve (x.legOld ℓ) = (x.restrict τ).legCurve ℓ := by
  funext s
  simp only [TailSystem.legCurve, legColumn_legOld, turnHeight_legOld, restrict_turnSize,
    x.legX_legOld, legOld_top, legOld_coupon]

/-- The chart time of the continuation of an old leg. -/
@[simp]
theorem legTime_legOld (ℓ : D.graph.Leg) :
    τ.legTime (x.legOld ℓ) = (x.restrict τ).legTime ℓ := by
  simp only [TailSystem.legTime, turnHeight_legOld, restrict_depth, legOld_top, legOld_coupon]

/-- The normal vector at an old leg. -/
@[simp]
theorem legNormal_legOld (ℓ : D.graph.Leg) :
    τ.legNormal (x.legOld ℓ) = (x.restrict τ).legNormal ℓ := by
  simp only [TailSystem.legNormal, restrict_chart, x.legBase_legOld, legOld_coupon]

/-- The plane curves of the continuations of the legs of an old coupon. -/
theorem core_old (c : Fin D.graph.coupons) : τ.core (x.old c) = (x.restrict τ).core c := by
  ext q
  simp only [TailSystem.core, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ℓ', hc, hq⟩
    obtain ⟨ℓ, rfl, rfl⟩ := x.exists_legOld hc
    rw [legCurve_legOld, legTime_legOld] at hq
    exact ⟨ℓ, rfl, hq⟩
  · rintro ⟨ℓ, rfl, hq⟩
    refine ⟨x.legOld ℓ, rfl, ?_⟩
    rw [legCurve_legOld, legTime_legOld]
    exact hq

/-! ### The ribbons of the old legs -/

/-- The parameter of the ribbon of a piece at a time after the base at which a leg is
attached. -/
theorem param_legMap_add {b : Fin D.graph.ribbons × Bool} (hb : D.graph.annular b.1 = false)
    (t : ℝ) : x.param (x.legMap b).1 (level b.2 + outward b.2 * t) =
      level b.2 + outward b.2 * (x.speed (x.legMap b).1 * t) := by
  have h := x.param_legMap_level hb
  unfold param at h ⊢
  linear_combination h

/-- The ribbon of the diagram with the mark near the base that is a base of a ribbon of the
diagram: the ribbon of the diagram, run at the speed of the piece. -/
theorem strand_baseMap {b : Fin D.graph.ribbons × Bool} (hb : D.graph.annular b.1 = false)
    (t : ℝ) :
    x.diagram.strand (x.baseMap b).1 (level (x.baseMap b).2 + outward (x.baseMap b).2 * t) =
      D.strand b.1 (level b.2 + outward b.2 * (x.speed (x.legMap b).1 * t)) := by
  have hp : D.graph.annular (x.rib (x.legMap b).1) = false := by rw [rib_legMap]; exact hb
  rw [x.baseMap_eq hb]
  show x.diagram.strand (x.ribbon (x.legMap b).1) _ = _
  rw [x.strand_ribbon hp, flipParam_level_add, curve, x.param_legMap_add hb, rib_legMap]

/-- The framing of the diagram with the mark near an old base. -/
theorem framing_baseMap {b : Fin D.graph.ribbons × Bool} (hb : D.graph.annular b.1 = false)
    (t : ℝ) :
    x.diagram.framing (x.baseMap b).1 (level (x.baseMap b).2 + outward (x.baseMap b).2 * t) =
      D.framing b.1 (level b.2 + outward b.2 * (x.speed (x.legMap b).1 * t)) := by
  have hp : D.graph.annular (x.rib (x.legMap b).1) = false := by rw [rib_legMap]; exact hb
  rw [x.baseMap_eq hb]
  show x.diagram.framing (x.ribbon (x.legMap b).1) _ = _
  rw [x.framing_ribbon hp, flipParam_level_add, frame, x.param_legMap_add hb, rib_legMap]

/-- The factor by which the time after the ribbon of an old leg has reached its coupon is
stretched in the diagram with the mark: the length of the piece of the ribbon that ends at the
leg, in the parameter of the ribbon. -/
def rate (ℓ : D.graph.Leg) : ℝ :=
  x.speed (x.legMap (D.graph.legEnd ℓ)).1

/-- The stretching factor of a leg is positive. -/
theorem rate_pos (ℓ : D.graph.Leg) : 0 < x.rate ℓ :=
  x.speed_pos _

/-- **The ribbon of an old leg** in the time after it has reached the coupon is the ribbon of
the leg in the diagram, in the stretched time. -/
theorem legPath_legOld (ℓ : D.graph.Leg) (t : ℝ) :
    x.diagram.legPath (x.legOld ℓ) t = D.legPath ℓ (x.rate ℓ * t) := by
  unfold legPath
  rw [x.legEnd_legOld]
  exact x.strand_baseMap (D.graph.annular_legEnd ℓ) t

/-- The framing of the ribbon of an old leg in the time after it has reached the coupon. -/
theorem legFramePath_legOld (ℓ : D.graph.Leg) (t : ℝ) :
    x.diagram.legFramePath (x.legOld ℓ) t = D.legFramePath ℓ (x.rate ℓ * t) := by
  unfold legFramePath
  rw [x.legEnd_legOld]
  exact x.framing_baseMap (D.graph.annular_legEnd ℓ) t

/-- The velocity with which the ribbon of an old leg reaches the coupon. -/
theorem deriv_legPath_legOld (ℓ : D.graph.Leg) :
    deriv (x.diagram.legPath (x.legOld ℓ)) 0 = x.rate ℓ • deriv (D.legPath ℓ) 0 := by
  have h1 : x.diagram.legPath (x.legOld ℓ) = fun t => D.legPath ℓ (x.rate ℓ * t) :=
    funext (x.legPath_legOld ℓ)
  have h2 : HasDerivAt (D.legPath ℓ) (deriv (D.legPath ℓ) (x.rate ℓ * 0)) (x.rate ℓ * 0) :=
    ((D.contDiff_legPath ℓ).differentiable (by simp) _).hasDerivAt
  have h3 : HasDerivAt (fun t : ℝ => x.rate ℓ * t) (x.rate ℓ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (x.rate ℓ)
  have h4 : HasDerivAt (fun t : ℝ => D.legPath ℓ (x.rate ℓ * t))
      (x.rate ℓ • deriv (D.legPath ℓ) (x.rate ℓ * 0)) 0 := h2.scomp 0 h3
  rw [h1, h4.deriv, mul_zero]

/-! ### The continuations of the old legs in space -/

/-- **The speed of an old leg** is its speed in the diagram, stretched. -/
theorem legSpeed_legOld (ℓ : D.graph.Leg) :
    τ.legSpeed (x.legOld ℓ) = x.rate ℓ * (x.restrict τ).legSpeed ℓ := by
  rw [TailSystem.legSpeed_eq_deriv_legPath, TailSystem.legSpeed_eq_deriv_legPath,
    x.deriv_legPath_legOld, legNormal_legOld, x.legBase_legOld]
  simp only [legOld_coupon, legOld_top, restrict_chart]
  have h := (det3Mid (fderiv ℝ (τ (x.old ℓ.coupon)).chart (D.legBase ℓ) (1, 0))
    ((x.restrict τ).legNormal ℓ)).map_smul (x.rate ℓ) (deriv (D.legPath ℓ) 0)
  simp only [det3Mid_apply, smul_eq_mul] at h
  rw [h]
  ring

/-- **The continuation of an old leg** is its continuation in the diagram, in the stretched
time. -/
theorem cont_legOld (ℓ : D.graph.Leg) (t : ℝ) :
    τ.cont (x.legOld ℓ) t = (x.restrict τ).cont ℓ (x.rate ℓ * t) := by
  unfold TailSystem.cont
  rw [legCurve_legOld, legSpeed_legOld, mul_right_comm, mul_comm (x.rate ℓ * t)]
  rfl

/-- The framing along the continuation of an old leg. -/
theorem contFrame_legOld (ℓ : D.graph.Leg) (t : ℝ) :
    τ.contFrame (x.legOld ℓ) t = (x.restrict τ).contFrame ℓ (x.rate ℓ * t) := by
  unfold TailSystem.contFrame
  rw [legCurve_legOld, legSpeed_legOld, mul_right_comm, mul_comm (x.rate ℓ * t)]
  rfl

/-- The time that the continuation of an old leg takes to reach the bottom face. -/
theorem lead_legOld (ℓ : D.graph.Leg) :
    τ.lead (x.legOld ℓ) = (x.restrict τ).lead ℓ / x.rate ℓ := by
  unfold TailSystem.lead
  rw [legTime_legOld, legSpeed_legOld, div_div, mul_comm]

/-- **The spliced curve of an old leg** is its spliced curve in the diagram with the stretched
width, in the stretched time. -/
theorem splice_legOld (δ : ℝ) (ℓ : D.graph.Leg) (t : ℝ) :
    τ.splice δ (x.legOld ℓ) t = (x.restrict τ).splice (x.rate ℓ * δ) ℓ (x.rate ℓ * t) := by
  unfold TailSystem.splice
  rw [x.legPath_legOld, cont_legOld, show 2 * (x.rate ℓ * δ) = x.rate ℓ * (2 * δ) by ring,
    smoothStep_mul_left (x.rate_pos ℓ).ne']

/-- The framing of the spliced curve of an old leg. -/
theorem spliceFrame_legOld (δ : ℝ) (ℓ : D.graph.Leg) (t : ℝ) :
    τ.spliceFrame δ (x.legOld ℓ) t =
      (x.restrict τ).spliceFrame (x.rate ℓ * δ) ℓ (x.rate ℓ * t) := by
  unfold TailSystem.spliceFrame
  rw [x.legFramePath_legOld, contFrame_legOld,
    show 2 * (x.rate ℓ * δ) = x.rate ℓ * (2 * δ) by ring, smoothStep_mul_left (x.rate_pos ℓ).ne']

/-! ### The bases of the ribbons of the diagram with the mark -/

/-- Different bases of ribbons of the diagram are different old bases. -/
theorem baseMap_inj {b b' : Fin D.graph.ribbons × Bool} (hb : D.graph.annular b.1 = false)
    (hb' : D.graph.annular b'.1 = false) (h : x.baseMap b = x.baseMap b') : b = b' :=
  x.legMap_injective (x.assembly.endMap_inj (x.mate_legMap hb) (x.mate_legMap hb') h)

/-- No base of a ribbon of the diagram is attached to the mark. -/
theorem legMap_notMem_legs_none (b : Fin D.graph.ribbons × Bool) (top : Bool) :
    x.legMap b ∉ x.legs none top := by
  cases top
  · rw [legs_none_false, List.mem_singleton]
    unfold zbot
    split_ifs
    · exact x.legMap_ne_fore_true b
    · exact x.legMap_ne_aft_false b
  · rw [legs_none_true, List.mem_singleton]
    unfold ztop
    split_ifs
    · exact x.legMap_ne_aft_false b
    · exact x.legMap_ne_fore_true b

/-- **The leg at which an old base is attached**: the leg of the diagram, if any. -/
theorem legOf_baseMap {b : Fin D.graph.ribbons × Bool} (hb : D.graph.annular b.1 = false) :
    x.diagram.graph.legOf (x.baseMap b) = (D.graph.legOf b).map x.legOld := by
  cases h : D.graph.legOf b with
  | none =>
    rw [Option.map_none, legOf_eq_none_iff]
    intro c' top hmem
    rw [legOf_eq_none_iff] at h
    rcases x.eq_coupon_or_eq_old c' with rfl | ⟨c, rfl⟩
    · rw [x.legs_coupon] at hmem
      obtain ⟨z, hz, hzb⟩ := List.mem_map.1 hmem
      have hz' : x.mate z = z := x.assembly.legs_unmatched none top z hz
      have := x.assembly.endMap_inj hz' (x.mate_legMap hb) hzb
      subst this
      exact x.legMap_notMem_legs_none b top hz
    · rw [x.legs_old] at hmem
      obtain ⟨b', hb', hbb⟩ := List.mem_map.1 hmem
      have := x.baseMap_inj (D.annular_eq_false_of_mem_legs hb') hb hbb
      subst this
      exact h c top hb'
  | some ℓ =>
    obtain rfl := (legOf_eq_some_iff _).1 h
    rw [Option.map_some, legOf_eq_some_iff, x.legEnd_legOld]

/-- An old base is attached to a coupon exactly if it is so in the diagram. -/
theorem endOn_baseMap {b : Fin D.graph.ribbons × Bool} (hb : D.graph.annular b.1 = false) :
    τ.endOn (x.baseMap b) = (x.restrict τ).endOn b := by
  cases h : D.graph.legOf b with
  | none =>
    have h' : x.diagram.graph.legOf (x.baseMap b) = none := by
      rw [x.legOf_baseMap hb, h, Option.map_none]
    rw [TailSystem.endOn_of_none τ h', TailSystem.endOn_of_none _ h]
  | some ℓ =>
    obtain rfl := (legOf_eq_some_iff _).1 h
    rw [← x.legEnd_legOld, TailSystem.endOn_legEnd, TailSystem.endOn_legEnd]

/-- The time by which a ribbon of the diagram with the mark is prolonged beyond an old base. -/
theorem endLead_baseMap {b : Fin D.graph.ribbons × Bool} (hb : D.graph.annular b.1 = false) :
    τ.endLead (x.baseMap b) = (x.restrict τ).endLead b / x.speed (x.legMap b).1 := by
  cases h : D.graph.legOf b with
  | none =>
    have h' : x.diagram.graph.legOf (x.baseMap b) = none := by
      rw [x.legOf_baseMap hb, h, Option.map_none]
    rw [TailSystem.endLead_of_none τ h', TailSystem.endLead_of_none _ h, zero_div]
  | some ℓ =>
    obtain rfl := (legOf_eq_some_iff _).1 h
    rw [← x.legEnd_legOld, TailSystem.endLead_legEnd, TailSystem.endLead_legEnd, lead_legOld]
    rfl

/-- The continuation of a ribbon of the diagram with the mark beyond an old base. -/
theorem endCont_baseMap {b : Fin D.graph.ribbons × Bool} (hb : D.graph.annular b.1 = false)
    (t : ℝ) : τ.endCont (x.baseMap b) t =
      (x.restrict τ).endCont b (x.speed (x.legMap b).1 * t) := by
  cases h : D.graph.legOf b with
  | none =>
    have h' : x.diagram.graph.legOf (x.baseMap b) = none := by
      rw [x.legOf_baseMap hb, h, Option.map_none]
    rw [TailSystem.endCont_of_none τ h', TailSystem.endCont_of_none _ h]
  | some ℓ =>
    obtain rfl := (legOf_eq_some_iff _).1 h
    rw [← x.legEnd_legOld, TailSystem.endCont_legEnd, TailSystem.endCont_legEnd, cont_legOld]
    rfl

/-- The framing of the continuation of a ribbon of the diagram with the mark beyond an old base. -/
theorem endFrame_baseMap {b : Fin D.graph.ribbons × Bool} (hb : D.graph.annular b.1 = false)
    (t : ℝ) : τ.endFrame (x.baseMap b) t =
      (x.restrict τ).endFrame b (x.speed (x.legMap b).1 * t) := by
  cases h : D.graph.legOf b with
  | none =>
    have h' : x.diagram.graph.legOf (x.baseMap b) = none := by
      rw [x.legOf_baseMap hb, h, Option.map_none]
    rw [TailSystem.endFrame_of_none τ h', TailSystem.endFrame_of_none _ h]
  | some ℓ =>
    obtain rfl := (legOf_eq_some_iff _).1 h
    rw [← x.legEnd_legOld, TailSystem.endFrame_legEnd, TailSystem.endFrame_legEnd,
      contFrame_legOld]
    rfl

/-! ### The ribbons other than the ribbon of the cut -/

/-- The two bases of an annulus other than the ribbon of the cut are joined to each other. -/
theorem mate_inl_of_annular {r' : Fin D.graph.ribbons} (h : r' ≠ x.r)
    (ha : D.graph.annular r' = true) :
    x.assembly.M.mate (Sum.inl r', false) = turn (Sum.inl r', false) := by
  have h1 : x.mate (Sum.inl r', false) = (Sum.inl r', true) := by
    rw [x.mate_inl_of_ne h, if_pos ha]
    rfl
  exact h1

/-- A ribbon other than the ribbon of the cut is a chain by itself. -/
theorem len_chainOf_inl {r' : Fin D.graph.ribbons} (h : r' ≠ x.r) :
    x.assembly.M.len (x.assembly.M.chainOf (Sum.inl r', false)) = 1 := by
  cases ha : D.graph.annular r'
  · exact x.len_chainOf (p := Sum.inl r') ha
  · exact (x.assembly.M.len_eq_one_of_mate_eq_turn (x.mate_inl_of_annular h ha)).1

/-- **A ribbon other than the ribbon of the cut** is a ribbon of the diagram with the mark, run
forwards or backwards, at all parameters. -/
theorem strand_ribbon_inl {r' : Fin D.graph.ribbons} (h : r' ≠ x.r) (s : ℝ) :
    x.diagram.strand (x.ribbon (Sum.inl r')) s =
      D.strand r' (flipParam (x.flipped (Sum.inl r')) s) := by
  cases ha : D.graph.annular r'
  · rw [x.strand_ribbon (p := Sum.inl r') ha, curve, x.param_inl_of_ne h]
    rfl
  · have hP := (x.assembly.M.len_eq_one_of_mate_eq_turn (x.mate_inl_of_annular h ha)).2
    show x.assembly.M.merged x.curve (x.assembly.chain (x.ribbon (Sum.inl r'))) s = _
    rw [chain_ribbon, Matching.merged_of_not_isPath_of_len_eq_one _ hP (x.len_chainOf_inl h),
      x.piece_zero_of_len (x.len_chainOf_inl h)]
    show x.curve (Sum.inl r') (flipParam (x.flipped (Sum.inl r')) (s - ⌊s⌋)) = _
    rw [curve, x.param_inl_of_ne h]
    show D.strand r' _ = _
    cases x.flipped (Sum.inl r')
    · rw [flipParam_false, flipParam_false, ← D.strand_add_intCast ha s (-⌊s⌋)]
      push_cast
      rfl
    · rw [flipParam_true, flipParam_true, ← D.strand_add_intCast ha (1 - s) ⌊s⌋]
      congr 1
      ring

/-- The framing of a ribbon other than the ribbon of the cut. -/
theorem framing_ribbon_inl {r' : Fin D.graph.ribbons} (h : r' ≠ x.r) (s : ℝ) :
    x.diagram.framing (x.ribbon (Sum.inl r')) s =
      D.framing r' (flipParam (x.flipped (Sum.inl r')) s) := by
  cases ha : D.graph.annular r'
  · rw [x.framing_ribbon (p := Sum.inl r') ha, frame, x.param_inl_of_ne h]
    rfl
  · have hP := (x.assembly.M.len_eq_one_of_mate_eq_turn (x.mate_inl_of_annular h ha)).2
    show x.assembly.M.merged x.frame (x.assembly.chain (x.ribbon (Sum.inl r'))) s = _
    rw [chain_ribbon, Matching.merged_of_not_isPath_of_len_eq_one _ hP (x.len_chainOf_inl h),
      x.piece_zero_of_len (x.len_chainOf_inl h)]
    show x.frame (Sum.inl r') (flipParam (x.flipped (Sum.inl r')) (s - ⌊s⌋)) = _
    rw [frame, x.param_inl_of_ne h]
    show D.framing r' _ = _
    cases x.flipped (Sum.inl r')
    · rw [flipParam_false, flipParam_false, ← D.framing_add_intCast ha s (-⌊s⌋)]
      push_cast
      rfl
    · rw [flipParam_true, flipParam_true, ← D.framing_add_intCast ha (1 - s) ⌊s⌋]
      congr 1
      ring

/-- A ribbon other than the ribbon of the cut is an annulus of the diagram with the mark
exactly if it is an annulus of the diagram. -/
theorem annular_ribbon_inl {r' : Fin D.graph.ribbons} (h : r' ≠ x.r) :
    x.diagram.graph.annular (x.ribbon (Sum.inl r')) = D.graph.annular r' := by
  cases ha : D.graph.annular r'
  · refine Bool.eq_false_iff.2 fun h2 => ?_
    have h3 := (x.assembly.annular_iff _).1 h2
    rw [chain_ribbon] at h3
    exact h3 (x.isPath_chainOf (p := Sum.inl r') ha)
  · refine (x.assembly.annular_iff _).2 ?_
    rw [chain_ribbon]
    exact (x.assembly.M.len_eq_one_of_mate_eq_turn (x.mate_inl_of_annular h ha)).2

/-- The base of the diagram with the mark that is a base of a ribbon other than the ribbon of
the cut. -/
theorem baseMap_inl {r' : Fin D.graph.ribbons} (h : r' ≠ x.r)
    (ha : D.graph.annular r' = false) (e : Bool) :
    x.baseMap (r', e) = (x.ribbon (Sum.inl r'), xor e (x.flipped (Sum.inl r'))) := by
  rw [x.baseMap_eq (b := (r', e)) ha, x.legMap_of_ne (b := (r', e)) h]

/-- **The cut ribbons other than the ribbon of the cut**, in the parameter of the ribbons: the
cut ribbons of the diagram along the tails of the old coupons, run forwards or backwards. -/
theorem cutPath_ribbon_inl {r' : Fin D.graph.ribbons} (h : r' ≠ x.r) (δ u : ℝ) :
    τ.cutPath δ (x.ribbon (Sum.inl r')) u =
      (x.restrict τ).cutPath δ r' (flipParam (x.flipped (Sum.inl r')) u) := by
  cases ha : D.graph.annular r'
  · have hk : ∀ e, x.speed (x.legMap (r', e)).1 = 1 := fun e => by
      rw [x.legMap_of_ne (b := (r', e)) h, speed_inl, if_neg h]
    have hb : ∀ e, (x.ribbon (Sum.inl r'), e) =
        x.baseMap (r', xor e (x.flipped (Sum.inl r'))) := fun e => by
      rw [x.baseMap_inl h ha, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    unfold TailSystem.cutPath
    rw [hb true, hb false, x.endOn_baseMap τ (b := (r', _)) ha, x.endOn_baseMap τ (b := (r', _)) ha,
      x.endCont_baseMap τ (b := (r', _)) ha, x.endCont_baseMap τ (b := (r', _)) ha, hk, hk, one_mul,
      one_mul, x.strand_ribbon_inl h]
    cases x.flipped (Sum.inl r')
    · rfl
    · simp only [flipParam_true, Bool.xor_true, Bool.not_true, Bool.not_false]
      rw [show 1 - u - 1 = -u by ring, show -(1 - u) = u - 1 by ring, add_right_comm]
  · rw [TailSystem.cutPath_of_annular _ δ ha,
      TailSystem.cutPath_of_annular _ δ ((x.annular_ribbon_inl h).trans ha)]
    exact x.strand_ribbon_inl h u

/-- The framings of the cut ribbons other than the ribbon of the cut, in the parameter of the
ribbons. -/
theorem cutFramePath_ribbon_inl {r' : Fin D.graph.ribbons} (h : r' ≠ x.r) (δ u : ℝ) :
    τ.cutFramePath δ (x.ribbon (Sum.inl r')) u =
      (x.restrict τ).cutFramePath δ r' (flipParam (x.flipped (Sum.inl r')) u) := by
  cases ha : D.graph.annular r'
  · have hk : ∀ e, x.speed (x.legMap (r', e)).1 = 1 := fun e => by
      rw [x.legMap_of_ne (b := (r', e)) h, speed_inl, if_neg h]
    have hb : ∀ e, (x.ribbon (Sum.inl r'), e) =
        x.baseMap (r', xor e (x.flipped (Sum.inl r'))) := fun e => by
      rw [x.baseMap_inl h ha, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    unfold TailSystem.cutFramePath
    rw [hb true, hb false, x.endOn_baseMap τ (b := (r', _)) ha, x.endOn_baseMap τ (b := (r', _)) ha,
      x.endFrame_baseMap τ (b := (r', _)) ha, x.endFrame_baseMap τ (b := (r', _)) ha, hk, hk,
      one_mul, one_mul, x.framing_ribbon_inl h]
    cases x.flipped (Sum.inl r')
    · rfl
    · simp only [flipParam_true, Bool.xor_true, Bool.not_true, Bool.not_false]
      rw [show 1 - u - 1 = -u by ring, show -(1 - u) = u - 1 by ring, add_right_comm]
  · rw [TailSystem.cutFramePath_of_annular _ δ ha,
      TailSystem.cutFramePath_of_annular _ δ ((x.annular_ribbon_inl h).trans ha)]
    exact x.framing_ribbon_inl h u

/-- The parameter of a ribbon other than the ribbon of the cut that corresponds to a parameter
of the cut ribbon. -/
theorem cutParam_ribbon_inl {r' : Fin D.graph.ribbons} (h : r' ≠ x.r) (s : ℝ) :
    τ.cutParam (x.ribbon (Sum.inl r')) s = flipParam (x.flipped (Sum.inl r'))
      ((x.restrict τ).cutParam r' (flipParam (x.flipped (Sum.inl r')) s)) := by
  cases ha : D.graph.annular r'
  · have hk : ∀ e, x.speed (x.legMap (r', e)).1 = 1 := fun e => by
      rw [x.legMap_of_ne (b := (r', e)) h, speed_inl, if_neg h]
    have hb : ∀ e, (x.ribbon (Sum.inl r'), e) =
        x.baseMap (r', xor e (x.flipped (Sum.inl r'))) := fun e => by
      rw [x.baseMap_inl h ha, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    unfold TailSystem.cutParam
    rw [hb true, hb false, x.endLead_baseMap τ (b := (r', _)) ha,
      x.endLead_baseMap τ (b := (r', _)) ha, hk, hk, div_one, div_one]
    cases x.flipped (Sum.inl r')
    · rfl
    · simp only [flipParam_true, Bool.xor_true, Bool.not_true, Bool.not_false]
      ring
  · rw [TailSystem.cutParam_of_annular _ ha,
      TailSystem.cutParam_of_annular _ ((x.annular_ribbon_inl h).trans ha), flipParam_flipParam]

/-- **The cut ribbons other than the ribbon of the cut** are the cut ribbons of the diagram
along the tails of the old coupons, with the same splicing width, run forwards or backwards. -/
theorem cutStrand_ribbon_inl {r' : Fin D.graph.ribbons} (h : r' ≠ x.r) (δ s : ℝ) :
    τ.cutStrand δ (x.ribbon (Sum.inl r')) s =
      (x.restrict τ).cutStrand δ r' (flipParam (x.flipped (Sum.inl r')) s) := by
  unfold TailSystem.cutStrand
  rw [cutPath_ribbon_inl _ _ h, cutParam_ribbon_inl _ _ h, flipParam_flipParam]

/-- The framings of the cut ribbons other than the ribbon of the cut. -/
theorem cutFraming_ribbon_inl {r' : Fin D.graph.ribbons} (h : r' ≠ x.r) (δ s : ℝ) :
    τ.cutFraming δ (x.ribbon (Sum.inl r')) s =
      (x.restrict τ).cutFraming δ r' (flipParam (x.flipped (Sum.inl r')) s) := by
  unfold TailSystem.cutFraming
  rw [cutFramePath_ribbon_inl _ _ h, cutParam_ribbon_inl _ _ h, flipParam_flipParam]

/-! ### The legs of the mark -/

/-- The mark has one leg on each base. -/
theorem length_legs_coupon (top : Bool) : (x.diagram.graph.legs x.coupon top).length = 1 := by
  rw [legs_coupon]
  cases top
  · rw [legs_none_false]
    rfl
  · rw [legs_none_true]
    rfl

/-- The leg of the mark at its bottom base. -/
def legBot : x.diagram.graph.Leg :=
  ⟨x.coupon, false, ⟨0, by rw [x.length_legs_coupon]; exact one_pos⟩⟩

/-- The leg of the mark at its top base. -/
def legTop : x.diagram.graph.Leg :=
  ⟨x.coupon, true, ⟨0, by rw [x.length_legs_coupon]; exact one_pos⟩⟩

/-- The base attached to the bottom base of the mark. -/
theorem legEnd_legBot : x.diagram.graph.legEnd x.legBot = x.assembly.endMap x.zbot := by
  refine get_eq_of_eq_singleton (l := x.diagram.graph.legs x.coupon false) ?_ _
  rw [legs_coupon, legs_none_false]
  rfl

/-- The base attached to the top base of the mark. -/
theorem legEnd_legTop : x.diagram.graph.legEnd x.legTop = x.assembly.endMap x.ztop := by
  refine get_eq_of_eq_singleton (l := x.diagram.graph.legs x.coupon true) ?_ _
  rw [legs_coupon, legs_none_true]
  rfl

/-- Every leg of the mark is its leg at the bottom base or its leg at the top base. -/
theorem eq_legBot_or_eq_legTop {ℓ' : x.diagram.graph.Leg} (h : ℓ'.coupon = x.coupon) :
    ℓ' = x.legBot ∨ ℓ' = x.legTop := by
  have hi : (ℓ'.idx : ℕ) = 0 := by
    have h1 := ℓ'.idx.isLt
    have h2 : (x.diagram.graph.legs ℓ'.coupon ℓ'.top).length = 1 := by
      rw [h]
      exact x.length_legs_coupon _
    omega
  cases ht : ℓ'.top
  · exact Or.inl (Leg.ext' h ht hi)
  · exact Or.inr (Leg.ext' h ht hi)

/-- **Every leg of the diagram with the mark** is a leg of the mark or a leg of the diagram. -/
theorem leg_cases (ℓ' : x.diagram.graph.Leg) :
    ℓ' = x.legBot ∨ ℓ' = x.legTop ∨ ∃ ℓ, x.legOld ℓ = ℓ' := by
  rcases x.eq_coupon_or_eq_old ℓ'.coupon with h | ⟨c, h⟩
  · rcases x.eq_legBot_or_eq_legTop h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨ℓ, -, hℓ⟩ := x.exists_legOld h
    exact Or.inr (Or.inr ⟨ℓ, hℓ⟩)

/-- The colour of the ribbon attached to the bottom base of the mark. -/
theorem colour_endMap_zbot :
    x.diagram.colouring.ribbon (x.assembly.endMap x.zbot).1 = D.colouring.ribbon x.r := by
  have h1 : x.assembly.col x.zbot.1 = D.colouring.ribbon x.r := by
    unfold zbot
    split_ifs <;> rfl
  exact (x.assembly.ribbonCol_endMap x.zbot).trans h1

/-- The colour of the ribbon attached to the top base of the mark. -/
theorem colour_endMap_ztop :
    x.diagram.colouring.ribbon (x.assembly.endMap x.ztop).1 = D.colouring.ribbon x.r := by
  have h1 : x.assembly.col x.ztop.1 = D.colouring.ribbon x.r := by
    unfold ztop
    split_ifs <;> rfl
  exact (x.assembly.ribbonCol_endMap x.ztop).trans h1

/-- The direction of the ribbon attached to the bottom base of the mark at that base. -/
theorem upward_endMap_zbot (below : Bool) :
    x.diagram.graph.upward (x.assembly.endMap x.zbot) below =
      ((x.zbot.2 == D.graph.dir x.r) == below) := by
  have h2 : x.assembly.dir x.zbot.1 = D.graph.dir x.r := by
    unfold zbot
    split_ifs <;> rfl
  rw [← h2]
  exact x.assembly.upward_endMap x.mate_zbot below

/-- The direction of the ribbon attached to the top base of the mark at that base. -/
theorem upward_endMap_ztop (below : Bool) :
    x.diagram.graph.upward (x.assembly.endMap x.ztop) below =
      ((x.ztop.2 == D.graph.dir x.r) == below) := by
  have h2 : x.assembly.dir x.ztop.1 = D.graph.dir x.r := by
    unfold ztop
    split_ifs <;> rfl
  rw [← h2]
  exact x.assembly.upward_endMap x.mate_ztop below

/-! ### The feet -/

/-- The colour of the ribbon of an old base. -/
theorem colour_baseMap (b : Fin D.graph.ribbons × Bool) :
    x.diagram.colouring.ribbon (x.baseMap b).1 = D.colouring.ribbon b.1 := by
  have h := x.assembly.ribbonCol_endMap (x.legMap b)
  rw [show x.assembly.col (x.legMap b).1 = D.colouring.ribbon (x.rib (x.legMap b).1) from rfl,
    rib_legMap] at h
  exact h

/-- The direction of the ribbon of an old base at that base. -/
theorem upward_baseMap {b : Fin D.graph.ribbons × Bool} (hb : D.graph.annular b.1 = false)
    (below : Bool) : x.diagram.graph.upward (x.baseMap b) below = D.graph.upward b below := by
  have h := x.assembly.upward_endMap (x.mate_legMap hb) below
  rw [legMap_snd, show x.assembly.dir (x.legMap b).1 = D.graph.dir (x.rib (x.legMap b).1) from
    rfl, rib_legMap] at h
  exact h

/-- The foot of an old leg. -/
theorem foot_legOld (ℓ : D.graph.Leg) : τ.foot (x.legOld ℓ) = (x.restrict τ).foot ℓ := by
  unfold TailSystem.foot
  rw [legColumn_legOld, x.legEnd_legOld, x.colour_baseMap,
    x.upward_baseMap (D.graph.annular_legEnd ℓ)]
  rfl

/-- **The feet of the tails of the diagram with the mark** are the feet of the tails of the old
coupons and the two feet of the mark. -/
theorem feet_eq : τ.feet = (x.restrict τ).feet ∪ {τ.foot x.legBot, τ.foot x.legTop} := by
  ext a
  constructor
  · rintro ⟨ℓ', rfl⟩
    rcases x.leg_cases ℓ' with rfl | rfl | ⟨ℓ, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨ℓ, (x.foot_legOld τ ℓ).symm⟩
  · rintro (⟨ℓ, rfl⟩ | rfl | rfl)
    · exact ⟨x.legOld ℓ, x.foot_legOld τ ℓ⟩
    · exact ⟨x.legBot, rfl⟩
    · exact ⟨x.legTop, rfl⟩

/-! ### Clear systems of tails -/

/-- Every point of a ribbon of the diagram is a point of a ribbon of the diagram with the mark
or a point of the arc of the cut. -/
theorem exists_strand_eq_or_mem_arc (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (∃ ρ, ∃ s' ∈ Icc (0 : ℝ) 1, x.diagram.strand ρ s' = D.strand r s) ∨
      D.strand r s ∈ D.strand x.r '' Ioo x.lo x.hi := by
  by_cases h : D.strand r s ∈ D.strand x.r '' Ioo x.lo x.hi
  · exact Or.inr h
  · left
    have hw : (D.strand r s, ((1 : ℝ) * outward (D.graph.dir r)) • deriv (D.strand r) s,
        (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s, D.colouring.ribbon r) ∈
        x.diagram.figure.1 := by
      rw [x.figure_diagram_fst]
      exact ⟨⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, h⟩
    obtain ⟨ρ, s', hs', a, -, b, -, c, hw'⟩ := hw
    exact ⟨ρ, s', hs', (congrArg Prod.fst hw').symm⟩

/-- The size of the turns in the chart of an old coupon. -/
theorem turnSizeOf_old (c : Fin D.graph.coupons) :
    x.diagram.turnSizeOf (x.old c) = D.turnSizeOf c := by
  unfold turnSizeOf
  rw [x.length_legs_old]

/-- The height of the turn of the continuation of an old leg. -/
theorem turnHeightOf_legOld (ℓ : D.graph.Leg) :
    x.diagram.turnHeightOf (x.legOld ℓ) = D.turnHeightOf ℓ := by
  show 2 * x.diagram.turnSizeOf (x.old ℓ.coupon) *
    (((x.diagram.graph.legs (x.old ℓ.coupon) false).length : ℝ) - (ℓ.idx : ℕ)) = _
  rw [x.length_legs_old, x.turnSizeOf_old]
  rfl

/-- The continuation of an old leg for a given column. -/
theorem legCurveAt_legOld (ℓ : D.graph.Leg) (p s : ℝ) :
    x.diagram.legCurveAt (x.legOld ℓ) p s = D.legCurveAt ℓ p s := by
  simp only [legCurveAt, x.turnSizeOf_old, x.turnHeightOf_legOld, x.legX_legOld, legOld_top,
    legOld_coupon]

/-- The column towards which the continuation of an old leg runs in the fan. -/
@[simp]
theorem fanColumn_legOld (ℓ : D.graph.Leg) (θ : ℝ) :
    τ.fanColumn (x.legOld ℓ) θ = (x.restrict τ).fanColumn ℓ θ := by
  simp only [TailSystem.fanColumn, legColumn_legOld, restrict_column, legOld_coupon]

/-- The fan of an old coupon. -/
theorem fan_old (c : Fin D.graph.coupons) : τ.fan (x.old c) = (x.restrict τ).fan c := by
  ext q
  simp only [TailSystem.fan, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨ℓ', hc, z, hz, rfl⟩
    obtain ⟨ℓ, rfl, rfl⟩ := x.exists_legOld hc
    rw [legTime_legOld] at hz
    exact ⟨ℓ, rfl, z, hz, by simp only [x.legCurveAt_legOld, fanColumn_legOld]⟩
  · rintro ⟨ℓ, rfl, z, hz, rfl⟩
    refine ⟨x.legOld ℓ, rfl, z, ?_, by simp only [x.legCurveAt_legOld, fanColumn_legOld]⟩
    rw [legTime_legOld]
    exact hz

variable {τ}

/-- **The tails of the old coupons of a clear system are clear**, if their bands do not meet the
arc of the cut: the arc is a part of a ribbon of the diagram that is not a part of a ribbon of
the diagram with the mark. -/
theorem isClear_restrict (h : τ.IsClear)
    (harc : ∀ c, ∀ s ∈ Ioo x.lo x.hi,
      D.strand x.r s ∉ (τ (x.old c)).chart '' (τ (x.old c)).band) :
    (x.restrict τ).IsClear where
  strand_notMem c r s hs hmem := by
    rcases x.exists_strand_eq_or_mem_arc r hs with ⟨ρ, s', hs', he⟩ | ⟨s', hs', he⟩
    · exact h.strand_notMem (x.old c) ρ s' hs' (he ▸ hmem)
    · exact harc c s' hs' (he ▸ hmem)
  disjoint c c' hc := by
    rw [← core_old]
    exact h.disjoint _ _ fun h' => hc (x.old_injective h')
  injOn c := by
    rw [← core_old]
    exact h.injOn _

/-- **The tails of the old coupons of a system that is clear for all narrower bands** are clear
for all narrower bands, if their bands do not meet the arc of the cut. -/
theorem isFanClear_restrict (h : τ.IsFanClear)
    (harc : ∀ c, ∀ s ∈ Ioo x.lo x.hi,
      D.strand x.r s ∉ (τ (x.old c)).chart '' (τ (x.old c)).band) :
    (x.restrict τ).IsFanClear where
  strand_notMem c r s hs hmem := by
    rcases x.exists_strand_eq_or_mem_arc r hs with ⟨ρ, s', hs', he⟩ | ⟨s', hs', he⟩
    · exact h.strand_notMem (x.old c) ρ s' hs' (he ▸ hmem)
    · exact harc c s' hs' (he ▸ hmem)
  disjoint c c' hc := by
    rw [← fan_old]
    exact h.disjoint _ _ fun h' => hc (x.old_injective h')
  injOn c := by
    rw [← fan_old]
    exact h.injOn _

variable (τ)

/-- The column from which the band of an old coupon hangs. -/
theorem tailColumn_old (c : Fin D.graph.coupons) :
    x.diagram.tailColumn (x.old c) = D.tailColumn c := by
  unfold tailColumn
  rw [x.legPos_old]

/-- The tails of the old coupons hang from the columns of the diagram, if the tails of the
diagram with the mark hang from its columns. -/
theorem column_restrict (h : ∀ c', (τ c').column = x.diagram.tailColumn c')
    (c : Fin D.graph.coupons) : (x.restrict τ c).column = D.tailColumn c :=
  (h (x.old c)).trans (x.tailColumn_old c)

/-! ### The order of the feet -/

/-- The coupon of the diagram that a coupon of the diagram with the mark is; nothing for the
mark. -/
def oldInv (c' : Fin x.diagram.graph.coupons) : Option (Fin D.graph.coupons) :=
  (Finite.equivFin (Coupon D)).symm c'

/-- An old coupon is the coupon of the diagram it comes from. -/
@[simp]
theorem oldInv_old (c : Fin D.graph.coupons) : x.oldInv (x.old c) = some c :=
  x.symm_old c

/-- The mark is no coupon of the diagram. -/
@[simp]
theorem oldInv_coupon : x.oldInv x.coupon = none :=
  x.symm_coupon

/-- A coupon of the diagram with the mark is the coupon `c` of the diagram exactly if it is the
old coupon `x.old c`. -/
theorem oldInv_eq_some_iff {c' : Fin x.diagram.graph.coupons} {c : Fin D.graph.coupons} :
    x.oldInv c' = some c ↔ c' = x.old c :=
  Equiv.symm_apply_eq _

/-- The coupons of the diagram in a list of coupons of the diagram with the mark, in the order
of the list. -/
def oldList (σ : List (Fin x.diagram.graph.coupons)) : List (Fin D.graph.coupons) :=
  σ.filterMap x.oldInv

/-- A coupon of the diagram is in the list of the coupons of the diagram of a list exactly if
it is in the list as an old coupon. -/
theorem mem_oldList {σ : List (Fin x.diagram.graph.coupons)} {c : Fin D.graph.coupons} :
    c ∈ x.oldList σ ↔ x.old c ∈ σ := by
  unfold oldList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨c', hc', h⟩
    rwa [← x.oldInv_eq_some_iff.1 h]
  · exact fun h => ⟨x.old c, h, x.oldInv_old c⟩

/-- The coupons of the diagram in a concatenation of lists. -/
theorem oldList_append (σ₁ σ₂ : List (Fin x.diagram.graph.coupons)) :
    x.oldList (σ₁ ++ σ₂) = x.oldList σ₁ ++ x.oldList σ₂ :=
  List.filterMap_append

/-- The mark is dropped from the list of the coupons of the diagram. -/
theorem oldList_cons_coupon (σ : List (Fin x.diagram.graph.coupons)) :
    x.oldList (x.coupon :: σ) = x.oldList σ :=
  List.filterMap_cons_none x.oldInv_coupon

/-- A list of coupons of the diagram with the mark without the mark is the list of the old
coupons of its coupons of the diagram. -/
theorem map_old_oldList {σ : List (Fin x.diagram.graph.coupons)} (h : x.coupon ∉ σ) :
    (x.oldList σ).map x.old = σ := by
  induction σ with
  | nil => rfl
  | cons c' σ ih =>
    rcases x.eq_coupon_or_eq_old c' with rfl | ⟨c, rfl⟩
    · exact absurd List.mem_cons_self h
    · rw [oldList, List.filterMap_cons_some (x.oldInv_old c), List.map_cons]
      exact congrArg _ (ih fun h' => h (List.mem_cons_of_mem _ h'))

variable {τ}

/-- **The order of the feet of the old coupons**: the coupons of the diagram in a list that
holds the coupons of the diagram with the mark in the order of their feet are in the order of
their feet. -/
theorem isFootOrder_oldList {σ : List (Fin x.diagram.graph.coupons)} (h : τ.IsFootOrder σ) :
    (x.restrict τ).IsFootOrder (x.oldList σ) := by
  refine ⟨fun c => x.mem_oldList.2 (h.1 _), ?_⟩
  unfold oldList
  refine List.Pairwise.filterMap _ ?_ h.2
  intro c₁' c₂' hlt c₁ hc₁ c₂ hc₂
  rw [x.oldInv_eq_some_iff.1 hc₁, x.oldInv_eq_some_iff.1 hc₂] at hlt
  exact hlt

/-- **The mark in the order of the feet**: a list that holds the coupons of the diagram with
the mark in the order of their feet is a list of old coupons, the mark, and a list of old
coupons. -/
theorem exists_order_eq {σ : List (Fin x.diagram.graph.coupons)} (h : τ.IsFootOrder σ) :
    ∃ σ₁ σ₂ : List (Fin D.graph.coupons),
      σ = σ₁.map x.old ++ x.coupon :: σ₂.map x.old ∧ x.oldList σ = σ₁ ++ σ₂ := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem (h.1 x.coupon)
  have hnd : (s ++ x.coupon :: t).Nodup := by
    refine h.2.imp fun {c c'} hlt hcc' => ?_
    subst hcc'
    unfold TailSystem.footRight TailSystem.footLeft at hlt
    linarith [(τ c).halfWidth_pos]
  have hs : x.coupon ∉ s := fun hs =>
    (List.nodup_append.1 hnd).2.2 _ hs _ List.mem_cons_self rfl
  have ht : x.coupon ∉ t := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  refine ⟨x.oldList s, x.oldList t, ?_, ?_⟩
  · rw [x.map_old_oldList hs, x.map_old_oldList ht]
  · rw [oldList_append, oldList_cons_coupon]

end Cut

end Diagram

end RibbonGraphB

end
