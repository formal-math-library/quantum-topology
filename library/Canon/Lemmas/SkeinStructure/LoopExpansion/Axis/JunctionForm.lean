import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.MarkedClosure
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Junction
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Reverse

/-!
# Struts in the middle of turned strands moved to the junctions

Every strand is cut into an upper and a lower half.  A product of two series on the strands with
powers of struts to the new colour between them, turned at some strands and joined into
components, is the joined series of the two factors on the halves, conjugated by struts weighted
with the windings before each half.

## Main definitions

* `SkeinStructure.LoopExpansion.Beads.halfColour k b`: the strands as upper or lower halves.
* `SkeinStructure.LoopExpansion.Beads.joinHalves k T`: the two halves of every strand joined.
* `SkeinStructure.LoopExpansion.Beads.halfWinding r w`: the windings at the halves.

## Main results

* `SkeinStructure.LoopExpansion.Beads.joinColours_reverse_mul_winding_pow_mul`: the comparison.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram Finset
open scoped Nat

namespace SkeinStructure.LoopExpansion.Beads

variable {T : Type}

/-- The two halves of every strand, the upper one first. -/
def halves (t : T) : List (T × Bool) := [(t, false), (t, true)]

/-- The halves cut the strands. -/
theorem isCutting_halves : IsCutting (halves (T := T)) := by
  refine ⟨fun t => by simp [halves], fun t t' h a ha ha' => ?_, fun a => ⟨a.1, ?_⟩⟩
  · simp only [halves, List.mem_cons, List.not_mem_nil, or_false] at ha ha'
    rcases ha with rfl | rfl <;> rcases ha' with ha' | ha' <;> exact h (Prod.mk.inj ha').1
  · obtain ⟨t, _ | _⟩ := a <;> simp [halves]

/-- The site of a half. -/
def halfSite (b : Bool) : Option T → Option (T × Bool) := Option.map fun t => (t, b)

/-- The strand of a half of one kind. -/
def ofHalfSite (b : Bool) : Option (T × Bool) → Option (Option T)
  | none => some none
  | some z => if z.2 = b then some (some z.1) else none

/-- They are inverse. -/
theorem isPartialInv_halfSite (b : Bool) :
    Function.IsPartialInv (halfSite (T := T) b) (ofHalfSite b) := by
  rintro (_ | t) (_ | ⟨t', b'⟩) <;> simp [halfSite, ofHalfSite, and_comm, eq_comm]

/-- The halves of strands are strands. -/
theorem withColour_halfSite (b : Bool) (s : Option T) :
    withColour (fun _ : T × Bool => SiteKind.interval) (halfSite b s) =
      withColour (fun _ : T => SiteKind.interval) s := by
  cases s <;> rfl

variable (k : Type*) [Field k] in
/-- The halves of every strand joined. -/
def joinHalves (T : Type) : TangleSpace k (withColour fun _ : T × Bool => SiteKind.interval) →ₗ[k]
    TangleSpace k (withColour fun _ : T => SiteKind.interval) :=
  joinColours k (isColouredJoining_cutColour isCutting_halves)

variable (k : Type*) [Field k] in
/-- The strands as halves of one kind. -/
def halfColour (b : Bool) : TangleSpace k (withColour fun _ : T => SiteKind.interval) →ₗ[k]
    TangleSpace k (withColour fun _ : T × Bool => SiteKind.interval) :=
  TangleSpace.embedSites k _ _ (isPartialInv_halfSite b) (withColour_halfSite b)

variable {k : Type*} [Field k]

/-- Joined, halves of one kind are the strands. -/
theorem joinHalves_halfColour (b : Bool)
    (f : TangleSpace k (withColour fun _ : T => SiteKind.interval)) :
    joinHalves k T (halfColour k b f) = f := by
  induction f using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]
  | hof D =>
    rw [halfColour, TangleSpace.embedSites_of, joinHalves, joinColours_of]
    refine TangleSpace.of_iso (Iso.of_same (V := D.V) (L := D.L) rfl (fun s => ?_) ..)
    cases s with
    | none =>
      change [none].flatMap _ = D.legs none
      exact List.flatMap_singleton ..
    | some t =>
      change ((List.map some [(t, false), (t, true)]).flatMap
        fun s => (ofHalfSite b s).elim [] D.legs) = D.legs (some t)
      cases b <;> simp [ofHalfSite]

/-- A diagram on the upper halves passes the joining from the left, one on the lower halves from
the right. -/
theorem joinHalves_of_mul_of (D E : TangleDiagram (Option (T × Bool)))
    (h : ∀ t, D.legs (some (t, true)) = [] ∨ E.legs (some (t, false)) = []) :
    joinHalves k T (TangleSpace.of k _ D * TangleSpace.of k _ E) =
      joinHalves k T (TangleSpace.of k _ D) * joinHalves k T (TangleSpace.of k _ E) := by
  rw [TangleSpace.of_mul_of, joinHalves, joinColours_of, joinColours_of, joinColours_of,
    TangleSpace.of_mul_of]
  refine TangleSpace.of_iso (Iso.of_same (V := D.V ⊕ E.V) (L := D.L ⊕ E.L) rfl (fun s => ?_) ..)
  rcases s with _ | t
  · simp [cutColour, TangleDiagram.join, TangleDiagram.stack]
    rfl
  · rcases h t with h | h <;>
      simp [cutColour, halves, TangleDiagram.join, TangleDiagram.stack, h] <;>
        first | rfl | exact (List.append_assoc ..).symm

variable [CharZero k]

omit [CharZero k] in
/-- An element on the upper halves passes the joining. -/
theorem joinHalves_halfColour_mul (a : TangleSpace k (withColour fun _ : T => SiteKind.interval))
    (g : TangleSpace k (withColour fun _ : T × Bool => SiteKind.interval)) :
    joinHalves k T (halfColour k false a * g) = a * joinHalves k T g := by
  induction a using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, add_mul, ha, hb]
  | hsmul c a ha => simp only [map_smul, smul_mul_assoc, ha]
  | hof D =>
    induction g using TangleSpace.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hsmul c a ha => simp only [mul_smul_comm, map_smul, ha]
    | hof E =>
      rw [halfColour, TangleSpace.embedSites_of,
        joinHalves_of_mul_of _ _ fun t => Or.inl (by
          change (ofHalfSite false (some (t, true))).elim [] D.legs = []
          rfl),
        ← TangleSpace.embedSites_of k _ _ (isPartialInv_halfSite false)
          (withColour_halfSite false), ← halfColour, joinHalves_halfColour]

variable [DecidableEq T]

omit [CharZero k] in
/-- A strut on a half is the strut on its strand. -/
theorem halfColour_colourStrut (b : Bool) (t : T) :
    halfColour k b (colourStrut k (fun _ : T => SiteKind.interval) t) =
      colourStrut k (fun _ : T × Bool => SiteKind.interval) (t, b) := by
  rw [colourStrut, colourStrut, halfColour, TangleSpace.embedSites_of]
  refine TangleSpace.of_iso (Iso.of_same (V := Empty) (L := Fin 1 ⊕ Fin 1) rfl (fun s => ?_) ..)
  change (ofHalfSite b s).elim [] (colourStrutDiagram t).legs = (colourStrutDiagram (t, b)).legs s
  rcases s with _ | ⟨t', b'⟩
  · change (colourStrutDiagram t).legs none = _
    rw [struts_legs_right, struts_legs_right]
  · by_cases hb : b' = b
    · subst hb
      simp only [ofHalfSite, if_true, Option.elim_some]
      by_cases ht : t' = t
      · subst ht
        rw [struts_legs_left, struts_legs_left]
      · rw [struts_legs_of_ne _ _ _ _ (by simp [ht]) (by simp),
          struts_legs_of_ne _ _ _ _ (by simp [ht]) (by simp)]
        rfl
    · simp only [ofHalfSite, hb, if_false, Option.elim_none]
      rw [struts_legs_of_ne _ _ _ _ (by simp [hb]) (by simp)]
      rfl

omit [CharZero k] in
/-- A strut commutes with a diagram without legs on its strand. -/
theorem commute_colourStrut_of_legs {S : Type} [DecidableEq S] (z : S)
    (D : TangleDiagram (Option S)) (h : D.legs (some z) = []) :
    Commute (colourStrut k (fun _ : S => SiteKind.interval) z) (TangleSpace.of k _ D) := by
  have h' : Iso (withColour fun _ : S => SiteKind.interval) ((colourStrutDiagram z).stack D)
      (D.stack (colourStrutDiagram z)) := by
    refine ⟨Equiv.sumComm _ _, Equiv.sumComm _ _, sum_comm _ _, ?_⟩
    rintro (_ | t)
    · change List.Perm _ _
      exact List.perm_append_comm.trans (List.Perm.of_eq (legs_sumComm _ _).symm)
    · refine SiteKind.SameLegs.of_eq _ (Eq.trans ?_ (legs_sumComm _ _).symm)
      refine stack_legs_comm_of_nil _ _ ?_
      by_cases ht : t = z
      · subst ht
        exact Or.inr h
      · exact Or.inl (struts_legs_of_ne _ _ _ _ (fun e => ht (Option.some.inj e))
          (Option.some_ne_none t))
  rw [Commute, SemiconjBy, colourStrut, TangleSpace.of_mul_of, TangleSpace.of_mul_of]
  exact (TangleSpace.of_iso h').symm

variable [Fintype T]

omit [CharZero k] in
/-- Struts on the upper halves commute with what lies on the lower ones. -/
theorem commute_colourWinding_halfColour (w : T → k)
    (a : TangleSpace k (withColour fun _ : T => SiteKind.interval)) :
    Commute (∑ t, w t • colourStrut k (fun _ : T × Bool => SiteKind.interval) (t, false))
      (halfColour k true a) := by
  induction a using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => rw [map_add]; exact ha.add_right hb
  | hsmul c a ha => rw [map_smul]; exact ha.smul_right c
  | hof D =>
    rw [halfColour, TangleSpace.embedSites_of]
    exact Commute.sum_left _ _ _ fun t _ => (commute_colourStrut_of_legs _ _ rfl).smul_left (w t)

variable (r : T → Bool) (w : T → k)

/-- The windings at the halves: at the lower half of a turned strand, at the upper half of one
that is not. -/
def halfWinding (z : T × Bool) : k :=
  if r z.1 then (if z.2 then -w z.1 else 0) else if z.2 then 0 else w z.1

/-- The turned halves. -/
def turnedHalves (z : T × Bool) : Bool := r z.1

variable (k) in
/-- Turning strands beside the new colour. -/
def reverseColour {S : Type} [Fintype S] (r : S → Bool) :
    TangleSpace k (withColour fun _ : S => SiteKind.interval) →ₗ[k]
      TangleSpace k (withColour fun _ : S => SiteKind.interval) :=
  reverseSites k _ (fun s => s.elim false r)
    (fun s => by cases s <;> exact nofun)

omit [CharZero k] in
/-- Turning passes a strut behind a strand that is not turned. -/
theorem reverseColour_mul_colourStrut {S : Type} [Fintype S] [DecidableEq S] (r : S → Bool)
    {z : S} (hz : r z = false) (g : TangleSpace k (withColour fun _ : S => SiteKind.interval)) :
    reverseColour k r (g * colourStrut k (fun _ : S => SiteKind.interval) z) =
      reverseColour k r g * colourStrut k (fun _ : S => SiteKind.interval) z := by
  induction g using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
  | hsmul c a ha => simp only [smul_mul_assoc, map_smul, ha]
  | hof D =>
    rw [colourStrut, TangleSpace.of_mul_of, reverseColour, reverseSites_of, reverseSites_of,
      smul_mul_assoc, TangleSpace.of_mul_of]
    have hno : ∀ s : Option S, s.elim false r = true →
        (colourStrutDiagram z).legs s = [] := by
      rintro (_ | s) hs
      · exact absurd hs Bool.false_ne_true
      · refine struts_legs_of_ne _ _ _ _ (fun e => ?_) (Option.some_ne_none s)
        rw [Option.some.inj e] at hs
        exact absurd (hz.symm.trans hs) Bool.false_ne_true
    have hn : reversedLegs (fun s => s.elim false r) (D.stack (colourStrutDiagram z)) =
        reversedLegs (fun s => s.elim false r) D := by
      refine Finset.sum_congr rfl fun s _ => ?_
      change (if _ then (List.map Sum.inl _ ++ List.map Sum.inr _).length else 0) = _
      split_ifs with hs
      · simp [hno s hs]
      · rfl
    rw [hn]
    refine congrArg (fun x => _ • x) (congrArg (TangleSpace.of k _)
      (mk_legs_congr _ (funext fun s => ?_) ..))
    change (if s.elim false r then
        ((D.legs s).map Sum.inl ++ ((colourStrutDiagram z).legs s).map Sum.inr).reverse
      else (D.legs s).map Sum.inl ++ ((colourStrutDiagram z).legs s).map Sum.inr) =
      (if s.elim false r then (D.legs s).reverse else D.legs s).map Sum.inl ++
        ((colourStrutDiagram z).legs s).map Sum.inr
    split_ifs with hs
    · simp [hno s hs, List.map_reverse]
    · rfl

omit [CharZero k] in
/-- Turning puts a strut in front of a turned strand behind it, with the sign `-1`. -/
theorem reverseColour_colourStrut_mul {S : Type} [Fintype S] [DecidableEq S] (r : S → Bool)
    {z : S} (hz : r z = true) (g : TangleSpace k (withColour fun _ : S => SiteKind.interval)) :
    reverseColour k r (colourStrut k (fun _ : S => SiteKind.interval) z * g) =
      -(reverseColour k r g * colourStrut k (fun _ : S => SiteKind.interval) z) := by
  induction g using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [mul_add, add_mul, map_add, ha, hb, neg_add]
  | hsmul c a ha => simp only [mul_smul_comm, smul_mul_assoc, map_smul, ha, smul_neg]
  | hof D =>
    rw [colourStrut, TangleSpace.of_mul_of, reverseColour, reverseSites_of, reverseSites_of,
      smul_mul_assoc, TangleSpace.of_mul_of]
    have hn : reversedLegs (fun s => s.elim false r) ((colourStrutDiagram z).stack D) =
        reversedLegs (fun s => s.elim false r) D + 1 := by
      rw [reversedLegs, reversedLegs, ← Finset.sum_add_sum_compl {some z},
        ← Finset.sum_add_sum_compl {some z} (fun s : Option S => if s.elim false r then _ else 0),
        Finset.sum_singleton, Finset.sum_singleton, add_right_comm]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun s hs => ?_)
      · change (if r z = true then (List.map Sum.inl _ ++ List.map Sum.inr _).length else 0) =
          (if r z = true then _ else 0) + 1
        rw [if_pos hz, if_pos hz, List.length_append, List.length_map, List.length_map,
          struts_legs_left]
        exact Nat.add_comm 1 _
      · rw [Finset.mem_compl, Finset.mem_singleton] at hs
        change (if _ then (List.map Sum.inl _ ++ List.map Sum.inr _).length else 0) = _
        split_ifs with hs'
        · rcases s with _ | s
          · exact absurd hs' Bool.false_ne_true
          · simp [struts_legs_of_ne _ _ _ _ hs (Option.some_ne_none s)]
        · rfl
    rw [hn, pow_succ, mul_neg_one, neg_smul]
    refine congrArg Neg.neg (congrArg (fun x => _ • x)
      (TangleSpace.of_iso ⟨Equiv.sumComm _ _, Equiv.sumComm _ _, sum_comm _ _, ?_⟩).symm)
    rintro (_ | s)
    · change List.Perm _ _
      exact List.perm_append_comm.trans (List.Perm.of_eq (legs_sumComm _ _).symm)
    · refine SiteKind.SameLegs.of_eq _ ?_
      change (if r s then (D.legs (some s)).reverse else D.legs (some s)).map Sum.inl ++
          ((colourStrutDiagram z).legs (some s)).map Sum.inr =
        (if r s then (((colourStrutDiagram z).legs (some s)).map Sum.inl ++
            (D.legs (some s)).map Sum.inr).reverse
          else ((colourStrutDiagram z).legs (some s)).map Sum.inl ++
            (D.legs (some s)).map Sum.inr).map (Equiv.sumComm _ _)
      by_cases h : s = z
      · subst h
        rw [if_pos hz, if_pos hz, struts_legs_left]
        simp [List.map_reverse, List.map_map, Function.comp_def]
        rfl
      · rw [struts_legs_of_ne _ _ _ _ (fun e => h (Option.some.inj e)) (Option.some_ne_none s)]
        split_ifs <;> simp [List.map_reverse, List.map_map, Function.comp_def]

/-- The components, read along their directions, as lists of halves. -/
def componentHalves {R : Type} (o : R → List T) (i : R) : List (T × Bool) :=
  (o i).flatMap fun t => if r t then [(t, true), (t, false)] else [(t, false), (t, true)]

omit [CharZero k] [DecidableEq T] [Fintype T] in
/-- The halves cut the components. -/
theorem isCutting_componentHalves {R : Type} {o : R → List T} (ho : IsCutting o) :
    IsCutting (componentHalves r o) := by
  have hmem : ∀ i z, z ∈ componentHalves r o i ↔ z.1 ∈ o i := by
    rintro i ⟨t, b⟩
    simp only [componentHalves, List.mem_flatMap]
    constructor
    · rintro ⟨t', ht', h⟩
      split_ifs at h <;> simp at h <;> rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ht'
    · intro h
      exact ⟨t, h, by split_ifs <;> cases b <;> simp⟩
  refine ⟨fun i => ?_, fun i j hij z hz hz' => ho.disjoint i j hij ((hmem i z).1 hz)
    ((hmem j z).1 hz'), fun z => (ho.cover z.1).imp fun i hi => (hmem i z).2 hi⟩
  refine List.nodup_flatMap.2 ⟨fun t _ => by split_ifs <;> simp, ?_⟩
  refine (ho.nodup i).imp fun {t t'} hne z hz hz' => hne ?_
  simp only at hz hz'
  split_ifs at hz hz' <;> simp at hz hz' <;> rcases hz with rfl | rfl <;>
    rcases hz' with h | h <;> exact (Prod.mk.inj h).1

omit [CharZero k] [DecidableEq T] in
/-- Turning and joining is joining the turned halves. -/
theorem joinColours_reverseColour_joinHalves {R : Type} {o : R → List T} (ho : IsCutting o)
    (f : TangleSpace k (withColour fun _ : T × Bool => SiteKind.interval)) :
    joinColours k (isColouredJoining_cutColour ho) (reverseColour k r (joinHalves k T f)) =
      joinColours k (isColouredJoining_cutColour (isCutting_componentHalves r ho))
        (reverseColour k (turnedHalves r) f) := by
  induction f using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, ha]
  | hof D =>
    rw [joinHalves, joinColours_of, reverseColour, reverseSites_of, reverseColour, reverseSites_of,
      map_smul, map_smul, joinColours_of, joinColours_of]
    refine congrArg₂ (fun n x => (-1 : k) ^ n • x) ?_ (congrArg (TangleSpace.of k _)
      (mk_legs_congr _ (funext fun s => ?_) ..))
    · rw [reversedLegs, reversedLegs, Fintype.sum_option, Fintype.sum_option,
        Fintype.sum_prod_type]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun t _ => ?_)
      rw [Fintype.sum_bool]
      change (if r t then ((cutColour halves (some t)).flatMap D.legs).length else 0) =
        (if r t then (D.legs (some (t, true))).length else 0) +
          if r t then (D.legs (some (t, false))).length else 0
      split_ifs <;> simp [cutColour, halves, add_comm]
    · cases s with
      | none => simp [cutColour, reverseDiagram, TangleDiagram.join]
      | some i =>
        change ((o i).map some).flatMap (fun p => if p.elim false r then
            ((cutColour halves p).flatMap D.legs).reverse
          else (cutColour halves p).flatMap D.legs) =
          ((componentHalves r o i).map some).flatMap fun p =>
            if p.elim false (turnedHalves r) then (D.legs p).reverse else D.legs p
        rw [List.flatMap_map, componentHalves, List.flatMap_map, List.flatMap_assoc]
        refine List.flatMap_congr fun t _ => ?_
        by_cases hr : r t <;> simp [hr, cutColour, halves, turnedHalves]

/-- **Struts in the middle moved to the junctions.** With windings that sum to zero on every
component and `P` minus the windings before a half, the joined turning of
`a * (∑ t, w t • X_t) ^ n * b` is `n !` times the joined conjugate of the turned product of `a`
and `b` on the halves. -/
theorem joinColours_reverse_mul_winding_pow_mul {R : Type} [Fintype R] {o : R → List T}
    (ho : IsCutting o) {P : T × Bool → k}
    (hP : ∀ i u z v, componentHalves r o i = u ++ z :: v →
      P z = -(u.map (halfWinding r w)).sum)
    (hw : ∀ i, ((componentHalves r o i).map (halfWinding r w)).sum = 0)
    (a b : TangleSpace k (withColour fun _ : T => SiteKind.interval)) (n : ℕ) :
    joinColours k (isColouredJoining_cutColour ho)
        (reverseColour k r
          (a * colourWinding k (fun _ : T => SiteKind.interval) w ^ n * b)) =
      (n ! : k) • joinColours k (isColouredJoining_cutColour (isCutting_componentHalves r ho))
        (colourLift k (fun _ : T × Bool => SiteKind.interval) P n
          (reverseColour k (turnedHalves r) (halfColour k false a * halfColour k true b))) := by
  set W : TangleSpace k (withColour (fun _ : T × Bool => SiteKind.interval)) := ∑ t,
      w t • colourStrut k (fun _ : T × Bool => SiteKind.interval) (t, false) with hW
  set Wd : TangleSpace k (withColour (fun _ : T × Bool => SiteKind.interval)) :=
    ∑ t, (if r t then 0 else w t) • colourStrut k (fun _ : T × Bool => SiteKind.interval) (t,
        false) with hWd
  set Wu : TangleSpace k (withColour (fun _ : T × Bool => SiteKind.interval)) :=
    ∑ t, (if r t then w t else 0) • colourStrut k (fun _ : T × Bool => SiteKind.interval) (t,
        true) with hWu
  have hWhalf : halfColour k false (colourWinding k (fun _ : T => SiteKind.interval) w) = W := by
    simp only [colourWinding, map_sum, map_smul, halfColour_colourStrut, hW]
  have hpow : joinHalves k T (W ^ n * halfColour k true b) =
      colourWinding k (fun _ : T => SiteKind.interval) w ^ n * b := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_mul, one_mul, joinHalves_halfColour]
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc, ← hWhalf, joinHalves_halfColour_mul,
        hWhalf, ih]
  rw [mul_assoc, ← hpow, ← joinHalves_halfColour_mul,
    ((commute_colourWinding_halfColour w b).pow_left n).eq, ← mul_assoc]
  set E := halfColour k false a * halfColour k true b
  -- a strut behind an upper half may stand before the lower one
  set F : Module.End k (TangleSpace k (withColour (fun _ : T × Bool => SiteKind.interval))) :=
    LinearMap.mulRight k Wd + LinearMap.mulLeft k Wu with hF
  have hjunc : ∀ g, joinHalves k T (g * W) = joinHalves k T (F g) := fun g => by
    simp only [hF, LinearMap.add_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, hW, hWd,
      hWu, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_add, map_sum,
      map_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h := joinColours_colourStrut_junction (k := k) (isColouredJoining_cutColour
      (isCutting_halves (T := T))) (r := some t) (s := (t, false)) (t := (t, true)) (u := [])
      (v := []) rfl g
    rw [joinHalves, h]
    split_ifs <;> simp
  have hcomm : ∀ g, F (g * W) = F g * W := fun g => by
    have h : Commute Wd W := by
      rw [hWd, hW]
      exact Commute.sum_left _ _ _ fun t _ => Commute.sum_right _ _ _ fun t' _ =>
        ((commute_colourStrut k (fun _ : T × Bool => SiteKind.interval) _ _).smul_right
            _).smul_left _
    simp only [hF, LinearMap.add_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, add_mul,
      mul_assoc, h.eq]
  have hFn : ∀ n g, joinHalves k T (g * W ^ n) = joinHalves k T ((F ^ n) g) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro g
      have hn : (F ^ n) (g * W) = (F ^ n) g * W := by
        clear ih
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, hcomm, Module.End.mul_apply]
      rw [pow_succ', ← mul_assoc, ih, hn, hjunc, pow_succ', Module.End.mul_apply]
  rw [hFn, joinColours_reverseColour_joinHalves r ho]
  have hrev : ∀ g, reverseColour k (turnedHalves r) (F g) =
      reverseColour k (turnedHalves r) g * colourWinding k (fun _ : T × Bool => SiteKind.interval)
          (halfWinding r w) := fun g => by
    simp only [hF, LinearMap.add_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, hWd,
      hWu, colourWinding, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_add,
      map_sum, map_smul, ← Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_bool]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hr : r t
    · rw [reverseColour_colourStrut_mul (turnedHalves r) (z := (t, true)) hr]
      simp [hr, halfWinding]
    · rw [reverseColour_mul_colourStrut (turnedHalves r) (z := (t, false))
        (by simpa [turnedHalves] using hr)]
      simp [hr, halfWinding]
  have hrevn : reverseColour k (turnedHalves r) ((F ^ n) E) =
      reverseColour k (turnedHalves r) E * colourWinding k (fun _ : T × Bool => SiteKind.interval)
          (halfWinding r w) ^ n := by
    clear hpow
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, hrev, ih, mul_assoc, pow_succ]
  have hn0 : (n ! : k) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [hrevn, ← joinColours_mul_colourWinding_pow (isColouredJoining_cutColour
      (isCutting_componentHalves r ho)) (isCutting_componentHalves r ho) (e := some)
      (fun i => rfl) hP hw, mul_smul_comm, map_smul, smul_smul, mul_inv_cancel₀ hn0, one_smul]

end SkeinStructure.LoopExpansion.Beads

end
