import Canon.Lemmas.SharedLemmas.Switch.ArrowPolynomial.SkeinTables
import Canon.Lemmas.Diagram.Erase
import Canon.Lemmas.Virtual.Arrow.CuspSide
import Canon.Lemmas.Virtual.Arrow.SmoothSplice

/-!
# States that leave some crossings alone

A partial state of an oriented diagram smooths some crossings and leaves the others alone, so that
the strands go straight on there. Its loops have cusps where a smoothing is against the directions.
This file compares the cusps on the loops of two partial states that differ at the corners of a
small face, and on the loops of a partial state before and after the erasure of crossings that it
leaves alone.

## Main definitions

* `splice`: the splices of a partial state.
* `loopNumbers`: the numbers of cusps that are left on its loops.
* `IsFace`: the corners of a face with a given number of sides.

## Main results

* `IsFace.loopNumbers_eq`: two partial states that differ at a face.
* `loopNumbers_erase`: the erasure of crossings.
-/

open Diagram Equiv Virtual.Arrow

namespace SharedLemmas.ArrowPolynomial

variable {D D' : PD}

/-- The splices of a partial state: the smoothing of the state where there is one, and straight on
at the crossings that it leaves alone. -/
def splice (t : D.Crossing → Option Bool) : Perm D.Dart :=
  Function.Involutive.toPerm
    (fun d => (t d.1).elim (D.opp d) fun b => D.smooth (fun _ => b) d) fun d => by
    obtain ⟨c, i⟩ := d
    cases h : t c with
    | none => simp [PD.opp, h, add_assoc, show (2 : ZMod 4) + 2 = 0 by decide]
    | some b =>
      have hfst : (D.smooth (fun _ => b) (c, i)).1 = c := by unfold PD.smooth; split <;> rfl
      simp [h, hfst, D.smooth_involutive (fun _ => b) (c, i)]

/-- Splicing twice leads back. -/
theorem splice_involutive (t : D.Crossing → Option Bool) : Function.Involutive (splice t) :=
  (splice t).left_inv

/-- The splices seen from an end at the crossing. -/
theorem splice_add (t : D.Crossing → Option Bool) (c : D.Crossing) (i j : ZMod 4) :
    splice t (c, i + j) = (c, i + turn ((t c).map (D.isOver (c, i) == ·)) j) := by
  have key : ∀ (w b : Bool) (i j : ZMod 4),
      (if (decide (i + j = 1 ∨ i + j = 3) == w) = b then i + j + 1 else i + j - 1) =
        i + turn (some ((decide (i = 1 ∨ i = 3) == w) == b)) j := by decide
  show (t c).elim (D.opp (c, i + j)) (fun b => D.smooth (fun _ => b) (c, i + j)) = _
  cases h : t c with
  | none => exact Prod.ext rfl (add_assoc i j 2)
  | some b =>
    rw [Option.map_some, D.isOver_eq c i, ← key]
    show (if D.isOver (c, i + j) = b then _ else _) = _
    rw [D.isOver_eq c (i + j)]
    split <;> rfl

/-- A splice joins two different ends. -/
theorem splice_ne (t : D.Crossing → Option Bool) (d : D.Dart) : splice t d ≠ d := by
  have key : ∀ (κ : Option Bool) (i : ZMod 4), i + turn κ 0 ≠ i := by decide
  intro h
  have := splice_add t d.1 d.2 0
  rw [add_zero] at this
  exact key _ _ (congrArg Prod.snd (this.symm.trans h))

/-- The signed cusps of a partial state: there is one where a splice joins two ends of one
direction, and its sign tells on which side of the loop it lies. -/
theorem smoothWeight_splice (o : D.Orientation) (t : D.Crossing → Option Bool) (d : D.Dart) :
    smoothWeight D o (splice t) d = if o.out (splice t d) = o.out d then
      (if splice t d = D.rot d then 1 else -1) * (if o.out d then -1 else 1) else 0 := by
  obtain ⟨c, i⟩ := d
  rw [smoothWeight]
  refine if_ctx_congr Iff.rfl (fun h => ?_) fun _ => rfl
  have hs := splice_add t c i 0
  rw [add_zero] at hs
  obtain ⟨h₁, h₂⟩ := cuspWeight_eq_of_planar_side D o c i
  rw [hs] at h ⊢
  have hturn : ∀ κ, turn κ 0 = 2 ∨ turn κ 0 = 1 ∨ turn κ 0 = -1 := by decide
  rcases hturn ((t c).map (D.isOver (c, i) == ·)) with hκ | hκ | hκ <;> rw [hκ] at h ⊢
  · exact (Bool.not_ne_self _ ((o.out_opp (c, i)).symm.trans h)).elim
  · rw [h₁ h, if_pos (show (c, i + 1) = D.rot (c, i) from rfl), one_mul]
    cases o.out (c, i) <;> rfl
  · rw [← sub_eq_add_neg] at h ⊢
    rw [h₂ h, if_neg fun e => (by decide : ∀ j : ZMod 4, j - 1 ≠ j + 1) i (congrArg Prod.snd e),
      neg_one_mul]
    cases o.out (c, i) <;> rfl

/-- The absolute sums of the signed cusps along the loops of a partial state, two for each loop; a
component without crossings has no cusps. -/
def loopNumbers (o : D.Orientation) (t : D.Crossing → Option Bool) : Multiset ℕ :=
  loopSums D.edgePerm (splice t) (smoothWeight D o (splice t)) + Multiset.replicate (2 * D.loops) 0

/-! ### Partial states near a face -/

section Face

variable {k : ℕ} [NeZero k]

/-- The darts `a` are the corners of a face with `k` sides at different crossings. -/
structure IsFace (a : Fin k → D.Dart) : Prop where
  /-- The corners are at different crossings. -/
  injective : Function.Injective fun i => (a i).1
  /-- The sides join the corners one after the other. -/
  edge_rot : ∀ i, D.edge (D.rot (a i)) = a (i + 1)

variable {a : Fin k → D.Dart}

/-- The ends at the corners of a face, counted from the corner. -/
def IsFace.ends (h : IsFace a) : Fin k × ZMod 4 ↪ D.Dart where
  toFun z := ((a z.1).1, (a z.1).2 + z.2)
  inj' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain rfl : i = i' := h.injective e₁
    exact Prod.ext rfl (add_left_cancel e₂)

/-- The ends at the corners of a face, by their numbers. -/
theorem IsFace.ends_apply (h : IsFace a) (z : Fin k × ZMod 4) :
    h.ends z = ((a z.1).1, (a z.1).2 + z.2) := rfl

/-- The sides of a face join its ends. -/
theorem IsFace.edge_ends (h : IsFace a) :
    ∀ s ∈ faceSides k, D.edgePerm (h.ends s.1) = h.ends s.2 := by
  intro s hs
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
  refine (h.edge_rot i).trans ?_
  rw [h.ends_apply, add_zero]

/-- The directions at the corners of a face. -/
theorem IsFace.out_ends (h : IsFace a) (o : D.Orientation) (z : Fin k × ZMod 4) :
    o.out (h.ends z) = faceOut (fun i => o.out (a i)) z := by
  obtain ⟨i, j⟩ := z
  have h1 : o.out ((a i).1, (a i).2 + 1) = !o.out (a (i + 1)) := by
    rw [← h.edge_rot i, o.out_edge, Bool.not_not]
    rfl
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
    (by decide : ∀ m : ZMod 4, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) j
  rw [h.ends_apply]
  rcases hj with rfl | rfl | rfl | rfl
  · rw [add_zero]
    rfl
  · exact h1
  · exact o.out_opp (a i)
  · have h3 := o.out_opp ((a i).1, (a i).2 + 1)
    rw [h1, Bool.not_not] at h3
    rw [← show (a i).2 + 1 + 2 = (a i).2 + 3 by rw [add_assoc]; rfl]
    exact h3

/-- A partial state near a face. -/
theorem IsFace.splice_ends (h : IsFace a) (o : D.Orientation) (t : D.Crossing → Option Bool)
    (z : Fin k × ZMod 4) :
    splice t (h.ends z) = h.ends ((faceData (fun i => o.out (a i)) fun i =>
        (t (a i).1).map (D.isOver (a i) == ·)).1 z) ∧
      smoothWeight D o (splice t) (h.ends z) = (faceData (fun i => o.out (a i)) fun i =>
        (t (a i).1).map (D.isOver (a i) == ·)).2 z := by
  have h1 : splice t (h.ends z) = h.ends ((faceData (fun i => o.out (a i)) fun i =>
      (t (a i).1).map (D.isOver (a i) == ·)).1 z) := splice_add t (a z.1).1 (a z.1).2 z.2
  refine ⟨h1, ?_⟩
  have h2 : D.rot (h.ends z) = h.ends (z.1, z.2 + 1) := Prod.ext rfl (add_assoc _ _ _)
  rw [smoothWeight_splice, h1, h2, h.out_ends, h.out_ends]
  simp only [faceData, h.ends.injective.eq_iff, Prod.mk.injEq, true_and]

/-- Two partial states that differ only at the corners of a face. -/
theorem IsFace.loopNumbers_eq (h : IsFace a) (o : D.Orientation)
    {t t' : D.Crossing → Option Bool} (ht : ∀ c, (∀ i, (a i).1 ≠ c) → t c = t' c) {m : ℕ}
    (hm : FaceRel m
      (faceData (fun i => o.out (a i)) fun i => (t (a i).1).map (D.isOver (a i) == ·))
      (faceData (fun i => o.out (a i)) fun i => (t' (a i).1).map (D.isOver (a i) == ·))) :
    loopNumbers o t = loopNumbers o t' + Multiset.replicate (2 * m) 0 := by
  have key := loopSums_eq_add_replicate (α := D.edgePerm) D.edge_edge D.edge_ne h.edge_ends
    (splice_involutive t) (splice_ne t) (splice_involutive t') (splice_ne t') (h.splice_ends o t)
    (h.splice_ends o t') (fun d hd => ?_) hm
  · rw [loopNumbers, loopNumbers, key, add_right_comm]
  · have hd' : t d.1 = t' d.1 := ht d.1 fun i hi =>
      hd ⟨(i, d.2 - (a i).2), Prod.ext hi (add_sub_cancel _ _)⟩
    have hs : splice t d = splice t' d := by
      show (t d.1).elim _ _ = (t' d.1).elim _ _
      rw [hd']
    exact ⟨hs, by rw [smoothWeight, smoothWeight, hs]⟩

end Face

/-! ### Crossings that a partial state leaves alone can be erased -/

/-- Pulling one strand straight that a state leaves alone cuts off a circle, unless the strand is a
circle already. -/
theorem loopSums_detach {H : Type*} [DecidableEq H] [Fintype H] {α β δ : Perm H} {w : H → ℤ}
    {a b : H} (hα : Function.Involutive α) (hα' : ∀ z, α z ≠ z) (hδ : Function.Involutive δ)
    (hab : a ≠ b) (hδb : δ b = a) (ha : w a = 0) (hb : w b = 0) (hβ : ∀ z, β z = detach α a b z) :
    loopSums β δ w + Multiset.replicate (2 * if α a = b then 1 else 0) 0 =
      loopSums α δ w + Multiset.replicate 2 0 := by
  by_cases h : α a = b
  · obtain rfl : β = α := Equiv.ext fun z => by rw [hβ, detach_of_eq hα h]
    rw [if_pos h, mul_one]
  · obtain rfl : β = smoothNode α δ b := Equiv.ext fun z => by
      rw [hβ, smoothNode, hδb, swap_comm]
      rfl
    rw [loopSums_smoothNode hα hα' hδ (by rwa [hδb]) hb (by rwa [hδb])
      (by rw [hδb]; exact fun e => h (by rw [← e, hα b])), if_neg h, mul_zero,
      Multiset.replicate_zero, add_zero, Multiset.replicate_succ, Multiset.replicate_one,
      Multiset.add_cons, add_comm _ {0}, Multiset.singleton_add]

variable (D) in
/-- The arcs after the strands through some crossings have been pulled straight, as a
permutation. -/
def straightenedPerm (cs : List D.Crossing) : Perm D.Dart :=
  Function.Involutive.toPerm (D.straightened cs) (D.straightened_straightened cs)

/-- Pulling the strands straight at crossings that a partial state leaves alone. -/
theorem loopSums_straightened (o : D.Orientation) {t : D.Crossing → Option Bool}
    {cs : List D.Crossing} (ht : ∀ c ∈ cs, t c = none) :
    loopSums (straightenedPerm D cs) (splice t) (smoothWeight D o (splice t)) +
        Multiset.replicate (2 * D.closedStrands cs) 0 =
      loopSums D.edgePerm (splice t) (smoothWeight D o (splice t)) +
        Multiset.replicate (4 * cs.length) 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hs : ∀ i, splice t (c, i) = (c, i + 2) := fun i => by
      show (t c).elim _ _ = _
      rw [ht c List.mem_cons_self]
      rfl
    have hw : ∀ i, smoothWeight D o (splice t) (c, i) = 0 := fun i => by
      rw [smoothWeight, hs, if_neg]
      rw [show o.out (c, i + 2) = !o.out (c, i) from o.out_opp (c, i)]
      exact Bool.not_ne_self _
    have hne : ∀ {i j : ZMod 4}, i ≠ j → ((c, i) : D.Dart) ≠ (c, j) := fun h =>
      PD.mk_ne_mk_of_ne c h
    let β : Perm D.Dart := Function.Involutive.toPerm (detach (D.straightened cs) (c, 0) (c, 2))
      (detach_involutive (D.straightened_straightened cs) _ _)
    have h₁ := loopSums_detach (α := straightenedPerm D cs) (β := β)
      (D.straightened_straightened cs) (D.straightened_ne cs) (splice_involutive t)
      (hne (show (0 : ZMod 4) ≠ 2 by decide)) (hs 2) (hw 0) (hw 2) fun _ => rfl
    have h₂ := loopSums_detach (α := β) (β := straightenedPerm D (c :: cs))
      (detach_involutive (D.straightened_straightened cs) _ _)
      (detach_ne (D.straightened_ne cs) _ _) (splice_involutive t)
      (hne (show (1 : ZMod 4) ≠ 3 by decide)) (hs 3) (hw 1) (hw 3) fun _ => rfl
    have h₃ := ih fun c' hc' => ht c' (List.mem_cons_of_mem _ hc')
    have h₄ : Multiset.replicate (2 * D.closedStrands (c :: cs)) 0 =
        Multiset.replicate (2 * if β (c, 1) = (c, 3) then 1 else 0) 0 +
          (Multiset.replicate (2 * if straightenedPerm D cs (c, 0) = (c, 2) then 1 else 0) 0 +
            Multiset.replicate (2 * D.closedStrands cs) 0) := by
      rw [← Multiset.replicate_add, ← Multiset.replicate_add]
      show Multiset.replicate (2 * (D.closedStrands cs +
        (if straightenedPerm D cs (c, 0) = (c, 2) then 1 else 0) +
          if β (c, 1) = (c, 3) then 1 else 0)) 0 = _
      congr 1
      ring
    rw [h₄, ← add_assoc, h₂, add_add_add_comm, h₁, add_comm (Multiset.replicate 2 0),
      add_add_add_comm, h₃, add_assoc, ← Multiset.replicate_add, ← Multiset.replicate_add]
    rfl

/-- The relabelling of the darts that takes the crossing `x` to `f x` and rotates its darts by
`r x`. -/
def relabel (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4) (d : D.Dart) : D'.Dart :=
  (f d.1, d.2 + r d.1)

section Relabel

variable {o : D.Orientation} {o' : D'.Orientation} {t : D.Crossing → Option Bool}
  {t' : D'.Crossing → Option Bool} {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4}

/-- A relabelling that carries directions, partial states and, where there is a smoothing, over
strands carries splices and cusps. -/
theorem splice_relabel (ht : ∀ x, t' (f x) = t x)
    (hover : ∀ x i, t x ≠ none → D'.isOver (f x, i + r x) = D.isOver (x, i))
    (hout : ∀ x i, o'.out (f x, i + r x) = o.out (x, i)) (d : D.Dart) :
    splice t' (relabel f r d) = relabel f r (splice t d) ∧
      smoothWeight D' o' (splice t') (relabel f r d) = smoothWeight D o (splice t) d := by
  obtain ⟨x, i⟩ := d
  have hκ : (t' (f x)).map (D'.isOver (f x, i + r x) == ·) = (t x).map (D.isOver (x, i) == ·) := by
    rw [ht]
    cases h : t x with
    | none => rfl
    | some b => rw [hover x i (by rw [h]; exact Option.some_ne_none b)]
  have h₀ := splice_add t x i 0
  have h₁ := splice_add t' (f x) (i + r x) 0
  rw [add_zero] at h₀ h₁
  rw [hκ, add_right_comm] at h₁
  refine ⟨by rw [h₀]; exact h₁, ?_⟩
  show smoothWeight D' o' (splice t') (f x, i + r x) = _
  rw [smoothWeight_splice, smoothWeight_splice, h₀, h₁, hout, hout]
  have hrot : (((f x, i + turn ((t x).map (D.isOver (x, i) == ·)) 0 + r x) : D'.Dart) =
      D'.rot (f x, i + r x)) ↔
        ((x, i + turn ((t x).map (D.isOver (x, i) == ·)) 0) : D.Dart) = D.rot (x, i) := by
    simp only [PD.rot, Prod.mk.injEq, true_and, add_right_comm i (r x) 1, add_left_inj]
  simp only [hrot]

/-- Erasing crossings that a partial state leaves alone keeps its loops. -/
theorem loopNumbers_erase {cs : List D'.Crossing} (hnd : cs.Nodup)
    (hloops : D.loops = D'.loops + D'.closedStrands cs) (hf : Function.Injective f)
    (hcs : ∀ b, b ∈ cs ↔ ∀ x, f x ≠ b)
    (hedge : ∀ x i, D'.straightened cs (f x, i + r x) =
      (f (D.edge (x, i)).1, (D.edge (x, i)).2 + r (D.edge (x, i)).1))
    (hnone : ∀ c ∈ cs, t' c = none) (ht : ∀ x, t' (f x) = t x)
    (hover : ∀ x i, t x ≠ none → D'.isOver (f x, i + r x) = D.isOver (x, i))
    (hout : ∀ x i, o'.out (f x, i + r x) = o.out (x, i)) :
    loopNumbers o' t' = loopNumbers o t := by
  let ι : D.Dart ↪ D'.Dart := ⟨relabel f r, by
    rintro ⟨x, i⟩ ⟨y, j⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain rfl : x = y := hf e₁
    exact Prod.ext rfl (add_right_cancel e₂)⟩
  have hι := splice_relabel (o := o) (o' := o') ht hover hout
  have hαι : ∀ d, straightenedPerm D' cs (ι d) = ι (D.edgePerm d) := fun d => hedge d.1 d.2
  have hmem : ∀ d, d ∉ Set.range ι → d.1 ∈ cs := fun d hd => (hcs d.1).2 fun x hx =>
    hd ⟨(x, d.2 - r x), Prod.ext hx (sub_add_cancel _ _)⟩
  have hstr : ∀ d, d ∉ Set.range ι → straightenedPerm D' cs d = D'.opp d := fun d hd =>
    D'.straightened_of_mem (hmem d hd) d.2
  have hsp : ∀ d, d ∉ Set.range ι →
      splice t' (D'.opp d) = d ∧ smoothWeight D' o' (splice t') (D'.opp d) = 0 := fun d hd => by
    have h₁ : splice t' (D'.opp d) = D'.opp (D'.opp d) := by
      show (t' d.1).elim _ _ = _
      rw [hnone _ (hmem d hd)]
      rfl
    rw [smoothWeight, h₁, o'.out_opp, if_neg (Bool.not_ne_self _)]
    exact ⟨D'.opp_opp d, rfl⟩
  have hcard : Fintype.card D'.Dart - Fintype.card D.Dart = 4 * cs.length := by
    have h₁ : (Finset.univ.image f)ᶜ = cs.toFinset := by
      ext b
      simp [hcs b]
    have h₂ := congrArg Finset.card h₁
    rw [Finset.card_compl, Finset.card_image_of_injective _ hf, List.toFinset_card_of_nodup hnd,
      Finset.card_univ] at h₂
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ← h₂]
    omega
  have key : loopSums (straightenedPerm D' cs) (splice t') (smoothWeight D' o' (splice t')) =
      loopSums D.edgePerm (splice t) (smoothWeight D o (splice t)) +
        Multiset.replicate (4 * cs.length) 0 := by
    rw [← hcard]
    refine (cycleSums_of_embedding ι (ψ := splice t * D.edgePerm) (fun d => ?_) (fun d hd => ?_)
      fun d hd => ?_).trans ?_
    · rw [Perm.mul_apply, hαι]
      exact (hι _).1
    · rw [Perm.mul_apply, hstr d hd]
      exact (hsp d hd).1
    · rw [hstr d hd]
      exact (hsp d hd).2
    · congr 1
      exact cycleSums_congr rfl fun d => (congrArg _ (hαι d)).trans (hι _).2
  have h := loopSums_straightened o' hnone
  rw [key, add_right_comm] at h
  rw [loopNumbers, loopNumbers, ← add_right_cancel h, hloops, add_assoc, ← Multiset.replicate_add]
  congr 2
  ring

end Relabel

end SharedLemmas.ArrowPolynomial
