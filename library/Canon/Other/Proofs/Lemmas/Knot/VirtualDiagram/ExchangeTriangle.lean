import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Exchange
import Mathlib.Algebra.BigOperators.Fin

/-!
# Slides of triangles

A triangle slide exchanges crossings along the three sides of the triangle. Its six visits are
numbered by the crossing and by the level; which side leaves which visit depends only on the three
directions, and with one sign these fix every turn. So what happens to flat labels is a check on
twelve ends. The changes of the intersection numbers at the six visits cancel.
-/

noncomputable section

open Function
open Equiv (swap)

namespace Canon.PairedPoints

/-- An end at a triangle: a crossing, whether the visit is the upper one, and whether the edge
leaves it. -/
private abbrev Slot : Type := (Fin 3 × Bool) × Bool

/-- The visit at the other end of the side of a triangle through a visit. -/
private def sidePartner : Equiv.Perm (Fin 3 × Bool) :=
  swap (0, true) (1, true) * swap (0, false) (2, true) * swap (1, false) (2, false)

section Model

variable (oT oM oB p : Bool)

/-- Whether the side at a visit leaves it. -/
private def sideLeaves (i : Fin 3 × Bool) : Bool :=
  if i.2 then ![oT, !oT, !oM] i.1 else ![oM, oB, !oB] i.1

/-- The signs of the three crossings, given the first. -/
private def slotSign : Fin 3 → Bool := ![p, p != (oM != oB), (p != (oM != oB)) != (oT != oM)]

/-- Turning anticlockwise at a triangle. -/
private def slotTurn (e : Slot) : Slot :=
  ((e.1.1, !e.1.2), xor e.2 (slotSign oT oM oB p e.1.1 != e.1.2))

/-- Turning clockwise at a triangle. -/
private def slotTurnBack (e : Slot) : Slot :=
  ((e.1.1, !e.1.2), xor e.2 (slotSign oT oM oB p e.1.1 != !e.1.2))

/-- A step along a face by a side of the triangle, if there is one at the end. -/
private def slotStep (e : Slot) : Slot :=
  if sideLeaves oT oM oB e.1 = e.2 then slotTurn oT oM oB p (sidePartner e.1, !e.2) else e

/-- The corner inside the triangle at a crossing. -/
private def innerCorner (c : Fin 3) : Slot :=
  if slotTurn oT oM oB p ((c, true), sideLeaves oT oM oB (c, true)) =
      ((c, false), sideLeaves oT oM oB (c, false))
  then ((c, false), sideLeaves oT oM oB (c, false))
  else ((c, true), sideLeaves oT oM oB (c, true))

/-- The end before the slide whose value is given to an end after it. -/
private def slideSource (e : Slot) : Slot :=
  if sideLeaves oT oM oB (sidePartner e.1) ≠ e.2 then (sidePartner e.1, e.2)
  else if sideLeaves oT oM oB (sidePartner (slotTurnBack oT oM oB p e).1) ≠
      (slotTurnBack oT oM oB p e).2
    then slotTurn oT oM oB p
      (sidePartner (slotTurnBack oT oM oB p e).1, (slotTurnBack oT oM oB p e).2)
    else ((0, true), true)

/-- Two ends that faces join inside the triangle. -/
private def SameRegion (a b : Slot) : Prop :=
  ∃ n m : Fin 3, (slotStep oT oM oB p)^[n] a = (slotStep oT oM oB p)^[m] b

private instance (a b : Slot) : Decidable (SameRegion oT oM oB p a b) :=
  inferInstanceAs (Decidable (∃ _, _))

end Model

/-- The sides pair the visits, leaving one end of each pair. -/
private lemma sideLeaves_partner : ∀ oT oM oB i,
    sideLeaves oT oM oB (sidePartner i) = !sideLeaves oT oM oB i ∧
      sidePartner (sidePartner i) = i := by decide

/-- The inner corners are joined across each side. -/
private lemma innerCorner_side : ∀ oT oM oB p i, sideLeaves oT oM oB i = true →
    (innerCorner oT oM oB p i.1 = (i, true) ∧
      innerCorner oT oM oB p (sidePartner i).1 = slotTurn oT oM oB p (sidePartner i, false)) ∨
    (innerCorner oT oM oB p (sidePartner i).1 = (sidePartner i, false) ∧
      innerCorner oT oM oB p i.1 = slotTurn oT oM oB p (i, true)) := by decide

/-- The values given after the slide agree outside the triangle. -/
private lemma slideSource_outer : ∀ oT oM oB p i o, sideLeaves oT oM oB i ≠ o →
    SameRegion oT oM oB p (slideSource oT oM oB p (sidePartner i, o)) (i, o) ∧
    SameRegion oT oM oB p (slideSource oT oM oB p (slotTurn oT oM oB p (sidePartner i, o)))
      (slotTurn oT oM oB p (i, o)) := by decide

/-- The values given after the slide agree along its sides. -/
private lemma slideSource_inner : ∀ oT oM oB p i o, sideLeaves oT oM oB i = o →
    SameRegion oT oM oB p (slideSource oT oM oB p (slotTurn oT oM oB p (i, !o)))
      (slideSource oT oM oB p (sidePartner i, o)) := by decide

variable {Q : Type*} {G G' : PairedPoints Q} {τ : Equiv.Perm Q}

variable (G) in
/-- The first points of the three sides of a triangle. -/
def triangleMids (x y z : Q) (oT oM oB : Bool) : Set Q :=
  {if oT then x else y, if oM then G.mate x else z, if oB then G.mate y else G.mate z}

/-- The six visits of a triangle, given by its upper ones. -/
private def visitPoint (G : PairedPoints Q) (x y z : Q) (i : Fin 3 × Bool) : Q :=
  if i.2 then ![x, y, z] i.1 else G.mate (![x, y, z] i.1)

namespace IsExchange

variable {M : Set Q} {s : Q → Q} (h : G.IsExchange G' τ M s)

include h

/-- Intersection numbers are kept when all changes lie in blocks with total change zero. -/
lemma inter_eq_of_blocks {I K : Type*} [Fintype K] (ι : I × K → Q) (hι : Injective ι)
    {a b : Q →₀ ℚ}
    (hzero : ∀ q, q ∉ Set.range ι →
      G'.crossTerm τ (s q) (shift τ M a) (shift τ M b) = G.crossTerm τ q a b)
    (hsum : ∀ i, ∑ k, (G'.crossTerm τ (s (ι (i, k))) (shift τ M a) (shift τ M b) -
      G.crossTerm τ (ι (i, k)) a b) = 0) :
    G'.inter τ (shift τ M a) (shift τ M b) = G.inter τ a b := by
  set f : Q → ℚ := fun q => G'.crossTerm τ (s q) (shift τ M a) (shift τ M b) -
    G.crossTerm τ q a b with hf
  have hfin : (support f).Finite :=
    (((G'.support_crossTerm_finite τ (shift τ M a) (shift τ M b)).preimage h.moved.involutive.injective.injOn).union
      (G.support_crossTerm_finite τ a b)).subset fun q hq => by
        by_contra hn
        simp only [Set.mem_union, Set.mem_preimage, mem_support, not_or, not_not] at hn
        exact hq (by simp [f, hn.1, hn.2])
  rw [← sub_eq_zero, h.inter_shift]
  calc ∑ᶠ q, f q = ∑ᶠ q ∈ Set.range ι, f q := finsum_congr fun q => by
        classical
        rw [finsum_eq_if]
        split_ifs with hq
        · rfl
        · simp [f, hzero q hq]
    _ = ∑ᶠ x, f (ι x) := finsum_mem_range hι
    _ = ∑ᶠ i, ∑ᶠ k, f (ι (i, k)) := finsum_curry _ (hfin.preimage hι.injOn)
    _ = 0 := finsum_eq_zero_of_forall_eq_zero fun i => by
        rw [finsum_eq_sum_of_fintype]; exact hsum i

/-- How a flow and its shift change along one side. -/
lemma side_values {o : Bool} {u v : Q} (hord : InOrder τ o u v)
    (hmem : (if o then u else v) ∈ M) (c : Q →₀ ℚ) {du dv : ℚ}
    (hu : c (τ.symm u) = c u - du) (hv : c (τ.symm v) = c v - dv) :
    shift τ M c (s u) = c u + (if o then dv else -dv) ∧
      shift τ M c (s v) = c v - (if o then du else -du) ∧
      c v = c u + if o then dv else -du := by
  cases o <;> simp only [InOrder, Bool.false_eq_true, if_false, if_true] at hord hmem ⊢ <;>
    subst hord <;> simp only [Equiv.symm_apply_apply] at hu hv <;>
    rw [h.shift_mem hmem, h.shift_next hmem] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The changes at the six visits of a slid triangle cancel. -/
lemma sum_triangle {x y z : Q} {oT oM oB : Bool} (hx : G.mate x ≠ x) (hy : G.mate y ≠ y)
    (hz : G.mate z ≠ z) (hwy : G.weight y = (if oM = oB then 1 else -1) * G.weight x)
    (hwz : G.weight z = (if oT = oM then 1 else -1) * G.weight y)
    (hT : InOrder τ oT x y) (hTm : (if oT then x else y) ∈ M)
    (hM : InOrder τ oM (G.mate x) z) (hMm : (if oM then G.mate x else z) ∈ M)
    (hB : InOrder τ oB (G.mate y) (G.mate z))
    (hBm : (if oB then G.mate y else G.mate z) ∈ M)
    {a b : Q →₀ ℚ} (ha : a ∈ G.cycles τ) (hb : b ∈ G.cycles τ) :
    ∑ k, (G'.crossTerm τ (s (visitPoint G x y z k)) (shift τ M a) (shift τ M b) -
      G.crossTerm τ (visitPoint G x y z k) a b) = 0 := by
  have key : ∀ c ∈ G.cycles τ, ∃ dx dy dz : ℚ,
      c (τ.symm x) = c x - dx ∧ c (τ.symm (G.mate x)) = c (G.mate x) + dx ∧
      c (τ.symm y) = c y - dy ∧ c (τ.symm (G.mate y)) = c (G.mate y) + dy ∧
      c (τ.symm z) = c z - dz ∧ c (τ.symm (G.mate z)) = c (G.mate z) + dz ∧
      shift τ M c (s x) = c x + (if oT then dy else -dy) ∧
      shift τ M c (s y) = c y - (if oT then dx else -dx) ∧
      shift τ M c (s (G.mate x)) = c (G.mate x) + (if oM then dz else -dz) ∧
      shift τ M c (s z) = c z + (if oM then dx else -dx) ∧
      shift τ M c (s (G.mate y)) = c (G.mate y) - (if oB then dz else -dz) ∧
      shift τ M c (s (G.mate z)) = c (G.mate z) + (if oB then dy else -dy) ∧
      c y = c x + (if oT then dy else -dx) ∧
      c z = c (G.mate x) + (if oM then dz else dx) ∧
      c (G.mate z) = c (G.mate y) + (if oB then -dz else dy) := by
    intro c hc
    have hcx := (G.mem_cycles τ).1 hc x
    have hcy := (G.mem_cycles τ).1 hc y
    have hcz := (G.mem_cycles τ).1 hc z
    rw [netFlow_apply] at hcx hcy hcz
    refine ⟨c x - c (τ.symm x), c y - c (τ.symm y), c z - c (τ.symm z), by ring, by linarith,
      by ring, by linarith, by ring, by linarith, ?_⟩
    obtain ⟨t₁, t₂, t₃⟩ := h.side_values hT hTm c (du := c x - c (τ.symm x))
      (dv := c y - c (τ.symm y)) (by ring) (by ring)
    obtain ⟨m₁, m₂, m₃⟩ := h.side_values hM hMm c (du := -(c x - c (τ.symm x)))
      (dv := c z - c (τ.symm z)) (by linarith) (by ring)
    obtain ⟨b₁, b₂, b₃⟩ := h.side_values hB hBm c (du := -(c y - c (τ.symm y)))
      (dv := -(c z - c (τ.symm z))) (by linarith) (by linarith)
    refine ⟨t₁, t₂, m₁, ?_, ?_, ?_, t₃, ?_, ?_⟩
    all_goals first
      | (cases oM <;> simp only [Bool.false_eq_true, if_false, if_true] at m₂ m₃ ⊢ <;> linarith)
      | (cases oB <;> simp only [Bool.false_eq_true, if_false, if_true] at b₁ b₂ b₃ ⊢ <;> linarith)
  obtain ⟨p, q, r, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, a₁₃, a₁₄, a₁₅⟩ := key a ha
  obtain ⟨u, v, w, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁, b₁₂, b₁₃, b₁₄, b₁₅⟩ := key b hb
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, visitPoint,
    Bool.false_eq_true, if_false, if_true, Matrix.cons_val, h.crossTerm_shift]
  simp only [crossTerm, turnFlow_apply, totalFlow_apply, G.mate_mate, G.weight_mate hx, G.weight_mate hy,
    G.weight_mate hz, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁, a₁₂, b₁, b₂, b₃, b₄, b₅, b₆,
    b₇, b₈, b₉, b₁₀, b₁₁, b₁₂]
  rw [hwz, hwy, a₁₃, a₁₄, a₁₅, b₁₃, b₁₄, b₁₅]
  cases oT <;> cases oM <;> cases oB <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true] <;> ring

end IsExchange

namespace TriangleData

variable [DecidableEq Q] {x y z : Q} {oT oM oB : Bool}
  (h : G.TriangleData G' τ x y z oT oM oB)

include h

/-- The six visits of a triangle are different. -/
private lemma visitPoint_injective : Injective (visitPoint G x y z) := by
  have hov : ∀ i, G.over (visitPoint G x y z i) = i.2 := by
    rintro ⟨c, _ | _⟩ <;> fin_cases c <;>
      simp [visitPoint, G.over_mate, h.over_x, h.over_y, h.over_z, h.mate_x, h.mate_y, h.mate_z]
  have hinj : Injective ![x, y, z] := by
    intro i j e
    fin_cases i <;> fin_cases j <;>
      simp_all [h.ne_xy, h.ne_xz, h.ne_yz, h.ne_xy.symm, h.ne_xz.symm, h.ne_yz.symm]
  intro i j e
  have hv : i.2 = j.2 := by rw [← hov i, ← hov j, e]
  refine Prod.ext (hinj ?_) hv
  simp only [visitPoint, hv] at e
  split_ifs at e with hb
  · exact e
  · simpa [G.mate_mate] using congrArg G.mate e

omit [DecidableEq Q] h in
/-- Mates of the six visits. -/
private lemma mate_visitPoint (i : Fin 3 × Bool) :
    G.mate (visitPoint G x y z i) = visitPoint G x y z (i.1, !i.2) := by
  obtain ⟨c, _ | _⟩ := i <;> simp [visitPoint, G.mate_mate]

/-- Turning at the six visits. -/
private lemma turn_visitPoint (e : Slot) :
    G.turn (visitPoint G x y z e.1, e.2) =
      (visitPoint G x y z (slotTurn oT oM oB (G.positive x) e).1,
        (slotTurn oT oM oB (G.positive x) e).2) := by
  have hy : G.positive y = (G.positive x != (oM != oB)) := by
    have := h.sign_top
    cases oM <;> cases oB <;> cases hx : G.positive x <;> simp_all
  have hz : G.positive z = (G.positive y != (oT != oM)) := by
    have := h.sign_middle
    cases oT <;> cases oM <;> cases hy' : G.positive y <;> simp_all
  have hflips : G.flips (visitPoint G x y z e.1) =
      (slotSign oT oM oB (G.positive x) e.1.1 != e.1.2) := by
    obtain ⟨⟨c, _ | _⟩, o⟩ := e <;> fin_cases c <;>
      simp [visitPoint, slotSign, flips, G.positive_mate, G.over_mate, h.over_x, h.over_y,
        h.over_z, h.mate_x, h.mate_y, h.mate_z, hy, hz]
  have hne : G.mate (visitPoint G x y z e.1) ≠ visitPoint G x y z e.1 := fun he => by
    rw [mate_visitPoint] at he
    simpa using congrArg Prod.snd (h.visitPoint_injective he)
  rw [turn, if_neg hne, hflips, mate_visitPoint]
  rfl

/-- The slide moves each visit to the other end of its side. -/
private lemma slide_visitPoint (i : Fin 3 × Bool) :
    (swap x y * swap (G.mate x) z * swap (G.mate y) (G.mate z) : Equiv.Perm Q)
      (visitPoint G x y z i) = visitPoint G x y z (sidePartner i) := by
  set P := visitPoint G x y z
  change (swap (P (0, true)) (P (1, true)) * swap (P (0, false)) (P (2, true)) *
    swap (P (1, false)) (P (2, false)) : Equiv.Perm Q) (P i) = _
  simp only [Equiv.Perm.mul_apply, sidePartner]
  rw [h.visitPoint_injective.swap_apply, h.visitPoint_injective.swap_apply,
    h.visitPoint_injective.swap_apply]

omit h in
/-- The slide fixes the other points. -/
private lemma slide_of_not_mem {q : Q} (hq : q ∉ Set.range (visitPoint G x y z)) :
    (swap x y * swap (G.mate x) z * swap (G.mate y) (G.mate z) : Equiv.Perm Q) q = q := by
  have hne : ∀ i, q ≠ visitPoint G x y z i := fun i e => hq ⟨i, e.symm⟩
  have h₁ : q ≠ G.mate y ∧ q ≠ G.mate z := ⟨hne (1, false), hne (2, false)⟩
  have h₂ : q ≠ G.mate x ∧ q ≠ z := ⟨hne (0, false), hne (2, true)⟩
  have h₃ : q ≠ x ∧ q ≠ y := ⟨hne (0, true), hne (1, true)⟩
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h₁, h₂, h₃]

/-- A side leaves its first visit for the second. -/
private lemma next_visitPoint {i : Fin 3 × Bool} (hi : sideLeaves oT oM oB i = true) :
    τ (visitPoint G x y z i) = visitPoint G x y z (sidePartner i) := by
  have h₁ := h.top
  have h₂ := h.middle
  have h₃ := h.bottom
  obtain ⟨c, _ | _⟩ := i <;> fin_cases c <;>
    simp_all [InOrder, sideLeaves, visitPoint, sidePartner, Equiv.swap_apply_def]

omit [DecidableEq Q] h in
/-- The first points of the sides among the six visits. -/
private lemma triangleMids_eq : G.triangleMids x y z oT oM oB =
    visitPoint G x y z '' {i | sideLeaves oT oM oB i = true} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro m (rfl | rfl | rfl)
    · exact ⟨((if oT then 0 else 1 : Fin 3), true), by cases oT <;> rfl, by cases oT <;> rfl⟩
    · exact ⟨(if oM then (0, false) else (2, true)), by cases oM <;> rfl, by cases oM <;> rfl⟩
    · exact ⟨((if oB then 1 else 2 : Fin 3), false), by cases oB <;> rfl, by cases oB <;> rfl⟩
  · rintro _ ⟨⟨c, _ | _⟩, hi, rfl⟩ <;> fin_cases c <;>
      simp_all [sideLeaves, visitPoint, triangleMids]

/-- A triangle slide is an exchange along its three sides. -/
lemma isExchange : G.IsExchange G' τ (G.triangleMids x y z oT oM oB)
    (swap x y * swap (G.mate x) z * swap (G.mate y) (G.mate z) : Equiv.Perm Q) where
  moved := h.moved
  apply_mem m hm := by
    rw [triangleMids_eq] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    rw [h.slide_visitPoint, h.next_visitPoint hi]
  next_not_mem m hm := by
    rw [triangleMids_eq] at hm ⊢
    obtain ⟨i, hi, rfl⟩ := hm
    rw [h.next_visitPoint hi]
    rintro ⟨j, hj, e⟩
    rw [h.visitPoint_injective e, Set.mem_ofPred_eq, (sideLeaves_partner oT oM oB i).1] at hj
    simp [show sideLeaves oT oM oB i = true from hi] at hj
  apply_other q hq hq' := by
    rw [triangleMids_eq] at hq hq'
    refine slide_of_not_mem fun ⟨i, hi⟩ => ?_
    subst hi
    cases hs : sideLeaves oT oM oB i
    · refine hq' ⟨sidePartner i, by simp [(sideLeaves_partner oT oM oB i).1, hs], ?_⟩
      have := h.next_visitPoint (i := sidePartner i)
        (by simp [(sideLeaves_partner oT oM oB i).1, hs])
      rw [(sideLeaves_partner oT oM oB i).2] at this
      rw [← this, Equiv.symm_apply_apply]
    · exact hq ⟨i, hs, rfl⟩

/-- The mates after a slide. -/
private lemma mate_slide (i : Fin 3 × Bool) :
    G'.mate (visitPoint G x y z (sidePartner i)) =
      visitPoint G x y z (sidePartner (i.1, !i.2)) := by
  rw [← h.slide_visitPoint, h.moved.mate_apply, mate_visitPoint, h.slide_visitPoint]

/-- A triangle slide read backwards. -/
theorem symm : G'.TriangleData G τ y x (G.mate x) (!oT) (!oM) (!oB) := by
  have hpos : ∀ i, G'.positive (visitPoint G x y z (sidePartner i)) =
      G.positive (visitPoint G x y z i) := fun i => by
    rw [← h.slide_visitPoint, h.moved.positive_eq, h.moved.involutive]
  have hov : ∀ i, G'.over (visitPoint G x y z (sidePartner i)) =
      G.over (visitPoint G x y z i) := fun i => by
    rw [← h.slide_visitPoint, h.moved.over_eq, h.moved.involutive]
  have e₁ : G'.mate y = z := h.mate_slide (0, true)
  have e₂ : G'.mate x = G.mate z := h.mate_slide (1, true)
  have e₃ : G'.mate (G.mate x) = G.mate y := h.mate_slide (2, true)
  have p₁ : G'.positive y = G.positive x := hpos (0, true)
  have p₂ : G'.positive x = G.positive y := hpos (1, true)
  have p₃ : G'.positive (G.mate x) = G.positive z := hpos (2, true)
  have inj := h.visitPoint_injective
  refine
    { over_x := (hov (0, true)).trans h.over_x
      over_y := (hov (1, true)).trans h.over_y
      over_z := (hov (2, true)).trans h.over_z
      mate_x := e₁ ▸ fun e => ?_
      mate_y := e₂ ▸ fun e => ?_
      mate_z := e₃ ▸ fun e => ?_
      ne_xy := h.ne_xy.symm
      ne_xz := fun e => ?_
      ne_yz := h.mate_x.symm
      top := by have := h.top; cases oT <;> simpa [InOrder] using this
      middle := by rw [e₁]; have := h.middle; cases oM <;> simpa [InOrder] using this
      bottom := by rw [e₂, e₃]; have := h.bottom; cases oB <;> simpa [InOrder] using this
      sign_top := by rw [p₁, p₂, ← h.sign_top]; cases oM <;> cases oB <;> simp
      sign_middle := by rw [p₂, p₃, ← h.sign_middle]; cases oT <;> cases oM <;> simp
      moved := ?_ }
  · exact absurd (@inj (2, true) (1, true) e) (by decide)
  · exact absurd (@inj (2, false) (0, true) e) (by decide)
  · exact absurd (@inj (1, false) (0, false) e) (by decide)
  · exact absurd (@inj (1, true) (0, false) e) (by decide)
  · convert h.moved.symm using 1
    funext q
    rw [e₁, e₂, e₃]
    by_cases hq : q ∈ Set.range (visitPoint G x y z)
    · obtain ⟨i, rfl⟩ := hq
      rw [h.slide_visitPoint]
      set P := visitPoint G x y z
      change (swap (P (1, true)) (P (0, true)) * swap (P (2, true)) (P (0, false)) *
        swap (P (2, false)) (P (1, false)) : Equiv.Perm Q) (P i) = _
      simp only [Equiv.Perm.mul_apply]
      rw [inj.swap_apply, inj.swap_apply, inj.swap_apply]
      refine congrArg P ?_
      revert i
      decide +kernel
    · have hne : ∀ i, q ≠ visitPoint G x y z i := fun i e => hq ⟨i, e.symm⟩
      have h₁ : q ≠ G.mate y ∧ q ≠ G.mate z := ⟨hne (1, false), hne (2, false)⟩
      have h₂ : q ≠ G.mate x ∧ q ≠ z := ⟨hne (0, false), hne (2, true)⟩
      have h₃ : q ≠ x ∧ q ≠ y := ⟨hne (0, true), hne (1, true)⟩
      rw [slide_of_not_mem hq]
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h₁, h₂, h₃]

/-- Both sides of a slide have the same first points. -/
lemma triangleMids_symm :
    G'.triangleMids y x (G.mate x) (!oT) (!oM) (!oB) = G.triangleMids x y z oT oM oB := by
  have e₁ : G'.mate y = z := h.mate_slide (0, true)
  have e₂ : G'.mate x = G.mate z := h.mate_slide (1, true)
  have e₃ : G'.mate (G.mate x) = G.mate y := h.mate_slide (2, true)
  cases oT <;> cases oM <;> cases oB <;> simp [triangleMids, e₁, e₂, e₃]

/-- A point off a triangle neither starts nor ends a side. -/
private lemma not_mem_mids {q : Q} (hq : q ∉ Set.range (visitPoint G x y z)) :
    q ∉ G.triangleMids x y z oT oM oB ∧ τ.symm q ∉ G.triangleMids x y z oT oM oB := by
  rw [triangleMids_eq]
  refine ⟨fun ⟨i, _, e⟩ => hq ⟨i, e⟩, fun ⟨i, hi, e⟩ => hq ⟨sidePartner i, ?_⟩⟩
  rw [← h.next_visitPoint hi, e, Equiv.apply_symm_apply]

omit [DecidableEq Q] h in
/-- The first points of the sides belong to the set of first points. -/
private lemma mem_triangleMids :
    (if oT then x else y) ∈ G.triangleMids x y z oT oM oB ∧
    (if oM then G.mate x else z) ∈ G.triangleMids x y z oT oM oB ∧
    (if oB then G.mate y else G.mate z) ∈ G.triangleMids x y z oT oM oB := by
  simp [triangleMids]

/-- The weights of the three crossings. -/
private lemma weights : G.weight y = (if oM = oB then 1 else -1) * G.weight x ∧
    G.weight z = (if oT = oM then 1 else -1) * G.weight y := by
  have h₁ := h.sign_top
  have h₂ := h.sign_middle
  simp only [weight, flips, h.over_x, h.over_y, h.over_z]
  cases hx : G.positive x <;> cases hy : G.positive y <;> cases hz : G.positive z <;> simp_all

/-- The two ends of a side. -/
private lemma face_side (i : Fin 3 × Bool) (o : Bool) (hi : sideLeaves oT oM oB i = o) :
    edgeEnd τ (visitPoint G x y z i, o) = (visitPoint G x y z (sidePartner i), !o) := by
  cases o
  · have := h.next_visitPoint (i := sidePartner i)
      (by simp [(sideLeaves_partner oT oM oB i).1, hi])
    rw [(sideLeaves_partner oT oM oB i).2] at this
    simp [← this]
  · simp [h.next_visitPoint hi]

variable {Γ Ω A : Type*} [Group Γ] {ℓ : Q → Γ}

/-- A gauge makes the labels of the sides of a triangle one if the labels are flat. -/
lemma exists_gauge (hf : G.IsFlat τ ℓ) : ∃ g : Q → Γ, (∀ p, g (G.mate p) = g p) ∧
    ∀ m ∈ G.triangleMids x y z oT oM oB, gaugeLabel τ ℓ g m = 1 := by
  obtain ⟨H, hH⟩ := hf
  set P := visitPoint G x y z
  set pos := G.positive x
  have inj : Injective P := h.visitPoint_injective
  let g : Q → Γ := extend P
    (fun i => (H (P (innerCorner oT oM oB pos i.1).1, (innerCorner oT oM oB pos i.1).2))⁻¹) 1
  refine ⟨g, fun q => ?_, fun m hm => ?_⟩
  · by_cases hq : q ∈ Set.range P
    · obtain ⟨i, rfl⟩ := hq
      simp only [P, mate_visitPoint]
      simp only [g, P] at inj ⊢
      rw [inj.extend_apply, inj.extend_apply]
    · have hq' : ¬ ∃ i, P i = G.mate q := fun ⟨i, e⟩ => hq ⟨(i.1, !i.2), by
        simp only [P] at e ⊢
        rw [← mate_visitPoint, e, G.mate_mate]⟩
      simp only [g]
      rw [extend_apply' _ _ _ hq', extend_apply' _ _ _ (by simpa using hq)]
      rfl
  · rw [triangleMids_eq] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    have hn : τ (P i) = P (sidePartner i) := h.next_visitPoint hi
    have r₁ := hH (P i, true)
    have r₂ := hH (P (sidePartner i), false)
    have hi' : sideLeaves oT oM oB (sidePartner i) = false := by
      simp [(sideLeaves_partner oT oM oB i).1, show sideLeaves oT oM oB i = true from hi]
    rw [face_apply, h.face_side i true hi, Bool.not_true,
      h.turn_visitPoint (sidePartner i, false)] at r₁
    rw [face_apply, h.face_side (sidePartner i) false hi', (sideLeaves_partner oT oM oB i).2,
      Bool.not_false, h.turn_visitPoint (i, true)] at r₂
    have l₂ : endLabel τ ℓ (P (sidePartner i), false) = (ℓ (P i))⁻¹ := by
      simp [endLabel, ← hn]
    have l₁ : endLabel τ ℓ (P i, true) = ℓ (P i) := rfl
    simp only [l₁] at r₁
    simp only [l₂] at r₂
    change gaugeLabel τ ℓ g (P i) = 1
    rw [gaugeLabel, hn]
    simp only [g, inj.extend_apply, inv_inv]
    rcases innerCorner_side oT oM oB pos i hi with ⟨c₁, c₂⟩ | ⟨c₁, c₂⟩
    · simp [P, pos, c₁, c₂, r₁, mul_assoc]
    · simp [P, pos, c₁, c₂, r₂, mul_assoc]

/-- With labels one on the sides, a slide of a triangle keeps flat labels flat. -/
private lemma isFlat_of (hone : ∀ m ∈ G.triangleMids x y z oT oM oB, ℓ m = 1)
    (hf : G.IsFlat τ ℓ) : G'.IsFlat τ ℓ := by
  classical
  obtain ⟨H, hH⟩ := hf
  set pos := G.positive x with hpos
  let σ : Slot → Q × Bool := fun e => (visitPoint G x y z e.1, e.2)
  have hσ : Injective σ := fun e e' he => by
    simp only [σ, Prod.mk.injEq] at he
    exact Prod.ext (h.visitPoint_injective he.1) he.2
  have hlab : ∀ i o, sideLeaves oT oM oB i = o → endLabel τ ℓ (σ (i, o)) = 1 := fun i o hi => by
    cases o
    · have hp : sideLeaves oT oM oB (sidePartner i) = true := by
        simp [(sideLeaves_partner oT oM oB i).1, hi]
      have := h.next_visitPoint hp
      rw [(sideLeaves_partner oT oM oB i).2] at this
      simp only [σ, endLabel, Bool.false_eq_true, if_false, ← this, Equiv.symm_apply_apply]
      rw [hone _ (by rw [triangleMids_eq]; exact ⟨_, hp, rfl⟩), inv_one]
    · simp only [σ, endLabel, if_true]
      rw [hone _ (by rw [triangleMids_eq]; exact ⟨_, hi, rfl⟩)]
  have hstep : ∀ e, H (σ (slotStep oT oM oB pos e)) = H (σ e) := fun e => by
    obtain ⟨i, o⟩ := e
    unfold slotStep
    split_ifs with hi
    · have := hH (σ (i, o))
      rw [hlab i o hi, one_mul, face_apply, h.face_side i o hi,
        h.turn_visitPoint (sidePartner i, !o)] at this
      exact this
    · rfl
  have hiter : ∀ (n : ℕ) e, H (σ ((slotStep oT oM oB pos)^[n] e)) = H (σ e) := fun n => by
    induction n with
    | zero => exact fun e => rfl
    | succ n ih => exact fun e => by rw [iterate_succ_apply', hstep, ih]
  have hsame : ∀ {e e'}, SameRegion oT oM oB pos e e' → H (σ e) = H (σ e') :=
    fun ⟨n, m, he⟩ => by rw [← hiter n, he, hiter]
  let H' : Q × Bool → Γ := extend σ
    (fun e => H (σ (slideSource oT oM oB pos (sidePartner e.1, e.2)))) H
  have hin : ∀ e, H' (σ e) = H (σ (slideSource oT oM oB pos (sidePartner e.1, e.2))) :=
    hσ.extend_apply _ _
  have hout : ∀ q o, q ∉ Set.range (visitPoint G x y z) → H' (q, o) = H (q, o) := fun q o hq =>
    extend_apply' _ _ _ fun ⟨e, he⟩ => hq ⟨e.1, congrArg Prod.fst he⟩
  have hturn : ∀ i o, H' (G'.turn (σ (i, o))) =
      H (σ (slideSource oT oM oB pos (slotTurn oT oM oB pos (sidePartner i, o)))) := fun i o => by
    have e := h.moved.turn_apply (visitPoint G x y z (sidePartner i)) o
    rw [h.slide_visitPoint, (sideLeaves_partner oT oM oB i).2,
      h.turn_visitPoint (sidePartner i, o), h.slide_visitPoint] at e
    simp only [σ] at hin ⊢
    rw [e, hin (sidePartner (slotTurn oT oM oB pos (sidePartner i, o)).1,
      (slotTurn oT oM oB pos (sidePartner i, o)).2), (sideLeaves_partner oT oM oB _).2]
  refine isFlat_of_inner hH H' (σ '' {e | sideLeaves oT oM oB e.1 = e.2}) (fun e => ?_)
    (fun e he => ?_) fun e he => ?_
  · have key : ∀ d ∈ σ '' {e | sideLeaves oT oM oB e.1 = e.2},
        edgeEnd τ d ∈ σ '' {e | sideLeaves oT oM oB e.1 = e.2} := by
      rintro _ ⟨⟨i, o⟩, hi, rfl⟩
      refine ⟨(sidePartner i, !o), ?_, (h.face_side i o hi).symm⟩
      simp [(sideLeaves_partner oT oM oB i).1, show sideLeaves oT oM oB i = o from hi]
    exact ⟨fun he => by simpa using key _ he, key e⟩
  · by_cases hq : e.1 ∈ Set.range (visitPoint G x y z)
    · obtain ⟨i, hi⟩ := hq
      obtain ⟨q, o⟩ := e
      obtain rfl : visitPoint G x y z i = q := hi
      have hne : sideLeaves oT oM oB i ≠ o := fun h' => he ⟨(i, o), h', rfl⟩
      obtain ⟨r₁, r₂⟩ := slideSource_outer oT oM oB pos i o hne
      refine ⟨(hin (i, o)).trans (hsame r₁), ?_⟩
      rw [show (visitPoint G x y z i, o) = σ (i, o) from rfl, hturn, hsame r₂]
      simp only [σ]
      rw [h.turn_visitPoint (i, o)]
    · obtain ⟨q, o⟩ := e
      refine ⟨hout q o hq, ?_⟩
      have hfix := slide_of_not_mem hq
      have htq : (G.turn (q, o)).1 ∉ Set.range (visitPoint G x y z) := by
        simp only [turn]
        split
        · exact hq
        · exact fun ⟨i, hi⟩ => hq ⟨(i.1, !i.2), by rw [← mate_visitPoint, hi, G.mate_mate]⟩
      have e := h.moved.turn_apply q o
      rw [hfix, slide_of_not_mem htq] at e
      rw [e, hout _ _ htq]
  · obtain ⟨⟨i, o⟩, hi, rfl⟩ := he
    refine ⟨hlab i o hi, ?_⟩
    rw [face_apply, h.face_side i o hi]
    refine (hturn (sidePartner i) (!o)).trans ?_
    rw [(sideLeaves_partner oT oM oB i).2]
    exact (hsame (slideSource_inner oT oM oB pos i o hi)).trans (hin (i, o)).symm

/-- With labels one on its sides, a triangle slide keeps flatness. -/
lemma isFlat_iff (hone : ∀ m ∈ G.triangleMids x y z oT oM oB, ℓ m = 1) :
    G'.IsFlat τ ℓ ↔ G.IsFlat τ ℓ :=
  ⟨h.symm.isFlat_of (by rwa [h.triangleMids_symm]), h.isFlat_of hone⟩

variable [MulAction Γ Ω] [AddCommGroup A] [Module ℚ A]

/-- With labels one on its sides, a triangle slide keeps fitting. -/
lemma fits_iff (hone : ∀ m ∈ G.triangleMids x y z oT oM oB, ℓ m = 1) {Φ : Γ → Ω → A}
    (hΦ : IsActionCocycle Φ) {B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ} :
    G'.Fits τ ℓ Φ B ↔ G.Fits τ ℓ Φ B := by
  refine h.isExchange.fits_iff hone hΦ B fun a ha b hb => ?_
  have hc := h.isExchange.cover (Ω := Ω) hone
  refine hc.inter_eq_of_blocks (fun k : Ω × (Fin 3 × Bool) => (visitPoint G x y z k.2, k.1))
    (fun k k' e => by
      simp only [Prod.mk.injEq] at e
      exact Prod.ext e.2 (h.visitPoint_injective e.1))
    (fun q hq => ?_) fun ω => ?_
  · have hq₁ : q.1 ∉ Set.range (visitPoint G x y z) := fun ⟨i, e⟩ => hq ⟨(q.2, i), Prod.ext e rfl⟩
    have hq₂ : G.mate q.1 ∉ Set.range (visitPoint G x y z) := fun ⟨i, e⟩ =>
      hq₁ ⟨(i.1, !i.2), by rw [← mate_visitPoint, e, G.mate_mate]⟩
    obtain ⟨m₁, m₂⟩ := h.not_mem_mids hq₁
    obtain ⟨m₃, m₄⟩ := h.not_mem_mids hq₂
    refine hc.crossTerm_shift_eq ?_ ?_
    · rw [hc.apply_other q m₁ m₂, shift_apply, shift_apply]
      simp [m₁]
    · rw [hc.apply_other ((G.cover Ω).mate q) m₃ m₄, shift_apply, shift_apply]
      simp [m₃]
  · obtain ⟨m₁, m₂, m₃⟩ := mem_triangleMids (G := G) (x := x) (y := y) (z := z) (oT := oT)
      (oM := oM) (oB := oB)
    have hord : ∀ {o u v}, InOrder τ o u v →
        (if o then u else v) ∈ G.triangleMids x y z oT oM oB →
        InOrder (coverNext τ ℓ Ω) o (u, ω) (v, ω) := by
      intro o u v huv hm
      cases o <;> simp_all [InOrder, coverNext_apply]
    have := hc.sum_triangle (x := (x, ω)) (y := (y, ω)) (z := (z, ω)) (oT := oT) (oM := oM)
      (oB := oB) (by simp [h.mate_x]) (by simp [h.mate_y]) (by simp [h.mate_z])
      h.weights.1 h.weights.2
      (hord h.top m₁) (by cases oT <;> simpa using m₁)
      (by simpa using hord h.middle m₂) (by cases oM <;> simpa using m₂)
      (by simpa using hord h.bottom m₃) (by cases oB <;> simpa using m₃) ha hb
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) this
    obtain ⟨c, _ | _⟩ := k <;> fin_cases c <;> rfl

omit [Group Γ] [MulAction Γ Ω] [AddCommGroup A] [Module ℚ A] in
/-- A triangle slide keeps the complexity. -/
lemma complexity_eq [Finite Q] : G'.complexity τ = G.complexity τ :=
  h.isExchange.complexity_eq fun a ha b hb => by
    refine h.isExchange.inter_eq_of_blocks (fun k : Unit × (Fin 3 × Bool) => visitPoint G x y z k.2)
      (fun k k' e => Prod.ext rfl (h.visitPoint_injective e)) (fun q hq => ?_) fun _ => ?_
    · have hq₁ : q ∉ Set.range (visitPoint G x y z) := fun ⟨i, e⟩ => hq ⟨((), i), e⟩
      have hq₂ : G.mate q ∉ Set.range (visitPoint G x y z) := fun ⟨i, e⟩ =>
        hq₁ ⟨(i.1, !i.2), by rw [← mate_visitPoint, e, G.mate_mate]⟩
      obtain ⟨m₁, m₂⟩ := h.not_mem_mids hq₁
      obtain ⟨m₃, m₄⟩ := h.not_mem_mids hq₂
      refine h.isExchange.crossTerm_shift_eq ?_ ?_
      · rw [h.isExchange.apply_other q m₁ m₂]; simp [shift_apply, m₁]
      · rw [h.isExchange.apply_other _ m₃ m₄]; simp [shift_apply, m₃]
    · obtain ⟨m₁, m₂, m₃⟩ := mem_triangleMids (G := G) (x := x) (y := y) (z := z) (oT := oT)
        (oM := oM) (oB := oB)
      exact h.isExchange.sum_triangle h.mate_x h.mate_y h.mate_z h.weights.1 h.weights.2 h.top m₁
        h.middle m₂ h.bottom m₃ ha hb

end TriangleData

end Canon.PairedPoints
