import Canon.Other.Proofs.Lemmas.Knot.Flyping.Sign
import Canon.Other.Proofs.Lemmas.Knot.StateCircles
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# The curves of a state in the upper sphere

The points of the white and of the black faces, events counted in both, carry two fixed point free
involutions: the chords, and the arcs from a face to the next one across an edge, an over arc or
a vertical arc. Their classes are the curves in the upper sphere; their composite has two orbits
on each curve, one for each of its sides.
-/

namespace Canon.Flyping

open Equiv

section Involutions

variable {α : Type*} {a b : Equiv.Perm α}

/-- Going along a chain of two fixed point free involutions, a point and its partner are never
met with the same parity. -/
theorem not_sameCycle_apply (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x)
    (hane : ∀ x, a x ≠ x) (hbne : ∀ x, b x ≠ x) (x : α) :
    ¬ (b * a).SameCycle x (a x) := by
  rintro ⟨i, hi⟩
  have hconj : a * (b * a) * a⁻¹ = (b * a)⁻¹ := by
    have haa : a * a = 1 := Equiv.ext ha
    have hbb : b * b = 1 := Equiv.ext hb
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right haa, inv_eq_of_mul_eq_one_right hbb]
    simp only [mul_assoc, haa, mul_one]
  have hrev : ∀ (j : ℤ) (y : α), a (((b * a) ^ j) y) = ((b * a) ^ (-j)) (a y) := by
    intro j y
    have h : (a * (b * a) * a⁻¹) ^ j = a * (b * a) ^ j * a⁻¹ := conj_zpow
    rw [hconj, inv_zpow, ← zpow_neg] at h
    rw [h]
    simp
  obtain ⟨m, rfl | rfl⟩ : ∃ m, i = 2 * m ∨ i = 2 * m + 1 := ⟨i / 2, by omega⟩
  · refine hane (((b * a) ^ m) x) ?_
    rw [hrev, ← hi, ← Perm.mul_apply, ← zpow_add, show -m + 2 * m = m by omega]
  · have h : a (((b * a) ^ (m + 1)) x) = ((b * a) ^ m) x := by
      rw [hrev, ← hi, ← Perm.mul_apply, ← zpow_add, show -(m + 1) + (2 * m + 1) = m by omega]
    have h' : a (((b * a) ^ m) x) = ((b * a) ^ (m + 1)) x := by rw [← h, ha]
    refine hbne (((b * a) ^ (m + 1)) x) ?_
    conv_rhs => rw [add_comm, zpow_one_add, Perm.mul_apply, Perm.mul_apply, h']

/-- A point of a chain of two involutions is met with one of the two parities. -/
theorem sameCycle_or_apply (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x) {x y : α}
    (h : generatedSetoid a b x y) :
    (b * a).SameCycle x y ∨ (b * a).SameCycle (a x) y := by
  let o : α → Quotient (Perm.SameCycle.setoid (b * a)) := fun z => ⟦z⟧
  have hab : ∀ z, o (b z) = o (a z) := fun z =>
    (Quotient.sound (show (b * a).SameCycle (a z) (b z) from ⟨1, by simp [ha]⟩)).symm
  have hstep : ∀ {z w}, (b * a).SameCycle z w → o (a z) = o (a w) := by
    have h₁ : ∀ z, o (a ((b * a) z)) = o (a z) := fun z => by
      rw [← hab, Perm.mul_apply, hb]
    rintro z w ⟨i, rfl⟩
    induction i using Int.induction_on generalizing z with
    | zero => rfl
    | succ j ih => rw [zpow_add_one, Perm.mul_apply, ← ih, h₁]
    | pred j ih =>
      rw [zpow_sub_one, Perm.mul_apply, ← ih, ← h₁ ((b * a)⁻¹ z),
        show (b * a) ((b * a)⁻¹ z) = z from (b * a).apply_symm_apply z]
  have hmem : ∀ {z w}, o z = o w → (b * a).SameCycle z w := fun h => Quotient.exact h
  let R : α → α → Prop := fun z w => o z = o w ∨ o (a z) = o w
  have htrans : ∀ {z w u}, R z w → R w u → R z u := by
    rintro z w u (h | h) (h' | h')
    · exact .inl (h.trans h')
    · exact .inr ((hstep (hmem h)).trans h')
    · exact .inr (h.trans h')
    · exact .inl (((congrArg o (ha z)).symm.trans (hstep (hmem h))).trans h')
  have hR : R x y := by
    induction h with
    | rel z w h =>
      rcases h with rfl | rfl
      · exact .inr rfl
      · exact .inr (hab z).symm
    | refl z => exact .inl rfl
    | symm z w _ ih =>
      refine ih.imp Eq.symm fun h => ?_
      rw [← hstep (hmem h), ha]
    | trans z w u _ _ ih ih' => exact htrans ih ih'
  exact hR.imp hmem hmem

/-- Two fixed point free involutions have half as many classes as their composite has orbits. -/
theorem card_sameCycle_mul (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x)
    (hane : ∀ x, a x ≠ x) (hbne : ∀ x, b x ≠ x) :
    Nat.card (Quotient (Perm.SameCycle.setoid (b * a))) =
      2 * Nat.card (Quotient (generatedSetoid a b)) := by
  let k : α → Quotient (generatedSetoid a b) := fun z => ⟦z⟧
  have hka : ∀ z, k (a z) = k z :=
    fun z => (Quotient.sound (Relation.EqvGen.rel _ _ (.inl rfl))).symm
  have hkb : ∀ z, k (b z) = k z :=
    fun z => (Quotient.sound (Relation.EqvGen.rel _ _ (.inr rfl))).symm
  have hle : ∀ {x y}, (b * a).SameCycle x y → k x = k y := by
    rintro x _ ⟨i, rfl⟩
    induction i using Int.induction_on generalizing x with
    | zero => rfl
    | succ j ih => rw [zpow_add_one, Perm.mul_apply, ← ih, Perm.mul_apply, hkb, hka]
    | pred j ih =>
      rw [zpow_sub_one, Perm.mul_apply, ← ih]
      conv_lhs =>
        rw [← show (b * a) ((b * a)⁻¹ x) = x from (b * a).apply_symm_apply x, Perm.mul_apply,
          hkb, hka]
  let g : Quotient (generatedSetoid a b) × Bool → Quotient (Perm.SameCycle.setoid (b * a)) :=
    fun q => ⟦cond q.2 (a q.1.out) q.1.out⟧
  have hg : Function.Bijective g := by
    have hout : ∀ q : Quotient (generatedSetoid a b) × Bool,
        k (cond q.2 (a q.1.out) q.1.out) = q.1 := by
      rintro ⟨q, _ | _⟩
      · exact q.out_eq
      · exact (hka _).trans q.out_eq
    constructor
    · rintro ⟨p, s⟩ ⟨q, t⟩ h
      obtain rfl : p = q := (hout (p, s)).symm.trans ((hle (Quotient.exact h)).trans (hout (q, t)))
      have hne := not_sameCycle_apply ha hb hane hbne p.out
      have h : (b * a).SameCycle _ _ := Quotient.exact h
      cases s <;> cases t <;> simp only [cond_false, cond_true] at h
      exacts [rfl, absurd h hne, absurd h.symm hne, rfl]
    · intro o
      induction o using Quotient.inductionOn with | _ y => ?_
      have hy : k (k y).out = k y := Quotient.out_eq _
      rcases sameCycle_or_apply ha hb (Quotient.exact hy) with h | h
      · exact ⟨(k y, false), Quotient.sound h⟩
      · exact ⟨(k y, true), Quotient.sound h⟩
  rw [← Nat.card_eq_of_bijective g hg, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, mul_comm]

end Involutions

variable {C : Type*} {F : Frame C}

namespace Marks

variable (S : Marks F)

/-- The points of the faces of both colours, events counted in both. -/
abbrev SideItem : Type _ := S.FaceItem ⊕ S.HoleItem

/-- A point of a face as a point of the upper sphere. -/
def itemPoint : S.SideItem → S.TopPoint := Sum.elim .inl S.holeTop

/-- The gap before a point going round its face. -/
def before : S.SideItem → S.Gap := Sum.elim S.faceBefore S.holeBefore

/-- The gap after a point going round its face. -/
def after : S.SideItem → S.Gap := Sum.elim S.faceAfter S.holeAfter

/-- On an edge that starts at a band there is a letter for each endpoint. -/
theorem numLetters_of_band {e : C × Bool} (h : S.band e.1 = true) :
    S.numLetters e = S.numEnds e := by
  simp [numLetters, listLength, h]

/-- An edge that starts at an open crossing has a letter between each two endpoints, one if none. -/
theorem numLetters_of_open {e : C × Bool} (h : S.band e.1 = false) :
    S.numLetters e = if S.numEnds e = 0 then 1 else S.numEnds e - 1 := by
  simp [numLetters, S.listLength_open h]

/-- The item at the first point of an edge that starts at an open crossing. -/
def firstItem (e : C × Bool) (h : S.band e.1 = false) : S.SideItem :=
  if h0 : S.numEnds e = 0 then .inr (.inl ⟨e, ⟨0, by simp [S.numLetters_of_open h, h0]⟩⟩)
  else .inl (.inl ⟨e, ⟨0, Nat.pos_of_ne_zero h0⟩⟩)

/-- The first item depends on the edge only. -/
theorem firstItem_congr {e e' : C × Bool} (he : e = e') (h : S.band e.1 = false)
    (h' : S.band e'.1 = false) : S.firstItem e h = S.firstItem e' h' := by
  subst he; rfl

/-- The arc that leaves a point of a face out of that face in the upper sphere. -/
def linkFun : S.SideItem → S.SideItem
  | .inl (.inr v) => .inr (.inr v)
  | .inr (.inr v) => .inl (.inr v)
  | .inl (.inl ⟨e, j⟩) =>
    if hb : S.band e.1 = true then .inr (.inl ⟨e, j.cast (S.numLetters_of_band hb).symm⟩)
    else if hj : (j : ℕ) = 0 then S.firstItem (Frame.flip e) (Bool.not_eq_true _ ▸ hb)
    else .inr (.inl ⟨e, ⟨j - 1, by
      have := j.isLt
      rw [S.numLetters_of_open (eq_false_of_ne_true hb), if_neg (by omega)]
      omega⟩⟩)
  | .inr (.inl ⟨e, i⟩) =>
    if hb : S.band e.1 = true then .inl (.inl ⟨e, i.cast (S.numLetters_of_band hb)⟩)
    else if h0 : S.numEnds e = 0 then S.firstItem (Frame.flip e) (eq_false_of_ne_true hb)
    else .inl (.inl ⟨e, ⟨i + 1, by
      have := i.isLt
      have hl := S.numLetters_of_open (eq_false_of_ne_true hb)
      rw [if_neg h0] at hl
      omega⟩⟩)

/-- Behind a band the link of an endpoint is the letter of the same number. -/
theorem linkFun_inl_of_band {e : C × Bool} (j : Fin (S.numEnds e)) (hb : S.band e.1 = true) :
    S.linkFun (.inl (.inl ⟨e, j⟩)) =
      .inr (.inl ⟨e, j.cast (S.numLetters_of_band hb).symm⟩) :=
  dif_pos hb

/-- Behind a band the link of a letter is the endpoint of the same number. -/
theorem linkFun_inr_of_band {e : C × Bool} (i : Fin (S.numLetters e)) (hb : S.band e.1 = true) :
    S.linkFun (.inr (.inl ⟨e, i⟩)) = .inl (.inl ⟨e, i.cast (S.numLetters_of_band hb)⟩) :=
  dif_pos hb

/-- The first endpoint at an open crossing is linked over it. -/
theorem linkFun_inl_of_zero {e : C × Bool} (j : Fin (S.numEnds e)) (hb : S.band e.1 = false)
    (hj : (j : ℕ) = 0) :
    S.linkFun (.inl (.inl ⟨e, j⟩)) = S.firstItem (Frame.flip e) hb := by
  simp only [linkFun]
  rw [dif_neg (by simp [hb]), dif_pos hj]

/-- A later endpoint at an open crossing is linked to the letter before it. -/
theorem linkFun_inl_of_ne {e : C × Bool} (j : Fin (S.numEnds e)) (hb : S.band e.1 = false)
    (hj : (j : ℕ) ≠ 0) :
    ∃ i : Fin (S.numLetters e), (i : ℕ) + 1 = j ∧
      S.linkFun (.inl (.inl ⟨e, j⟩)) = .inr (.inl ⟨e, i⟩) := by
  refine ⟨⟨j - 1, ?_⟩, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj), ?_⟩
  · have := j.isLt
    rw [S.numLetters_of_open hb, if_neg (by omega)]
    omega
  · simp only [linkFun]
    rw [dif_neg (by simp [hb]), dif_neg hj]

/-- The one letter of an edge without endpoints is linked over its crossing. -/
theorem linkFun_inr_of_empty {e : C × Bool} (i : Fin (S.numLetters e)) (hb : S.band e.1 = false)
    (h0 : S.numEnds e = 0) :
    S.linkFun (.inr (.inl ⟨e, i⟩)) = S.firstItem (Frame.flip e) hb := by
  simp only [linkFun]
  rw [dif_neg (by simp [hb]), dif_pos h0]

/-- Another letter at an open crossing is linked to the endpoint after it. -/
theorem linkFun_inr_of_ne {e : C × Bool} (i : Fin (S.numLetters e)) (hb : S.band e.1 = false)
    (h0 : S.numEnds e ≠ 0) :
    ∃ j : Fin (S.numEnds e), (j : ℕ) = i + 1 ∧
      S.linkFun (.inr (.inl ⟨e, i⟩)) = .inl (.inl ⟨e, j⟩) := by
  refine ⟨⟨i + 1, ?_⟩, rfl, ?_⟩
  · have := i.isLt
    have hl := S.numLetters_of_open hb
    rw [if_neg h0] at hl
    omega
  · simp only [linkFun]
    rw [dif_neg (by simp [hb]), dif_neg h0]

/-- An endpoint of number zero is the first item. -/
theorem firstItem_eq_inl {e : C × Bool} (j : Fin (S.numEnds e)) (hb : S.band e.1 = false)
    (hj : (j : ℕ) = 0) : S.firstItem e hb = .inl (.inl ⟨e, j⟩) := by
  rw [firstItem, dif_neg (fun h => by have := j.isLt; omega)]
  simp [Fin.ext_iff, hj]

/-- The letter of an edge without endpoints is the first item. -/
theorem firstItem_eq_inr {e : C × Bool} (i : Fin (S.numLetters e)) (hb : S.band e.1 = false)
    (h0 : S.numEnds e = 0) : S.firstItem e hb = .inr (.inl ⟨e, i⟩) := by
  have := i.isLt
  have hl := S.numLetters_of_open hb
  rw [if_pos h0] at hl
  rw [firstItem, dif_pos h0]
  simp [Fin.ext_iff]
  omega

/-- The two first items at an open crossing are linked. -/
theorem linkFun_firstItem (e : C × Bool) (h : S.band e.1 = false) :
    S.linkFun (S.firstItem e h) = S.firstItem (Frame.flip e) h := by
  unfold firstItem
  split
  · exact S.linkFun_inr_of_empty _ h (by assumption)
  · exact S.linkFun_inl_of_zero _ h rfl

/-- The two first items at a crossing differ. -/
theorem firstItem_flip_ne (e : C × Bool) (h : S.band e.1 = false) :
    S.firstItem (Frame.flip e) h ≠ S.firstItem e h := by
  unfold firstItem
  split <;> split <;> simp [Prod.ext_iff]

/-- The links are an involution. -/
theorem linkFun_linkFun : ∀ x, S.linkFun (S.linkFun x) = x := by
  have hfirst : ∀ (e : C × Bool) (hb : S.band e.1 = false),
      S.linkFun (S.firstItem (Frame.flip e) hb) = S.firstItem e hb := fun e hb =>
    (S.linkFun_firstItem _ _).trans (S.firstItem_congr (Frame.flip_flip e) _ _)
  rintro ((⟨e, j⟩ | v) | (⟨e, i⟩ | v))
  · cases hb : S.band e.1
    · by_cases hj : (j : ℕ) = 0
      · rw [S.linkFun_inl_of_zero j hb hj, hfirst, S.firstItem_eq_inl j hb hj]
      · obtain ⟨i, hi, h⟩ := S.linkFun_inl_of_ne j hb hj
        obtain ⟨j', hj', h'⟩ := S.linkFun_inr_of_ne i hb (fun h0 => by have := j.isLt; omega)
        rw [h, h', show j' = j from Fin.ext (by omega)]
    · rw [S.linkFun_inl_of_band j hb, S.linkFun_inr_of_band _ hb]
      simp
  · rfl
  · cases hb : S.band e.1
    · by_cases h0 : S.numEnds e = 0
      · rw [S.linkFun_inr_of_empty i hb h0, hfirst, S.firstItem_eq_inr i hb h0]
      · obtain ⟨j, hj, h⟩ := S.linkFun_inr_of_ne i hb h0
        obtain ⟨i', hi', h'⟩ := S.linkFun_inl_of_ne j hb (by omega)
        rw [h, h', show i' = i from Fin.ext (by omega)]
    · rw [S.linkFun_inr_of_band i hb, S.linkFun_inl_of_band _ hb]
      simp
  · rfl

/-- The arcs between the faces in the upper sphere, as a permutation. -/
def link : Equiv.Perm S.SideItem := Function.Involutive.toPerm S.linkFun S.linkFun_linkFun

@[simp] theorem link_apply (x : S.SideItem) : S.link x = S.linkFun x := rfl

/-- No item is linked to itself. -/
theorem link_ne : ∀ x, S.link x ≠ x := by
  rintro ((⟨e, j⟩ | v) | (⟨e, i⟩ | v)) <;> rw [link_apply]
  · cases hb : S.band e.1
    · by_cases hj : (j : ℕ) = 0
      · rw [S.linkFun_inl_of_zero j hb hj, ← S.firstItem_eq_inl j hb hj]
        exact S.firstItem_flip_ne e hb
      · obtain ⟨i, -, h⟩ := S.linkFun_inl_of_ne j hb hj
        simp [h]
    · simp [S.linkFun_inl_of_band j hb]
  · simp [linkFun]
  · cases hb : S.band e.1
    · by_cases h0 : S.numEnds e = 0
      · rw [S.linkFun_inr_of_empty i hb h0, ← S.firstItem_eq_inr i hb h0]
        exact S.firstItem_flip_ne e hb
      · obtain ⟨j, -, h⟩ := S.linkFun_inr_of_ne i hb h0
        simp [h]
    · simp [S.linkFun_inr_of_band i hb]
  · simp [linkFun]

end Marks

namespace State

variable (S : State F)

/-- The chords in the faces of both colours. -/
def chord : Equiv.Perm S.SideItem := Equiv.sumCongr S.faceMate S.holeMate

@[simp] theorem chord_inl (p : S.FaceItem) : S.chord (.inl p) = .inl (S.faceMate p) := rfl

@[simp] theorem chord_inr (q : S.HoleItem) : S.chord (.inr q) = .inr (S.holeMate q) := rfl

/-- The chords are an involution. -/
theorem chord_chord : ∀ x, S.chord (S.chord x) = x := by
  rintro (p | q) <;> simp [S.faceMate_mate, S.holeMate_mate]

/-- No chord joins an item to itself. -/
theorem chord_ne : ∀ x, S.chord x ≠ x := by
  rintro (p | q) <;> simp [S.faceMate_ne, S.holeMate_ne]

/-- The curves in the upper sphere. -/
abbrev TopNode : Type _ :=
  Quotient (Relation.EqvGen.setoid fun a b : S.TopPoint => S.TopStep (.inl a) (.inl b))

/-- The curve through a point of a face. -/
def node (x : S.SideItem) : S.TopNode := ⟦S.itemPoint x⟧

/-- The sides of the curves in the upper sphere. -/
abbrev CurveSide : Type _ := Quotient (Equiv.Perm.SameCycle.setoid (S.link * S.chord))

/-- A chord stays on its curve. -/
theorem node_chord (x : S.SideItem) : S.node (S.chord x) = S.node x := by
  refine Eq.symm (Quotient.sound (.rel _ _ ?_))
  rcases x with p | q
  · exact .inl ⟨p, rfl, rfl⟩
  · exact .inr (.inr ⟨q, rfl, rfl⟩)

/-- The first points of the edges at an open crossing. -/
theorem inl_itemPoint_firstItem (e : C × Bool) (h : S.band e.1 = false) :
    (.inl (S.itemPoint (S.firstItem e h)) : S.Point) = S.firstPoint e := by
  unfold Marks.firstItem Marks.firstPoint
  have hl := S.listLength_open h
  split <;> rename_i h0
  · rw [dif_pos (hl.trans h0)]
    rfl
  · rw [dif_neg (hl.symm ▸ h0)]
    simp [Marks.listPoint, Marks.itemPoint, h]

/-- The first items at an open crossing lie on one curve. -/
theorem node_firstItem_flip (e : C × Bool) (h : S.band e.1 = false) :
    S.node (S.firstItem (Frame.flip e) h) = S.node (S.firstItem e h) := by
  have key := S.inl_itemPoint_firstItem
  obtain ⟨c, b⟩ := e
  have : S.node (S.firstItem (c, false) h) = S.node (S.firstItem (c, true) h) := by
    refine Quotient.sound (.rel _ _ (.inr (.inl ?_)))
    rw [key (c, false) h, key (c, true) h]
    exact .across c h
  cases b <;> simp [Frame.flip_apply, this]

/-- A link stays on its curve. -/
theorem node_link (x : S.SideItem) : S.node (S.link x) = S.node x := by
  have key : ∀ (l : S.Letter) (p : S.Endpoint) (hl : (l.2 : ℕ) + 1 < S.listLength l.1),
      S.listPoint l.1 ⟨l.2 + 1, hl⟩ = .inl (.inl (.inl p)) →
        S.node (.inr (.inl l)) = S.node (.inl (.inl p)) := fun l p hl h =>
    Quotient.sound (.rel _ _ (.inr (.inl (h ▸ Marks.TopLink.rung l hl))))
  have hleft : ∀ p, S.node (S.link (.inl p)) = S.node (.inl p) := by
    rintro (⟨e, j⟩ | v) <;> rw [Marks.link_apply]
    · cases hb : S.band e.1
      · by_cases hj : (j : ℕ) = 0
        · rw [S.linkFun_inl_of_zero j hb hj, ← S.firstItem_eq_inl j hb hj]
          exact S.node_firstItem_flip e hb
        · obtain ⟨i, hi, h⟩ := S.linkFun_inl_of_ne j hb hj
          rw [h]
          refine key ⟨e, i⟩ ⟨e, j⟩ (by rw [S.listLength_open hb]; simp only; omega) ?_
          simp [Marks.listPoint, hb, hi]
      · rw [S.linkFun_inl_of_band j hb]
        refine key ⟨e, _⟩ ⟨e, j⟩ (by simp [Marks.listLength, hb]; omega) ?_
        simp [Marks.listPoint, hb]
    · rfl
  rcases x with p | (⟨e, i⟩ | v)
  · exact hleft p
  · rcases h : S.link (.inr (.inl ⟨e, i⟩)) with p | q
    · rw [← hleft p, ← h, Marks.link_apply, Marks.link_apply, S.linkFun_linkFun]
    · cases hb : S.band e.1
      · by_cases h0 : S.numEnds e = 0
        · rw [← h, Marks.link_apply, S.linkFun_inr_of_empty i hb h0,
            ← S.firstItem_eq_inr i hb h0]
          exact S.node_firstItem_flip e hb
        · obtain ⟨j, -, h'⟩ := S.linkFun_inr_of_ne i hb h0
          simp [h'] at h
      · simp [S.linkFun_inr_of_band i hb] at h
  · rfl

/-- Every curve passes a point of a face. -/
theorem node_surjective : Function.Surjective S.node := by
  intro γ
  induction γ using Quotient.inductionOn with | _ a => ?_
  rcases a with p | l
  · exact ⟨.inl p, rfl⟩
  · exact ⟨.inr (.inl l), rfl⟩

/-- Two points of faces lie on one curve when chords and arcs join them. -/
theorem node_eq_iff {x y : S.SideItem} :
    S.node x = S.node y ↔ generatedSetoid S.chord S.link x y := by
  constructor
  · let g : S.TopPoint → S.SideItem := Sum.elim .inl fun l => .inr (.inl l)
    have hg : ∀ z, generatedSetoid S.chord S.link (g (S.itemPoint z)) z := by
      rintro (p | (l | v))
      · exact .refl _
      · exact .refl _
      · exact .rel _ _ (.inr rfl)
    have hmap : (Relation.EqvGen.setoid fun a b : S.TopPoint => S.TopStep (.inl a) (.inl b)) ≤
        (generatedSetoid S.chord S.link).comap g := by
      refine Setoid.eqvGen_le fun a b h => ?_
      rcases h with ⟨p, hp, hq⟩ | h | ⟨q, hp, hq⟩
      · obtain rfl := Sum.inl_injective hp
        obtain rfl := Sum.inl_injective hq
        exact .rel _ _ (.inl rfl)
      · generalize ha : (Sum.inl a : S.Point) = a', hb : (Sum.inl b : S.Point) = b' at h
        cases h with
        | rung l hl =>
          obtain rfl := Sum.inl_injective ha
          obtain ⟨e, i⟩ := l
          refine .rel _ _ (.inr ?_)
          simp only [g, Sum.elim_inr, Marks.link_apply]
          cases hbd : S.band e.1
          · obtain ⟨j, hj, h⟩ := S.linkFun_inr_of_ne i hbd (by
              have := hl; rw [S.listLength_open hbd] at this; omega)
            simp [Marks.listPoint, hbd] at hb
            subst hb
            rw [h]
            simp [Fin.ext_iff, hj]
          · simp [Marks.listPoint, hbd] at hb
            subst hb
            rw [S.linkFun_inr_of_band i hbd]
            simp [Fin.ext_iff]
        | across c hc =>
          rw [← S.inl_itemPoint_firstItem (c, false) hc] at ha
          rw [← S.inl_itemPoint_firstItem (c, true) hc] at hb
          obtain rfl := Sum.inl_injective ha
          obtain rfl := Sum.inl_injective hb
          refine .trans _ _ _ (hg _) (.trans _ _ _ (.rel _ _ (.inr ?_)) (.symm _ _ (hg _)))
          exact S.linkFun_firstItem (c, false) hc
      · obtain rfl := Sum.inl_injective hp
        obtain rfl := Sum.inl_injective hq
        exact .trans _ _ _ (hg (.inr q)) (.trans _ _ _ (.rel _ _ (.inl rfl))
          (.symm _ _ (hg (.inr (S.holeMate q)))))
    intro h
    exact .trans _ _ _ (.symm _ _ (hg x)) (.trans _ _ _ (hmap (Quotient.exact h)) (hg y))
  · intro h
    exact Setoid.eqvGen_le (s := Setoid.ker S.node) (by
      rintro z w (rfl | rfl)
      · exact (S.node_chord z).symm
      · exact (S.node_link z).symm) h

/-- Each curve in the upper sphere has two sides. -/
theorem card_curveSide : Nat.card S.CurveSide = 2 * Nat.card S.TopNode := by
  rw [card_sameCycle_mul S.chord_chord S.linkFun_linkFun S.chord_ne S.link_ne]
  congr 1
  refine Nat.card_eq_of_bijective
    (Quotient.lift S.node fun _ _ h => S.node_eq_iff.2 h) ⟨?_, ?_⟩
  · intro p q h
    induction p, q using Quotient.inductionOn₂ with | _ x y => ?_
    exact Quotient.sound (S.node_eq_iff.1 h)
  · intro γ
    obtain ⟨x, rfl⟩ := S.node_surjective γ
    exact ⟨⟦x⟧, rfl⟩

/-- The two sides of the curve through a point. -/
theorem curveSide_eq_or {x y : S.SideItem} (h : S.node x = S.node y) :
    (⟦x⟧ : S.CurveSide) = ⟦y⟧ ∨ (⟦S.chord x⟧ : S.CurveSide) = ⟦y⟧ :=
  (sameCycle_or_apply S.chord_chord S.linkFun_linkFun (S.node_eq_iff.1 h)).imp
    (fun h => Quotient.sound h) fun h => Quotient.sound h

end State

end Canon.Flyping
