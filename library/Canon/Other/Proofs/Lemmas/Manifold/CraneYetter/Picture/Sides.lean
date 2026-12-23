import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Places
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.JoinShadow
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# The coordinates along a side of the picture

A side rises from its block along its leg and goes on over the arch of its pair and down the leg
of the other side of the pair. With the two coordinates of its disc this gives coordinates on an
open piece of space, in which the leg is straight. Two sides meet only in the part of their arch,
where the coordinates of the one are those of the other reflected.

## Main definitions

* `Canon.CraneYetter.sideCurve`, `Canon.CraneYetter.sideDomain`: the coordinates and their domain.

## Main results

* `Canon.CraneYetter.sideCurve_meet`: how two sides meet;
* `Canon.CraneYetter.isOpenEmbedding_sideCurve`.
-/

open Set Real Topology

noncomputable section

namespace Canon.CraneYetter

open ChainMail

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {β : Type*} [DecidableEq β] (L L' : List β)

/-- The direction in which the parameter of an arch grows along a side: towards the other side. -/
def archSign (x : β) : ℝ := if L'.idxOf x % 2 = 0 then 1 else -1

/-- The point of a side at the length `p 1` of the way with the disc coordinates `(p 0, p 2)`. -/
def sideCurve (x : β) (p : E) : E :=
  if p 1 ≤ stepStart L'.length then rowLeg L L' x (p 1) (p 0) (p 2)
  else archPoint (archCentre (L'.idxOf x)) (archHeight L') (archRadius (L'.idxOf x) (p 0)) (p 2)
    (archSign L' x * ((p 1 - archHeight L') / archRadius (L'.idxOf x) (p 0)))

/-- The domain of the coordinates along a side. -/
def sideDomain : Set E :=
  {p | |p 0| < 1 / 8 ∧ p 1 < 2 * archHeight L' - stepStart L'.length ∧ |p 2| < 1 / 8}

omit [DecidableEq β] in
theorem isOpen_sideDomain : IsOpen (sideDomain L') := by
  have h : ∀ i, Continuous fun p : E => p i := fun i => PiLp.continuous_apply 2 _ i
  exact (isOpen_lt (h 0).abs continuous_const).inter
    ((isOpen_lt (h 1) continuous_const).inter (isOpen_lt (h 2).abs continuous_const))

variable {L L'}

theorem abs_archSign (x : β) : |archSign L' x| = 1 := by
  unfold archSign
  split_ifs <;> simp

/-- Above the sorting a side is above the last step until it is down at it again. -/
theorem stepStart_lt_sideCurve (x : β) {p : E} (hp : p ∈ sideDomain L')
    (hs : stepStart L'.length < p 1) : stepStart L'.length < sideCurve L L' x p 1 := by
  obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf x) hp.1.le
  set r := archRadius (L'.idxOf x) (p 0) with hr
  set t := archSign L' x * ((p 1 - archHeight L') / r) with ht
  have hrt : |r * t| = |p 1 - archHeight L'| := by
    rw [ht, mul_left_comm, abs_mul, abs_archSign, one_mul, mul_div_cancel₀ _ (by linarith)]
  have hH : archHeight L' = stepStart L'.length + 16 := rfl
  have hlt : |r * t| < 16 := by
    rw [hrt, abs_lt]
    have := hp.2.1
    constructor <;> linarith
  rw [sideCurve, if_neg (not_le.2 hs), ← hr, ← ht]
  simp only [archPoint, Matrix.cons_val_one, Matrix.cons_val_zero]
  obtain ⟨l0, l1⟩ := abs_lt.1 hlt
  rcases le_or_gt t (-1) with h | h
  · rw [archRise_of_le_neg_one h]
    linarith
  rcases le_or_gt 1 t with h' | h'
  · rw [archRise_of_one_le h']
    linarith
  · have := mul_lt_mul_of_pos_left (neg_one_lt_archRise (abs_lt.2 ⟨h, h'⟩))
      (show 0 < r by linarith)
    linarith

/-- Below the sorting ends a side is its leg, and so at that height. -/
theorem sideCurve_of_le (x : β) {p : E} (hs : p 1 ≤ stepStart L'.length) :
    sideCurve L L' x p = rowLeg L L' x (p 1) (p 0) (p 2) :=
  if_pos hs

/-- **How two sides meet.** Either it is one side at one point, or two sides of one pair at
reflected points. -/
theorem sideCurve_meet (hp : L.Perm L') (hn : L'.Nodup) {x y : β} (hx : x ∈ L) (hy : y ∈ L)
    {p q : E} (hpd : p ∈ sideDomain L') (hqd : q ∈ sideDomain L')
    (e : sideCurve L L' x p = sideCurve L L' y q) :
    (x = y ∧ p = q) ∨ (x ≠ y ∧ L'.idxOf x / 2 = L'.idxOf y / 2 ∧ stepStart L'.length < p 1 ∧
      stepStart L'.length < q 1 ∧ q 0 = -p 0 ∧ q 1 = 2 * archHeight L' - p 1 ∧ q 2 = p 2) := by
  have e1 := congrArg (fun a : E => a 1) e
  rcases le_or_gt (p 1) (stepStart L'.length) with hs | hs
  · rcases le_or_gt (q 1) (stepStart L'.length) with hs' | hs'
    · rw [sideCurve_of_le x hs, sideCurve_of_le y hs'] at e
      obtain ⟨rfl, e1, e0, e2⟩ :=
        rowLeg_inj hp hn hx hy hpd.1.le hqd.1.le hpd.2.2.le hqd.2.2.le e
      exact .inl ⟨rfl, PiLp.ext fun i => by fin_cases i <;> assumption⟩
    · have := stepStart_lt_sideCurve (L := L) y hqd hs'
      simp only [sideCurve_of_le x hs, rowLeg_apply_one] at e1
      linarith
  rcases le_or_gt (q 1) (stepStart L'.length) with hs' | hs'
  · have := stepStart_lt_sideCurve (L := L) x hpd hs
    simp only [sideCurve_of_le y hs', rowLeg_apply_one] at e1
    linarith
  rw [sideCurve, sideCurve, if_neg (not_le.2 hs), if_neg (not_le.2 hs')] at e
  obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf x) hpd.1.le
  obtain ⟨s0, s1⟩ := archRadius_mem (L'.idxOf y) hqd.1.le
  have hhalf : L'.idxOf x / 2 = L'.idxOf y / 2 := by
    have a := abs_le.1 (abs_archPoint_sub_le (archCentre (L'.idxOf x)) (archHeight L')
      (show 0 ≤ archRadius (L'.idxOf x) (p 0) by linarith) (p 2)
      (archSign L' x * ((p 1 - archHeight L') / archRadius (L'.idxOf x) (p 0))))
    have b := abs_le.1 (abs_archPoint_sub_le (archCentre (L'.idxOf y)) (archHeight L')
      (show 0 ≤ archRadius (L'.idxOf y) (q 0) by linarith) (q 2)
      (archSign L' y * ((q 1 - archHeight L') / archRadius (L'.idxOf y) (q 0))))
    rw [e] at a
    simp only [archCentre] at a b
    rcases lt_trichotomy (L'.idxOf x / 2) (L'.idxOf y / 2) with c | c | c
    · have : ((L'.idxOf x / 2 : ℕ) : ℝ) + 1 ≤ (L'.idxOf y / 2 : ℕ) := by exact_mod_cast c
      linarith
    · exact c
    · have : ((L'.idxOf y / 2 : ℕ) : ℝ) + 1 ≤ (L'.idxOf x / 2 : ℕ) := by exact_mod_cast c
      linarith
  rw [show archCentre (L'.idxOf y) = archCentre (L'.idxOf x) by simp only [archCentre, hhalf]] at e
  obtain ⟨er, ev, et⟩ := archPoint_inj (by linarith) (by linarith) e
  rw [← er] at et
  have hne : archRadius (L'.idxOf x) (p 0) ≠ 0 := by linarith
  by_cases hxy : x = y
  · subst hxy
    refine .inl ⟨rfl, PiLp.ext fun i => ?_⟩
    have h0 : p 0 = q 0 := by
      revert er
      unfold archRadius
      split_ifs <;> intro er <;> linarith
    have h1 := mul_left_cancel₀ (by simp [← abs_pos, abs_archSign]) et
    rw [div_left_inj' hne, sub_left_inj] at h1
    fin_cases i <;> assumption
  have hidx : L'.idxOf x ≠ L'.idxOf y := fun h =>
    hxy ((List.idxOf_inj (hp.mem_iff.1 hx)).1 h)
  refine .inr ⟨hxy, hhalf, hs, hs', ?_, ?_, ev.symm⟩
  · revert er
    unfold archRadius
    split_ifs <;> intro er <;> first | linarith | omega
  · revert et
    unfold archSign
    split_ifs <;> intro et <;> first
      | omega
      | (simp only [neg_mul, one_mul, ← neg_div] at et
         rw [div_left_inj' hne] at et
         linarith)

/-- Along a side the coordinates change continuously. -/
theorem continuousOn_sideCurve (hp : L.Perm L') (x : β) :
    ContinuousOn (sideCurve L L' x) (sideDomain L') := by
  unfold sideCurve
  refine ContinuousOn.if (fun p hp' => ?_) ?_ ?_
  · have hs : p 1 = stepStart L'.length :=
      frontier_le_subset_eq (f := fun a : E => a 1) (by fun_prop) continuous_const hp'.2
    obtain ⟨r0, r1⟩ := archRadius_mem (L'.idxOf x) hp'.1.1.le
    have hr : archRadius (L'.idxOf x) (p 0) ≠ 0 := by linarith
    have hH : archHeight L' = stepStart L'.length + 16 := rfl
    rw [rowLeg_eq_legPoint x (by rw [hs]; exact twentyFive_le_stepStart _)]
    unfold archSign
    by_cases he : L'.idxOf x % 2 = 0
    · rw [legPoint_eq_archPoint_left hp he hp'.1.1.le hs.ge (by linarith), if_pos he, one_mul,
        ← neg_div, neg_sub]
    · have hh : archHeight L' - archRadius (L'.idxOf x) (p 0) *
          ((archHeight L' - p 1) / archRadius (L'.idxOf x) (p 0)) = p 1 := by
        rw [mul_div_cancel₀ _ hr, sub_sub_cancel]
      have key := legPoint_eq_archPoint_right hp he
        (t := (archHeight L' - p 1) / archRadius (L'.idxOf x) (p 0)) (u := p 0) (v := p 2)
        (by rw [one_le_div (by linarith)]; linarith) (by rw [hh]; exact hs.ge)
      rw [hh] at key
      rw [key, if_neg he, neg_one_mul, ← neg_div, neg_sub]
  · have h1 := (contDiff_legLift (L := L) (L' := L') x).continuous
    have h2 := fun k => (contDiff_slideShare k).continuous
    unfold rowLeg
    fun_prop
  · have h1 := contDiff_archTurn.continuous
    have h2 := contDiff_archRise.continuous
    have hr : ∀ p ∈ sideDomain L' ∩ closure {a : E | ¬a 1 ≤ stepStart L'.length},
        archRadius (L'.idxOf x) (p 0) ≠ 0 := fun p hp' => by
      linarith [(archRadius_mem (L'.idxOf x) hp'.1.1.le).1]
    have hc : Continuous (archRadius (L'.idxOf x)) := by
      unfold archRadius
      split_ifs <;> fun_prop
    unfold archPoint
    fun_prop (disch := assumption)

/-- The coordinates along a side are an open embedding. -/
theorem isOpenEmbedding_sideCurve (hp : L.Perm L') (hn : L'.Nodup) {x : β} (hx : x ∈ L) :
    IsOpenEmbedding ((sideDomain L').domRestrict (sideCurve L L' x)) := by
  have hc := continuousOn_sideCurve hp x
  have hinj : InjOn (sideCurve L L' x) (sideDomain L') := fun p hpd q hqd e => by
    obtain ⟨-, h⟩ | ⟨h, -⟩ := sideCurve_meet hp hn hx hx hpd hqd e
    · exact h
    · exact absurd rfl h
  refine .of_continuous_injective_isOpenMap hc.domRestrict hinj.injective fun U hU => ?_
  rw [domRestrict_eq, image_comp]
  exact isOpen_image_of_continuousOn_injOn ((isOpen_sideDomain L').isOpenMap_subtype_val U hU)
    (hc.mono (Subtype.coe_image_subset _ U)) (hinj.mono (Subtype.coe_image_subset _ U))

end Canon.CraneYetter

end
