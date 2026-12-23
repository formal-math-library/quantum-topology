/-
A height on the spheres of the cells from the sides of their circles.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CurveSides
import Canon.Lemmas.NormalSurfaces.Knottedness.HeightPattern

/-!
# The height of circles

On the sphere of each cell the circles of a pattern have one side each away from a base gap. The
number of these sides at a gap is a height, zero at the base, that is kept along arcs and across
edges and changes by one at a point. Its low gaps in a cell are connected: a component without
the base would lie inside one of the circles round it, and just outside that circle is lower.

## Main definitions

* `PatternedComplex.Pattern.IsLowStep`: a step between gaps not above a value.
* `PatternedComplex.Pattern.IsCircleLabelling`: labels of the circles from base gaps.

## Main results

* `PatternedComplex.Pattern.exists_circleHeight`: the height.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern}

/-- A side is one seen from both ends of an edge. -/
theorem IsSideLabel.apply_reverseGap {S : Point P.count → Prop} {ℓ : Place P.count → ZMod 2}
    (h : P.IsSideLabel S ℓ) (x : Place P.count) :
    ℓ (P.reverseGap C.flip P.count_flip x) = ℓ x := by
  by_cases hx : x.2.1 = 0
  · have e : P.reverseGap C.flip P.count_flip x = ⟨C.flip x.1, Fin.last _⟩ :=
      Place.ext_val rfl (by simp [reverseGap, hx, P.count_flip])
    rw [e, h.flip_tail]
    exact congrArg ℓ (Place.ext_val rfl hx.symm)
  · let q : Point P.count := ⟨x.1, ⟨x.2.1 - 1, by have := x.2.2; omega⟩⟩
    have hq : x = q.place := Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero hx).symm
    have e : P.reverseGap C.flip P.count_flip x = P.gapBefore (P.flipPoint q) := by
      refine Place.ext_val (P.fst_flipPoint q).symm ?_
      have := x.2.2
      simp only [reverseGap, gapBefore, Fin.val_castSucc, val_flipPoint, q]
      omega
    rw [e, h.flip q, ← hq]

variable (P)

/-- A step between gaps not above a value: across an edge, along the rim of a face or along the rim
of a region. -/
def IsLowStep (g : Place P.count → ℤ) (k : ℤ) (a b : Place P.count) : Prop :=
  g a ≤ k ∧ g b ≤ k ∧
    (b = P.reverseGap C.flip P.count_flip a ∨ b = P.nextGap a ∨ b = succPlace P.count a)

/-- Labels of the circles seen from a base gap of each cell: zero there, kept at corners, along
arcs and across edges and at the points of other circles, and changed at the circle's own points. -/
structure IsCircleLabelling (base : Fin C.size → Place P.count)
    (lab : Quotient (circleSetoid P.arc P.flipPoint) → Place P.count → ZMod 2) : Prop where
  /-- The base gap lies in the cell. -/
  cell_base : ∀ d, C.cellSetoid d (base d).1
  /-- It depends on the cell alone. -/
  base_eq : ∀ {d e}, C.cellSetoid d e → base e = base d
  /-- Each label is zero at the base gaps. -/
  apply_base : ∀ c d, lab c (base d) = 0
  /-- Labels are kept at corners. -/
  corner : ∀ c d, lab c ⟨C.next d, 0⟩ = lab c ⟨d, Fin.last _⟩
  /-- Labels are kept across edges. -/
  rev : ∀ c x, lab c (P.reverseGap C.flip P.count_flip x) = lab c x
  /-- Labels are kept along arcs. -/
  arc : ∀ c p, lab c (P.arc p).place = lab c p.before
  /-- A label is kept at the points of other circles. -/
  pass : ∀ c (p : Point P.count), (⟦p⟧ : Quotient (circleSetoid P.arc P.flipPoint)) ≠ c →
    lab c p.place = lab c p.before
  /-- A label changes at the points of its own circle. -/
  cross : ∀ p : Point P.count, lab ⟦p⟧ p.place = lab ⟦p⟧ p.before + 1

/-- The sides of the circles, taken from base gaps, label them. -/
theorem exists_isCircleLabelling (hC : C.IsSpherical) :
    ∃ base lab, P.IsCircleLabelling base lab := by
  classical
  have harcC : ∀ q, (⟦P.arc q⟧ : Quotient (circleSetoid P.arc P.flipPoint)) = ⟦q⟧ := fun q =>
    Quotient.sound (Setoid.symm' _ (circleSetoid_left _ _ q))
  have hflipC : ∀ q, (⟦P.flipPoint q⟧ : Quotient (circleSetoid P.arc P.flipPoint)) = ⟦q⟧ := fun q =>
    Quotient.sound (Setoid.symm' _ (circleSetoid_right _ _ q))
  choose ℓ hℓ using fun c : Quotient (circleSetoid P.arc P.flipPoint) => P.exists_isSideLabel hC
    (S := fun q => (⟦q⟧ : Quotient (circleSetoid P.arc P.flipPoint)) = c) (fun q => by rw [harcC])
    fun q => by rw [hflipC]
  let base : Fin C.size → Place P.count := fun d => ⟨(⟦d⟧ : Quotient C.cellSetoid).out, 0⟩
  have hbase : ∀ d, C.cellSetoid d (base d).1 := fun d =>
    Setoid.symm' _ (Quotient.mk_out (s := C.cellSetoid) d)
  have base_eq : ∀ {d e}, C.cellSetoid d e → base e = base d := fun h =>
    congrArg (fun q : Quotient C.cellSetoid => (⟨q.out, 0⟩ : Place P.count))
      (Quotient.sound h).symm
  have hflipd : ∀ d, C.cellSetoid d (C.flip d) := circleSetoid_right C.rot C.flip
  have hnext : ∀ d, C.cellSetoid d (C.next d) := fun d =>
    Setoid.trans' _ (hflipd d) (circleSetoid_left C.rot C.flip (C.flip d))
  have hregion : ∀ {d e}, C.SameRegion d e → C.cellSetoid d e := fun {d e} h => by
    obtain ⟨n, -, rfl⟩ := exists_iterate_next_eq h
    clear h
    induction n with
    | zero => exact Setoid.refl' _ d
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Setoid.trans' _ ih (hnext _)
  let lab : Quotient (circleSetoid P.arc P.flipPoint) → Place P.count → ZMod 2 := fun c x =>
    ℓ c x + ℓ c (base x.1)
  have hcorner : ∀ c d, lab c ⟨C.next d, 0⟩ = lab c ⟨d, Fin.last _⟩ := fun c d => by
    show ℓ c _ + ℓ c (base (C.next d)) = ℓ c _ + ℓ c (base d)
    rw [(hℓ c).corner, base_eq (hnext d)]
  have hrev : ∀ c x, lab c (P.reverseGap C.flip P.count_flip x) = lab c x := fun c x => by
    show ℓ c _ + ℓ c (base (C.flip x.1)) = ℓ c x + ℓ c (base x.1)
    rw [(hℓ c).apply_reverseGap, base_eq (hflipd x.1)]
  have harc : ∀ c p, lab c (P.arc p).place = lab c p.before := fun c p => by
    show ℓ c _ + ℓ c (base (P.arc p).1) = ℓ c p.before + ℓ c (base p.1)
    rw [(hℓ c).arc, base_eq (hregion (P.sameRegion_arc p))]
    rfl
  have hpass : ∀ c (p : Point P.count), (⟦p⟧ : Quotient (circleSetoid P.arc P.flipPoint)) ≠ c →
      lab c p.place = lab c p.before :=
    fun c p hp => by
      simp only [lab, (hℓ c).pass p hp]
      rfl
  have hcross : ∀ p : Point P.count, lab ⟦p⟧ p.place = lab ⟦p⟧ p.before + 1 := fun p => by
    simp only [lab, (hℓ ⟦p⟧).cross p rfl]
    exact add_right_comm _ _ _
  exact ⟨base, lab,
    { cell_base := hbase
      base_eq := base_eq
      apply_base := fun c d => by
        show ℓ c _ + ℓ c (base (base d).1) = 0
        rw [base_eq (hbase d), CharTwo.add_self_eq_zero]
      corner := hcorner
      rev := hrev
      arc := harc
      pass := hpass
      cross := hcross }⟩

variable {P} in
/-- A set of gaps kept at corners, across edges and along arcs that holds a gap and not the base
of its cell is left at a point of a circle with the gap on its far side. -/
theorem IsCircleLabelling.exists_jump {base : Fin C.size → Place P.count}
    {lab : Quotient (circleSetoid P.arc P.flipPoint) → Place P.count → ZMod 2}
    (h : P.IsCircleLabelling base lab) {χ : Place P.count → ZMod 2}
    (χrev : ∀ a, χ (P.reverseGap C.flip P.count_flip a) = χ a)
    (χcorner : ∀ d, χ ⟨C.next d, 0⟩ = χ ⟨d, Fin.last _⟩)
    (χarc : ∀ p, χ (P.arc p).place = χ p.before) {z : Place P.count} (hz : χ z = 1)
    (hz0 : χ (base z.1) = 0) :
    ∃ p : Point P.count, lab ⟦p⟧ z = 1 ∧
      ∀ q : Point P.count, (⟦q⟧ : Quotient (circleSetoid P.arc P.flipPoint)) = ⟦p⟧ →
        χ q.place + χ q.before = 1 := by
  classical
  have : Fintype (Quotient (circleSetoid P.arc P.flipPoint)) := Fintype.ofFinite _
  let jump : Point P.count → ZMod 2 := fun p => χ p.place + χ p.before
  have jarc : ∀ p, jump (P.arc p) = jump p := fun p => by
    have e := χarc (P.arc p)
    rw [P.arc_arc] at e
    simp only [jump, χarc, ← e]
    exact add_comm _ _
  have χflip : ∀ q, χ (P.flipPoint q).before = χ q.place := fun q => by
    rw [← χrev q.place]
    refine congrArg χ (Place.ext_val (P.fst_flipPoint q) ?_)
    have := q.2.2
    simp only [reverseGap, Point.before, Point.place, Fin.val_castSucc, Fin.val_succ,
      val_flipPoint]
    omega
  have jflip : ∀ p, jump (P.flipPoint p) = jump p := fun p => by
    have e := χflip (P.flipPoint p)
    rw [P.flipPoint_flipPoint] at e
    simp only [jump, χflip, ← e]
    exact add_comm _ _
  let J : Quotient (circleSetoid P.arc P.flipPoint) → ZMod 2 := Quotient.lift jump fun a b hab =>
    circleSetoid_le (r := Setoid.ker jump) (fun q => (jarc q).symm) (fun q => (jflip q).symm) hab
  let f : Place P.count → ZMod 2 := fun a => χ a + ∑ c, J c * lab c a
  have hf_point : ∀ p : Point P.count, f p.place = f p.before := fun p => by
    let cp : Quotient (circleSetoid P.arc P.flipPoint) := ⟦p⟧
    have hrest : ∑ c ∈ Finset.univ.erase cp, J c * lab c p.place =
        ∑ c ∈ Finset.univ.erase cp, J c * lab c p.before :=
      Finset.sum_congr rfl fun c hc => by rw [h.pass c p fun e => (Finset.mem_erase.1 hc).1 e.symm]
    simp only [f, ← Finset.add_sum_erase _ _ (Finset.mem_univ cp), hrest, cp, h.cross]
    show χ p.place + ((χ p.place + χ p.before) * _ + _) = χ p.before + ((χ p.place + _) * _ + _)
    generalize χ p.place = a, χ p.before = b, lab ⟦p⟧ p.before = u
    generalize ∑ c ∈ Finset.univ.erase cp, J c * lab c p.before = s
    revert a b u s
    decide
  have hf_dart : ∀ d (i : Fin (P.count d + 1)), f ⟨d, i⟩ = f ⟨d, 0⟩ := fun d i => by
    obtain ⟨n, hn⟩ := i
    induction n with
    | zero => rfl
    | succ n ih => exact (hf_point ⟨d, ⟨n, Nat.lt_of_succ_lt_succ hn⟩⟩).trans (ih _)
  have hf_next : ∀ d, f ⟨C.next d, 0⟩ = f ⟨d, 0⟩ := fun d => by
    rw [← hf_dart d (Fin.last _)]
    simp only [f, h.corner, χcorner]
  have hf_flip : ∀ d, f ⟨C.flip d, 0⟩ = f ⟨d, 0⟩ := fun d => by
    have : f (P.reverseGap C.flip P.count_flip ⟨d, 0⟩) = f ⟨d, 0⟩ := by simp only [f, h.rev, χrev]
    exact (hf_dart _ _).symm.trans this
  have hf_cell : ∀ d e, C.cellSetoid d e → f ⟨e, 0⟩ = f ⟨d, 0⟩ := fun d e hde =>
    (circleSetoid_le (r := Setoid.ker fun a => f ⟨a, 0⟩) (fun a => by
        show f ⟨a, 0⟩ = f ⟨C.rot a, 0⟩
        rw [← C.next_flip, hf_next, hf_flip])
      (fun a => (hf_flip a).symm) hde).symm
  have hbase0 : f (base z.1) = 0 := by
    simp only [f, h.apply_base, mul_zero, Finset.sum_const_zero, add_zero, hz0]
  have hfz : f z = 0 := (hf_dart z.1 z.2).trans ((hf_cell _ _ (h.cell_base z.1)).symm.trans
    ((hf_dart _ (base z.1).2).symm.trans hbase0))
  have hsum : ∑ c, J c * lab c z = 1 := by
    simp only [f, hz] at hfz
    exact (CharTwo.add_eq_zero.1 hfz).symm
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  induction c using Quotient.ind with
  | _ p =>
  have hJ : jump p = 1 := ((show ∀ u : ZMod 2, u ≠ 0 → u = 1 by decide) _ (left_ne_zero_of_mul hc))
  exact ⟨p, (show ∀ u : ZMod 2, u ≠ 0 → u = 1 by decide) _ (right_ne_zero_of_mul hc),
    fun q hq => hJ ▸ congrArg J hq⟩

variable {P} in
/-- In a height of labelled circles each low gap is joined to the base of its cell by low steps. -/
theorem IsCircleLabelling.isLowStep_base {base : Fin C.size → Place P.count}
    {lab : Quotient (circleSetoid P.arc P.flipPoint) → Place P.count → ZMod 2}
    (h : P.IsCircleLabelling base lab) {g : Place P.count → ℤ}
    (gcorner : ∀ d, g ⟨C.next d, 0⟩ = g ⟨d, Fin.last _⟩)
    (grev : ∀ x, g (P.reverseGap C.flip P.count_flip x) = g x)
    (garc : ∀ p, g (P.arc p).place = g p.before)
    (htwo : ∀ p : Point P.count,
      g p.place - (lab ⟦p⟧ p.place).val = g p.before - (lab ⟦p⟧ p.before).val)
    {k : ℤ} {z : Place P.count} (hz : g z ≤ k) :
    Relation.EqvGen (P.IsLowStep g k) z (base z.1) := by
  classical
  by_contra hne
  let R : Setoid (Place P.count) := Relation.EqvGen.setoid (P.IsLowStep g k)
  have hlow : ∀ {a b}, R a b → (g a ≤ k ↔ g b ≤ k) := fun h => by
    induction h with
    | rel a b hab => exact iff_of_true hab.1 hab.2.1
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  -- the indicator of the component
  let χ : Place P.count → ZMod 2 := fun a => if R z a then 1 else 0
  have hlink : ∀ a b, g a = g b →
      (b = P.reverseGap C.flip P.count_flip a ∨ b = P.nextGap a ∨ b = succPlace P.count a) →
        χ b = χ a := fun a b hab hs => by
    have hiff : R z b ↔ R z a := by
      constructor <;> intro h
      · have := (hlow h).1 hz
        exact Setoid.trans' R h (.symm _ _ (.rel _ _ ⟨hab ▸ this, this, hs⟩))
      · have := (hlow h).1 hz
        exact Setoid.trans' R h (.rel _ _ ⟨this, hab ▸ this, hs⟩)
    simp only [χ, hiff]
  have χrev : ∀ a, χ (P.reverseGap C.flip P.count_flip a) = χ a := fun a =>
    hlink _ _ (grev a).symm (.inl rfl)
  have χcorner : ∀ d, χ ⟨C.next d, 0⟩ = χ ⟨d, Fin.last _⟩ := fun d =>
    hlink _ _ (gcorner d).symm (.inr (.inr (by simp [succPlace])))
  have χarc : ∀ p, χ (P.arc p).place = χ p.before := fun p =>
    hlink _ _ (garc p).symm (.inr (.inl (by
      rw [nextGap, dif_pos (show p.before.2.1 < P.count p.before.1 from p.2.2)]
      rfl)))
  obtain ⟨p, hL, hjump⟩ :=
    h.exists_jump χrev χcorner χarc (if_pos (Setoid.refl' R z)) (if_neg hne)
  have hJ : χ p.place + χ p.before = 1 := hjump p rfl
  have hone : ∀ u : ZMod 2, (u = 1 ∧ u + 1 = 0) ∨ (u = 0 ∧ u + 1 = 1) := by decide
  have hval : (1 : ZMod 2).val = 1 ∧ (0 : ZMod 2).val = 0 := ⟨rfl, rfl⟩
  -- every side is one on the component, save where it is left
  have hkeep : ∀ {a b}, R a b → R z a → lab ⟦p⟧ a = lab ⟦p⟧ b := fun hR => by
    induction hR with
    | rel a b hab =>
      intro hza
      have hzb : R z b := Setoid.trans' R hza (.rel _ _ hab)
      rcases hab.2.2 with rfl | rfl | e
      · exact (h.rev _ a).symm
      · rw [nextGap]
        split
        · next hlt => exact (h.arc _ ⟨a.1, ⟨a.2.1, hlt⟩⟩).symm
        · next hlt =>
          rw [h.corner]
          refine congrArg _ (Place.ext_val rfl ?_)
          have := a.2.2
          simp only [Fin.val_last]
          omega
      · rcases succPlace_eq_corner_or_place a with ⟨ha, hs⟩ | ⟨q, rfl, hs⟩
        · rw [e, hs, h.corner, ← ha]
        · rw [e, hs]
          refine (h.pass _ q fun hq => ?_).symm
          have hj := hjump q hq
          rw [e, hs] at hzb
          simp only [χ, if_pos hzb, if_pos hza] at hj
          exact absurd hj (by decide)
    | refl a => exact fun _ => rfl
    | symm a b hab ih => exact fun hzb => (ih (Setoid.trans' R hzb (.symm _ _ hab))).symm
    | trans a b c hab _ ih ih' => exact fun hza => (ih hza).trans (ih' (Setoid.trans' R hza hab))
  -- the gap beyond the circle is low
  have h2 := htwo p
  rw [h.cross] at h2
  have hin : ∀ w, R z w → lab ⟦p⟧ w = 1 ∧ g w ≤ k := fun w hw =>
    ⟨(hkeep hw (Setoid.refl' R z)).symm.trans hL, (hlow hw).1 hz⟩
  have hrel : Relation.EqvGen (P.IsLowStep g k) p.before p.place := by
    have hzero : (1 : ZMod 2) + 1 = 0 := rfl
    by_cases hb : R z p.before
    · obtain ⟨e, hk⟩ := hin _ hb
      rw [e, hzero, hval.1, hval.2] at h2
      exact .rel _ _ ⟨hk, by push_cast at h2; omega, .inr (.inr (succPlace_before p).symm)⟩
    · by_cases hp : R z p.place
      · obtain ⟨e, hk⟩ := hin _ hp
        rw [h.cross] at e
        have e' : lab ⟦p⟧ p.before = 0 := by
          rcases hone (lab ⟦p⟧ p.before) with ⟨-, he⟩ | ⟨he, -⟩
          · exact absurd (he.symm.trans e) (by decide)
          · exact he
        rw [e', zero_add, hval.1, hval.2] at h2
        exact .rel _ _ ⟨by push_cast at h2; omega, hk, .inr (.inr (succPlace_before p).symm)⟩
      · simp [χ, hb, hp] at hJ
  have hiff : R z p.place ↔ R z p.before :=
    ⟨fun h => Setoid.trans' R h (Setoid.symm' R hrel), fun h => Setoid.trans' R h hrel⟩
  simp only [χ, hiff] at hJ
  exact absurd (hJ.symm.trans (CharTwo.add_self_eq_zero _)) one_ne_zero

/-- **The circles on the spheres of the cells give a height**: zero at a base gap of each cell,
kept along arcs and across edges, with connected low gaps. -/
theorem exists_circleHeight (hC : C.IsSpherical) :
    ∃ g : Place P.count → ℤ, IsHeight g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x, g (P.reverseGap C.flip P.count_flip x) = g x) ∧
      (∀ p, g (P.arc p).place = g p.before) ∧
      (∀ d, ∃ x : Place P.count, C.cellSetoid d x.1 ∧ g x = 0) ∧
      ∀ (k : ℤ) x y, C.cellSetoid x.1 y.1 → g x ≤ k → g y ≤ k →
        Relation.EqvGen (P.IsLowStep g k) x y := by
  classical
  have : Fintype (Quotient (circleSetoid P.arc P.flipPoint)) := Fintype.ofFinite _
  obtain ⟨base, lab, h⟩ := P.exists_isCircleLabelling hC
  let g : Place P.count → ℤ := fun x => ∑ c, ((lab c x).val : ℤ)
  -- the heights at the two gaps at a point
  have htwo : ∀ p : Point P.count,
      g p.place - (lab ⟦p⟧ p.place).val = g p.before - (lab ⟦p⟧ p.before).val := fun p => by
    let cp : Quotient (circleSetoid P.arc P.flipPoint) := ⟦p⟧
    have hrest : ∑ c ∈ Finset.univ.erase cp, ((lab c p.place).val : ℤ) =
        ∑ c ∈ Finset.univ.erase cp, ((lab c p.before).val : ℤ) :=
      Finset.sum_congr rfl fun c hc => by rw [h.pass c p fun e => (Finset.mem_erase.1 hc).1 e.symm]
    simp only [g, ← Finset.add_sum_erase _ _ (Finset.mem_univ cp), hrest, cp]
    ring
  have hone : ∀ u : ZMod 2, (u = 1 ∧ u + 1 = 0) ∨ (u = 0 ∧ u + 1 = 1) := by decide
  have hval : (1 : ZMod 2).val = 1 ∧ (0 : ZMod 2).val = 0 := ⟨rfl, rfl⟩
  have hstep : ∀ p : Point P.count, g p.place = g p.before + 1 ∨ g p.place = g p.before - 1 :=
    fun p => by
      have := htwo p
      rw [h.cross] at this
      rcases hone (lab ⟦p⟧ p.before) with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
        rw [e', e, hval.1, hval.2] at this <;> push_cast at this <;> omega
  have gcorner : ∀ d, g ⟨C.next d, 0⟩ = g ⟨d, Fin.last _⟩ := fun d => by simp only [g, h.corner]
  have grev : ∀ x, g (P.reverseGap C.flip P.count_flip x) = g x := fun x => by simp only [g, h.rev]
  have garc : ∀ p, g (P.arc p).place = g p.before := fun p => by simp only [g, h.arc]
  have gnonneg : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun c _ => Int.natCast_nonneg _
  have gbase : ∀ d, g (base d) = 0 := fun d => by simp [g, h.apply_base]
  refine ⟨g, ⟨gcorner, hstep⟩, gnonneg, grev, garc, fun d => ⟨base d, h.cell_base d, gbase d⟩,
    fun k x y hxy hx hy => ?_⟩
  -- each low gap is joined to the base
  have key := fun {z} (hz : g z ≤ k) => h.isLowStep_base gcorner grev garc htwo (z := z) hz
  have h' := key hy
  rw [h.base_eq hxy] at h'
  exact .trans _ _ _ (key hx) (.symm _ _ h')

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
