/-
Patterns whose arcs are given by a height along the rims.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Noncrossing
import Canon.Lemmas.NormalSurfaces.Knottedness.RunPattern
import Canon.Lemmas.NormalSurfaces.Knottedness.Useful

/-!
# Arcs from a height

Let a height on the places of all regions be constant round corners and change by one at every
point. Joining each rising point to the first falling point after it at which the height is back to
the value before it gives disjoint arcs. Along the rim of a face of these arcs the height is
constant, and a face above a level is told by the point at which it first falls to that level.

## Main definitions

* `PatternedComplex.IsHeight`, `PatternedComplex.IsHeight.IsFall`.
* `PatternedComplex.IsHeight.arc`: the other end of an arc.
* `PatternedComplex.IsHeight.pattern`: the pattern, when the height is seen alike from glued
  regions.

## Main results

* `PatternedComplex.IsHeight.isFall_unique`, `PatternedComplex.IsHeight.apply_arc_place`.
* `PatternedComplex.IsHeight.isFall_nextGap`: faces above a level have one fall.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex} {count : Fin C.size → ℕ}

section Order

variable {p q r : Point count}

/-- The cyclic order may be started at the point between. -/
theorem between_place_rotate (hq : C.SameRegion p.1 q.1)
    (h : Between p.place q.place r.place) : Between r.place p.place q.place := by
  have hr : C.SameRegion p.1 r.1 := h.sameRegion
  rw [between_place_iff hr (Perm.SameCycle.refl _ _) hq]
  rw [between_place_iff (Perm.SameCycle.refl _ _) hq hr] at h
  omega

/-- A point is on one side of two points only. -/
theorem not_between_place_swap (hq : C.SameRegion p.1 q.1)
    (h : Between p.place q.place r.place) : ¬ Between q.place p.place r.place := by
  have hr : C.SameRegion p.1 r.1 := h.sameRegion
  rw [between_place_iff hq (Perm.SameCycle.refl _ _) hr]
  rw [between_place_iff (Perm.SameCycle.refl _ _) hq hr] at h
  omega

/-- Of three points of a region each is on one side of the other two. -/
theorem between_place_total (hq : C.SameRegion p.1 q.1) (hr : C.SameRegion p.1 r.1) (h₁ : p ≠ q)
    (h₂ : p ≠ r) (h₃ : q ≠ r) :
    Between p.place q.place r.place ∨ Between q.place p.place r.place := by
  rw [between_place_iff (Perm.SameCycle.refl _ _) hq hr,
    between_place_iff hq (Perm.SameCycle.refl _ _) hr]
  have e₁ := mt (eq_of_rimPos_eq (Perm.SameCycle.refl _ _) hq) h₁
  have e₂ := mt (eq_of_rimPos_eq (Perm.SameCycle.refl _ _) hr) h₂
  have e₃ := mt (eq_of_rimPos_eq hq hr) h₃
  omega

end Order

/-- The place just before a point. -/
def Point.before (p : Point count) : Place count :=
  ⟨p.1, p.2.castSucc⟩

/-- The place after that before a point is the place of the point. -/
theorem succPlace_before (p : Point count) : succPlace count p.before = p.place :=
  dif_pos p.2.2

/-- A step along a rim passes a corner or a point. -/
theorem succPlace_eq_corner_or_place (x : Place count) :
    (x = ⟨x.1, Fin.last _⟩ ∧ succPlace count x = ⟨C.next x.1, 0⟩) ∨
      ∃ p : Point count, x = p.before ∧ succPlace count x = p.place := by
  by_cases h : x.2.1 < count x.1
  · exact .inr ⟨⟨x.1, ⟨x.2.1, h⟩⟩, rfl, dif_pos h⟩
  · refine .inl ⟨Place.ext_val rfl ?_, dif_neg h⟩
    have := x.2.2
    simp only [Fin.val_last]
    omega

/-- A height along the rims: constant round corners and changed by one at points. -/
structure IsHeight (h : Place count → ℤ) : Prop where
  /-- One height round a corner. -/
  corner : ∀ d, h ⟨C.next d, 0⟩ = h ⟨d, Fin.last _⟩
  /-- A point changes it by one. -/
  step : ∀ p : Point count, h p.place = h p.before + 1 ∨ h p.place = h p.before - 1

namespace IsHeight

variable {h : Place count → ℤ}

/-- The height rises at a point. -/
def IsUp (h : Place count → ℤ) (p : Point count) : Prop :=
  h p.before < h p.place

/-- From a place the height stays above a value up to a point at which it falls to it. -/
def IsFall (h : Place count → ℤ) (x : Place count) (l : ℤ) (q : Point count) : Prop :=
  ∃ n, (succPlace count)^[n] x = q.before ∧
    (∀ j ≤ n, l < h ((succPlace count)^[j] x)) ∧ h q.place ≤ l

/-- **A place has one fall to a value.** -/
theorem isFall_unique {x : Place count} {l : ℤ} {q q' : Point count} (hq : IsFall h x l q)
    (hq' : IsFall h x l q') : q = q' := by
  obtain ⟨n, hn, habove, hle⟩ := hq
  obtain ⟨m, hm, habove', hle'⟩ := hq'
  rcases lt_trichotomy n m with hlt | rfl | hlt
  · have := habove' (n + 1) hlt
    rw [iterate_succ_apply', hn, succPlace_before] at this
    omega
  · have e := congrArg (succPlace count) (hn.symm.trans hm)
    rw [succPlace_before, succPlace_before] at e
    exact Pattern.place_injective e
  · have := habove (m + 1) hlt
    rw [iterate_succ_apply', hm, succPlace_before] at this
    omega

/-- A fall after a stretch above its value is one from the start. -/
theorem IsFall.prepend {x y : Place count} {l : ℤ} {q : Point count} {m : ℕ}
    (hm : (succPlace count)^[m] x = y) (habove : ∀ j ≤ m, l < h ((succPlace count)^[j] x))
    (hq : IsFall h y l q) : IsFall h x l q := by
  obtain ⟨n, hn, habove', hle⟩ := hq
  refine ⟨n + m, by rw [iterate_add_apply, hm, hn], fun j hj => ?_, hle⟩
  rcases le_or_gt j m with hjm | hjm
  · exact habove j hjm
  · rw [show j = (j - m) + m by omega, iterate_add_apply, hm]
    exact habove' (j - m) (by omega)

/-- A fall stays in the region. -/
theorem IsFall.sameRegion {x : Place count} {l : ℤ} {q : Point count} (hq : IsFall h x l q) :
    C.SameRegion x.1 q.1 := by
  obtain ⟨n, hn, -, -⟩ := hq
  have := sameRegion_iterate_succPlace x n
  rw [hn] at this
  exact this

variable (hh : IsHeight h)
include hh

/-- The height is kept at a step or a point is passed. -/
theorem apply_succPlace (x : Place count) :
    h (succPlace count x) = h x ∨ ∃ p : Point count, x = p.before ∧
      succPlace count x = p.place := by
  rcases succPlace_eq_corner_or_place x with ⟨hx, e⟩ | hp
  · refine .inl ?_
    rw [e, hh.corner, ← hx]
  · exact .inr hp

/-- At a point off the rising ones the height falls. -/
theorem of_not_isUp {p : Point count} (hp : ¬ IsUp h p) : h p.place = h p.before - 1 :=
  (hh.step p).resolve_left fun e => hp (by rw [IsUp]; omega)

/-- At a rising point the height is raised by one. -/
theorem of_isUp {p : Point count} (hp : IsUp h p) : h p.place = h p.before + 1 :=
  (hh.step p).resolve_right fun e => by rw [IsUp] at hp; omega

/-- The height falls at a fall, to the value. -/
theorem apply_fall {x : Place count} {l : ℤ} {q : Point count} (hq : IsFall h x l q) :
    h q.place = l ∧ h q.before = l + 1 ∧ ¬ IsUp h q := by
  obtain ⟨n, hn, habove, hle⟩ := hq
  have h1 := habove n le_rfl
  rw [hn] at h1
  have := hh.step q
  refine ⟨by omega, by omega, ?_⟩
  rw [IsUp]
  omega

/-- A place with a lower one on its rim has a fall. -/
theorem exists_isFall {x y : Place count} {l : ℤ} (hxy : C.SameRegion x.1 y.1) (hx : l < h x)
    (hy : h y ≤ l) : ∃ q, IsFall h x l q := by
  classical
  obtain ⟨m, hm⟩ := exists_iterate_succPlace_eq hxy
  have hex : ∃ n, h ((succPlace count)^[n] x) ≤ l := ⟨m, by rw [hm]; exact hy⟩
  have hlt : ∀ j < Nat.find hex, l < h ((succPlace count)^[j] x) := fun j hj =>
    not_le.1 (Nat.find_min hex hj)
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by
    have : Nat.find hex ≠ 0 := fun e => by
      have := Nat.find_spec hex
      rw [e, iterate_zero, id] at this
      omega
    omega⟩
  have hspec := Nat.find_spec hex
  rw [hn, iterate_succ_apply'] at hspec
  rcases hh.apply_succPlace ((succPlace count)^[n] x) with e | ⟨q, hq, hq'⟩
  · have := hlt n (by omega)
    omega
  · exact ⟨q, n, hq, fun j hj => hlt j (by omega), hq' ▸ hspec⟩

/-- A rising point has a fall to its value. -/
theorem exists_isFall_of_isUp {p : Point count} (hp : IsUp h p) :
    ∃ q, IsFall h p.place (h p.before) q :=
  hh.exists_isFall (y := p.before) (Perm.SameCycle.refl _ _) hp le_rfl

/-- Rising points with one fall are one point. -/
theorem eq_of_isFall {p p' q : Point count} (hq : IsFall h p.place (h p.before) q)
    (hq' : IsFall h p'.place (h p'.before) q) : p = p' := by
  have e₁ := (hh.apply_fall hq).1
  have e₂ := (hh.apply_fall hq').1
  have key : ∀ {a b : Point count} {n m : ℕ}, n ≤ m →
      (succPlace count)^[n] a.place = q.before → (succPlace count)^[m] b.place = q.before →
      (∀ j ≤ m, h b.before < h ((succPlace count)^[j] b.place)) → h a.before = h b.before →
      a = b := by
    intro a b n m hnm ha hb habove hval
    rw [show m = n + (m - n) by omega, iterate_add_apply] at hb
    have hab := ((succPlace_injective _).iterate n) (ha.trans hb.symm)
    rcases Nat.eq_zero_or_pos (m - n) with e | e
    · rw [e] at hab
      exact Pattern.place_injective hab
    · rw [show m - n = m - n - 1 + 1 by omega, iterate_succ_apply', ← succPlace_before] at hab
      have := habove (m - n - 1) (by omega)
      rw [← (succPlace_injective _) hab] at this
      omega
  obtain ⟨n, hn, habove, -⟩ := hq
  obtain ⟨m, hm, habove', -⟩ := hq'
  have hval : h p.before = h p'.before := e₁.symm.trans e₂
  rcases le_total n m with hnm | hnm
  · exact key hnm hn hm habove' hval
  · exact (key hnm hm hn habove hval.symm).symm

/-- A falling point is the fall of a rising one. -/
theorem exists_isUp_isFall {q : Point count} (hq : ¬ IsUp h q) :
    ∃ p, IsUp h p ∧ IsFall h p.place (h p.before) q := by
  classical
  have hv := hh.of_not_isUp hq
  obtain ⟨m, hm⟩ :=
    exists_iterate_succPlace_eq (x := q.place) (y := q.before) (Perm.SameCycle.refl _ _)
  let f : ℕ → Place count := fun j => (succPlace count)^[j] q.place
  have h0 : h (f 0) ≤ h q.place := le_rfl
  set k := Nat.findGreatest (fun j => h (f j) ≤ h q.place) m with hk
  have hkm : k ≤ m := Nat.findGreatest_le m
  have hklow : h (f k) ≤ h q.place :=
    Nat.findGreatest_spec (P := fun j => h (f j) ≤ h q.place) (Nat.zero_le m) h0
  have habove : ∀ j, k < j → j ≤ m → h q.place < h (f j) := fun j hj hjm =>
    not_le.1 (Nat.findGreatest_is_greatest (P := fun j => h (f j) ≤ h q.place) hj hjm)
  have hkne : k ≠ m := fun e => by
    rw [e] at hklow
    simp only [f, hm] at hklow
    omega
  have hnext := habove (k + 1) (by omega) (by omega)
  simp only [f, iterate_succ_apply'] at hnext
  rcases hh.apply_succPlace (f k) with e | ⟨p, hp, hp'⟩
  · simp only [f] at e hklow
    omega
  have hstep := hh.step p
  simp only [f] at hp hp' hklow
  rw [hp] at hklow
  rw [hp'] at hnext
  have hval : h p.before = h q.place := by omega
  refine ⟨p, by rw [IsUp]; omega, m - (k + 1), ?_, fun j hj => ?_, hval.symm.le⟩
  · rw [← hp', ← iterate_succ_apply' (succPlace count) k q.place, ← iterate_add_apply,
      show m - (k + 1) + (k + 1) = m by omega, hm]
  · rw [← hp', ← iterate_succ_apply' (succPlace count) k q.place, ← iterate_add_apply, hval]
    exact habove _ (by omega) (by omega)

open Classical in
/-- The other end of the arc at a point. -/
noncomputable def arcFun (p : Point count) : Point count :=
  if hp : IsUp h p then (hh.exists_isFall_of_isUp hp).choose
  else (hh.exists_isUp_isFall hp).choose

/-- The arc of a rising point ends at its fall. -/
theorem arcFun_of_isUp {p q : Point count} (hp : IsUp h p)
    (hq : IsFall h p.place (h p.before) q) : hh.arcFun p = q := by
  rw [arcFun, dif_pos hp]
  exact isFall_unique (hh.exists_isFall_of_isUp hp).choose_spec hq

/-- The arc at a fall begins at its rising point. -/
theorem arcFun_fall {p q : Point count} (hq : IsFall h p.place (h p.before) q) :
    hh.arcFun q = p := by
  have hn := (hh.apply_fall hq).2.2
  rw [arcFun, dif_neg hn]
  exact hh.eq_of_isFall (hh.exists_isUp_isFall hn).choose_spec.2 hq

/-- Every point is one end of an arc from a rising point to its fall. -/
theorem exists_arc (p : Point count) :
    ∃ a b, (p = a ∨ p = b) ∧ IsUp h a ∧ IsFall h a.place (h a.before) b ∧
      hh.arcFun a = b ∧ hh.arcFun b = a := by
  suffices ∃ a b, (p = a ∨ p = b) ∧ IsUp h a ∧ IsFall h a.place (h a.before) b by
    obtain ⟨a, b, hp, ha, hb⟩ := this
    exact ⟨a, b, hp, ha, hb, hh.arcFun_of_isUp ha hb, hh.arcFun_fall hb⟩
  by_cases hp : IsUp h p
  · exact ⟨p, _, .inl rfl, hp, (hh.exists_isFall_of_isUp hp).choose_spec⟩
  · exact ⟨_, p, .inr rfl, (hh.exists_isUp_isFall hp).choose_spec⟩

/-- An arc has two ends, seen from each other. -/
theorem arcFun_arcFun (p : Point count) : hh.arcFun (hh.arcFun p) = p := by
  obtain ⟨a, b, rfl | rfl, -, -, ha, hb⟩ := hh.exists_arc p <;> simp [ha, hb]

/-- The arcs as a permutation of the points. -/
noncomputable def arc : Perm (Point count) :=
  Involutive.toPerm hh.arcFun hh.arcFun_arcFun

/-- The height rises at just one end of an arc. -/
theorem isUp_arcFun (p : Point count) : IsUp h (hh.arcFun p) ↔ ¬ IsUp h p := by
  obtain ⟨a, b, rfl | rfl, hu, hf, ha, hb⟩ := hh.exists_arc p
  · rw [ha]
    exact iff_of_false (hh.apply_fall hf).2.2 (not_not.2 hu)
  · rw [hb]
    exact iff_of_true hu (hh.apply_fall hf).2.2

/-- An arc stays in its region. -/
theorem sameRegion_arcFun (p : Point count) : C.SameRegion p.1 (hh.arcFun p).1 := by
  obtain ⟨a, b, rfl | rfl, -, hf, ha, hb⟩ := hh.exists_arc p
  · rw [ha]
    exact IsFall.sameRegion hf
  · rw [hb]
    exact (IsFall.sameRegion hf).symm

/-- The heights on the two sides of an arc. -/
theorem apply_arc_place (p : Point count) :
    h (hh.arcFun p).place = h p.before ∧ h (hh.arcFun p).before = h p.place := by
  obtain ⟨a, b, rfl | rfl, hu, hf, ha, hb⟩ := hh.exists_arc p
  · have := hh.apply_fall hf
    have := hh.of_isUp hu
    rw [ha]
    omega
  · have := hh.apply_fall hf
    have := hh.of_isUp hu
    rw [hb]
    omega

/-- The arc of a point beside an arc from a rising point is beside it. -/
theorem between_fall {a b r : Point count}
    (hf : IsFall h a.place (h a.before) b) (hr : Between a.place b.place r.place) :
    Between a.place b.place (hh.arcFun r).place := by
  obtain ⟨n, hn, habove, hle⟩ := hf
  obtain ⟨k, hk, hkr, hne⟩ := hr
  have hkn : k ≤ n := not_lt.1 fun hlt => hne (n + 1) hlt <| by
    rw [iterate_succ_apply', hn, succPlace_before]
  have hrb : (succPlace count)^[k - 1] a.place = r.before := by
    refine (succPlace_injective _) ?_
    rw [← iterate_succ_apply' (succPlace count), show (k - 1).succ = k by omega, hkr,
      succPlace_before]
  have h1 := habove k hkn
  have h2 := habove (k - 1) (by omega)
  rw [hkr] at h1
  rw [hrb] at h2
  have mk : ∀ i, 0 < i → i ≤ n → (succPlace count)^[i] a.place = (hh.arcFun r).place →
      Between a.place b.place (hh.arcFun r).place := fun i hi hin e =>
    ⟨i, hi, e, fun j hj ej => by
      have := habove j (by omega)
      rw [ej] at this
      omega⟩
  obtain ⟨c, e, rfl | rfl, hu, hf', hc, he⟩ := hh.exists_arc r
  · obtain ⟨m, hm, habove', hle'⟩ := hf'
    rw [hc] at mk ⊢
    have hval := hh.apply_fall ⟨m, hm, habove', hle'⟩
    have hva := hh.of_isUp hu
    refine mk (k + m + 1) (by omega) (not_lt.1 fun hlt => ?_) ?_
    · rcases lt_or_ge n (k + m) with hnm | hnm
      swap
      · have e₁ : (succPlace count)^[n + 1] a.place = e.place := by
          rw [show n + 1 = (m + 1) + k by omega, iterate_add_apply, hkr, iterate_succ_apply', hm,
            succPlace_before]
        rw [iterate_succ_apply', hn, succPlace_before] at e₁
        have := congrArg h e₁
        omega
      have hj := habove' (n + 1 - k) (by omega)
      rw [← hkr, ← iterate_add_apply, show n + 1 - k + k = n + 1 by omega, iterate_succ_apply', hn,
        succPlace_before] at hj
      omega
    · rw [show k + m + 1 = (m + 1) + k by omega, iterate_add_apply, hkr, iterate_succ_apply', hm,
        succPlace_before]
  · obtain ⟨m, hm, habove', hle'⟩ := hf'
    have hval := hh.apply_fall ⟨m, hm, habove', hle'⟩
    rw [he] at mk ⊢
    have hmk : m < k - 1 := by
      refine not_le.1 fun hle₂ => ?_
      have e' : (succPlace count)^[m - (k - 1)] c.place = a.place := by
        refine ((succPlace_injective _).iterate (k - 1)) ?_
        rw [← iterate_add_apply, show k - 1 + (m - (k - 1)) = m by omega, hm, hrb]
      rcases Nat.eq_zero_or_pos (m - (k - 1)) with hz | hz
      · rw [hz, iterate_zero, id] at e'
        have h3 := hval.1
        rw [Pattern.place_injective e'] at h3
        omega
      · rw [show m - (k - 1) = m - (k - 1) - 1 + 1 by omega, iterate_succ_apply',
          ← succPlace_before (p := a)] at e'
        have h3 := habove' (m - (k - 1) - 1) (by omega)
        rw [(succPlace_injective _) e'] at h3
        omega
    refine mk (k - 1 - m) (by omega) (by omega) (((succPlace_injective _).iterate m) ?_)
    rw [← iterate_add_apply, show m + (k - 1 - m) = k - 1 by omega, hrb, hm]

/-- **The arcs are disjoint.** -/
theorem between_arcFun (p q : Point count) (hq : Between p.place (hh.arcFun p).place q.place) :
    Between p.place (hh.arcFun p).place (hh.arcFun q).place := by
  obtain ⟨a, b, rfl | rfl, hu, hf, ha, hb⟩ := hh.exists_arc p
  · rw [ha] at hq ⊢
    exact hh.between_fall hf hq
  · rw [hb] at hq ⊢
    have hab : C.SameRegion p.1 a.1 := (IsFall.sameRegion hf).symm
    have hpa : a ≠ p := fun e => (hh.apply_fall hf).2.2 (e ▸ hu)
    have hr : C.SameRegion p.1 (hh.arcFun q).1 := hq.sameRegion.trans (hh.sameRegion_arcFun q)
    have hne₁ : hh.arcFun q ≠ p := fun e => by
      obtain rfl : q = a := by rw [← hh.arcFun_arcFun q, e, hb]
      obtain ⟨k, -, hkr, hne⟩ := hq
      exact hne k le_rfl hkr
    have hne₂ : hh.arcFun q ≠ a := fun e => by
      obtain rfl : q = p := by rw [← hh.arcFun_arcFun q, e, ha]
      rw [between_place_iff (Perm.SameCycle.refl _ _) hab (Perm.SameCycle.refl _ _)] at hq
      omega
    rcases between_place_total hab hr hpa.symm hne₁.symm hne₂.symm with hb' | hb'
    · exact hb'
    · have hin := hh.between_fall hf hb'
      rw [hh.arcFun_arcFun] at hin
      exact absurd hin (not_between_place_swap hab hq)

/-- A glued region's arcs seen from the other region, when the height is seen alike there. -/
theorem arcFun_reversePoint (hc : ∀ d, count (C.glue d) = count d)
    (hside : ∀ x y : Place count, C.kind x.1 = .glued → y.1 = C.glue x.1 →
      x.2.1 + y.2.1 = count x.1 → h y = h x)
    (p : Point count) :
    hh.arcFun (reversePoint C.glue C.glue_glue hc p) =
      reversePoint C.glue C.glue_glue hc (hh.arcFun p) := by
  set g := reversePoint C.glue C.glue_glue hc with hg
  by_cases hp : C.kind p.1 = .glued
  swap
  · have h₁ : C.kind (hh.arcFun p).1 ≠ .glued := by
      rwa [C.kind_eq_of_sameRegion (hh.sameRegion_arcFun p)]
    rw [hg, reversePoint_apply_of_eq (C.glue_eq_self hp),
      reversePoint_apply_of_eq (C.glue_eq_self h₁)]
  have hgg : ∀ x, g (g x) = x := fun x => by
    rw [hg]
    exact Equiv.symm_apply_apply (reversePoint C.glue C.glue_glue hc) x
  suffices key : ∀ a b, C.kind a.1 = .glued → IsUp h a → IsFall h a.place (h a.before) b →
      hh.arcFun (g b) = g a by
    obtain ⟨a, b, rfl | rfl, hu, hf, ha, hb⟩ := hh.exists_arc p
    · rw [ha, ← key p b hp hu hf, hh.arcFun_arcFun]
    · rw [hb, ← key a p ((C.kind_eq_of_sameRegion (IsFall.sameRegion hf)).symm.trans hp) hu hf]
  intro a b hka hu hf
  have hkb : C.kind b.1 = .glued :=
    (C.kind_eq_of_sameRegion (IsFall.sameRegion hf)).trans hka
  have hva := hh.of_isUp hu
  obtain ⟨hvb, hvb', -⟩ := hh.apply_fall hf
  have sides : ∀ r : Point count, C.kind r.1 = .glued →
      h (g r).place = h r.before ∧ h (g r).before = h r.place := fun r hr => by
    have e : g r = ⟨C.glue r.1, ⟨count r.1 - 1 - r.2.1, by have := r.2.2; rw [hc]; omega⟩⟩ :=
      reversePoint_apply_of_ne ((C.glue_ne_iff _).2 hr)
    have := r.2.2
    constructor <;> refine hside _ _ hr (congrArg Sigma.fst e) ?_ <;>
      rw [e] <;> simp [Point.place, Point.before] <;> omega
  obtain ⟨hga, hga'⟩ := sides a hka
  obtain ⟨hgb, hgb'⟩ := sides b hkb
  refine hh.arcFun_of_isUp (by rw [IsUp]; omega) ?_
  obtain ⟨n, hn, habove, -⟩ := hf
  have hr : ∀ j ≤ n, (succPlace count)^[j] (g b).place =
      reversePlace hc (succPlace count ((succPlace count)^[n - j] a.place)) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [iterate_zero, id, Nat.sub_zero, hn, succPlace_before, hg, place_reversePoint hkb]
    | succ j ih =>
      intro hj
      rw [iterate_succ_apply', ih (by omega), show n - j = n - (j + 1) + 1 by omega,
        iterate_succ_apply' (succPlace count) (n - (j + 1))]
      refine succPlace_reversePlace_succPlace ?_
      rw [C.kind_eq_of_sameRegion (sameRegion_succPlace _),
        C.kind_eq_of_sameRegion (sameRegion_iterate_succPlace _ _)]
      exact hka
  have height : ∀ x : Place count, C.kind x.1 = .glued →
      h (reversePlace hc (succPlace count x)) = h x := by
    intro x hx
    rcases succPlace_eq_corner_or_place x with ⟨hlast, e⟩ | ⟨r, rfl, e⟩
    · rw [e, reversePlace_of_eq_zero rfl]
      refine hside _ _ hx ?_ ?_
      · show C.next (C.glue (C.next x.1)) = C.glue x.1
        rw [next_apply, next_apply, C.next_glue_next _ hx]
      · have := congrArg (fun z : Place count => z.2.1) hlast
        simpa using this
    · rw [e, ← place_reversePoint (p := r) hx, ← hg]
      exact (sides r hx).1
  refine ⟨n, ?_, fun j hj => ?_, by omega⟩
  · rw [hr n le_rfl, Nat.sub_self, iterate_zero, id]
    refine (succPlace_injective _) ?_
    rw [succPlace_before, succPlace_reversePlace_succPlace (show C.kind a.place.1 = _ from hka), hg,
      place_reversePoint hka]
  · rw [hr j hj, height _ (by
      rw [C.kind_eq_of_sameRegion (sameRegion_iterate_succPlace _ _)]; exact hka)]
    have := habove (n - j) (by omega)
    omega

/-- **The pattern of a height** with the numbers of its points, seen alike from glued regions. -/
noncomputable def pattern (hflip : ∀ d, count (C.flip d) = count d)
    (hc : ∀ d, count (C.glue d) = count d) (hcap : ∀ d, C.kind d = .cap → count d = 0)
    (hside : ∀ x y : Place count, C.kind x.1 = .glued → y.1 = C.glue x.1 →
      x.2.1 + y.2.1 = count x.1 → h y = h x) : C.Pattern where
  count := count
  count_flip := hflip
  count_glue := hc
  count_eq_zero_of_cap := hcap
  arc := hh.arc
  arc_arc := hh.arcFun_arcFun
  arc_ne p e := by
    have := hh.isUp_arcFun p
    rw [show hh.arcFun p = p from e] at this
    exact iff_not_self this
  sameRegion_arc := hh.sameRegion_arcFun
  between_arc := hh.between_arcFun
  arc_glue := hh.arcFun_reversePoint hc hside

end IsHeight

namespace IsHeight

variable {P : C.Pattern} {h : Place P.count → ℤ} (hh : IsHeight h)
  (harc : ∀ p, P.arc p = hh.arcFun p)
include hh harc

/-- The height is one along the rim of a face. -/
theorem apply_nextGap (x : Place P.count) : h (P.nextGap x) = h x := by
  by_cases hlt : x.2.1 < P.count x.1
  · rw [Pattern.nextGap, dif_pos hlt, harc]
    exact (hh.apply_arc_place _).1
  · rw [Pattern.nextGap, dif_neg hlt, hh.corner]
    exact congrArg h (Place.ext_val rfl (by have := x.2.2; simp only [Fin.val_last]; omega))

/-- The height is one on a face. -/
theorem apply_eq_of_faceSetoid {x y : Place P.count} (hxy : P.faceSetoid x y) : h x = h y := by
  induction hxy with
  | rel a b hab => rw [hab, hh.apply_nextGap harc]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **A face above a value has one fall to it.** -/
theorem isFall_nextGap {x : Place P.count} {l : ℤ} (hl : l < h x) {q : Point P.count} :
    IsFall h (P.nextGap x) l q ↔ IsFall h x l q := by
  suffices key : ∀ {q}, IsFall h (P.nextGap x) l q → IsFall h x l q by
    refine ⟨key, fun hq => ?_⟩
    have he := hh.apply_nextGap harc x
    have hreg : C.SameRegion (P.nextGap x).1 q.1 := by
      refine Perm.SameCycle.trans ?_ (IsFall.sameRegion hq)
      by_cases hlt : x.2.1 < P.count x.1
      · rw [Pattern.nextGap, dif_pos hlt]
        exact (P.sameRegion_arc ⟨x.1, ⟨x.2.1, hlt⟩⟩).symm
      · rw [Pattern.nextGap, dif_neg hlt]
        exact Perm.SameCycle.symm ⟨1, by simp⟩
    obtain ⟨q', hq'⟩ := hh.exists_isFall (x := P.nextGap x) (y := q.place) hreg (by omega)
      (hh.apply_fall hq).1.le
    rwa [isFall_unique hq (key hq')]
  intro q hq
  rcases succPlace_eq_corner_or_place x with ⟨hx, e⟩ | ⟨p, rfl, e⟩
  · have hn : P.nextGap x = succPlace P.count x := by
      have : ¬ x.2.1 < P.count x.1 := by rw [hx]; simp
      rw [Pattern.nextGap, dif_neg this, e]
    refine IsFall.prepend (m := 1) hn.symm (fun j hj => ?_) hq
    have := hh.apply_nextGap harc x
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
    · exact hl
    · rw [iterate_one, ← hn]
      omega
  have hn : P.nextGap p.before = (hh.arcFun p).place := by
    rw [← harc]
    exact dif_pos p.2.2
  rw [hn] at hq
  by_cases hp : IsUp h p
  · obtain ⟨r, n, hn', habove, hle⟩ := hh.exists_isFall_of_isUp hp
    rw [hh.arcFun_of_isUp hp ⟨n, hn', habove, hle⟩] at hq
    have hv := hh.apply_fall ⟨n, hn', habove, hle⟩
    refine IsFall.prepend (m := n + 2) ?_ (fun j hj => ?_) hq
    · rw [iterate_succ_apply', iterate_succ_apply, succPlace_before, hn', succPlace_before]
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact hl
      rcases (show j ≤ n + 1 ∨ j = n + 2 by omega) with hj' | rfl
      · rw [show j = j - 1 + 1 by omega, iterate_succ_apply, succPlace_before]
        have := habove (j - 1) (by omega)
        omega
      · rw [iterate_succ_apply', iterate_succ_apply, succPlace_before, hn', succPlace_before]
        omega
  · obtain ⟨a, b, rfl | rfl, hu, hf, -, hb⟩ := hh.exists_arc p
    · exact absurd hu hp
    rw [hb] at hq
    have hv := hh.apply_fall hf
    obtain ⟨q', hq'⟩ := hh.exists_isFall (x := p.before) (y := q.place)
      ((IsFall.sameRegion hf).symm.trans (IsFall.sameRegion hq)) hl (hh.apply_fall hq).1.le
    obtain ⟨n, hn', habove, -⟩ := hf
    have hpre := IsFall.prepend hn' (fun j hj => by have := habove j hj; omega) hq'
    rwa [isFall_unique hq hpre]

end IsHeight

end NormalSurfaces.Knottedness.PatternedComplex
