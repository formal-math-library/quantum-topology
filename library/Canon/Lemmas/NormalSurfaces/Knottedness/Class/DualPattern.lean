/-
The two-sided surface dual to an integral level.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Carrier
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.DualHeight
import Canon.Lemmas.NormalSurfaces.Knottedness.HeightPattern
import Mathlib.Data.Fintype.EquivFin

/-!
# The dual pattern of a cocycle

An integral cocycle that avoids the caps is the signed number of points of a two-sided pattern,
with as few points on every dart as it allows: every rising point of a level is joined to the next
falling point of its value. These arcs are disjoint and none returns to its dart.

## Main definitions

* `PatternedComplex.dualPattern`: the pattern dual to a level.

## Main results

* `PatternedComplex.IsCocycle.exists_pattern`: every cocycle avoiding the caps is the signed
  number of points of a two-sided pattern of as many points as its absolute values.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex}

variable {h : Fin C.size → ℤ}

/-- The end of the arc of a rising point and a witness of what it is. -/
theorem exists_descentPoint {p : Point (dualCount h)} (hp : IsUpPoint h p) :
    ∃ q : Point (dualCount h), ¬ IsUpPoint h q ∧ C.SameRegion p.1 q.1 ∧
      pointLevel h q = pointLevel h p ∧
      ∀ r : Point (dualCount h), Between p.place q.place r.place →
        pointLevel h p < pointLevel h r := by
  obtain ⟨q, n, -, hq, hdown, hlev, hlt⟩ := exists_descent hp
  refine ⟨q, hdown, ?_, hlev, fun r hr => ?_⟩
  · rw [show q.1 = q.place.1 from rfl, ← hq]
    exact sameRegion_iterate_succPlace p.place n
  obtain ⟨k, hk, hkr, hne⟩ := hr
  have hkn : k < n := not_le.1 fun hle => hne n hle hq
  rw [show k = k - 1 + 1 by omega, iterate_succ_apply'] at hkr
  rcases succPlace_cases ((succPlace (dualCount h))^[k - 1] p.place) with e | ⟨r', hr', hcase⟩
  · have e' := e.1
    rw [hkr] at e'
    simp [Point.place] at e'
  · obtain rfl : r' = r := Pattern.place_injective (hr'.symm.trans hkr)
    rcases hcase with ⟨-, e⟩ | ⟨hdown', -⟩
    · exact e ▸ hlt (k - 1) (by omega)
    · have h2 := hlt k hkn
      rw [show k = k - 1 + 1 by omega, iterate_succ_apply', hkr, placeHeight_place_down hdown']
        at h2
      exact h2

/-- The end of the arc of a rising point: the next falling point of its value. -/
noncomputable def descentPoint (p : {p : Point (dualCount h) // IsUpPoint h p}) :
    {p : Point (dualCount h) // ¬ IsUpPoint h p} :=
  ⟨(exists_descentPoint p.2).choose, (exists_descentPoint p.2).choose_spec.1⟩

/-- An arc stays in its region. -/
theorem sameRegion_descentPoint (p : {p : Point (dualCount h) // IsUpPoint h p}) :
    C.SameRegion p.1.1 (descentPoint p).1.1 :=
  (exists_descentPoint p.2).choose_spec.2.1

/-- The two ends of an arc have one value. -/
theorem pointLevel_descentPoint (p : {p : Point (dualCount h) // IsUpPoint h p}) :
    pointLevel h (descentPoint p).1 = pointLevel h p.1 :=
  (exists_descentPoint p.2).choose_spec.2.2.1

/-- The points beside an arc on its side have higher values. -/
theorem lt_pointLevel_of_between (p : {p : Point (dualCount h) // IsUpPoint h p})
    {r : Point (dualCount h)} (hr : Between p.1.place (descentPoint p).1.place r.place) :
    pointLevel h p.1 < pointLevel h r :=
  (exists_descentPoint p.2).choose_spec.2.2.2 r hr

/-- The ends differ. -/
theorem ne_descentPoint {p : Point (dualCount h)} (hp : IsUpPoint h p)
    (u : {p : Point (dualCount h) // IsUpPoint h p}) : p ≠ (descentPoint u).1 :=
  fun e => (descentPoint u).2 (e ▸ hp)

/-- The end of an arc is told by its value and the values between. -/
theorem descentPoint_eq (p : {p : Point (dualCount h) // IsUpPoint h p})
    {q : Point (dualCount h)} (hne : p.1 ≠ q) (hq : C.SameRegion p.1.1 q.1)
    (hlev : pointLevel h q = pointLevel h p.1)
    (hno : ∀ r : Point (dualCount h), Between p.1.place q.place r.place →
      pointLevel h r ≠ pointLevel h p.1) : (descentPoint p).1 = q := by
  by_contra hcon
  have hd := sameRegion_descentPoint p
  rcases between_place_total hd hq (ne_descentPoint p.2 p) hne hcon with hb | hb
  · have := lt_pointLevel_of_between p hb
    omega
  · have hb' := between_place_rotate (hd.symm) hb
    exact hno _ (between_place_rotate (hq.symm.trans hd) hb') (pointLevel_descentPoint p)

/-- Different rising points start different arcs. -/
theorem descentPoint_injective : Injective (descentPoint (h := h)) := by
  intro p p' e
  by_contra hcon
  have hne : p.1 ≠ p'.1 := fun e' => hcon (Subtype.ext e')
  have hlev : pointLevel h p.1 = pointLevel h p'.1 := by
    rw [← pointLevel_descentPoint p, e, pointLevel_descentPoint]
  have hd := sameRegion_descentPoint p
  have hd' : C.SameRegion p'.1.1 (descentPoint p).1.1 := e ▸ sameRegion_descentPoint p'
  rcases between_place_total hd (hd.trans hd'.symm) (ne_descentPoint p.2 p) hne
    (ne_descentPoint p'.2 p).symm with hb | hb
  · have := lt_pointLevel_of_between p hb
    omega
  · have := lt_pointLevel_of_between (r := p.1) p'
      (by rw [← e]; exact between_place_rotate hd.symm hb)
    omega

variable (hh : C.IsLevel h)

include hh in
/-- Every falling point ends one arc. -/
theorem descentPoint_bijective : Bijective (descentPoint (h := h)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨descentPoint_injective, ?_⟩
  refine Fintype.card_congr ((reversePoint C.flip C.flip_flip (dualCount_flip hh)).subtypeEquiv
    fun p => ?_)
  rw [isUpPoint_reversePoint_flip hh, not_not]

/-- The other end of the arc at a point. -/
noncomputable def dualArcFun (p : Point (dualCount h)) : Point (dualCount h) :=
  if hp : IsUpPoint h p then (descentPoint ⟨p, hp⟩).1
  else ((Equiv.ofBijective _ (descentPoint_bijective hh)).symm ⟨p, hp⟩).1

/-- The arc at a rising point. -/
theorem dualArcFun_up (u : {p : Point (dualCount h) // IsUpPoint h p}) :
    dualArcFun hh u.1 = (descentPoint u).1 :=
  dif_pos u.2

/-- The arc at the end of the arc of a rising point. -/
theorem dualArcFun_descentPoint (u : {p : Point (dualCount h) // IsUpPoint h p}) :
    dualArcFun hh (descentPoint u).1 = u.1 := by
  rw [dualArcFun, dif_neg (descentPoint u).2]
  exact congrArg Subtype.val ((Equiv.ofBijective _ (descentPoint_bijective hh)).symm_apply_apply u)

include hh in
/-- A point is an end of the arc of a rising point. -/
theorem exists_isUpPoint_or_descentPoint (p : Point (dualCount h)) :
    ∃ u : {p : Point (dualCount h) // IsUpPoint h p}, p = u.1 ∨ p = (descentPoint u).1 := by
  by_cases hp : IsUpPoint h p
  · exact ⟨⟨p, hp⟩, Or.inl rfl⟩
  · obtain ⟨u, hu⟩ := (descentPoint_bijective hh).2 ⟨p, hp⟩
    exact ⟨u, Or.inr (congrArg Subtype.val hu).symm⟩

/-- An arc has two ends, seen from each other. -/
theorem dualArcFun_involutive : Involutive (dualArcFun hh) := fun p => by
  obtain ⟨u, rfl | rfl⟩ := exists_isUpPoint_or_descentPoint hh p
  · rw [dualArcFun_up, dualArcFun_descentPoint]
  · rw [dualArcFun_descentPoint, dualArcFun_up]

/-- An arc stays in its region. -/
theorem sameRegion_dualArcFun (p : Point (dualCount h)) :
    C.SameRegion p.1 (dualArcFun hh p).1 := by
  obtain ⟨u, rfl | rfl⟩ := exists_isUpPoint_or_descentPoint hh p
  · rw [dualArcFun_up]
    exact sameRegion_descentPoint u
  · rw [dualArcFun_descentPoint]
    exact (sameRegion_descentPoint u).symm

/-- The height rises at one end of an arc and falls at the other. -/
theorem isUpPoint_dualArcFun (p : Point (dualCount h)) :
    IsUpPoint h (dualArcFun hh p) ↔ ¬ IsUpPoint h p := by
  obtain ⟨u, rfl | rfl⟩ := exists_isUpPoint_or_descentPoint hh p
  · rw [dualArcFun_up]
    exact iff_of_false (descentPoint u).2 (not_not.2 u.2)
  · rw [dualArcFun_descentPoint]
    exact iff_of_true u.2 (descentPoint u).2

/-- No arc crosses the arc of a rising point. -/
theorem between_descentPoint (u : {p : Point (dualCount h) // IsUpPoint h p})
    {q : Point (dualCount h)} (hq : Between u.1.place (descentPoint u).1.place q.place) :
    Between u.1.place (descentPoint u).1.place (dualArcFun hh q).place := by
  have hd := sameRegion_descentPoint u
  have hr : C.SameRegion u.1.1 q.1 := hq.sameRegion
  have hlt := lt_pointLevel_of_between u hq
  have hr' : C.SameRegion u.1.1 (dualArcFun hh q).1 := hr.trans (sameRegion_dualArcFun hh q)
  obtain ⟨v, rfl | rfl⟩ := exists_isUpPoint_or_descentPoint hh q
  · rw [dualArcFun_up] at hr' ⊢
    rcases between_place_total hd hr' (ne_descentPoint u.2 u) (ne_descentPoint u.2 v)
      (fun e => by
        have := pointLevel_descentPoint v
        rw [← e, pointLevel_descentPoint] at this
        omega) with hb | hb
    · exact hb
    · -- the end of the arc of `u` would be beside the arc of `v`
      have := lt_pointLevel_of_between (r := (descentPoint u).1) v (by
        rw [between_place_iff hr hr' hd]
        rw [between_place_iff (Perm.SameCycle.refl _ _) hd hr] at hq
        rw [between_place_iff hd (Perm.SameCycle.refl _ _) hr'] at hb
        omega)
      rw [pointLevel_descentPoint] at this
      omega
  · rw [dualArcFun_descentPoint] at hr' ⊢
    rw [pointLevel_descentPoint] at hlt
    rcases between_place_total hd hr' (ne_descentPoint u.2 u) (fun e => by rw [e] at hlt; omega)
      (ne_descentPoint v.2 u).symm with hb | hb
    · exact hb
    · have := lt_pointLevel_of_between (r := u.1) v (by
        rw [between_place_iff hr' hr (Perm.SameCycle.refl _ _)]
        rw [between_place_iff (Perm.SameCycle.refl _ _) hd hr] at hq
        rw [between_place_iff hd (Perm.SameCycle.refl _ _) hr'] at hb
        omega)
      omega

/-- The arcs are disjoint. -/
theorem between_dualArcFun (p q : Point (dualCount h))
    (hq : Between p.place (dualArcFun hh p).place q.place) :
    Between p.place (dualArcFun hh p).place (dualArcFun hh q).place := by
  obtain ⟨u, rfl | rfl⟩ := exists_isUpPoint_or_descentPoint hh p
  · rw [dualArcFun_up] at hq ⊢
    exact between_descentPoint hh u hq
  · rw [dualArcFun_descentPoint] at hq ⊢
    have hd := sameRegion_descentPoint u
    have hr : C.SameRegion (descentPoint u).1.1 (dualArcFun hh q).1 :=
      hq.sameRegion.trans (sameRegion_dualArcFun hh q)
    have hne₁ : q ≠ u.1 := fun e => by
      subst e
      rw [between_place_iff (Perm.SameCycle.refl _ _) hd.symm hd.symm] at hq
      omega
    have hne₂ : q ≠ (descentPoint u).1 := fun e => by
      subst e
      rw [between_place_iff (Perm.SameCycle.refl _ _) hd.symm (Perm.SameCycle.refl _ _)] at hq
      omega
    rcases between_place_total hd.symm hr (ne_descentPoint u.2 u).symm
      (fun e => hne₁ (by
        rw [← dualArcFun_involutive hh q, ← e, dualArcFun_descentPoint]))
      (fun e => hne₂ (by rw [← dualArcFun_involutive hh q, ← e, dualArcFun_up])) with hb | hb
    · exact hb
    · have hb' := between_descentPoint hh u hb
      rw [dualArcFun_involutive hh q] at hb'
      exact absurd hb' (not_between_place_swap hd.symm hq)

/-- Seen from the glued region an arc runs between the same points. -/
theorem dualArcFun_reversePoint (p : Point (dualCount h)) :
    dualArcFun hh (reversePoint C.glue C.glue_glue (dualCount_glue hh) p) =
      reversePoint C.glue C.glue_glue (dualCount_glue hh) (dualArcFun hh p) := by
  set g := reversePoint C.glue C.glue_glue (dualCount_glue hh) with hg
  by_cases hp : C.kind p.1 = .glued
  swap
  · have h₁ : C.kind (dualArcFun hh p).1 ≠ .glued := by
      rwa [C.kind_eq_of_sameRegion (sameRegion_dualArcFun hh p)]
    rw [hg, reversePoint_apply_of_eq (C.glue_eq_self hp),
      reversePoint_apply_of_eq (C.glue_eq_self h₁)]
  suffices key : ∀ u : {p : Point (dualCount h) // IsUpPoint h p}, C.kind u.1.1 = .glued →
      dualArcFun hh (g (descentPoint u).1) = g u.1 by
    obtain ⟨u, rfl | rfl⟩ := exists_isUpPoint_or_descentPoint hh p
    · rw [dualArcFun_up, ← key u hp, dualArcFun_involutive hh]
    · rw [dualArcFun_descentPoint,
        key u (by rw [← C.kind_eq_of_sameRegion (sameRegion_descentPoint u), hp])]
  intro u hu
  have hd := sameRegion_descentPoint u
  have hkd : C.kind (descentPoint u).1.1 = .glued := by rw [C.kind_eq_of_sameRegion hd, hu]
  have hup : IsUpPoint h (g (descentPoint u).1) :=
    (isUpPoint_reversePoint_glue hh hkd).2 (descentPoint u).2
  have hlev : ∀ {r}, C.SameRegion u.1.1 r.1 → pointLevel h (g r) =
      pointLevel h r + C.levelJump h u.1.1 := fun {r} hr => by
    rw [hg, pointLevel_reversePoint hh (by rw [C.kind_eq_of_sameRegion hr, hu]),
      levelJump_eq_of_sameRegion hh hu hr]
  have hreg : C.SameRegion (g (descentPoint u).1).1 (g u.1).1 := by
    rw [hg, fst_reversePoint, fst_reversePoint]
    exact sameRegion_glue hkd hd.symm
  rw [show dualArcFun hh (g (descentPoint u).1) = _ from dualArcFun_up hh ⟨_, hup⟩]
  refine descentPoint_eq ⟨_, hup⟩ (fun e => ne_descentPoint u.2 u (g.injective e).symm) hreg ?_
    fun r hr => ?_
  · rw [hlev hd, hlev (Perm.SameCycle.refl _ _), pointLevel_descentPoint]
  · have hk : C.kind (g (descentPoint u).1).1 = .glued := by
      rw [hg, fst_reversePoint, C.kind_glue, hkd]
    have hr' := between_reversePoint (hc := dualCount_glue hh) hk hreg hr
    rw [← hg] at hr'
    have hgg : ∀ x, g (g x) = x := fun x => by
      rw [hg]
      exact Equiv.symm_apply_apply (reversePoint C.glue C.glue_glue (dualCount_glue hh)) x
    rw [hgg, hgg] at hr'
    have hlt := lt_pointLevel_of_between u hr'
    have hreg' : C.SameRegion u.1.1 (g r).1 := hr'.sameRegion
    change pointLevel h r ≠ pointLevel h (g (descentPoint u).1)
    rw [← hgg r, hlev hreg', hlev hd, pointLevel_descentPoint]
    omega

/-- **The pattern dual to a level.** -/
noncomputable def dualPattern : C.Pattern where
  count := dualCount h
  count_flip := dualCount_flip hh
  count_glue := dualCount_glue hh
  count_eq_zero_of_cap d hd := by simp [dualCount, -next_apply, hh.apply_next_cap d hd]
  arc := (dualArcFun_involutive hh).toPerm _
  arc_arc := dualArcFun_involutive hh
  arc_ne p e := by
    have := isUpPoint_dualArcFun hh p
    rw [show dualArcFun hh p = p from e] at this
    exact iff_not_self this
  sameRegion_arc := sameRegion_dualArcFun hh
  between_arc := between_dualArcFun hh
  arc_glue := dualArcFun_reversePoint hh

/-- **A cocycle avoiding the caps is a two-sided surface.** Its dual pattern has as many points on
each dart as the value there, all crossing alike, and no arc returning to its dart. -/
theorem IsCocycle.exists_pattern (hC : C.IsSpherical) {w : Fin C.size → ℤ} (hw : C.IsCocycle w)
    (hcap : ∀ d, C.kind d = .cap → w d = 0) :
    ∃ (P : C.Pattern) (s : Point P.count → Bool), P.IsCoorientation s ∧ P.signedCount s = w ∧
      (∀ d, P.count d = (w d).natAbs) ∧ ∀ p, (P.arc p).1 ≠ p.1 := by
  obtain ⟨h, hh, hw'⟩ := hw.exists_level hC hcap
  have hdiff : ∀ d, h (C.next d) - h d = w d := fun d => by rw [hw']; omega
  refine ⟨dualPattern hh, fun p : Point (dualCount h) => decide (IsUpPoint h p),
    ⟨fun p : Point (dualCount h) => ?_, fun p : Point (dualCount h) => ?_,
      fun (p : Point (dualCount h)) hp => ?_⟩,
    funext fun d => ?_, fun d => congrArg Int.natAbs (hdiff d), fun p e => ?_⟩
  · refine (decide_eq_decide.2 ?_).trans decide_not
    exact isUpPoint_reversePoint_flip hh p
  · refine (decide_eq_decide.2 ?_).trans decide_not
    exact isUpPoint_dualArcFun hh p
  · refine (decide_eq_decide.2 ?_).trans decide_not
    exact isUpPoint_reversePoint_glue hh hp
  · change ∑ _i : Fin (dualCount h d), Pattern.sideSign (decide (h d < h (C.next d))) = w d
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change ((dualCount h d : ℕ) : ℤ) * _ = _
    rw [← hdiff d]
    unfold dualCount Pattern.sideSign
    by_cases hup : h d < h (C.next d) <;>
      simp only [hup, decide_true, decide_false, Bool.false_eq_true, if_true, if_false] <;> omega
  · have := isUpPoint_dualArcFun hh p
    have e' : (dualArcFun hh p).1 = p.1 := e
    simp only [IsUpPoint] at this
    rw [e'] at this
    exact iff_not_self this

end NormalSurfaces.Knottedness.PatternedComplex
