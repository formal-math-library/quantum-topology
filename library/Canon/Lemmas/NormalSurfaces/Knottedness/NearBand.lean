/-
Bands between a surface near the vertices and the nearest arc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Beside
import Canon.Lemmas.NormalSurfaces.Knottedness.Separation

/-!
# Bands to the nearest arc

When a surface near the vertices is put beside another, its point before or after all points of
the other on a rim faces the first end of an arc of the other that no arc parts from the corner.

## Main results

* `PatternedComplex.Pattern.isBandable_beside`: the two points may be banded.
* `PatternedComplex.Pattern.not_flagSetoid_beside`: they are in different components.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles

variable {C : PatternedComplex} {P D : C.Pattern} {lo : Fin C.size → ℕ} (h : D.IsOuter lo)

/-- An arc is free at a corner: the arcs that start before it end before it. -/
def IsFirst (P : C.Pattern) (a : Fin C.size) (c : Point P.count) : Prop :=
  C.SameRegion a c.1 ∧
    ∀ r : Point P.count, C.SameRegion a r.1 → rimPos a r < rimPos a c →
      rimPos a (P.arc r) < rimPos a c

/-- A free arc starts at its first end. -/
theorem IsFirst.lt_arc {a : Fin C.size} {c : Point P.count} (hc : P.IsFirst a c) :
    rimPos a c < rimPos a (P.arc c) := by
  have ha := hc.1.trans (P.sameRegion_arc c)
  rcases lt_trichotomy (rimPos a c) (rimPos a (P.arc c)) with e | e | e
  · exact e
  · exact absurd (eq_of_rimPos_eq hc.1 ha e).symm (P.arc_ne c)
  · exact absurd (hc.2 _ ha e) (by simp [P.arc_arc])

include h

/-- The first points of the outer surface come before all others. -/
theorem rimPos_outerPoint_lt {a : Fin C.size} {q : Point D.count} (hq : q.1 = a)
    (hlo : q.2.1 < lo a) {x : Point P.count} (hx : C.SameRegion a x.1) :
    rimPos a (outerPoint (P := P) h q) < rimPos a (innerPoint h x) := by
  subst hq
  have e : rimPos q.1 (outerPoint (P := P) h q) = q.2.1 + 1 :=
    (rimPos_self (outerPoint (P := P) h q)).trans (congrArg (· + 1) (if_pos hlo))
  have := q.2.2
  rw [e]
  by_contra hle
  have hx' : x.1 = q.1 := fst_eq_of_rimPos_le (p := innerPoint h x) hx
    (by simp only [Pi.add_apply]; omega)
  have e' : rimPos q.1 (innerPoint h x) = (innerPoint h x).2.1 + 1 := by
    simp [rimPos, show (innerPoint h x).1 = q.1 from hx', dartDist_self]
  have : (innerPoint h x).2.1 = lo q.1 + x.2.1 := congrArg (lo · + x.2.1) hx'
  omega

/-- The last points of the outer surface on the dart before a corner come after all others. -/
theorem rimPos_innerPoint_lt {a : Fin C.size} {q : Point D.count} (hq : C.next q.1 = a)
    (hlo : lo q.1 ≤ q.2.1) {x : Point P.count} (hx : C.SameRegion a x.1) :
    rimPos a (innerPoint h x) < rimPos a (outerPoint (P := P) h q) := by
  have hreg : C.SameRegion a q.1 := by
    rw [← hq]
    exact (sameRegion_iterate_next 1 q.1).symm
  obtain ⟨hxl, hxe⟩ := dartDist_spec hx
  obtain ⟨hql, hqe⟩ := dartDist_spec hreg
  have hper : dartDist a q.1 + 1 = minimalPeriod C.next a := by
    by_contra hne
    have hstep : C.next^[dartDist a q.1 + 1] a = C.next^[0] a := by
      rw [iterate_succ_apply', hqe, hq]
      rfl
    exact absurd (iterate_injOn_Iio_minimalPeriod (show dartDist a q.1 + 1 < _ by omega)
      (minimalPeriod_next_pos a) hstep) (Nat.succ_ne_zero _)
  rcases Nat.lt_or_ge (dartDist a x.1) (dartDist a q.1) with e | e
  · exact rimPos_lt_rimPos_of_dartDist_lt (p := innerPoint h x) hx e
  have hd : x.1 = q.1 := by
    rw [← hxe, show dartDist a x.1 = dartDist a q.1 by omega, hqe]
  have hlo' : lo x.1 = lo q.1 := congrArg lo hd
  have hP : P.count x.1 = P.count q.1 := congrArg P.count hd
  have := x.2.2
  show rimOffset _ a (dartDist a x.1) + (lo x.1 + x.2.1 + 1) <
    rimOffset _ a (dartDist a q.1) + ((if q.2.1 < lo q.1 then _ else P.count q.1 + q.2.1) + 1)
  rw [if_neg (by omega), show dartDist a x.1 = dartDist a q.1 by omega]
  omega

/-- **A point at the end of the rim faces the first free arc.** -/
theorem isBandable_beside {a : Fin C.size} (hk : C.kind a ≠ .glued) {q : Point D.count}
    (hq : C.SameRegion a q.1) {c : Point P.count} (hc : P.IsFirst a c)
    (hext : (∀ x : Point P.count, C.SameRegion a x.1 →
        rimPos a (outerPoint (P := P) h q) < rimPos a (innerPoint h x)) ∨
      ∀ x : Point P.count, C.SameRegion a x.1 →
        rimPos a (innerPoint h x) < rimPos a (outerPoint (P := P) h q))
    (hside : ¬ Between (outerPoint (P := P) h q).place (innerPoint h c).place
      (outerPoint (P := P) h (D.arc q)).place) :
    (beside h P).IsBandable (outerPoint h q) (innerPoint h c) := by
  have hkq : C.kind q.1 ≠ .glued := by rwa [C.kind_eq_of_sameRegion hq]
  refine ⟨⟨hq.symm.trans hc.1, fun e => ?_, fun e => ?_, fun r r₁ r₂ r₃ r₄ => ?_, ?_⟩,
    fun e => absurd e hkq⟩
  · exact Sum.inr_ne_inl ((besideEquiv h).injective (e : _))
  · rw [show (beside h P).arc (outerPoint h q) = _ from besideArc_outerPoint h q] at e
    exact Sum.inr_ne_inl ((besideEquiv h).injective (e : _))
  · by_cases hr : C.SameRegion a r.1
    swap
    · exact iff_of_false (fun e => hr (hq.trans e.sameRegion.symm))
        fun e => hr (hc.1.trans e.sameRegion.symm)
    obtain ⟨x | x, rfl⟩ := (besideEquiv h).surjective r
    · change C.SameRegion a x.1 at hr
      have hax := hr.trans (P.sameRegion_arc x)
      rw [show (beside h P).arc (besideEquiv h (Sum.inl x)) = innerPoint h (P.arc x) from
        besideArc_innerPoint h x]
      refine (between_place_iff (p := innerPoint h x) (q := innerPoint h (P.arc x))
          (r := outerPoint h q) (d := a) hr hax hq).trans (Iff.trans ?_
        (between_place_iff (p := innerPoint h x) (q := innerPoint h (P.arc x))
          (r := innerPoint h c) (d := a) hr hax hc.1).symm)
      have h₁ := hc.2 x hr
      have h₂ := hc.2 (P.arc x) hax
      rw [P.arc_arc] at h₂
      simp only [← rimPos_innerPoint_lt_iff h hr hc.1, ← rimPos_innerPoint_lt_iff h hax hc.1]
        at h₁ h₂
      have e₁ : rimPos a (innerPoint h x) ≠ rimPos a (innerPoint h c) := fun e =>
        r₃ (eq_of_rimPos_eq (p := innerPoint h x) (q := innerPoint h c) hr hc.1 e)
      have e₂ : rimPos a (innerPoint h (P.arc x)) ≠ rimPos a (innerPoint h c) := fun e => by
        have := Sum.inl.inj ((besideEquiv h).injective
          (eq_of_rimPos_eq (p := innerPoint h (P.arc x)) (q := innerPoint h c) hax hc.1 e : _))
        refine r₄ ?_
        rw [show (beside h P).arc (innerPoint h c) = _ from besideArc_innerPoint h c, ← this,
          P.arc_arc]
        rfl
      rcases hext with he | he <;>
      · have := he x hr
        have := he (P.arc x) hax
        have := he c hc.1
        omega
    · have hsh := not_between_outerPoint (P := P) h x
      change C.SameRegion a x.1 at hr
      have hax := hr.trans (D.sameRegion_arc x)
      have hax' : C.SameRegion a (besideArc h (outerPoint (P := P) h x)).1 := by
        rw [besideArc_outerPoint]
        exact hax
      show Between (outerPoint h x).place (besideArc h (outerPoint h x)).place _ ↔
        Between (outerPoint h x).place (besideArc h (outerPoint h x)).place _
      rcases hsh with e | e
      · exact iff_of_false (e _) (e _)
      · have hself : C.SameRegion (besideArc h (outerPoint (P := P) h x)).1
            (outerPoint (P := P) h x).1 :=
          hax'.symm.trans hr
        have hne : besideArc h (outerPoint (P := P) h x) ≠ outerPoint h x :=
          (beside h P).arc_ne _
        have e₁ : (innerPoint h c : Point (P.count + D.count)) ≠
            besideArc h (outerPoint (P := P) h x) := by
          rw [besideArc_outerPoint]
          exact fun e' => Sum.inl_ne_inr ((besideEquiv h).injective (e' : _))
        have e₂ : outerPoint (P := P) h q ≠ besideArc h (outerPoint (P := P) h x) := fun e' =>
          r₂ (by
            show outerPoint h x = _
            rw [e']
            exact ((beside h P).arc_arc _).symm)
        exact iff_of_true
          ((between_swap_iff (r := outerPoint h q) hself (hax'.symm.trans hq) hne e₂
            fun e' => r₁ e'.symm).2 (e _))
          ((between_swap_iff (r := innerPoint h c) hself (hax'.symm.trans hc.1) hne e₁
            fun e' => r₃ e'.symm).2 (e _))
  · rw [show (beside h P).arc (outerPoint h q) = _ from besideArc_outerPoint h q,
      show (beside h P).arc (innerPoint h c) = _ from besideArc_innerPoint h c]
    refine iff_of_false hside fun e => ?_
    have e := (between_place_iff (p := outerPoint h q) (q := innerPoint h c)
      (r := innerPoint h (P.arc c)) (d := a) hq hc.1 (hc.1.trans (P.sameRegion_arc c))).1 e
    have := (rimPos_innerPoint_lt_iff h hc.1 (hc.1.trans (P.sameRegion_arc c))).2 hc.lt_arc
    rcases hext with he | he <;>
    · have := he c hc.1
      have := he _ (hc.1.trans (P.sameRegion_arc c))
      omega

/-- The two surfaces are apart. -/
theorem not_flagSetoid_beside (p : Point P.count) (q : Point D.count) :
    ¬ FlagSurface.flagSetoid (beside h P).arc (beside h P).flipPoint (beside h P).gluePoint
      (outerPoint h q) (innerPoint h p) := by
  intro e
  let side : Point (beside h P).count → Bool := fun x => ((besideEquiv h).symm x).isLeft
  have hl : ∀ x, side (innerPoint h x) = true := fun x => by
    show ((besideEquiv h).symm (besideEquiv h (Sum.inl x))).isLeft = true
    rw [Equiv.symm_apply_apply]
    rfl
  have hr : ∀ x, side (outerPoint h x) = false := fun x => by
    show ((besideEquiv h).symm (besideEquiv h (Sum.inr x))).isLeft = false
    rw [Equiv.symm_apply_apply]
    rfl
  have := FlagSurface.flagSetoid_le (r := Setoid.ker side) (fun x => ?_) (fun x => ?_)
    (fun x => ?_) e
  · have e' : side (outerPoint h q) = side (innerPoint h p) := this
    rw [hl, hr] at e'
    exact Bool.noConfusion e'
  all_goals
    obtain ⟨y | y, rfl⟩ := (besideEquiv h).surjective x
  · show side (innerPoint h y) = side (besideArc h (innerPoint h y))
    rw [besideArc_innerPoint, hl, hl]
  · show side (outerPoint h y) = side (besideArc h (outerPoint h y))
    rw [besideArc_outerPoint, hr, hr]
  · show side (innerPoint h y) = side ((beside h P).flipPoint (innerPoint h y))
    rw [(flipPoint_beside h).1, hl, hl]
  · show side (outerPoint h y) = side ((beside h P).flipPoint (outerPoint h y))
    rw [(flipPoint_beside h).2, hr, hr]
  · show side (innerPoint h y) = side ((beside h P).gluePoint (innerPoint h y))
    rw [(gluePoint_beside h).1, hl, hl]
  · show side (outerPoint h y) = side ((beside h P).gluePoint (outerPoint h y))
    rw [(gluePoint_beside h).2, hr, hr]

/-- The curves of the first surface are curves of the union. -/
theorem sameCurve_innerPoint {x y : Point P.count} (hxy : P.SameCurve x y) :
    (beside h P).SameCurve (innerPoint h x) (innerPoint h y) :=
  circleSetoid_le
    (r := (circleSetoid (beside h P).arc (beside h P).flipPoint).comap (innerPoint h))
    (fun z => by
      have := (beside h P).sameCurve_arc (innerPoint h z)
      rwa [show (beside h P).arc (innerPoint h z) = _ from besideArc_innerPoint h z] at this)
    (fun z => by
      have := (beside h P).sameCurve_flipPoint (innerPoint h z)
      rwa [(flipPoint_beside h).1] at this) hxy

/-- The curves of the outer surface are curves of the union. -/
theorem sameCurve_outerPoint {x y : Point D.count} (hxy : D.SameCurve x y) :
    (beside h P).SameCurve (outerPoint h x) (outerPoint h y) :=
  circleSetoid_le
    (r := (circleSetoid (beside h P).arc (beside h P).flipPoint).comap (outerPoint h))
    (fun z => by
      have := (beside h P).sameCurve_arc (outerPoint h z)
      rwa [show (beside h P).arc (outerPoint h z) = _ from besideArc_outerPoint h z] at this)
    (fun z => by
      have := (beside h P).sameCurve_flipPoint (outerPoint h z)
      rwa [(flipPoint_beside h).2] at this) hxy

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
