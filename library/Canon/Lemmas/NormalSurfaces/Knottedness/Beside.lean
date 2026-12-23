/-
A pattern beside another, near the ends of the edges.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Band

/-!
# Patterns beside one another

A surface `D` near the vertices of the complex is put beside a surface `P`: on every dart some of
its points come before all of `P` and the others after them. When every arc of `D` joins
neighbouring points of one end, or passes a corner from the last to the first, the arcs of both
are disjoint. The cost and the signed numbers of the union are the sums of those of the two.

## Main definitions

* `PatternedComplex.Pattern.IsOuter`: the points of `D` before and after, with its short arcs.
* `PatternedComplex.Pattern.beside`: the union, with `innerPoint` and `outerPoint`.

## Main results

* `PatternedComplex.Pattern.cost_beside`, `PatternedComplex.Pattern.signedCount_beside`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex} {count : Fin C.size → ℕ}

/-- Two points joined past at most a corner have nothing between them. -/
theorem not_between_of_short {p q : Point count}
    (h : q.1 = p.1 ∧ q.2.1 = p.2.1 + 1 ∨
      q.1 = C.next p.1 ∧ p.2.1 + 1 = count p.1 ∧ q.2.1 = 0) (x : Point count) :
    ¬ Between p.place q.place x.place := by
  rintro ⟨k, hk, hkx, hkq⟩
  have h₁ := hkq 1 hk
  rw [Function.iterate_one] at h₁
  rcases h with ⟨hd, hi⟩ | ⟨hd, hi, hq⟩
  · refine h₁ ?_
    rw [succPlace, dif_pos (show p.place.2.1 < count p.place.1 by
      show p.2.1 + 1 < count p.1
      have h₂ : q.2.1 < count q.1 := q.2.2
      have : count q.1 = count p.1 := by rw [hd]
      omega)]
    exact Place.ext_val hd.symm (show p.2.1 + 1 + 1 = q.2.1 + 1 by omega)
  · have hs : succPlace count p.place = ⟨C.next p.1, 0⟩ := by
      rw [succPlace, dif_neg (show ¬ p.place.2.1 < count p.place.1 by
        show ¬ p.2.1 + 1 < count p.1
        omega)]
      rfl
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · obtain rfl : k = 1 := by omega
      rw [Function.iterate_one, hs] at hkx
      have := congrArg (fun y : Place count => y.2.1) hkx
      simp [Point.place] at this
    · refine hkq 2 hk2 ?_
      have hc : q.2.1 < count q.1 := q.2.2
      have hn : (0 : ℕ) < count (C.next p.1) := by
        have : count q.1 = count (C.next p.1) := by rw [hd]
        omega
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one, hs]
      exact (dif_pos hn).trans (Place.ext_val hd.symm (show 0 + 1 = q.2.1 + 1 by omega))

/-- A pair with nothing between does not cut a chord. -/
theorem between_iff_of_not_between {a : Perm (Point count)} (ha : ∀ x, a (a x) = x)
    (hne : ∀ x, a x ≠ x) (hreg : ∀ x, C.SameRegion x.1 (a x).1) {p : Point count}
    (hp : ∀ x : Point count, ¬ Between p.place (a p).place x.place) {r : Point count} (h₁ : r ≠ p)
    (h₂ : r ≠ a p) :
    Between r.place (a r).place p.place ↔ Between r.place (a r).place (a p).place := by
  by_cases hr : C.SameRegion p.1 r.1
  · exact between_pair_comm (hreg p) hr (hr.trans (hreg r)) h₁ h₂
      (fun e => h₂ (by rw [← e, ha])) (fun e => h₁ (a.injective e)) (hne p).symm (hne r).symm
      (iff_of_false (hp r) (hp (a r)))
  · exact iff_of_false (fun h => hr h.sameRegion.symm)
      fun h => hr ((hreg p).trans h.sameRegion.symm)

/-- **Chords of which some are short are disjoint** once the others are. -/
theorem between_chord {a : Perm (Point count)} (ha : ∀ x, a (a x) = x) (hne : ∀ x, a x ≠ x)
    (hreg : ∀ x, C.SameRegion x.1 (a x).1) {inner : Point count → Prop}
    (hin : ∀ x y, inner x → inner y → Between x.place (a x).place y.place →
      Between x.place (a x).place (a y).place)
    (hshort : ∀ x, ¬ inner x → (∀ y : Point count, ¬ Between x.place (a x).place y.place) ∨
      ∀ y : Point count, ¬ Between (a x).place x.place y.place)
    (x y : Point count) (h : Between x.place (a x).place y.place) :
    Between x.place (a x).place (a y).place := by
  have hyx : y ≠ x := fun e => by
    subst e
    rw [between_place_iff (Perm.SameCycle.refl _ _) (hreg y) (Perm.SameCycle.refl _ _)] at h
    omega
  have hyax : y ≠ a x := fun e => by
    subst e
    rw [between_place_iff (Perm.SameCycle.refl _ _) (hreg x) (hreg x)] at h
    omega
  by_cases hy : inner y
  swap
  · rcases hshort y hy with hy' | hy'
    · exact (between_iff_of_not_between ha hne hreg hy' hyx.symm
        (fun e => hyax (by rw [e, ha]))).1 h
    · have := between_iff_of_not_between ha hne hreg (p := a y) (by rwa [ha])
        (r := x) (fun e => hyax (by rw [e, ha])) (by rw [ha]; exact hyx.symm)
      rw [ha] at this
      exact this.2 h
  by_cases hx : inner x
  · exact hin x y hx hy h
  · rcases hshort x hx with hx' | hx'
    · exact absurd h (hx' y)
    · have hr : C.SameRegion x.1 y.1 := h.sameRegion
      exact (between_swap_iff (hreg x).symm ((hreg x).symm.trans (hr.trans (hreg y)))
        (hne x) (fun e => hyx (a.injective e)) (fun e => hyax (by rw [← e, ha]))).2 (hx' (a y))

namespace Pattern

variable (P D : C.Pattern)

/-- On every dart `lo` points of `D` come first and the others last, and the arcs of `D` are
short. -/
structure IsOuter (lo : Fin C.size → ℕ) : Prop where
  /-- The first points are among the points. -/
  le : ∀ e, lo e ≤ D.count e
  /-- The first points are last ones from the other end. -/
  flip : ∀ e, lo (C.flip e) = D.count e - lo e
  /-- The first points are last ones from the glued region. -/
  glue : ∀ e, C.kind e = .glued → lo (C.glue e) = D.count e - lo e
  /-- An arc joins neighbours at one end or the last point to the next first one. -/
  short : ∀ p, ∃ u v : Point D.count, (u = p ∧ v = D.arc p ∨ u = D.arc p ∧ v = p) ∧
    (v.1 = u.1 ∧ v.2.1 = u.2.1 + 1 ∧ (v.2.1 < lo u.1 ∨ lo u.1 ≤ u.2.1) ∨
      v.1 = C.next u.1 ∧ u.2.1 + 1 = D.count u.1 ∧ lo u.1 ≤ u.2.1 ∧ v.2.1 = 0 ∧ 0 < lo v.1)

variable {P D} {lo : Fin C.size → ℕ} (h : D.IsOuter lo)
include h

/-- A point of `P` among those of the union. -/
def innerPoint (p : Point P.count) : Point (P.count + D.count) :=
  ⟨p.1, ⟨lo p.1 + p.2.1, by
    have := p.2.2
    have := h.le p.1
    simp only [Pi.add_apply]
    omega⟩⟩

/-- A point of `D` among those of the union. -/
def outerPoint (_h : D.IsOuter lo) (q : Point D.count) : Point (P.count + D.count) :=
  ⟨q.1, ⟨if q.2.1 < lo q.1 then q.2.1 else P.count q.1 + q.2.1, by
    have := q.2.2
    simp only [Pi.add_apply]
    split_ifs <;> omega⟩⟩

/-- The points of the union are those of the two. -/
noncomputable def besideEquiv : Point P.count ⊕ Point D.count ≃ Point (P.count + D.count) :=
  Equiv.ofBijective (Sum.elim (innerPoint h) (outerPoint h)) <| by
    constructor
    · rintro (⟨d, i⟩ | ⟨d, i⟩) (⟨e, j⟩ | ⟨e, j⟩) hh <;>
        obtain rfl : d = e := congrArg Sigma.fst hh <;>
        have hv := congrArg (fun x : Point (P.count + D.count) => x.2.1) hh
      · simp only [Sum.elim_inl, innerPoint] at hv
        exact congrArg Sum.inl (Point.ext_val rfl (show i.1 = j.1 by omega))
      · have := i.2
        simp only [Sum.elim_inl, Sum.elim_inr, innerPoint, outerPoint] at hv
        split_ifs at hv <;> omega
      · have := j.2
        simp only [Sum.elim_inl, Sum.elim_inr, innerPoint, outerPoint] at hv
        split_ifs at hv <;> omega
      · simp only [Sum.elim_inr, outerPoint] at hv
        exact congrArg Sum.inr (Point.ext_val rfl (show i.1 = j.1 by split_ifs at hv <;> omega))
    · rintro ⟨d, i, hi⟩
      simp only [Pi.add_apply] at hi
      have := h.le d
      by_cases h₁ : i < lo d
      · exact ⟨Sum.inr ⟨d, ⟨i, by omega⟩⟩, Point.ext_val rfl (if_pos h₁)⟩
      by_cases h₂ : i < lo d + P.count d
      · exact ⟨Sum.inl ⟨d, ⟨i - lo d, by omega⟩⟩,
          Point.ext_val rfl (show lo d + (i - lo d) = i by omega)⟩
      · refine ⟨Sum.inr ⟨d, ⟨i - P.count d, by omega⟩⟩, Point.ext_val rfl ?_⟩
        show (if i - P.count d < lo d then i - P.count d else P.count d + (i - P.count d)) = i
        rw [if_neg (by omega)]
        omega

/-- Reversing edges carries the points of both to their reverses. -/
theorem reversePoint_beside {f : Perm (Fin C.size)} (hf : ∀ d, f (f d) = d)
    {hP : ∀ d, P.count (f d) = P.count d} {hD : ∀ d, D.count (f d) = D.count d}
    {hU : ∀ d, (P.count + D.count) (f d) = (P.count + D.count) d}
    (hlo : ∀ d, f d ≠ d → lo (f d) = D.count d - lo d) :
    (∀ p, reversePoint f hf hU (innerPoint h p) = innerPoint h (reversePoint f hf hP p)) ∧
      ∀ q, reversePoint f hf hU (outerPoint h q) = outerPoint h (reversePoint f hf hD q) := by
  constructor
  · intro p
    by_cases hp : f p.1 = p.1
    · rw [reversePoint_apply_of_eq (p := innerPoint h p) hp, reversePoint_apply_of_eq hp]
    · rw [reversePoint_apply_of_ne (p := innerPoint h p) hp, reversePoint_apply_of_ne hp]
      refine Point.ext_val rfl ?_
      show (P.count + D.count) p.1 - 1 - (lo p.1 + p.2.1) = lo (f p.1) + (P.count p.1 - 1 - p.2.1)
      have := p.2.2
      have := h.le p.1
      simp only [Pi.add_apply, hlo p.1 hp]
      omega
  · intro q
    by_cases hq : f q.1 = q.1
    · rw [reversePoint_apply_of_eq (p := outerPoint h q) hq, reversePoint_apply_of_eq hq]
    · rw [reversePoint_apply_of_ne (p := outerPoint h q) hq, reversePoint_apply_of_ne hq]
      refine Point.ext_val rfl ?_
      show (P.count + D.count) q.1 - 1 - (if q.2.1 < lo q.1 then q.2.1 else P.count q.1 + q.2.1) =
        if D.count q.1 - 1 - q.2.1 < lo (f q.1) then D.count q.1 - 1 - q.2.1
          else P.count (f q.1) + (D.count q.1 - 1 - q.2.1)
      have := q.2.2
      have := h.le q.1
      simp only [Pi.add_apply, hlo q.1 hq, hP]
      split_ifs <;> omega

/-- The other end of the arc in the union. -/
noncomputable def besideArc : Perm (Point (P.count + D.count)) :=
  (besideEquiv h).symm.trans ((Equiv.sumCongr P.arc D.arc).trans (besideEquiv h))

/-- The arcs at the points of `P` in the union. -/
theorem besideArc_innerPoint (p : Point P.count) :
    besideArc h (innerPoint h p) = innerPoint h (P.arc p) := by
  show besideEquiv h (Equiv.sumCongr P.arc D.arc ((besideEquiv h).symm
    (besideEquiv h (Sum.inl p)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The arcs at the points of `D` in the union. -/
theorem besideArc_outerPoint (q : Point D.count) :
    besideArc (P := P) h (outerPoint h q) = outerPoint h (D.arc q) := by
  show besideEquiv h (Equiv.sumCongr P.arc D.arc ((besideEquiv h).symm
    (besideEquiv h (Sum.inr q)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The order of the points of `P` along a rim is kept. -/
theorem rimPos_innerPoint_lt_iff {a : Fin C.size} {x y : Point P.count}
    (hx : C.SameRegion a x.1) (hy : C.SameRegion a y.1) :
    rimPos a (innerPoint h x) < rimPos a (innerPoint h y) ↔ rimPos a x < rimPos a y := by
  have ex := (dartDist_spec hx).2
  have ey := (dartDist_spec hy).2
  have := h.le x.1
  have := h.le y.1
  have := x.2.2
  have := y.2.2
  show rimOffset _ _ (dartDist a x.1) + (lo x.1 + x.2.1 + 1) <
      rimOffset _ _ (dartDist a y.1) + (lo y.1 + y.2.1 + 1) ↔
    rimOffset _ _ (dartDist a x.1) + (x.2.1 + 1) <
      rimOffset _ _ (dartDist a y.1) + (y.2.1 + 1)
  rw [rimOffset_add_lt_iff (by rw [ex]; simp only [Pi.add_apply]; omega)
    (by rw [ey]; simp only [Pi.add_apply]; omega),
    rimOffset_add_lt_iff (by rw [ex]; omega) (by rw [ey]; omega)]
  refine or_congr_right (and_congr_right fun e => ?_)
  have : lo x.1 = lo y.1 := by rw [← ex, ← ey, e]
  omega

/-- The cyclic order of the points of `P` is kept. -/
theorem between_innerPoint (p q r : Point P.count) (hq : C.SameRegion p.1 q.1) :
    Between (innerPoint h p).place (innerPoint h q).place (innerPoint h r).place ↔
      Between p.place q.place r.place := by
  by_cases hr : C.SameRegion p.1 r.1
  swap
  · exact iff_of_false (fun e => hr e.sameRegion) fun e => hr e.sameRegion
  have hself : C.SameRegion p.1 p.1 := Perm.SameCycle.refl _ _
  have hlt := fun {x y : Point P.count} => rimPos_innerPoint_lt_iff (x := x) (y := y) h (a := p.1)
  rw [between_place_iff (p := innerPoint h p) hself hq hr, between_place_iff hself hq hr]
  simp only [hlt hq hself, hlt hr hq, hlt hself hr]

/-- An arc of `D` has nothing between its ends. -/
theorem not_between_outerPoint (q : Point D.count) :
    (∀ x : Point (P.count + D.count), ¬ Between (outerPoint (P := P) h q).place
        (besideArc h (outerPoint h q)).place x.place) ∨
      ∀ x : Point (P.count + D.count), ¬ Between (besideArc h (outerPoint h q)).place
        (outerPoint (P := P) h q).place x.place := by
  rw [besideArc_outerPoint]
  obtain ⟨u, v, huv, hs⟩ := h.short q
  have hshort : ∀ x : Point (P.count + D.count), ¬ Between (outerPoint (P := P) h u).place
      (outerPoint h v).place x.place := by
    refine not_between_of_short ?_
    rcases hs with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃, h₄, h₅⟩
    · refine Or.inl ⟨h₁, ?_⟩
      show (if v.2.1 < lo v.1 then v.2.1 else P.count v.1 + v.2.1) =
        (if u.2.1 < lo u.1 then u.2.1 else P.count u.1 + u.2.1) + 1
      have : lo v.1 = lo u.1 := congrArg lo h₁
      have : P.count v.1 = P.count u.1 := congrArg P.count h₁
      split_ifs <;> omega
    · refine Or.inr ⟨h₁, ?_, ?_⟩
      · show (if u.2.1 < lo u.1 then u.2.1 else P.count u.1 + u.2.1) + 1 =
          (P.count + D.count) u.1
        rw [if_neg (by omega), Pi.add_apply]
        omega
      · show (if v.2.1 < lo v.1 then v.2.1 else P.count v.1 + v.2.1) = 0
        rw [if_pos (by omega), h₄]
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Or.inl hshort, Or.inr hshort]

omit h in
/-- The numbers of the union are those seen from the other end. -/
theorem count_add_flip (d : Fin C.size) :
    (P.count + D.count) (C.flip d) = (P.count + D.count) d := by
  simp [P.count_flip, D.count_flip]

omit h in
/-- The numbers of the union are those seen from the glued region. -/
theorem count_add_glue (d : Fin C.size) :
    (P.count + D.count) (C.glue d) = (P.count + D.count) d := by
  simp [P.count_glue, D.count_glue]

/-- **The two patterns beside one another.** -/
noncomputable def beside (P : C.Pattern) : C.Pattern where
  count := P.count + D.count
  count_flip := count_add_flip
  count_glue := count_add_glue
  count_eq_zero_of_cap d hd := by
    simp [P.count_eq_zero_of_cap d hd, D.count_eq_zero_of_cap d hd]
  arc := besideArc h
  arc_arc x := by
    obtain ⟨p | q, rfl⟩ := (besideEquiv h).surjective x
    · show besideArc h (besideArc h (innerPoint h p)) = innerPoint h p
      rw [besideArc_innerPoint, besideArc_innerPoint, P.arc_arc]
    · show besideArc h (besideArc h (outerPoint h q)) = outerPoint h q
      rw [besideArc_outerPoint, besideArc_outerPoint, D.arc_arc]
  arc_ne x e := by
    obtain ⟨p | q, rfl⟩ := (besideEquiv h).surjective x
    · exact P.arc_ne p (Sum.inl.inj ((besideEquiv h).injective
        ((besideArc_innerPoint h p).symm.trans e)))
    · exact D.arc_ne q (Sum.inr.inj ((besideEquiv h).injective
        ((besideArc_outerPoint h q).symm.trans e)))
  sameRegion_arc x := by
    obtain ⟨p | q, rfl⟩ := (besideEquiv h).surjective x
    · show C.SameRegion p.1 (besideArc h (innerPoint h p)).1
      rw [besideArc_innerPoint]
      exact P.sameRegion_arc p
    · show C.SameRegion q.1 (besideArc h (outerPoint h q)).1
      rw [besideArc_outerPoint]
      exact D.sameRegion_arc q
  between_arc := by
    have hinv : ∀ x, besideArc (P := P) h (besideArc h x) = x := fun x => by
      obtain ⟨p | q, rfl⟩ := (besideEquiv h).surjective x
      · show besideArc h (besideArc h (innerPoint h p)) = innerPoint h p
        rw [besideArc_innerPoint, besideArc_innerPoint, P.arc_arc]
      · show besideArc h (besideArc h (outerPoint h q)) = outerPoint h q
        rw [besideArc_outerPoint, besideArc_outerPoint, D.arc_arc]
    refine between_chord hinv (fun x e => ?_) (fun x => ?_)
      (inner := fun x => ∃ p, x = innerPoint h p) ?_ fun x hx => ?_
    · obtain ⟨p | q, rfl⟩ := (besideEquiv h).surjective x
      · exact P.arc_ne p (Sum.inl.inj ((besideEquiv h).injective
          ((besideArc_innerPoint h p).symm.trans e)))
      · exact D.arc_ne q (Sum.inr.inj ((besideEquiv h).injective
          ((besideArc_outerPoint h q).symm.trans e)))
    · obtain ⟨p | q, rfl⟩ := (besideEquiv h).surjective x
      · show C.SameRegion p.1 (besideArc h (innerPoint h p)).1
        rw [besideArc_innerPoint]
        exact P.sameRegion_arc p
      · show C.SameRegion q.1 (besideArc h (outerPoint h q)).1
        rw [besideArc_outerPoint]
        exact D.sameRegion_arc q
    · rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ hb
      rw [besideArc_innerPoint] at hb ⊢
      rw [besideArc_innerPoint, between_innerPoint h _ _ _ (P.sameRegion_arc p)] at *
      exact P.between_arc p q hb
    · obtain ⟨p | q, rfl⟩ := (besideEquiv h).surjective x
      · exact absurd ⟨p, rfl⟩ hx
      · exact not_between_outerPoint h q
  arc_glue x := by
    obtain ⟨hi, ho⟩ := reversePoint_beside h (f := C.glue) C.glue_glue (hP := P.count_glue)
      (hD := D.count_glue) (hU := count_add_glue)
      fun d hd => h.glue d ((C.glue_ne_iff d).1 hd)
    obtain ⟨p | q, rfl⟩ := (besideEquiv h).surjective x
    · show besideArc h (reversePoint _ _ _ (innerPoint h p)) =
        reversePoint _ _ _ (besideArc h (innerPoint h p))
      rw [hi, besideArc_innerPoint, besideArc_innerPoint, hi]
      exact congrArg _ (P.arc_gluePoint p)
    · show besideArc h (reversePoint _ _ _ (outerPoint h q)) =
        reversePoint _ _ _ (besideArc h (outerPoint h q))
      rw [ho, besideArc_outerPoint, besideArc_outerPoint, ho]
      exact congrArg _ (D.arc_gluePoint q)

/-- Seen from the other side the points stay in their patterns. -/
theorem flipPoint_beside :
    (∀ p, (beside h P).flipPoint (innerPoint h p) = innerPoint h (P.flipPoint p)) ∧
      ∀ q, (beside h P).flipPoint (outerPoint h q) = outerPoint h (D.flipPoint q) :=
  reversePoint_beside h (f := C.flip) C.flip_flip (hP := P.count_flip) (hD := D.count_flip)
    (hU := count_add_flip) fun d _ => h.flip d

/-- Seen from the glued region the points stay in their patterns. -/
theorem gluePoint_beside :
    (∀ p, (beside h P).gluePoint (innerPoint h p) = innerPoint h (P.gluePoint p)) ∧
      ∀ q, (beside h P).gluePoint (outerPoint h q) = outerPoint h (D.gluePoint q) :=
  reversePoint_beside h (f := C.glue) C.glue_glue (hP := P.count_glue) (hD := D.count_glue)
    (hU := count_add_glue) fun d hd => h.glue d ((C.glue_ne_iff d).1 hd)

/-- A flag of the double of one of the two, in the double of the union. -/
theorem doubleSwap_beside (i : Bool) :
    (∀ p, doubleSwap (beside h P).gluePoint (beside h P).gluePoint_gluePoint
        (innerPoint h p, i) =
      (innerPoint h (doubleSwap P.gluePoint P.gluePoint_gluePoint (p, i)).1,
        (doubleSwap P.gluePoint P.gluePoint_gluePoint (p, i)).2)) ∧
    ∀ q, doubleSwap (beside h P).gluePoint (beside h P).gluePoint_gluePoint
        (outerPoint h q, i) =
      (outerPoint h (doubleSwap D.gluePoint D.gluePoint_gluePoint (q, i)).1,
        (doubleSwap D.gluePoint D.gluePoint_gluePoint (q, i)).2) := by
  constructor <;> intro x <;> rw [doubleSwap_apply, doubleSwap_apply]
  · rw [(gluePoint_beside h).1]
    by_cases hx : P.gluePoint x = x
    · rw [if_pos (by rw [hx]), if_pos hx]
      rfl
    · exact (if_neg fun e => hx (Sum.inl.inj ((besideEquiv h).injective e))).trans
        (by rw [if_neg hx]; rfl)
  · rw [(gluePoint_beside h).2]
    by_cases hx : D.gluePoint x = x
    · rw [if_pos (by rw [hx]), if_pos hx]
      rfl
    · exact (if_neg fun e => hx (Sum.inr.inj ((besideEquiv h).injective e))).trans
        (by rw [if_neg hx]; rfl)

/-- **The defects of the doubles add up.** -/
theorem doubleDefect_beside : (beside h P).doubleDefect = P.doubleDefect + D.doubleDefect := by
  classical
  set U := beside h P
  let e : (Point P.count × Bool) ⊕ (Point D.count × Bool) ≃ Point U.count × Bool :=
    (Equiv.sumProdDistrib _ _ Bool).symm.trans ((besideEquiv h).prodCongr (Equiv.refl Bool))
  let K : Set (Point U.count × Bool) := {u | ∃ x, e (Sum.inl x) = u}
  have hK : ∀ x, e (Sum.inr x) ∈ Kᶜ := fun x ⟨y, hy⟩ =>
    Sum.inl_ne_inr (e.injective hy)
  have iff_of : ∀ {g : Perm (Point U.count × Bool)} {gP : Perm (Point P.count × Bool)}
      {gD : Perm (Point D.count × Bool)},
      (∀ x, g (e (Sum.inl x)) = e (Sum.inl (gP x))) →
      (∀ y, g (e (Sum.inr y)) = e (Sum.inr (gD y))) → ∀ u, g u ∈ K ↔ u ∈ K := by
    intro g gP gD hl hr u
    obtain ⟨x | y, rfl⟩ := e.surjective u
    · exact iff_of_true ⟨_, (hl x).symm⟩ ⟨x, rfl⟩
    · exact iff_of_false (by rw [hr]; exact hK _) (hK y)
  have l₀ : ∀ x, doublePerm U.arc (e (Sum.inl x)) = e (Sum.inl (doublePerm P.arc x)) :=
    fun x => Prod.ext (besideArc_innerPoint h x.1) rfl
  have r₀ : ∀ y, doublePerm U.arc (e (Sum.inr y)) = e (Sum.inr (doublePerm D.arc y)) :=
    fun y => Prod.ext (besideArc_outerPoint h y.1) rfl
  have l₁ : ∀ x, doublePerm U.flipPoint (e (Sum.inl x)) =
      e (Sum.inl (doublePerm P.flipPoint x)) := fun x => Prod.ext ((flipPoint_beside h).1 x.1) rfl
  have r₁ : ∀ y, doublePerm U.flipPoint (e (Sum.inr y)) =
      e (Sum.inr (doublePerm D.flipPoint y)) := fun y => Prod.ext ((flipPoint_beside h).2 y.1) rfl
  have l₂ : ∀ x, doubleSwap U.gluePoint U.gluePoint_gluePoint (e (Sum.inl x)) =
      e (Sum.inl (doubleSwap P.gluePoint P.gluePoint_gluePoint x)) := fun x =>
    (doubleSwap_beside h x.2).1 x.1
  have r₂ : ∀ y, doubleSwap U.gluePoint U.gluePoint_gluePoint (e (Sum.inr y)) =
      e (Sum.inr (doubleSwap D.gluePoint D.gluePoint_gluePoint y)) := fun y =>
    (doubleSwap_beside h y.2).2 y.1
  let eP : Point P.count × Bool ≃ K :=
    Equiv.ofBijective (fun x => ⟨e (Sum.inl x), x, rfl⟩)
      ⟨fun x y hxy => Sum.inl.inj (e.injective (congrArg Subtype.val hxy)),
        fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  let eD : Point D.count × Bool ≃ (Kᶜ : Set (Point U.count × Bool)) :=
    Equiv.ofBijective (fun y => ⟨e (Sum.inr y), hK y⟩)
      ⟨fun x y hxy => Sum.inr.inj (e.injective (congrArg Subtype.val hxy)), fun ⟨u, hu⟩ => by
        obtain ⟨x | y, rfl⟩ := e.surjective u
        · exact absurd ⟨x, rfl⟩ hu
        · exact ⟨y, rfl⟩⟩
  have eqP : P.doubleDefect = FlagMove.defect ((doublePerm U.arc).subtypePerm (iff_of l₀ r₀))
      ((doublePerm U.flipPoint).subtypePerm (iff_of l₁ r₁))
      ((doubleSwap U.gluePoint U.gluePoint_gluePoint).subtypePerm (iff_of l₂ r₂)) :=
    FlagMove.defect_congr eP (fun x => Subtype.ext (l₀ x).symm) (fun x => Subtype.ext (l₁ x).symm)
      fun x => Subtype.ext (l₂ x).symm
  have eqD : D.doubleDefect = FlagMove.defect
      ((doublePerm U.arc).subtypePerm (FlagMove.apply_mem_compl_iff (iff_of l₀ r₀)))
      ((doublePerm U.flipPoint).subtypePerm (FlagMove.apply_mem_compl_iff (iff_of l₁ r₁)))
      ((doubleSwap U.gluePoint U.gluePoint_gluePoint).subtypePerm
        (FlagMove.apply_mem_compl_iff (iff_of l₂ r₂))) :=
    FlagMove.defect_congr eD (fun x => Subtype.ext (r₀ x).symm) (fun x => Subtype.ext (r₁ x).symm)
      fun x => Subtype.ext (r₂ x).symm
  rw [eqP, eqD]
  exact FlagMove.defect_eq_add _ _ _

/-- **The costs add up.** -/
theorem cost_beside : (beside h P).cost = P.cost + D.cost := by
  have e₁ := (beside h P).two_mul_crossings
  have e₂ := P.two_mul_crossings
  have e₃ := D.two_mul_crossings
  change _ = ∑ d with _, (P.count d + D.count d) at e₁
  rw [Finset.sum_add_distrib] at e₁
  have := doubleDefect_beside (P := P) h
  unfold cost
  omega

/-- The signs of the two together. -/
noncomputable def besideSign (s : Point P.count → Bool) (t : Point D.count → Bool) :
    Point (beside h P).count → Bool := fun x => Sum.elim s t ((besideEquiv h).symm x)

/-- The signs at the points of the two. -/
theorem besideSign_apply (s : Point P.count → Bool) (t : Point D.count → Bool) :
    (∀ p, besideSign h s t (innerPoint h p) = s p) ∧
      ∀ q, besideSign h s t (outerPoint h q) = t q :=
  ⟨fun p => congrArg (Sum.elim s t) ((besideEquiv h).symm_apply_apply (Sum.inl p)),
    fun q => congrArg (Sum.elim s t) ((besideEquiv h).symm_apply_apply (Sum.inr q))⟩

/-- The signs of two coorientations make one. -/
theorem isCoorientation_beside {s : Point P.count → Bool} {t : Point D.count → Bool}
    (hs : P.IsCoorientation s) (ht : D.IsCoorientation t) :
    (beside h P).IsCoorientation (besideSign h s t) := by
  obtain ⟨vi, vo⟩ := besideSign_apply h s t
  refine ⟨fun x => ?_, fun x => ?_, fun x hx => ?_⟩ <;>
    obtain ⟨p | q, rfl⟩ := (besideEquiv h).surjective x
  · show besideSign h s t ((beside h P).flipPoint (innerPoint h p)) =
      !besideSign h s t (innerPoint h p)
    rw [(flipPoint_beside h).1, vi, vi, hs.flip]
  · show besideSign h s t ((beside h P).flipPoint (outerPoint h q)) =
      !besideSign h s t (outerPoint h q)
    rw [(flipPoint_beside h).2, vo, vo, ht.flip]
  · show besideSign h s t (besideArc h (innerPoint h p)) = !besideSign h s t (innerPoint h p)
    rw [besideArc_innerPoint, vi, vi, hs.arc]
  · show besideSign h s t (besideArc h (outerPoint h q)) = !besideSign h s t (outerPoint h q)
    rw [besideArc_outerPoint, vo, vo, ht.arc]
  · show besideSign h s t ((beside h P).gluePoint (innerPoint h p)) =
      !besideSign h s t (innerPoint h p)
    rw [(gluePoint_beside h).1, vi, vi, hs.glue p hx]
  · show besideSign h s t ((beside h P).gluePoint (outerPoint h q)) =
      !besideSign h s t (outerPoint h q)
    rw [(gluePoint_beside h).2, vo, vo, ht.glue q hx]

/-- **The signed numbers add up.** -/
theorem signedCount_beside (s : Point P.count → Bool) (t : Point D.count → Bool) :
    (beside h P).signedCount (besideSign h s t) = P.signedCount s + D.signedCount t := by
  classical
  obtain ⟨vi, vo⟩ := besideSign_apply h s t
  funext d
  have key : ∀ {n : Fin C.size → ℕ} (F : Point n → ℤ),
      ∑ x : Point n with x.1 = d, F x = ∑ i, F ⟨d, i⟩ := fun {n} F => by
    rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single d]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  show ∑ i, sideSign (besideSign h s t ⟨d, i⟩) =
    (∑ i, sideSign (s ⟨d, i⟩)) + ∑ i, sideSign (t ⟨d, i⟩)
  rw [← key fun x => sideSign (besideSign h s t x), ← key fun x => sideSign (s x),
    ← key fun x => sideSign (t x), Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  refine ((besideEquiv h).sum_comp _).symm.trans ((Fintype.sum_sum_type _).trans ?_)
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_)
    (Finset.sum_congr rfl fun q _ => ?_)
  · exact if_congr Iff.rfl (congrArg sideSign (vi p)) rfl
  · exact if_congr Iff.rfl (congrArg sideSign (vo q)) rfl

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
