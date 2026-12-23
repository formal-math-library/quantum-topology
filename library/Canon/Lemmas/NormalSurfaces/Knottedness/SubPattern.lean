/-
Parts of patterns.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.SurfaceExact
import Canon.Lemmas.NormalSurfaces.Knottedness.Rim
import Mathlib.Data.Finset.Sort

/-!
# Parts of patterns

A set of points of a pattern that holds with a point its mates along the arc and across the edge
is a union of components of the surface. The points of the set, numbered along each edge in their
old order, with the old arcs make a pattern again.

## Main definitions

* `PatternedComplex.Pattern.IsPartition`: a union of components.
* `PatternedComplex.Pattern.part`, `PatternedComplex.Pattern.oldPoint`: the part and its points
  among the old ones.

## Main results

* `PatternedComplex.Pattern.oldPoint_flipPoint`, `PatternedComplex.Pattern.oldPoint_gluePoint`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex}

/-- Positions on a rim are ordered first by the dart and then by the number. -/
theorem rimOffset_add_lt_iff {count : Fin C.size → ℕ} {d : Fin C.size} {k l i j : ℕ}
    (hi : i ≤ count (C.next^[k] d)) (hj : j ≤ count (C.next^[l] d)) :
    rimOffset count d k + i < rimOffset count d l + j ↔ k < l ∨ k = l ∧ i < j := by
  rcases lt_trichotomy k l with h | rfl | h
  · have := rimOffset_add_lt (count := count) h hi
    simp [h]
    omega
  · simp
  · have := rimOffset_add_lt (count := count) h hj
    simp [h.not_gt, h.ne']
    omega

namespace Pattern

variable (P : C.Pattern)

/-- A set of points that is a union of components of the surface. -/
structure IsPartition (keep : Point P.count → Prop) : Prop where
  /-- With a point the set holds the other end of its arc. -/
  arc : ∀ p, keep (P.arc p) ↔ keep p
  /-- With a point the set holds it seen from the other side. -/
  flip : ∀ p, keep (P.flipPoint p) ↔ keep p
  /-- With a point the set holds it seen from the glued region. -/
  glue : ∀ p, keep (P.gluePoint p) ↔ keep p

section Kept

variable {count : Fin C.size → ℕ} (keep : Point count → Prop)

open Classical in
/-- The old numbers of the kept points on an edge. -/
noncomputable def keptNumbers (d : Fin C.size) : Finset (Fin (count d)) :=
  {i | keep ⟨d, i⟩}

/-- The numbers of the points of a part. -/
noncomputable def partCount (d : Fin C.size) : ℕ :=
  (keptNumbers keep d).card

/-- A point of a part among the old points. -/
noncomputable def oldPoint (q : Point (partCount keep)) : Point count :=
  ⟨q.1, (keptNumbers keep q.1).orderEmbOfFin rfl q.2⟩

/-- The old point is kept. -/
theorem keep_oldPoint (q : Point (partCount keep)) : keep (oldPoint keep q) := by
  have := Finset.orderEmbOfFin_mem (keptNumbers keep q.1) rfl q.2
  simp only [keptNumbers, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

/-- Different points of a part are different old points. -/
theorem oldPoint_injective : Injective (oldPoint keep) := by
  rintro ⟨d, i⟩ ⟨e, j⟩ h
  obtain rfl : d = e := congrArg Sigma.fst h
  obtain rfl : i = j :=
    ((keptNumbers keep d).orderEmbOfFin rfl).injective (eq_of_heq (Sigma.mk.inj h).2)
  rfl

/-- Every kept point is one of the part. -/
theorem exists_oldPoint {p : Point count} (h : keep p) : ∃ q, oldPoint keep q = p := by
  obtain ⟨d, i⟩ := p
  have : i ∈ Set.range ((keptNumbers keep d).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    simp [keptNumbers, h]
  obtain ⟨j, rfl⟩ := this
  exact ⟨⟨d, j⟩, rfl⟩

/-- The points of a part are the kept ones. -/
noncomputable def partEquiv : Point (partCount keep) ≃ {p // keep p} :=
  Equiv.ofBijective (fun q => ⟨oldPoint keep q, keep_oldPoint keep q⟩)
    ⟨fun _ _ h => oldPoint_injective keep (congrArg Subtype.val h), fun p => by
      obtain ⟨q, hq⟩ := exists_oldPoint keep p.2
      exact ⟨q, Subtype.ext hq⟩⟩

/-- Reversed edges carry as many kept points, in the opposite order. -/
theorem oldPoint_reversePoint {f : Perm (Fin C.size)} {hf : ∀ d, f (f d) = d}
    {hc : ∀ d, count (f d) = count d}
    (hk : ∀ p, keep (reversePoint f hf hc p) ↔ keep p) :
    ∃ hc' : ∀ d, partCount keep (f d) = partCount keep d,
      ∀ q, oldPoint keep (reversePoint f hf hc' q) = reversePoint f hf hc (oldPoint keep q) := by
  classical
  let ρ : ∀ d, Fin (count d) → Fin (count (f d)) := fun d i =>
    ⟨count d - 1 - i.1, by have := i.2; rw [hc]; omega⟩
  have hρ : ∀ d i, f d ≠ d → reversePoint f hf hc ⟨d, i⟩ = ⟨f d, ρ d i⟩ := fun d i h => if_neg h
  have hmem : ∀ d i, f d ≠ d → (ρ d i ∈ keptNumbers keep (f d) ↔ i ∈ keptNumbers keep d) :=
    fun d i h => by
      simp only [keptNumbers, Finset.mem_filter, Finset.mem_univ, true_and, ← hρ d i h, hk]
  have hc' : ∀ d, partCount keep (f d) = partCount keep d := by
    intro d
    by_cases h : f d = d
    · rw [h]
    symm
    refine Finset.card_bij (fun i _ => ρ d i) (fun i hi => (hmem d i h).2 hi)
      (fun i _ j _ e => Fin.ext ?_) fun j hj => ?_
    · have := congrArg Fin.val e
      have := i.2
      have := j.2
      simp only [ρ] at *
      omega
    · refine ⟨⟨count d - 1 - j.1, by have := j.2; simp only [hc] at this; omega⟩, ?_,
        Fin.ext (by have := j.2; simp only [hc] at this; simp only [ρ]; omega)⟩
      refine (hmem d _ h).1 ?_
      convert hj
      exact Fin.ext (by have := j.2; simp only [hc] at this; simp only [ρ]; omega)
  refine ⟨hc', fun q => ?_⟩
  obtain ⟨d, i⟩ := q
  by_cases h : f d = d
  · rw [show reversePoint f hf hc' ⟨d, i⟩ = ⟨d, i⟩ from if_pos h]
    exact (if_pos h).symm
  rw [show reversePoint f hf hc' ⟨d, i⟩ =
    ⟨f d, ⟨partCount keep d - 1 - i.1, by have := i.2; rw [hc']; omega⟩⟩ from if_neg h]
  show (⟨f d, _⟩ : Point count) = reversePoint f hf hc ⟨d, _⟩
  rw [hρ d _ h]
  let g : Fin (partCount keep (f d)) → Fin (count (f d)) := fun j =>
    ρ d ((keptNumbers keep d).orderEmbOfFin rfl
      ⟨partCount keep d - 1 - j.1, by
        have : j.1 < partCount keep d := (hc' d) ▸ j.2
        show _ < partCount keep d
        omega⟩)
  have hg : g = (keptNumbers keep (f d)).orderEmbOfFin rfl := by
    refine Finset.orderEmbOfFin_unique _ (fun j => (hmem d _ h).2 (Finset.orderEmbOfFin_mem _ _ _))
      fun a b hab => ?_
    have ha : a.1 < partCount keep d := (hc' d) ▸ a.2
    have hb : b.1 < partCount keep d := (hc' d) ▸ b.2
    have hlt : (keptNumbers keep d).orderEmbOfFin rfl
        ⟨partCount keep d - 1 - b.1, show _ < partCount keep d by omega⟩ <
        (keptNumbers keep d).orderEmbOfFin rfl
          ⟨partCount keep d - 1 - a.1, show _ < partCount keep d by omega⟩ :=
      (OrderEmbedding.lt_iff_lt _).2 (Fin.mk_lt_mk.2 (by have hab' : a.1 < b.1 := hab; omega))
    have := ((keptNumbers keep d).orderEmbOfFin rfl
      ⟨partCount keep d - 1 - a.1, show _ < partCount keep d by omega⟩).2
    show count d - 1 - _ < count d - 1 - _
    have hlt' : ((keptNumbers keep d).orderEmbOfFin rfl
        ⟨partCount keep d - 1 - b.1, show _ < partCount keep d by omega⟩).1 < _ := hlt
    omega
  refine congrArg (Sigma.mk (f d)) ((congrFun hg.symm _).trans ?_)
  show ρ d _ = ρ d _
  refine congrArg (fun x => ρ d ((keptNumbers keep d).orderEmbOfFin rfl x)) (Fin.ext ?_)
  have : i.1 < partCount keep d := i.2
  show partCount keep d - 1 - (partCount keep d - 1 - i.1) = i.1
  omega

/-- The cyclic order of points of a part is the old one. -/
theorem between_oldPoint_iff (p q r : Point (partCount keep)) :
    Between p.place q.place r.place ↔
      Between (oldPoint keep p).place (oldPoint keep q).place (oldPoint keep r).place := by
  classical
  by_cases hr : C.SameRegion p.1 r.1
  swap
  · exact ⟨fun h => (hr h.sameRegion).elim, fun h => (hr h.sameRegion).elim⟩
  have key : ∀ (q : Point (partCount keep)), C.SameRegion p.1 q.1 →
      ∃ k i, ∃ hi : i + 1 ≤ partCount keep (C.next^[k] p.1), ∃ hk : k < minimalPeriod C.next p.1,
        rimPlace (partCount keep) p.1 (rimOffset (partCount keep) p.1 k + (i + 1)) = q.place ∧
        rimPlace count p.1 (rimOffset count p.1 k +
          (((keptNumbers keep (C.next^[k] p.1)).orderEmbOfFin rfl ⟨i, hi⟩).1 + 1)) =
          (oldPoint keep q).place := by
    rintro ⟨e, i⟩ h
    obtain ⟨k, hk, rfl⟩ := exists_iterate_next_eq h
    exact ⟨k, i.1, i.2, hk, rimPlace_eq_place ⟨_, i⟩ rfl,
      rimPlace_eq_place (oldPoint keep ⟨_, i⟩) rfl⟩
  obtain ⟨a, i, hi, hap, ha, ha'⟩ := key p (Perm.SameCycle.refl _ _)
  obtain ⟨c, l, hl, hcp, hc, hc'⟩ := key r hr
  by_cases hq : C.SameRegion p.1 q.1
  swap
  · have hall : ∀ (n : Fin C.size → ℕ) (x y z : Point n), x.1 = p.1 → y.1 = q.1 → z.1 = r.1 →
        Between x.place y.place z.place := by
      intro n x y z hx hy hz
      have hself : C.SameRegion p.1 x.place.1 := by
        show C.SameRegion p.1 x.1
        rw [hx]
        exact Perm.SameCycle.refl _ _
      obtain ⟨u, hu, hu'⟩ := exists_rimPlace_eq (count := n) hself
      obtain ⟨v, hv, hv'⟩ := exists_rimPlace_eq (count := n) (x := z.place) (d := p.1)
        (show C.SameRegion p.1 z.1 by rw [hz]; exact hr)
      refine ⟨v + (rimLength n p.1 - u), by omega, ?_, fun j _ e => hq ?_⟩
      · rw [← hu', iterate_succPlace_rimPlace, ← hv', ← rimPlace_mod _ (_ + (_ + _)),
          show u + (v + (rimLength n p.1 - u)) = v + rimLength n p.1 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hv]
      · have := hself.trans (sameRegion_iterate_succPlace x.place j)
        rw [e] at this
        exact hy ▸ this
    exact iff_of_true (hall _ p q r rfl rfl rfl) (hall _ _ _ _ rfl rfl rfl)
  obtain ⟨b, j, hj, hbp, hb, hb'⟩ := key q hq
  rw [← ha, ← hb, ← hc, ← ha', ← hb', ← hc',
    between_rimPlace_iff _ (rimOffset_add_lt hap hi) (rimOffset_add_lt hbp hj)
      (rimOffset_add_lt hcp hl),
    between_rimPlace_iff _
      (rimOffset_add_lt hap ((keptNumbers keep _).orderEmbOfFin rfl ⟨i, hi⟩).2)
      (rimOffset_add_lt hbp ((keptNumbers keep _).orderEmbOfFin rfl ⟨j, hj⟩).2)
      (rimOffset_add_lt hcp ((keptNumbers keep _).orderEmbOfFin rfl ⟨l, hl⟩).2)]
  have hmono : ∀ (u v s t : ℕ) (hs : s + 1 ≤ partCount keep (C.next^[u] p.1))
      (ht : t + 1 ≤ partCount keep (C.next^[v] p.1)),
      rimOffset (partCount keep) p.1 u + (s + 1) < rimOffset (partCount keep) p.1 v + (t + 1) ↔
      rimOffset count p.1 u +
          (((keptNumbers keep (C.next^[u] p.1)).orderEmbOfFin rfl ⟨s, hs⟩).1 + 1) <
        rimOffset count p.1 v +
          (((keptNumbers keep (C.next^[v] p.1)).orderEmbOfFin rfl ⟨t, ht⟩).1 + 1) := by
    intro u v s t hs ht
    rw [rimOffset_add_lt_iff hs ht, rimOffset_add_lt_iff
      ((keptNumbers keep _).orderEmbOfFin rfl ⟨s, hs⟩).2
      ((keptNumbers keep _).orderEmbOfFin rfl ⟨t, ht⟩).2]
    refine or_congr_right (and_congr_right ?_)
    rintro rfl
    simp only [Nat.succ_eq_add_one, Nat.add_lt_add_iff_right, Fin.val_fin_lt,
      OrderEmbedding.lt_iff_lt]
    exact Fin.mk_lt_mk.symm
  rw [hmono a c i l hi hl, hmono c b l j hl hj, hmono b a j i hj hi]

end Kept

variable {P} {keep : Point P.count → Prop} (h : P.IsPartition keep)

/-- The other end of the arc within a part. -/
noncomputable def partArc : Perm (Point (partCount keep)) :=
  (partEquiv keep).trans ((P.arc.subtypePerm h.arc).trans (partEquiv keep).symm)

/-- The arcs of a part are the old ones. -/
theorem oldPoint_partArc (q : Point (partCount keep)) :
    oldPoint keep (partArc h q) = P.arc (oldPoint keep q) :=
  congrArg Subtype.val ((partEquiv keep).apply_symm_apply
    ((P.arc.subtypePerm h.arc) (partEquiv keep q)))

/-- **The part of a pattern on a union of components.** -/
noncomputable def part : C.Pattern where
  count := partCount keep
  count_flip := (oldPoint_reversePoint keep h.flip).1
  count_glue := (oldPoint_reversePoint keep h.glue).1
  count_eq_zero_of_cap d hd := Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2
    fun i => absurd i.2 (by have := P.count_eq_zero_of_cap d hd; omega))
  arc := partArc h
  arc_arc q := oldPoint_injective keep (by rw [oldPoint_partArc, oldPoint_partArc, P.arc_arc])
  arc_ne q e := P.arc_ne (oldPoint keep q) (by rw [← oldPoint_partArc h, e])
  sameRegion_arc q := by
    have := P.sameRegion_arc (oldPoint keep q)
    rw [← oldPoint_partArc h] at this
    exact this
  between_arc p q hb := by
    rw [between_oldPoint_iff, oldPoint_partArc] at hb ⊢
    rw [oldPoint_partArc]
    exact P.between_arc _ _ hb
  arc_glue q := oldPoint_injective keep (by
    rw [oldPoint_partArc, (oldPoint_reversePoint keep h.glue).2,
      (oldPoint_reversePoint keep h.glue).2, oldPoint_partArc]
    exact P.arc_gluePoint _)

/-- A point of a part seen from the other side. -/
theorem oldPoint_flipPoint (q : Point (part h).count) :
    oldPoint keep ((part h).flipPoint q) = P.flipPoint (oldPoint keep q) :=
  (oldPoint_reversePoint keep h.flip).2 q

/-- A point of a part seen from the glued region. -/
theorem oldPoint_gluePoint (q : Point (part h).count) :
    oldPoint keep ((part h).gluePoint q) = P.gluePoint (oldPoint keep q) :=
  (oldPoint_reversePoint keep h.glue).2 q

/-- Two points of a part lie on one circle in it exactly when they do in the pattern. -/
theorem circleSetoid_oldPoint_iff (q x : Point (part h).count) :
    circleSetoid P.arc P.flipPoint (oldPoint keep q) (oldPoint keep x) ↔
      circleSetoid (part h).arc (part h).flipPoint q x := by
  classical
  let R := Pattern.part h
  let T : Setoid (Point P.count) := Setoid.ker fun y : Point P.count =>
    if hy : keep y then
      some (Quotient.mk (circleSetoid R.arc R.flipPoint) ((partEquiv keep).symm ⟨y, hy⟩))
    else none
  have hT : ∀ y, keep y → ∀ u, oldPoint keep u = y →
      (if hy : keep y then some (Quotient.mk (circleSetoid R.arc R.flipPoint)
        ((partEquiv keep).symm ⟨y, hy⟩)) else none) = some ⟦u⟧ := by
    rintro _ hy u rfl
    rw [dif_pos hy]
    exact congrArg some (congrArg (Quotient.mk _) ((partEquiv keep).symm_apply_apply u))
  constructor
  · intro hx
    have hle : circleSetoid P.arc P.flipPoint ≤ T := by
      refine circleSetoid_le (fun y => ?_) fun y => ?_
      · by_cases hy : keep y
        · obtain ⟨u, rfl⟩ := exists_oldPoint keep hy
          exact ((hT _ hy u rfl).trans (congrArg some
            (Quotient.sound (circleSetoid_left R.arc R.flipPoint u)))).trans
            (hT _ ((h.arc _).2 hy) (R.arc u) (oldPoint_partArc h u)).symm
        · show dite _ _ _ = dite _ _ _
          rw [dif_neg hy, dif_neg fun e => hy ((h.arc y).1 e)]
      · by_cases hy : keep y
        · obtain ⟨u, rfl⟩ := exists_oldPoint keep hy
          exact ((hT _ hy u rfl).trans (congrArg some
            (Quotient.sound (circleSetoid_right R.arc R.flipPoint u)))).trans
            (hT _ ((h.flip _).2 hy) (R.flipPoint u) (oldPoint_flipPoint h u)).symm
        · show dite _ _ _ = dite _ _ _
          rw [dif_neg hy, dif_neg fun e => hy ((h.flip y).1 e)]
    have := hle hx
    exact Quotient.exact (Option.some.inj (((hT _ (keep_oldPoint keep q) q rfl).symm.trans
      this).trans (hT _ (keep_oldPoint keep x) x rfl)))
  · intro hx
    exact circleSetoid_le
      (r := Setoid.comap (oldPoint keep) (circleSetoid P.arc P.flipPoint))
      (fun u => by
        show circleSetoid P.arc P.flipPoint _ (oldPoint keep (R.arc u))
        rw [show oldPoint keep (R.arc u) = _ from oldPoint_partArc h u]
        exact circleSetoid_left _ _ _)
      (fun u => by
        show circleSetoid P.arc P.flipPoint _ (oldPoint keep (R.flipPoint u))
        rw [show oldPoint keep (R.flipPoint u) = _ from oldPoint_flipPoint h u]
        exact circleSetoid_right _ _ _) hx

/-- A part of an exact surface is exact. -/
theorem IsExact.part {P : C.Pattern} {keep : Point P.count → Prop} (hP : P.IsExact)
    (h : P.IsPartition keep) : (Pattern.part h).IsExact := by
  classical
  intro z hz
  let zbar : Point P.count → ZMod 2 := fun p =>
    if hp : keep p then z ((partEquiv keep).symm ⟨p, hp⟩) else 0
  have hold : ∀ q, zbar (oldPoint keep q) = z q := fun q => by
    rw [show zbar (oldPoint keep q) = z ((partEquiv keep).symm ⟨_, keep_oldPoint keep q⟩) from
      dif_pos _]
    exact congrArg z ((partEquiv keep).symm_apply_apply q)
  have harc : ∀ p, zbar (P.arc p) = zbar p := fun p => by
    by_cases hp : keep p
    · obtain ⟨q, rfl⟩ := exists_oldPoint keep hp
      exact (congrArg zbar (oldPoint_partArc h q)).symm.trans
        ((hold _).trans ((hz.arc q).trans (hold q).symm))
    · simp only [zbar]
      rw [dif_neg fun e => hp ((h.arc p).1 e), dif_neg hp]
  have hglue : ∀ p, zbar (P.gluePoint p) = zbar p := fun p => by
    by_cases hp : keep p
    · obtain ⟨q, rfl⟩ := exists_oldPoint keep hp
      exact (congrArg zbar (oldPoint_gluePoint h q)).symm.trans
        ((hold _).trans ((hz.glue q).trans (hold q).symm))
    · simp only [zbar]
      rw [dif_neg fun e => hp ((h.glue p).1 e), dif_neg hp]
  obtain ⟨G, hGf, hGg, hG⟩ := hP zbar
    { arc := harc
      glue := hglue
      polygon := fun p => by
        by_cases hp : keep p
        swap
        · refine Finset.sum_eq_zero fun x hx => ?_
          have : ¬ keep x := fun hk => hp (Iff.mpr (iff_of_eq
              (circleSetoid_le (r := Setoid.ker keep)
            (fun y => propext (h.arc y).symm) (fun y => propext (h.flip y).symm)
            (Finset.mem_filter.1 hx).2)) hk)
          simp [halfValue, zbar, this]
        obtain ⟨q, rfl⟩ := exists_oldPoint keep hp
        let R := Pattern.part h
        let S : Finset (Point R.count) := {x | circleSetoid R.arc R.flipPoint q x}
        have hSarc : ∀ x ∈ S, R.arc x ∈ S := fun x hx => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact Setoid.trans' _ hx (circleSetoid_left _ _ x)
        have hclass : ∀ x, circleSetoid P.arc P.flipPoint (oldPoint keep q) (oldPoint keep x) ↔
            circleSetoid R.arc R.flipPoint q x := circleSetoid_oldPoint_iff h q
        have hsame := hz.polygon q
        rw [← hsame]
        symm
        calc ∑ x ∈ S, R.halfValue z x = ∑ x ∈ S, P.halfValue zbar (oldPoint keep x) := by
              rw [← CharTwo.add_eq_zero, ← Finset.sum_add_distrib]
              refine Finset.sum_involution (fun x _ => R.arc x) (fun x _ => ?_)
                (fun x _ _ => R.arc_ne x) hSarc (fun x _ => R.arc_arc x)
              rw [show oldPoint keep (R.arc x) = P.arc (oldPoint keep x) from oldPoint_partArc h x,
                add_add_add_comm, R.halfValue_add_arc hz.arc, P.halfValue_add_arc harc,
                show zbar (oldPoint keep x) = z x from hold x, CharTwo.add_self_eq_zero]
          _ = _ := by
              refine Finset.sum_bij (fun x _ => oldPoint keep x) (fun x hx => ?_)
                (fun x _ y _ e => oldPoint_injective keep e) (fun y hy => ?_) fun _ _ => rfl
              · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                exact (hclass x).2 hx
              · obtain ⟨x, rfl⟩ := exists_oldPoint keep (p := y) (Iff.mp (iff_of_eq
                  (circleSetoid_le (r := Setoid.ker keep) (fun y => propext (h.arc y).symm)
                    (fun y => propext (h.flip y).symm) (Finset.mem_filter.1 hy).2))
                  (keep_oldPoint keep q))
                refine ⟨x, ?_, rfl⟩
                exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  (hclass x).1 (Finset.mem_filter.1 hy).2⟩ }
  refine ⟨fun q => G (oldPoint keep q), fun q => ?_, fun q => ?_, fun q => ?_⟩
  · exact (congrArg G (oldPoint_flipPoint h q)).trans (hGf _)
  · exact (congrArg G (oldPoint_gluePoint h q)).trans (hGg _)
  · show z q = _ + G (oldPoint keep ((Pattern.part h).arc q))
    exact (hold q).symm.trans ((hG _).trans
      (congrArg (fun x => G (oldPoint keep q) + G x) (oldPoint_partArc h q).symm))

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
