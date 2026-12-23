/-
Surfaces of the cut complex that avoid the cuts, seen in the complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LiftPoints
import Canon.Lemmas.LinkPoly.Contraction

/-!
# Lifting patterns out of a cut

A surface in the complex cut along a pattern that has no point on the sides of the cuts is a
surface of the complex itself: its points lie on segments of old edges, and each region of the cut
complex other than the new lakes keeps the order of the rim of its old region, so its arcs stay
disjoint.  The lifted surface has the same vertices, sides and polygons.

## Main definitions

* `PatternedComplex.Pattern.lift`: the surface in the complex.

## Main results

* `PatternedComplex.Pattern.eulerChar_lift`, `PatternedComplex.Pattern.crossings_lift`,
  `PatternedComplex.Pattern.isConnected_lift`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern}

/-- An interval whose ends are the ends of a chord holds with one end of another chord the
other, in the cyclic order. -/
private theorem interleave {a c b e : ℕ} {r : Prop} (h₀ : ¬ r → a ≤ c) (h₁ : r → c ≤ a)
    (hbc : b ≠ c) (hea : e ≠ a) (hec : e ≠ c)
    (hk : a < c → (a < b ∧ b < c ↔ a < e ∧ e < c)) (hk' : c < a → (c < b ∧ b < a ↔ c < e ∧ e < a))
    (hb : a < b ∧ b < c ∨ r ∧ (a < b ∨ b < c)) : a < e ∧ e < c ∨ r ∧ (a < e ∨ e < c) := by
  rcases lt_trichotomy a c with h | rfl | h
  · have hr : ¬ r := fun hr => by have := h₁ hr; omega
    simp only [hr, false_and, or_false] at hb ⊢
    exact (hk h).1 hb
  · have hr : r := by
      rcases hb with hb | hb
      · omega
      · exact hb.1
    exact Or.inr ⟨hr, by omega⟩
  · have hr : r := by
      by_contra hr
      have := h₀ hr
      omega
    have := hk' h
    exact Or.inr ⟨hr, by simp only [hr, true_and] at hb; omega⟩

variable {Q : (C.cut P).Pattern} (hQ : IsOnSegments Q)

/-- The gaps of two segments of one region of the cut complex are on one face. -/
theorem exists_iterate_nextGap_of_sameRegion {u v : Σ x : Place P.count, Fin (segCount Q x)}
    (h : (C.cut P).SameRegion (segPoint u).1 (segPoint v).1) : ∃ k, P.nextGap^[k] u.1 = v.1 := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [Perm.coe_pow, show (segPoint u).1 = cutEquiv P (.seg u.1) from rfl,
    iterate_cut_next] at hn
  exact exists_iterate_nextGap ((cutEquiv P).injective hn)

include hQ in
/-- In one face the lifted arcs are disjoint: the order is that of the cut complex. -/
theorem between_liftPoint_of_sameRegion
    (A B : Point Q.count) (hab : (C.cut P).SameRegion A.1 B.1)
    (hb : Between (liftPoint hQ A).place (liftPoint hQ (Q.arc A)).place (liftPoint hQ B).place) :
    Between (liftPoint hQ A).place (liftPoint hQ (Q.arc A)).place
      (liftPoint hQ (Q.arc B)).place := by
  classical
  set d := (liftPoint hQ A).1 with hd
  have hA : C.SameRegion d (liftPoint hQ A).1 := Perm.SameCycle.refl _ _
  have hA' : C.SameRegion d (liftPoint hQ (Q.arc A)).1 :=
    sameRegion_liftPoint hQ (Q.sameRegion_arc A)
  have hB : C.SameRegion d (liftPoint hQ B).1 := by
    have := Between.sameRegion hb
    exact this
  have hB' : C.SameRegion d (liftPoint hQ (Q.arc B)).1 :=
    hB.trans (sameRegion_liftPoint hQ (Q.sameRegion_arc B))
  rw [between_place_iff hA hA' hB] at hb
  rw [between_place_iff hA hA' hB']
  obtain ⟨a, hae⟩ := hQ.segPoint_surjective A
  simp only [← hae, fst_liftPoint_segPoint] at hA
  obtain ⟨m, ⟨i₀, hi₀⟩, hmin⟩ : ∃ m, (∃ i, P.nextGap^[i] a.1 = m) ∧
      ∀ k, gapPos d m ≤ gapPos d (P.nextGap^[k] m) := by
    have hex : ∃ g, ∃ i, gapPos d (P.nextGap^[i] a.1) = g := ⟨_, 0, rfl⟩
    obtain ⟨i₀, hi₀⟩ := Nat.find_spec hex
    refine ⟨_, ⟨i₀, rfl⟩, fun k => ?_⟩
    rw [hi₀]
    exact Nat.find_min' hex ⟨k + i₀, by rw [iterate_add_apply]⟩
  have hm : C.SameRegion d m.1 := hi₀ ▸ (chordSystem_iterate_step hA i₀).1
  set u := cutEquiv P (.seg m) with hu
  have hum : (C.cut P).SameRegion u A.1 := by
    have := (sameRegion_iterate_nextGap a.1 i₀).symm
    rw [hi₀] at this
    rw [← hae]
    exact this
  have hmono : ∀ {X Y : Point Q.count}, (C.cut P).SameRegion u X.1 →
      (C.cut P).SameRegion u Y.1 → rimPos u X < rimPos u Y →
      rimPos d (liftPoint hQ X) < rimPos d (liftPoint hQ Y) := by
    intro X Y hX hY hlt
    obtain ⟨x, rfl⟩ := hQ.segPoint_surjective X
    obtain ⟨y, rfl⟩ := hQ.segPoint_surjective Y
    have hregion : ∀ {z : Σ x : Place P.count, Fin (segCount Q x)},
        (C.cut P).SameRegion u (segPoint z).1 → C.SameRegion d z.1.1 ∧
          P.cutNext^[dartDist u (segPoint z).1] (.seg m) = .seg z.1 ∧
          dartDist u (segPoint z).1 < minimalPeriod (C.cut P).next u := by
      intro z hz
      obtain ⟨h1, h2⟩ := dartDist_spec hz
      rw [hu, iterate_cut_next] at h2
      have h3 := (cutEquiv P).injective h2
      obtain ⟨k, hk⟩ := exists_iterate_nextGap h3
      exact ⟨hk ▸ (chordSystem_iterate_step hm k).1, h3, h1⟩
    obtain ⟨hxd, hxn, -⟩ := hregion hX
    obtain ⟨hyd, hyn, hyp⟩ := hregion hY
    refine rimPos_liftPoint_lt hQ hxd hyd ?_
    rcases lt_trichotomy (dartDist u (segPoint x).1) (dartDist u (segPoint y).1) with h | h | h
    · exact Or.inl (gapPos_lt_gapPos hm hmin h hyp hxn hyn)
    · right
      rw [h, hyn] at hxn
      injection hxn with hxy
      refine ⟨hxy.symm, ?_⟩
      simp only [rimPos, h] at hlt
      have hx2 : ((segPoint x).2 : ℕ) = x.2.1 := rfl
      have hy2 : ((segPoint y).2 : ℕ) = y.2.1 := rfl
      omega
    · have := rimPos_lt_rimPos_of_dartDist_lt (p := segPoint y) (q := segPoint x) hY h
      omega
  have hiff : ∀ {X Y : Point Q.count}, (C.cut P).SameRegion u X.1 →
      (C.cut P).SameRegion u Y.1 → (rimPos u X < rimPos u Y ↔
        rimPos d (liftPoint hQ X) < rimPos d (liftPoint hQ Y)) := by
    intro X Y hX hY
    refine ⟨hmono hX hY, fun h => ?_⟩
    rcases lt_trichotomy (rimPos u X) (rimPos u Y) with h' | h' | h'
    · exact h'
    · rw [eq_of_rimPos_eq hX hY h'] at h
      omega
    · have := hmono hY hX h'
      omega
  have h1 := hum
  have h2 := hum.trans (Q.sameRegion_arc A)
  have h3 := hum.trans hab
  have h4 := h3.trans (Q.sameRegion_arc B)
  rw [← hiff h1 h3, ← hiff h3 h2, ← hiff h2 h1] at hb
  rw [← hiff h1 h4, ← hiff h4 h2, ← hiff h2 h1]
  exact (between_place_iff h1 h2 h4).1 (Q.between_arc A B ((between_place_iff h1 h2 h3).2 hb))

include hQ in
/-- Lifted arcs in two faces do not interleave. -/
theorem between_liftPoint_of_not_sameRegion
    (A B : Point Q.count) (hab : ¬ (C.cut P).SameRegion A.1 B.1)
    (hb : Between (liftPoint hQ A).place (liftPoint hQ (Q.arc A)).place (liftPoint hQ B).place) :
    Between (liftPoint hQ A).place (liftPoint hQ (Q.arc A)).place
      (liftPoint hQ (Q.arc B)).place := by
  classical
  set d := (liftPoint hQ A).1 with hd
  have hA : C.SameRegion d (liftPoint hQ A).1 := Perm.SameCycle.refl _ _
  have hA' : C.SameRegion d (liftPoint hQ (Q.arc A)).1 :=
    sameRegion_liftPoint hQ (Q.sameRegion_arc A)
  have hB : C.SameRegion d (liftPoint hQ B).1 := by
    have := Between.sameRegion hb
    exact this
  have hB' : C.SameRegion d (liftPoint hQ (Q.arc B)).1 :=
    hB.trans (sameRegion_liftPoint hQ (Q.sameRegion_arc B))
  rw [between_place_iff hA hA' hB] at hb
  rw [between_place_iff hA hA' hB']
  obtain ⟨a, hae⟩ := hQ.segPoint_surjective A
  obtain ⟨c, hce⟩ := hQ.segPoint_surjective (Q.arc A)
  obtain ⟨b, hbe⟩ := hQ.segPoint_surjective B
  obtain ⟨e, hee⟩ := hQ.segPoint_surjective (Q.arc B)
  simp only [← hae, fst_liftPoint_segPoint] at hA
  simp only [← hce, fst_liftPoint_segPoint] at hA'
  simp only [← hbe, fst_liftPoint_segPoint] at hB
  simp only [← hee, fst_liftPoint_segPoint] at hB'
  obtain ⟨kc, hkc⟩ := exists_iterate_nextGap_of_sameRegion (u := a) (v := c)
    (by rw [hae, hce]; exact Q.sameRegion_arc A)
  obtain ⟨ke, hke⟩ := exists_iterate_nextGap_of_sameRegion (u := b) (v := e)
    (by rw [hbe, hee]; exact Q.sameRegion_arc B)
  have hne : ∀ k, P.nextGap^[k] a.1 ≠ b.1 := by
    intro k hk
    refine hab ?_
    have := sameRegion_iterate_nextGap a.1 k
    rw [hk] at this
    rw [← hae, ← hbe]
    exact this
  have hnotA : ∀ {z : Σ x : Place P.count, Fin (segCount Q x)},
      (∃ k, P.nextGap^[k] b.1 = z.1) → ∀ k, P.nextGap^[k] a.1 ≠ z.1 := by
    rintro z ⟨k, hk⟩ i hi
    obtain ⟨j, hj⟩ := exists_iterate_nextGap_symm b.1 k
    exact hne (j + i) (by rw [iterate_add_apply, hi, ← hk, hj])
  have hcmp : ∀ {z w : Σ x : Place P.count, Fin (segCount Q x)}, C.SameRegion d z.1.1 →
      C.SameRegion d w.1.1 → z.1 ≠ w.1 →
      (rimPos d (liftPoint hQ (segPoint z)) < rimPos d (liftPoint hQ (segPoint w)) ↔
        gapPos d z.1 < gapPos d w.1) := by
    intro z w hz hw hzw
    refine ⟨fun h => ?_, fun h => rimPos_liftPoint_lt hQ hz hw (Or.inl h)⟩
    rcases lt_trichotomy (gapPos d z.1) (gapPos d w.1) with h' | h' | h'
    · exact h'
    · exact absurd (gapPos_injective hz hw h') hzw
    · have := rimPos_liftPoint_lt hQ hw hz (Or.inl h')
      omega
  have hca : ∀ k, P.nextGap^[k] a.1 ≠ b.1 ∧ P.nextGap^[k] a.1 ≠ e.1 :=
    fun k => ⟨hne k, hnotA ⟨ke, hke⟩ k⟩
  have hab' : a.1 ≠ b.1 := (hca 0).1
  have hae' : a.1 ≠ e.1 := (hca 0).2
  have hcb' : c.1 ≠ b.1 := hkc ▸ (hca kc).1
  have hce' : c.1 ≠ e.1 := hkc ▸ (hca kc).2
  rw [← hce, ← hae, ← hbe, hcmp hA hB hab', hcmp hB hA' hcb'.symm] at hb
  rw [← hce, ← hee, ← hae, hcmp hA hB' hae', hcmp hB' hA' hce'.symm]
  have horder : ¬ (rimPos d (liftPoint hQ (segPoint c)) < rimPos d (liftPoint hQ (segPoint a))) →
      gapPos d a.1 ≤ gapPos d c.1 := fun h => by
    by_contra hlt
    exact h (rimPos_liftPoint_lt hQ hA' hA (Or.inl (not_le.1 hlt)))
  have horder' : rimPos d (liftPoint hQ (segPoint c)) < rimPos d (liftPoint hQ (segPoint a)) →
      gapPos d c.1 ≤ gapPos d a.1 := fun h => by
    by_contra hlt
    have := rimPos_liftPoint_lt hQ hA hA' (Or.inl (not_le.1 hlt))
    omega
  have hgb := fun h => hab' (gapPos_injective hA hB h)
  have hge := fun h => hae' (gapPos_injective hA hB' h)
  have hgcb := fun h => hcb' (gapPos_injective hA' hB h)
  have hgce := fun h => hce' (gapPos_injective hA' hB' h)
  have hbd : ∃ k, (chordSystem P d).step^[k] (gapPos d b.1) = gapPos d e.1 :=
    ⟨ke, by rw [(chordSystem_iterate_step hB ke).2, hke]⟩
  have key : ∀ {x y : Place P.count}, C.SameRegion d x.1 → gapPos d x < gapPos d y →
      (∃ k, P.nextGap^[k] x = y) → (∀ k, P.nextGap^[k] x ≠ b.1) →
      (gapPos d x < gapPos d b.1 ∧ gapPos d b.1 < gapPos d y ↔
        gapPos d x < gapPos d e.1 ∧ gapPos d e.1 < gapPos d y) := by
    intro x y hx hlt hxy hxb
    obtain ⟨k, hk⟩ := hxy
    refine (chordSystem P d).mem_interval_iff (fun n hn i => chordSystem_periodic d hn i)
      (gapPos_lt hx) (gapPos_lt hB) hlt ⟨k, by rw [(chordSystem_iterate_step hx k).2, hk]⟩ hbd ?_
    intro i hi
    rw [(chordSystem_iterate_step hx i).2] at hi
    exact hxb i (gapPos_injective (chordSystem_iterate_step hx i).1 hB hi)
  refine interleave horder horder' (fun h => hgcb h.symm)
    (fun h => hge h.symm) (fun h => hgce h.symm) ?_ ?_ hb
  · intro h
    exact key hA h ⟨kc, hkc⟩ hne
  · intro h
    obtain ⟨j, hj⟩ := exists_iterate_nextGap_symm a.1 kc
    rw [hkc] at hj
    exact key hA' h ⟨j, hj⟩ fun k hk => hne (k + kc) (by rw [iterate_add_apply, hkc, hk])

include hQ in
/-- The lifted arcs are disjoint. -/
theorem between_liftPoint (A B : Point Q.count)
    (hb : Between (liftPoint hQ A).place (liftPoint hQ (Q.arc A)).place (liftPoint hQ B).place) :
    Between (liftPoint hQ A).place (liftPoint hQ (Q.arc A)).place
      (liftPoint hQ (Q.arc B)).place := by
  by_cases hab : (C.cut P).SameRegion A.1 B.1
  · exact between_liftPoint_of_sameRegion hQ A B hab hb
  · exact between_liftPoint_of_not_sameRegion hQ A B hab hb


/-- **The surface of the complex** given by one of the cut complex on segments. -/
noncomputable def lift : C.Pattern where
  count := (liftCount Q)
  count_flip := (liftCount_flip Q)
  count_glue := (liftCount_glue Q)
  count_eq_zero_of_cap d hd :=
    Finset.sum_eq_zero fun _ _ => Q.count_eq_zero_of_cap _ (by rw [cut_kind]; exact hd)
  arc := (liftPoint hQ).permCongr Q.arc
  arc_arc p := by simp [Q.arc_arc]
  arc_ne p := by
    obtain ⟨q, rfl⟩ := (liftPoint hQ).surjective p
    simpa using Q.arc_ne q
  sameRegion_arc p := by
    obtain ⟨q, rfl⟩ := (liftPoint hQ).surjective p
    simpa using sameRegion_liftPoint hQ (Q.sameRegion_arc q)
  between_arc p q := by
    obtain ⟨A, rfl⟩ := (liftPoint hQ).surjective p
    obtain ⟨B, rfl⟩ := (liftPoint hQ).surjective q
    simpa using between_liftPoint hQ A B
  arc_glue p := by
    obtain ⟨q, rfl⟩ := (liftPoint hQ).surjective p
    simp only [Equiv.permCongr_apply]
    rw [← liftPoint_gluePoint hQ q, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      ← liftPoint_gluePoint hQ]
    exact congrArg _ (Q.arc_gluePoint q)

/-- The arcs of the lifted surface. -/
theorem lift_arc (p : Point Q.count) :
    (lift hQ).arc (liftPoint hQ p) = liftPoint hQ (Q.arc p) := by
  show liftPoint hQ (Q.arc ((liftPoint hQ).symm (liftPoint hQ p))) = _
  rw [Equiv.symm_apply_apply]

/-- Flipping in the lifted surface. -/
theorem lift_flipPoint (p : Point Q.count) :
    (lift hQ).flipPoint (liftPoint hQ p) = liftPoint hQ (Q.flipPoint p) :=
  (liftPoint_flipPoint hQ p).symm

/-- Gluing in the lifted surface. -/
theorem lift_gluePoint (p : Point Q.count) :
    (lift hQ).gluePoint (liftPoint hQ p) = liftPoint hQ (Q.gluePoint p) :=
  (liftPoint_gluePoint hQ p).symm

/-- The lifted surface has the same Euler characteristic. -/
theorem eulerChar_lift : (lift hQ).eulerChar = Q.eulerChar := by
  unfold eulerChar
  rw [StateCircles.Contraction.numCircles_congr (lift hQ).flipPoint (lift hQ).gluePoint
      Q.flipPoint Q.gluePoint (liftPoint hQ) (fun u => (lift_flipPoint hQ u).symm)
      (fun u => (lift_gluePoint hQ u).symm),
    StateCircles.Contraction.numCircles_congr (lift hQ).arc (lift hQ).gluePoint Q.arc Q.gluePoint
      (liftPoint hQ) (fun u => (lift_arc hQ u).symm) (fun u => (lift_gluePoint hQ u).symm),
    StateCircles.Contraction.numCircles_congr (lift hQ).arc (lift hQ).flipPoint Q.arc Q.flipPoint
      (liftPoint hQ) (fun u => (lift_arc hQ u).symm) (fun u => (lift_flipPoint hQ u).symm)]

include hQ in
/-- The lifted surface crosses the marked edges as often. -/
theorem crossings_lift : (lift hQ).crossings = Q.crossings := by
  classical
  unfold crossings
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter,
    ← (cutEquiv P).sum_comp, ← P.cutDartEquiv.symm.sum_comp, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  have h0 : ∀ p : Point P.count, Q.count (cutEquiv P (P.cutDartEquiv.symm (.inr (.inl p)))) = 0 :=
    fun p => hQ p
  have h1 : ∀ p : Point P.count, Q.count (cutEquiv P (P.cutDartEquiv.symm (.inr (.inr p)))) = 0 :=
    fun p => hQ.count_beside p
  simp only [h0, h1, ite_self, Finset.sum_const_zero, Nat.add_zero, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  show (if C.mark d = true ∧ C.kind d = .lake then (liftCount Q) d else 0) = _
  simp only [show ∀ x, P.cutDartEquiv.symm (.inl x) = Pattern.CutDart.seg x from fun _ => rfl,
    cut_mark, cut_kind, cutMark, cutKind]
  split_ifs with h
  · rfl
  · simp

/-- The lifted surface is connected when the surface is. -/
theorem isConnected_lift (h : Q.IsConnected) : (lift hQ).IsConnected := by
  intro p q
  obtain ⟨A, rfl⟩ := (liftPoint hQ).surjective p
  obtain ⟨B, rfl⟩ := (liftPoint hQ).surjective q
  have h := h A B
  induction h with
  | rel x y e =>
    refine Relation.EqvGen.rel _ _ ?_
    rw [lift_arc, lift_flipPoint, lift_gluePoint]
    exact e.imp (congrArg _) fun e => e.imp (congrArg _) (congrArg _)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- The lifted surface is a disc when the surface is. -/
theorem isDisc_lift (h : Q.IsDisc) : (lift hQ).IsDisc := by
  refine ⟨isConnected_lift hQ h.1, (eulerChar_lift hQ).trans h.2.1, ?_⟩
  obtain ⟨p, hp⟩ := h.2.2
  obtain ⟨x, rfl⟩ := hQ.segPoint_surjective p
  refine ⟨liftPoint hQ (segPoint x), ?_⟩
  rw [fst_liftPoint_segPoint]
  rwa [show (segPoint x).1 = cutEquiv P (.seg x.1) from rfl, cut_kind] at hp

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
