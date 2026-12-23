/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Double
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PurgeExists
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.LeafChain

/-!
# The classes of the bundle of a double

The class between the two copies of a least surface is no sphere and no disc with few marks. Any
other class reaches the frontier of the bundle: otherwise its gaps would pair the points of the
surface along every edge, so the surface would cross each edge an even number of times and its
class would vanish.

## Main results

* `PatternedComplex.Pattern.IsDouble.exists_innerGap`.
* `PatternedComplex.Pattern.IsDouble.bundleClass_spec`.
* `PatternedComplex.Pattern.kind_ne_cap_of_mem_bundleVerticals`: bundle verticals are no caps.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Finset

/-- Unglued, no fewer verticals are marked. -/
theorem verticalMarks_le_unglue {C : PatternedComplex} {W : Finset (Fin C.size)}
    (hW : C.IsUngluable W) (V : Finset (Fin C.size)) :
    C.verticalMarks V ≤ (C.unglue hW).verticalMarks V := by
  classical
  unfold verticalMarks
  refine Finset.card_le_card (Finset.subset_iff.2 fun e he => ?_)
  obtain ⟨he, hk, hm⟩ := Finset.mem_filter.1 he
  refine (@Finset.mem_filter _ _ (_) _ _).2 ⟨he, ?_, mark_unglue_of_mark hW hm⟩
  by_cases h : e ∈ W
  · exact kind_unglue_of_mem hW h
  · exact (kind_unglue_of_not_mem hW h).trans hk

namespace Pattern

variable {C : PatternedComplex} {P Q : C.Pattern}

/-- Verticals of the bundle are no caps. -/
theorem kind_ne_cap_of_mem_bundleVerticals {d : Fin (C.cut P).size}
    (hd : d ∈ P.bundleVerticals P.parallelGaps) : (C.cut P).kind d ≠ .cap := by
  obtain ⟨x, hx, rfl⟩ := mem_bundleVerticals.1 hd
  obtain ⟨p, -, hp, -⟩ := (mem_parallelGaps.1 hx).isStrip
  rw [cut_kind, cutKind, ← show p.1 = x.1 from congrArg Sigma.fst hp]
  exact P.kind_ne_cap p

/-- The strip after a point leads to the gap before the other end of its arc. -/
private theorem IsStrip.stripMate_place {p : Point P.count} (h : P.IsStrip p.place) :
    P.stripMate p.place = P.gapBefore (P.arc p) := by
  obtain ⟨a, b, ha, hb, hd, hn⟩ := h
  obtain rfl := place_injective ha
  rw [stripMate_eq hb]
  refine Place.ext_val hd ?_
  simp only [gapBefore, Point.place, Fin.val_castSucc, Fin.val_succ]
  omega

/-- Two properties of points that the steps along curves exchange hold together or singly all
along a curve. -/
theorem eqvGen_or_and_iff {A B : Point P.count → Prop}
    (hflip : ∀ p, (A p → B (P.flipPoint p)) ∧ (B p → A (P.flipPoint p)))
    (harc : ∀ p, (A p → B (P.arc p)) ∧ (B p → A (P.arc p)))
    (hgp : ∀ p, C.kind p.1 = .glued → (A p → B (P.gluePoint p)) ∧ (B p → A (P.gluePoint p)))
    {a b : Point P.count} (hab : Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) a b) :
    (A a ∨ B a ↔ A b ∨ B b) ∧ (A a ∧ B a ↔ A b ∧ B b) := by
  induction hab with
  | rel a b hab =>
    suffices ∀ f : Point P.count → Point P.count, (∀ p, f (f p) = p) → b = f a →
        (∀ p, p = a ∨ p = f a → (A p → B (f p)) ∧ (B p → A (f p))) →
        (A a ∨ B a ↔ A b ∨ B b) ∧ (A a ∧ B a ↔ A b ∧ B b) by
      rcases hab with e | e | e
      · exact this P.arc P.arc_arc e fun p _ => harc p
      · exact this P.flipPoint P.flipPoint_flipPoint e fun p _ => hflip p
      · by_cases hk : C.kind a.1 = .glued
        · refine this P.gluePoint P.gluePoint_gluePoint e fun p hp => hgp p ?_
          rcases hp with rfl | rfl
          exacts [hk, by rw [fst_gluePoint, C.kind_glue, hk]]
        · rw [e, P.gluePoint_eq_self hk]
          simp
    intro f hf hb hm
    obtain ⟨m₁, m₂⟩ := hm a (.inl rfl)
    obtain ⟨m₃, m₄⟩ := hm b (.inr hb)
    rw [show f b = a by rw [hb, hf]] at m₃ m₄
    rw [← hb] at m₁ m₂
    exact ⟨⟨fun e => e.symm.imp m₂ m₁, fun e => e.symm.imp m₄ m₃⟩,
      ⟨fun e => ⟨m₂ e.2, m₁ e.1⟩, fun e => ⟨m₄ e.2, m₃ e.1⟩⟩⟩
  | refl => exact ⟨Iff.rfl, Iff.rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

namespace IsDouble

variable (h : Q.IsDouble P)
include h

/-- **A class glued within the bundle holds a gap between the copies**, when the surface is
connected and crosses an edge an odd number of times. -/
theorem exists_innerGap (hc : P.IsConnected) {d : Fin C.size} (hd : ¬ Even (P.count d))
    {x : Place Q.count} (hx : Q.IsParallelGap x)
    (hglue : ∀ y, Q.bundleSetoid x y → C.kind y.1 = .glued → Q.IsParallelGap (Q.glueGap y)) :
    ∃ p, Q.bundleSetoid x (h.innerGap p) := by
  by_contra hno
  simp only [not_exists] at hno
  let S : Place Q.count → Prop := fun y => Q.bundleSetoid x y
  have hpar : ∀ {y}, S y → Q.IsParallelGap y := fun hy => by
    rcases bundleSetoid_eq_or hy with rfl | e
    exacts [hx, e.2]
  have hstep : ∀ {y z}, S y → Q.IsParallelGap z →
      (z = Q.flipGap y ∨ z = Q.stripMate y ∨ (C.kind y.1 = .glued ∧ z = Q.glueGap y)) → S z :=
    fun hy hz e => Setoid.trans' _ hy (Relation.EqvGen.rel _ _ ⟨hpar hy, hz, e⟩)
  -- the gaps outside the two copies of a point
  let A : Point P.count → Prop := fun p => S (h.upper p).place
  let B : Point P.count → Prop := fun p => S (Q.gapBefore (h.lower p))
  have hflip : ∀ p, (A p → B (P.flipPoint p)) ∧ (B p → A (P.flipPoint p)) := fun p =>
    ⟨fun hA => hstep hA (by
        rw [← h.flipPoint_upper, ← flipGap_place]
        exact (hpar hA).flipGap) (.inl (by rw [← h.flipPoint_upper, flipGap_place])),
      fun hB => hstep hB (by
        rw [← h.flipPoint_lower]
        have := (hpar hB).flipGap
        rwa [show Q.flipGap (Q.gapBefore (h.lower p)) = (Q.flipPoint (h.lower p)).place by
          rw [← Q.flipGap_flipGap (Q.flipPoint _).place, flipGap_place,
            Q.flipPoint_flipPoint]] at this) (.inl (by
          rw [← h.flipPoint_lower, ← Q.flipGap_flipGap (Q.flipPoint _).place, flipGap_place,
            Q.flipPoint_flipPoint]))⟩
  have harc : ∀ p, (A p → B (P.arc p)) ∧ (B p → A (P.arc p)) := fun p =>
    ⟨fun hA => hstep hA (by
        rw [← h.arc_upper, ← (hpar hA).isStrip.stripMate_place]
        exact (hpar hA).stripMate) (.inr (.inl (by
          rw [← h.arc_upper, (hpar hA).isStrip.stripMate_place]))),
      fun hB => hstep hB (by
        rw [← h.arc_lower, ← stripMate_eq (rfl : Q.gapBefore (h.lower p) = _)]
        exact (hpar hB).stripMate) (.inr (.inl (by
          rw [← h.arc_lower, stripMate_eq (rfl : Q.gapBefore (h.lower p) = _)])))⟩
  have hgp : ∀ p, C.kind p.1 = .glued → (A p → B (P.gluePoint p)) ∧ (B p → A (P.gluePoint p)) :=
    fun p hk =>
    ⟨fun hA => hstep hA (by
        rw [← h.gluePoint_upper hk, gapBefore_gluePoint (q := h.upper p) hk]
        exact hglue _ hA hk) (.inr (.inr ⟨hk, by
          rw [← h.gluePoint_upper hk, gapBefore_gluePoint (q := h.upper p) hk]⟩)),
      fun hB => by
        have e : Q.gluePoint (h.lower p) = h.upper (P.gluePoint p) := by
          have e := h.gluePoint_upper (p := P.gluePoint p) (by rw [fst_gluePoint, C.kind_glue, hk])
          rw [P.gluePoint_gluePoint] at e
          rw [← e, Q.gluePoint_gluePoint]
        have e' : (h.upper (P.gluePoint p)).place = Q.glueGap (Q.gapBefore (h.lower p)) := by
          rw [← e, ← Q.glueGap_glueGap (Q.gluePoint _).place, ← gapBefore_gluePoint,
            Q.gluePoint_gluePoint]
          rw [fst_gluePoint, C.kind_glue]
          exact hk
        exact hstep hB (e' ▸ hglue _ hB hk) (.inr (.inr ⟨hk, e'⟩))⟩
  have hconst : ∀ a b, Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) a b →
      (A a ∨ B a ↔ A b ∨ B b) ∧ (A a ∧ B a ↔ A b ∧ B b) :=
    fun _ _ hab => eqvGen_or_and_iff hflip harc hgp hab
  -- the gap of the class is outside the copies of one point
  obtain ⟨a, ha⟩ : ∃ a, B a := by
    obtain ⟨-, q, -, hq, -⟩ := hx.isStrip
    obtain ⟨a, rfl | rfl⟩ := h.eq_lower_or_upper q
    · refine ⟨a, ?_⟩
      show Q.bundleSetoid x _
      rw [hq]
    · rw [h.gapBefore_upper] at hq
      exact absurd (by rw [hq]) (hno a)
  have hone : ∀ p, A p ∨ B p := fun p => (hconst a p (hc a p)).1.1 (.inr ha)
  have hfirst : ∀ p : Point P.count, p.2.1 = 0 → ¬ B p := fun p hp hB => by
    obtain ⟨u, -, hu, -⟩ := (hpar hB).isStrip
    have := congrArg (fun y : Place Q.count => (y.2 : ℕ)) hu
    simp only [Point.place, gapBefore, lower, Fin.val_succ, Fin.val_castSucc] at this
    omega
  have hlast : ∀ p : Point P.count, p.2.1 + 1 = P.count p.1 → ¬ A p := fun p hp hA => by
    obtain ⟨-, v, -, hv, -⟩ := (hpar hA).isStrip
    obtain ⟨h₁, h₂⟩ := Q.gapBefore_eq_iff.1 hv
    have := v.2.2
    have : Q.count v.1 = Q.count (h.upper p).1 := congrArg Q.count h₁
    simp only [Point.place, upper, Fin.val_succ, h.count] at *
    omega
  have hboth : ∀ p, ¬ (A p ∧ B p) := fun p hAB => by
    have hpos : 0 < P.count p.1 := lt_of_le_of_lt (Nat.zero_le _) p.2.2
    exact hfirst ⟨p.1, ⟨0, hpos⟩⟩ rfl ((hconst p _ (hc p _)).2.1 hAB).2
  -- along an edge the gaps of the class alternate
  have halt : ∀ i (hi : i < P.count d), B ⟨d, ⟨i, hi⟩⟩ ↔ ¬ Even i := by
    intro i
    induction i with
    | zero => exact fun hi => iff_of_false (hfirst _ rfl) (by simp)
    | succ i ih =>
      intro hi
      have e : (h.upper ⟨d, ⟨i, by omega⟩⟩).place =
          Q.gapBefore (h.lower ⟨d, ⟨i + 1, hi⟩⟩) :=
        Place.ext_val rfl (by simp [Point.place, gapBefore, upper, lower]; omega)
      rw [Nat.even_add_one, not_not]
      refine ⟨fun hB => ?_, fun hev => ?_⟩
      · by_contra hev
        exact hboth ⟨d, ⟨i, by omega⟩⟩ ⟨(congrArg S e).mpr hB, (ih _).2 hev⟩
      · refine (congrArg S e).mp ((hone ⟨d, ⟨i, by omega⟩⟩).resolve_right fun hB => ?_)
        exact (ih _).1 hB hev
  obtain ⟨n, hn⟩ : ∃ n, P.count d = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun e => hd (by rw [e]; exact ⟨0, rfl⟩)
  have hB := (hone ⟨d, ⟨n, by omega⟩⟩).resolve_left (hlast _ (by simp [hn]))
  exact hd (by rw [hn, Nat.even_add_one]; exact (halt n _).1 hB)

variable (hedge : ∀ d, ∀ i j : Fin (Q.count d), Q.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include hedge

open scoped Classical in
/-- **Each class of the bundle of a double of a least surface reaches the frontier or is no
sphere and no disc with few marks.** -/
theorem bundleClass_spec (hG : C.IsGoodStage) (hP : P.IsLeastSurface) {x : Place Q.count}
    (hx : Q.IsParallelGap x) :
    (∃ y, Q.bundleSetoid x y ∧
      cutEquiv Q (.seg y) ∈ (C.cut Q).frontier (Q.bundleVerticals Q.parallelGaps)) ∨
    Q.baseEuler (univ.filter fun y => Q.bundleSetoid x y) ≤ 0 ∨
      (Q.baseEuler (univ.filter fun y => Q.bundleSetoid x y) = 1 ∧
        8 ≤ ((C.cut Q).unglue
          (isBundleClosed_parallelGaps.isProductSet hedge).isUngluable_frontier).verticalMarks
            (Q.bundleVerticals (univ.filter fun y => Q.bundleSetoid x y))) := by
  classical
  refine or_iff_not_imp_left.2 fun hfr => ?_
  have hV := (isBundleClosed_parallelGaps (P := Q)).isProductSet hedge
  have hglue : ∀ y, Q.bundleSetoid x y → C.kind y.1 = .glued →
      Q.IsParallelGap (Q.glueGap y) := fun y hy hk => by
    have hpy : Q.IsParallelGap y := by
      rcases bundleSetoid_eq_or hy with rfl | e
      exacts [hx, e.2]
    by_contra hn
    refine hfr ⟨y, hy, mem_frontier.2 ⟨(cut_kind Q _).trans hk, fun e => hn ?_⟩⟩
    have := isParallelGap_glue hV subset_rfl (d := cutEquiv Q (.seg y)) (by simpa [dartGap])
      (e.1 (mem_productDarts_iff.2
        (.inl (mem_bundleVerticals.2 ⟨y, mem_parallelGaps.2 hpy, rfl⟩))))
    rw [cut_glue, cutGlue, if_pos hk, Equiv.symm_apply_apply] at this
    exact this
  obtain ⟨d, hd⟩ : ∃ d, ¬ Even (P.count d) := by
    by_contra hno
    refine hP.not_isNull_count hG ?_
    rw [show (fun d => (P.count d : ZMod 2)) = 0 from funext fun d =>
      ZMod.natCast_eq_zero_iff_even.2 (not_not.1 fun e => hno ⟨d, e⟩)]
    exact isNull_zero
  obtain ⟨p, hp⟩ := h.exists_innerGap hP.isConnected hd hx hglue
  have hmem := h.innerGaps_mem_bundleClasses hP.isConnected p
  have heq : (univ.filter fun y => Q.bundleSetoid x y) = h.innerGaps := by
    obtain ⟨z, -, e⟩ := mem_image.1 hmem
    have hz : Q.bundleSetoid z (h.innerGap p) :=
      (mem_filter.1 (e.symm ▸ h.mem_innerGaps.2 ⟨p, rfl⟩)).2
    rw [← e]
    refine filter_congr fun y _ => ⟨fun hy => ?_, fun hy => ?_⟩
    · exact Setoid.trans' _ hz (Setoid.trans' _ (Setoid.symm' _ hp) hy)
    · exact Setoid.trans' _ hp (Setoid.trans' _ (Setoid.symm' _ hz) hy)
  have hK := h.isBundleClosed_innerGaps.isProductSet hedge
  rw [heq]
  refine ((isUsefulBase_bundleClass_iff hmem hK).1 (h.isUsefulBase_innerGaps hG hP hK)).imp_right
    fun hu => ⟨hu.1, hu.2.trans ?_⟩
  rw [← verticalMarks_bundleVerticals]
  exact verticalMarks_le_unglue _ _

end IsDouble

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
