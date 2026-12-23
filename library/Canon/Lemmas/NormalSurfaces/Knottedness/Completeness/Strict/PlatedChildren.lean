/-
The children of a plated prism that face a core child.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.GluedChildren

/-!
# The children of plated prisms

A child of a prism that has no new lake as an end weighs no more than the prism, and no curve meets
a bridge there.  When cutting keeps the potential, the child of a core cell reaches every bridge, so
a child of a plated prism that faces one such child faces one beyond each side of the run: it has
the glued darts of the prism and is plated.

## Main results

* `Pattern.IsNormal.count_eq_zero_of_isBridge`, `Pattern.IsNormal.weight_child_le`.
* `Pattern.KeepsPotential.exists_glued_of_isPlatedCell`.
* `Pattern.KeepsPotential.isPlatedCell_child`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

variable {C : PatternedComplex}

/-- Glued darts of one region follow each other. -/
theorem eqvGen_gluedStep_of_sameRegion {x y : Fin C.size} (hk : C.kind x = .glued)
    (h : C.SameRegion x y) : Relation.EqvGen C.GluedStep x y := by
  obtain ⟨n, rfl⟩ := SameRegion.exists_iterate h
  clear h
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    have hn : C.kind (C.next^[n] x) = .glued := (kind_iterate_next n x).trans hk
    rw [iterate_succ_apply']
    exact .trans _ _ _ ih (.rel _ _ ⟨hn, (C.kind_next _).trans hn, Or.inl rfl⟩)

namespace Pattern

variable {P : C.Pattern}

namespace IsNormal

variable (hP : P.IsNormal) (hC : C.IsSpherical) (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
  {u : P.CutDart} (hd : ¬ C.IsCore (P.origin u)) (hbeside : ¬ P.IsBesidePrism u)
include hP hC hV hB hd hbeside

/-- No curve meets a bridge of a prism with a child that has no new lake as an end. -/
theorem count_eq_zero_of_isBridge {v : Fin C.size} (hv : v ∈ cellDarts (P.origin u))
    (hb : C.IsBridge v) : P.count v = 0 := by
  obtain ⟨V, hd⟩ := not_not.1 hd
  have hcr : ∀ q : Point P.count, q.1 ∈ cellDarts (P.origin u) → ∀ e, C.rot e ∈ V →
      C.Crosses (P.curveDarts q) e := fun q hq x hx => by_contra fun hmiss =>
    hbeside (hP.isBesidePrism_of_not_crosses hC hV hB hd hq ⟨x, hx, hmiss⟩ (Setoid.refl' _ _))
  by_contra h
  exact hP.not_isBridge_of_point hC hd hcr (q := ⟨v, ⟨0, Nat.pos_of_ne_zero h⟩⟩) hv hb

/-- **A child that has no new lake as an end weighs no more than its prism.** -/
theorem weight_child_le : weight (cellDarts (cutEquiv P u)) ≤ weight (cellDarts (P.origin u)) := by
  obtain ⟨V, hd⟩ := not_not.1 hd
  by_cases hne : ∃ q : Point P.count, q.1 ∈ cellDarts (P.origin u)
  · have hcr : ∀ q : Point P.count, q.1 ∈ cellDarts (P.origin u) → ∀ e, C.rot e ∈ V →
        C.Crosses (P.curveDarts q) e := fun q hq x hx => by_contra fun hmiss =>
      hbeside (hP.isBesidePrism_of_not_crosses hC hV hB hd hq ⟨x, hx, hmiss⟩ (Setoid.refl' _ _))
    have hu : cellDarts (cutEquiv P u) ∈ P.childCells (P.origin u) :=
      cellDarts_mem_childCells (Setoid.refl' _ _)
    have h₁ := hP.sum_weight_le hC hd hcr
    have h₂ := Nat.mul_le_mul_left 24 (hP.card_curves_succ_le hC (d := P.origin u))
    have h₃ := Finset.card_nsmul_le_sum
      ((P.childCells (P.origin u)).erase (cellDarts (cutEquiv P u))) (fun c => weight c) 24
      fun c hc => by
        obtain ⟨v, hv, rfl⟩ := exists_eq_cellDarts (Finset.mem_of_mem_erase hc)
        exact hP.le_weight_child hC hV hB hd hcr hv hne
    rw [smul_eq_mul, Finset.card_erase_of_mem hu] at h₃
    rw [← Finset.add_sum_erase _ _ hu] at h₁
    omega
  · have h₁ := card_filter_le_of_forall_count_eq (u := u) (Setoid.refl' _ _) (not_exists.1 hne)
      (fun _ => True) (fun _ => True) fun _ _ => trivial
    have h₂ := card_filter_le_of_forall_count_eq (u := u) (Setoid.refl' _ _) (not_exists.1 hne)
      (C.cut P).IsBridge C.IsBridge fun x hx => by simpa [IsBridge, cutFlip, cutKind] using hx
    simp only [Finset.filter_true] at h₁
    simp only [weight, bridgeDarts] at *
    omega

end IsNormal

namespace KeepsPotential

variable (hK : P.KeepsPotential) (hsteady : C.HasSteadyBridges) {u : P.CutDart}
  (hd : C.IsPlatedCell (P.origin u)) (hbeside : ¬ P.IsBesidePrism u)
  {w : Fin (C.cut P).size} (hw : w ∈ cellDarts (cutEquiv P u))
  (hk : (C.cut P).kind w = .glued) (hcore : (C.cut P).IsCore ((C.cut P).glue w))
include hK hsteady hd hbeside hw hk hcore

/-- **Beyond each side of the run the child faces a core child**, and these sides follow each
other. -/
theorem exists_glued_of_isPlatedCell {x : Fin C.size}
    (hxd : C.cellSetoid (P.origin u) x) (hxk : C.kind x = .glued) :
    ∃ e ∈ cellDarts (cutEquiv P u), (C.cut P).kind e = .glued ∧
      C.SameRegion (P.origin ((cutEquiv P).symm e)) x ∧ (C.cut P).IsCore ((C.cut P).glue e) ∧
      Relation.EqvGen (C.cut P).GluedStep w e := by
  obtain ⟨f, hf, -⟩ := hK.normal.exists_gluedDarts_injOn hK.spherical hK.capped u
  obtain ⟨hr, hrd, hrk⟩ := hf w hw hk
  let R : Fin C.size → Prop := fun x => ∃ e ∈ cellDarts (cutEquiv P u),
    (C.cut P).kind e = .glued ∧ C.SameRegion (P.origin ((cutEquiv P).symm e)) x ∧
      (C.cut P).IsCore ((C.cut P).glue e) ∧ Relation.EqvGen (C.cut P).GluedStep w e
  -- across a bridge
  have hflip : ∀ a, C.IsBridge a → C.cellSetoid (P.origin u) a → R a → R (C.flip a) := by
    rintro a hab had ⟨e, he, hek, hea, hec, hwe⟩
    obtain ⟨v, rfl⟩ := (cutEquiv P).surjective e
    rw [Equiv.symm_apply_apply] at hea
    rw [cut_glue] at hec
    obtain ⟨y, hy, hyu, hyf⟩ := hK.exists_glued_across_bridge hsteady hd.not_core
      (PatternedComplex.mem_cellDarts.1 he) (by rwa [← cut_kind]) hec hea hab
    have hyk : (C.cut P).kind (cutEquiv P (.seg y)) = .glued := by
      rw [cut_kind]
      show C.kind y.1 = _
      rw [hy]
      exact hab.1
    have hfk : (C.cut P).kind (cutEquiv P (P.cutFlip (.seg y))) = .glued := by
      rw [cut_kind]
      show C.kind (C.flip y.1) = _
      rw [hy]
      exact hab.2
    refine ⟨_, PatternedComplex.mem_cellDarts.2 hyf, hfk, ?_, ?_, .trans _ _ _ hwe
      (.trans _ _ _ (eqvGen_gluedStep_of_sameRegion hek ?_) (.rel _ _ ⟨hyk, hfk, Or.inr ?_⟩))⟩
    · rw [Equiv.symm_apply_apply]
      show C.SameRegion (C.flip y.1) _
      rw [hy]
      exact Perm.SameCycle.refl _ _
    · -- the child beyond reaches the bridge
      have hg := hd.glue_core (C.flip a)
        (Setoid.trans' _ had (circleSetoid_right C.rot C.flip a)) hab.2
      obtain ⟨c, hc, -⟩ := hK.exists_child hg
      have hgb : C.IsBridge (C.glue (C.flip a)) := by
        refine ⟨(C.kind_glue _).trans hab.2, (hsteady _ hab.2).trans ?_⟩
        rw [C.flip_flip]
        exact hab.1
      obtain ⟨z, hz, hzc⟩ := hK.exists_seg_bridge hc hgb
      have h0 : P.count a = 0 := hK.normal.count_eq_zero_of_isBridge hK.spherical hK.capped
        hK.bridgeless hd.not_core hbeside (PatternedComplex.mem_cellDarts.2 had) hab
      have hgz : P.cutGlue (P.cutFlip (.seg y)) = .seg z := by
        show P.cutGlue (.seg _) = _
        rw [cutGlue, if_pos (show C.kind (C.flip y.1) = .glued by rw [hy]; exact hab.2)]
        refine congrArg CutDart.seg (Place.ext_val
          ((congrArg C.glue (congrArg C.flip hy)).trans hz.symm) ?_)
        have := z.2.2
        have hy' := y.2.2
        have : P.count y.1 = 0 := by rw [hy, h0]
        have : P.count z.1 = 0 := by rw [hz, P.count_glue, P.count_flip, h0]
        have : P.count (C.flip y.1) = 0 := by rw [P.count_flip]; omega
        simp only
        omega
      rw [cut_glue, hgz]
      exact hc.1.congr hzc
    · exact hK.normal.sameRegion_of_sameRegion_origin hK.spherical hK.capped hK.bridgeless
        hd.not_core he (PatternedComplex.mem_cellDarts.2 hyu) hek hyk (by
          simp only [Equiv.symm_apply_apply]
          exact hea.trans (hy ▸ Perm.SameCycle.refl _ _))
    · rw [cut_flip]
  have hmove : ∀ a b, C.SameRegion a b → R a → R b :=
    fun a b hab ⟨e, he, hek, hea, hec⟩ => ⟨e, he, hek, hea.trans hab, hec⟩
  suffices key : ∀ a b, Relation.EqvGen C.GluedStep a b → C.cellSetoid a b ∧
      (C.cellSetoid (P.origin u) a → (R a ↔ R b)) from
    ((key _ x (hd.linked (f w) x (PatternedComplex.mem_cellDarts.1 hrd) hxd hrk hxk)).2
      (PatternedComplex.mem_cellDarts.1 hrd)).1 ⟨w, hw, hk, hr, hcore, .refl _⟩
  intro a b hab
  induction hab with
  | rel a b hab =>
    obtain ⟨hka, hkb, rfl | rfl⟩ := hab
    · have h := (Perm.SameCycle.refl C.next a).apply_right
      exact ⟨cellSetoid_of_sameRegion h, fun _ => ⟨hmove _ _ h, hmove _ _ h.symm⟩⟩
    · refine ⟨circleSetoid_right C.rot C.flip a, fun ha => ⟨hflip a ⟨hka, hkb⟩ ha, fun h => ?_⟩⟩
      have h' := hflip (C.flip a) ⟨hkb, by rwa [C.flip_flip]⟩
        (Setoid.trans' _ ha (circleSetoid_right C.rot C.flip a)) h
      rwa [C.flip_flip] at h'
  | refl a => exact ⟨Setoid.refl' _ _, fun _ => Iff.rfl⟩
  | symm a b _ ih =>
    exact ⟨Setoid.symm' _ ih.1, fun hb => (ih.2 (Setoid.trans' _ hb (Setoid.symm' _ ih.1))).symm⟩
  | trans a b c _ _ ih ih' =>
    exact ⟨Setoid.trans' _ ih.1 ih'.1, fun ha => (ih.2 ha).trans (ih'.2 (Setoid.trans' _ ha ih.1))⟩

/-- **A child of a plated prism that faces a core child is plated.** -/
theorem isPlatedCell_child : (C.cut P).IsPlatedCell (cutEquiv P u) := by
  obtain ⟨f, hf, hinj⟩ := hK.normal.exists_gluedDarts_injOn hK.spherical hK.capped u
  have hex : ∀ {z}, z ∈ cellDarts (cutEquiv P u) → (C.cut P).kind z = .glued →
      ∃ e, (C.cut P).SameRegion z e ∧ (C.cut P).IsCore ((C.cut P).glue e) ∧
        (C.cut P).kind e = .glued ∧ Relation.EqvGen (C.cut P).GluedStep w e := fun {z} hz hzk => by
    obtain ⟨hzr, hzd, hzk'⟩ := hf z hz hzk
    obtain ⟨e, he, hek, her, hec, hwe⟩ := hK.exists_glued_of_isPlatedCell hsteady hd hbeside hw hk
      hcore (PatternedComplex.mem_cellDarts.1 hzd) hzk'
    exact ⟨e, hK.normal.sameRegion_of_sameRegion_origin hK.spherical hK.capped hK.bridgeless
      hd.not_core hz he hzk hek (hzr.trans her.symm), hec, hek, hwe⟩
  refine ⟨fun h => hd.not_core
      (hK.normal.isCore_origin hK.spherical hK.capped hK.bridgeless h), fun z hz hzk => ?_,
    fun y z hy hz hyk hzk => ?_, ?_⟩
  · obtain ⟨e, he, hec, -, -⟩ := hex (PatternedComplex.mem_cellDarts.2 hz) hzk
    exact hec.congr (Setoid.symm' _ (cellSetoid_glue_of_sameRegion hzk he))
  · obtain ⟨e, he, -, hek, hwe⟩ := hex (PatternedComplex.mem_cellDarts.2 hy) hyk
    obtain ⟨e', he', -, hek', hwe'⟩ := hex (PatternedComplex.mem_cellDarts.2 hz) hzk
    exact .trans _ _ _ (eqvGen_gluedStep_of_sameRegion hyk he) (.trans _ _ _ (.symm _ _ hwe)
      (.trans _ _ _ hwe' (eqvGen_gluedStep_of_sameRegion hek' he'.symm)))
  · have hg : ({x ∈ cellDarts (P.origin u) | C.kind x = .glued} : Finset (Fin C.size)).card ≤
        ({z ∈ cellDarts (cutEquiv P u) | (C.cut P).kind z = .glued} : Finset _).card := by
      refine Finset.card_le_card_of_surjOn f fun x hx => ?_
      obtain ⟨hxd, hxk⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      obtain ⟨e, he, hek, her, -, -⟩ := hK.exists_glued_of_isPlatedCell hsteady hd hbeside hw hk
        hcore (PatternedComplex.mem_cellDarts.1 hxd) hxk
      obtain ⟨z, hz, hzx⟩ := hK.normal.exists_sameRegion_apply_eq hK.spherical hK.capped
        hK.bridgeless hd.not_core hf hinj he hek her
      exact ⟨z, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨PatternedComplex.mem_cellDarts.2
        (Setoid.trans' _ (PatternedComplex.mem_cellDarts.1 he) (cellSetoid_of_sameRegion hz)),
        ((C.cut P).kind_eq_of_sameRegion hz).trans hek⟩), hzx⟩
    have := hd.weight_le
    have := hK.normal.weight_child_le hK.spherical hK.capped hK.bridgeless hd.not_core hbeside
    omega

end KeepsPotential

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
