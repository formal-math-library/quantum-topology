/-
The classes of the base of a purge at the bundle.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.RestGluing

/-!
# The component of the base at a bundle vertical that is left

Components of the bundle joined by plates, left after the collapses, make with the plates glued
into them one component of the base of the product part of the plated and unglued complex.

## Main results

* `Pattern.exists_restComponent`: the component at a bundle vertical that is left.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Finset StateCircles

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern} {D : (C.cut P).PlateData}

/-- Neighbours in the bundle are neighbours in either order. -/
theorem IsBundleStep.symm {y z : Place P.count} (h : P.IsBundleStep y z) :
    P.IsBundleStep z y := by
  obtain ⟨hy, hz, rfl | rfl | ⟨hk, rfl⟩⟩ := h
  · exact ⟨hz, hy, .inl (P.flipGap_flipGap y).symm⟩
  · exact ⟨hz, hy, .inr (.inl (hy.isStrip.stripMate.2).symm)⟩
  · exact ⟨hz, hy, .inr (.inr ⟨(C.kind_glue y.1).trans hk, (P.glueGap_glueGap y).symm⟩)⟩

variable (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include hedge
variable (hR : P.HasBundlePlates D)
include hR
variable {W : Finset (Fin ((C.cut P).plated D).size)} (hW : ((C.cut P).plated D).IsUngluable W)
  (hWspec : ∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
    ¬ (d ∈ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
            (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding) ↔
        ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
            (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)))
include hWspec

/-- One step in the base of the product part of the unglued complex. -/
abbrev RestStep (hW : ((C.cut P).plated D).IsUngluable W) (a b : Fin ((C.cut P).plated D).size) :
    Prop :=
  BaseStep (((C.cut P).plated D).unglue hW)
    ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
      (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding) a b

omit hedge hR hWspec in
/-- A bundle vertical that is left is a vertical of the product part. -/
theorem seg_mem_verticals {y : Place P.count} (hy : P.IsParallelGap y)
    (hyk : cutEquiv P (.seg y) ∈ D.kept) : D.dartNumber (.old ⟨_, hyk⟩) ∈
      (D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
        (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding :=
  mem_map_of_mem _ (by
    simpa [PlateData.verticals] using mem_bundleVerticals.2 ⟨y, mem_parallelGaps.2 hy, rfl⟩)

omit hedge hR hWspec in
/-- The upright edges of a plate glued into the product part are verticals of it. -/
theorem side_mem_verticals {i : Fin D.sides} {j : Fin 4}
    (hi : ∃ k, D.succ.SameCycle i k ∧ ∃ e, D.side k = some e ∧
      e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) (hj : j = 1 ∨ j = 3) :
    D.dartNumber (.side (i, j)) ∈
      (D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
        (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding :=
  mem_map_of_mem _ (by simpa [PlateData.verticals] using And.intro hj hi)

omit hedge hR hWspec in
/-- The two verticals of a plate glued into the product part are joined across it. -/
theorem baseJoined_side_across {i : Fin D.sides}
    (hi : ∃ k, D.succ.SameCycle i k ∧ ∃ e, D.side k = some e ∧
      e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    Relation.EqvGen (RestStep hW) (D.dartNumber (.side (i, 1))) (D.dartNumber (.side (i, 3))) := by
  have hnextU : ∀ w, (((C.cut P).plated D).unglue hW).next (D.dartNumber w) =
      D.dartNumber (D.plateNext w) := fun w => PlateData.plated_next_apply w
  exact .rel _ _ ⟨side_mem_verticals hi (.inl rfl), side_mem_verticals hi (.inr rfl),
    .inr (.inl (by rw [hnextU, hnextU]; rfl))⟩

omit hedge hR hWspec in
/-- The verticals of the sides of a plate glued into the product part are joined round it. -/
theorem baseJoined_side_round {i k : Fin D.sides}
    (hi : ∃ l, D.succ.SameCycle i l ∧ ∃ e, D.side l = some e ∧
      e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hik : D.succ.SameCycle i k) :
    Relation.EqvGen (RestStep hW) (D.dartNumber (.side (i, 1))) (D.dartNumber (.side (k, 1))) := by
  have hflipU : ∀ w, (((C.cut P).plated D).unglue hW).flip (D.dartNumber w) =
      D.dartNumber (D.plateFlip w) := fun w => PlateData.plated_flip_apply w
  obtain ⟨n, rfl⟩ := hik.exists_nat_pow_eq
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    obtain ⟨l, hl, he⟩ := hi
    have hn : D.succ.SameCycle ((D.succ ^ n) i) l :=
      (Equiv.Perm.sameCycle_pow_right.2 (.refl D.succ i)).symm.trans hl
    have hs : D.succ.SameCycle (D.succ ((D.succ ^ n) i)) l :=
      Equiv.Perm.sameCycle_apply_left.2 hn
    refine .trans _ _ _ (ih (Equiv.Perm.sameCycle_pow_right.2 (.refl _ _)))
      (.trans _ (D.dartNumber (.side (D.succ ((D.succ ^ n) i), 3))) _
        (.rel _ _ ⟨side_mem_verticals ⟨l, hn, he⟩ (.inl rfl),
          side_mem_verticals ⟨l, hs, he⟩ (.inr rfl), .inl (by rw [hflipU]; rfl)⟩) ?_)
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact .symm _ _ (baseJoined_side_across hW ⟨l, hs, he⟩)

/-- A bundle vertical that is left is joined to its neighbours in the bundle, which are left. -/
theorem baseJoined_of_isBundleStep {y z : Place P.count} (h : P.IsBundleStep y z)
    (hyk : cutEquiv P (.seg y) ∈ D.kept) :
    ∃ hz : cutEquiv P (.seg z) ∈ D.kept,
      Relation.EqvGen (RestStep hW) (D.dartNumber (.old ⟨_, hyk⟩))
        (D.dartNumber (.old ⟨_, hz⟩)) := by
  have hflipU : ∀ w, (((C.cut P).plated D).unglue hW).flip (D.dartNumber w) =
      D.dartNumber (D.plateFlip w) := fun w => PlateData.plated_flip_apply w
  have hnextU : ∀ w, (((C.cut P).plated D).unglue hW).next (D.dartNumber w) =
      D.dartNumber (D.plateNext w) := fun w => PlateData.plated_next_apply w
  obtain ⟨hy, hz, h⟩ := h
  suffices key : ∃ hzk : cutEquiv P (.seg z) ∈ D.kept,
      D.dartNumber (.old ⟨_, hzk⟩) =
          (((C.cut P).plated D).unglue hW).flip (D.dartNumber (.old ⟨_, hyk⟩)) ∨
        D.dartNumber (.old ⟨_, hzk⟩) = (((C.cut P).plated D).unglue hW).next
          ((((C.cut P).plated D).unglue hW).next (D.dartNumber (.old ⟨_, hyk⟩))) ∨
        D.dartNumber (.old ⟨_, hzk⟩) =
          (((C.cut P).plated D).unglue hW).glue (D.dartNumber (.old ⟨_, hyk⟩)) from
    key.imp fun hzk e => .rel _ _ ⟨seg_mem_verticals hy hyk, seg_mem_verticals hz hzk, e⟩
  obtain rfl | rfl | ⟨hk, rfl⟩ := h
  · refine ⟨cut_flip_seg (P := P) y ▸ D.flip_mem _ hyk, .inl ?_⟩
    exact ((hflipU _).trans (PlateData.dartNumber_old_congr _ _ (cut_flip_seg y))).symm
  · have e := (isBundleClosed_parallelGaps (P := P)).next_next_seg (mem_parallelGaps.2 hy)
    refine ⟨e ▸ D.next_mem (D.next_mem hyk), .inr (.inl ?_)⟩
    rw [hnextU, hnextU]
    exact PlateData.dartNumber_old_congr _ _ e.symm
  · have hg : P.glueIn y = P.glueGap y := by rw [glueIn, if_pos ⟨hy, hk, hz⟩]
    have hno : ¬ ∃ c, D.IsCorner c (cutEquiv P (.seg y)) := by
      rintro ⟨⟨i, j⟩, hc⟩
      have e := (glue_unglue_seg_of_isCorner hedge hR hW hWspec hy hyk hc).1
      have := congrArg Sigma.fst (hg.symm.trans e)
      exact (C.glue_ne_iff y.1).2 hk this
    obtain ⟨hk', e⟩ := glue_unglue_seg hedge hW hWspec hy hyk hno
    refine ⟨hg ▸ hk', .inr (.inr (e.trans ?_).symm)⟩
    exact PlateData.dartNumber_old_congr _ _ (congrArg (fun z => cutEquiv P (.seg z)) hg)

/-- A receiver in the bundle is reached from the vertical at its gap. -/
theorem baseJoined_receiver {k : Fin D.sides} {e : Fin (C.cut P).size} (he : D.side k = some e)
    (hm : e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    ∃ hy : cutEquiv P (.seg (dartGap ((cutEquiv P).symm e))) ∈ D.kept,
      Relation.EqvGen (RestStep hW) (D.dartNumber (.old ⟨_, hy⟩))
        (D.dartNumber (.side (k, 1))) := by
  have hn := hR.next_receiver he hm
  have hc : D.IsCorner (k, 1) (cutEquiv P (.seg (dartGap ((cutEquiv P).symm e)))) :=
    ⟨e, he, hn⟩
  have hp : P.IsParallelGap (dartGap ((cutEquiv P).symm e)) := by
    rwa [← mem_parallelGaps, ← isBundleClosed_parallelGaps.mem_productDarts_iff]
  exact ⟨hc.mem, .rel _ _ ⟨seg_mem_verticals hp hc.mem,
    side_mem_verticals ⟨k, .refl _ _, e, he, hm⟩ (.inl rfl),
    .inr (.inr (glue_unglue_seg_of_isCorner hedge hR hW hWspec hp hc.mem hc).2.2.2.symm)⟩⟩

/-- The bundle verticals of gaps joined by plates are left together and are joined. -/
theorem baseJoined_of_plateSetoid {y z : Place P.count} (h : P.plateSetoid D y z) :
    (∀ hy : cutEquiv P (.seg y) ∈ D.kept, ∃ hz : cutEquiv P (.seg z) ∈ D.kept,
      Relation.EqvGen (RestStep hW) (D.dartNumber (.old ⟨_, hy⟩)) (D.dartNumber (.old ⟨_, hz⟩))) ∧
    ∀ hz : cutEquiv P (.seg z) ∈ D.kept, ∃ hy : cutEquiv P (.seg y) ∈ D.kept,
      Relation.EqvGen (RestStep hW) (D.dartNumber (.old ⟨_, hz⟩))
        (D.dartNumber (.old ⟨_, hy⟩)) := by
  induction h with
  | rel y z h =>
    rcases h with h | ⟨hy, hz, i, k, e, e', hik, he, he', rfl, rfl⟩
    · exact ⟨baseJoined_of_isBundleStep hedge hR hW hWspec h,
        baseJoined_of_isBundleStep hedge hR hW hWspec h.symm⟩
    rw [← mem_parallelGaps, ← isBundleClosed_parallelGaps.mem_productDarts_iff] at hy hz
    obtain ⟨hyk, ey⟩ := baseJoined_receiver hedge hR hW hWspec he hy
    obtain ⟨hzk, ez⟩ := baseJoined_receiver hedge hR hW hWspec he' hz
    have h' := Relation.EqvGen.trans _ _ _ ey (.trans _ _ _
      (baseJoined_side_round hW ⟨i, .refl _ _, e, he, hy⟩ hik) (.symm _ _ ez))
    exact ⟨fun _ => ⟨hzk, h'⟩, fun _ => ⟨hyk, .symm _ _ h'⟩⟩
  | refl y => exact ⟨fun hy => ⟨hy, .refl _⟩, fun hy => ⟨hy, .refl _⟩⟩
  | symm y z _ ih => exact ⟨ih.2, ih.1⟩
  | trans y z w _ _ ih ih' =>
    refine ⟨fun hy => ?_, fun hw => ?_⟩
    · obtain ⟨hz, e⟩ := ih.1 hy
      obtain ⟨hw, e'⟩ := ih'.1 hz
      exact ⟨hw, .trans _ _ _ e e'⟩
    · obtain ⟨hz, e⟩ := ih'.2 hw
      obtain ⟨hy, e'⟩ := ih.2 hz
      exact ⟨hy, .trans _ _ _ e e'⟩

/-- The components of the bundle joined by plates to that of a vertical that is left are left as
wholes, and they and these plates are in the component of the base at it. -/
theorem mem_restComponent {x : Place P.count} (hx : P.IsParallelGap x)
    (hxk : cutEquiv P (.seg x) ∈ D.kept) :
    (∀ y, P.plateSetoid D x y → cutEquiv P (.seg y) ∈ D.kept) ∧
    ∀ u : Fin (((C.cut P).plated D).unglue hW).size,
      ((∃ y, P.plateSetoid D x y ∧ ∃ hy, u = D.dartNumber (.old ⟨cutEquiv P (.seg y), hy⟩)) ∨
      ∃ i j, P.IsPlateInto D x i ∧ (j = 1 ∨ j = 3) ∧ u = D.dartNumber (.side (i, j))) →
      u ∈ baseComponent (C := ((C.cut P).plated D).unglue hW)
        ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
          (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
        (D.dartNumber (.old ⟨_, hxk⟩)) := by
  classical
  refine ⟨fun y hxy => ((baseJoined_of_plateSetoid hedge hR hW hWspec hxy).1 hxk).fst, fun u => ?_⟩
  rintro (⟨y, hxy, hy, rfl⟩ | ⟨i, j, hi, hj, rfl⟩)
  · obtain ⟨_, e⟩ := (baseJoined_of_plateSetoid hedge hR hW hWspec hxy).1 hxk
    exact mem_filter.2 ⟨seg_mem_verticals (isParallelGap_of_plateSetoid hx hxy) hy, e⟩
  refine mem_filter.2 ⟨mem_map_of_mem _ (by
    simpa [PlateData.verticals] using And.intro hj (hi.exists_mem hx)), ?_⟩
  obtain ⟨k, hk, e, he, hxe⟩ := id hi
  have hm := (plateSetoid_of_side hR hx (hi.congr hk) he).2
  obtain ⟨hy, ey⟩ := baseJoined_receiver hedge hR hW hWspec he hm
  obtain ⟨_, hey⟩ := (baseJoined_of_plateSetoid hedge hR hW hWspec hxe).1 hxk
  have h1 := Relation.EqvGen.trans _ _ _ hey (.trans _ _ _ ey
    (baseJoined_side_round hW ⟨k, .refl _ _, e, he, hm⟩ hk.symm))
  rcases hj with rfl | rfl
  exacts [h1, .trans _ _ _ h1 (baseJoined_side_across hW (hi.exists_mem hx))]

omit hedge hR hWspec in
/-- The darts that can be joined to a gap in the base: those of the components of the bundle joined
to it and of the plates glued into them. -/
def InRest (P : C.Pattern) (D : (C.cut P).PlateData) (x : Place P.count) : D.PlateDart → Prop
  | .old d => P.plateSetoid D x (dartGap ((cutEquiv P).symm d.1))
  | .side (i, _) => P.IsPlateInto D x i
  | .cover i _ => P.IsPlateInto D x i

omit hR hWspec in
/-- The darts that can be joined to a gap are closed under flipping. -/
theorem InRest.flip {x : Place P.count} (hx : P.IsParallelGap x) {w : D.PlateDart} :
    P.InRest D x w → P.InRest D x (D.plateFlip w) := by
  rcases w with d | ⟨i, j⟩ | ⟨i, _ | _⟩
  · exact fun hd => (P.plateSetoid D).trans' hd
      (plateSetoid_of_bundleSetoid
        (bundleSetoid_dartGap_step hedge (isParallelGap_of_plateSetoid hx hd)).2)
  · fin_cases j
    exacts [id, fun h => h.congr (Equiv.Perm.SameCycle.refl _ _).apply_right, id,
      fun h => h.congr (Equiv.Perm.SameCycle.refl _ _).symm_apply_right]
  · exact id
  · exact id

omit hR hWspec in
/-- The darts that can be joined to a gap are closed under the successor in a region. -/
theorem inRest_plateNext_iff {x : Place P.count} (hx : P.IsParallelGap x) {w : D.PlateDart} :
    P.InRest D x (D.plateNext w) ↔ P.InRest D x w := by
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  have hprod : ∀ {d}, P.plateSetoid D x (dartGap ((cutEquiv P).symm d)) →
      d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := fun {d} hd => by
    rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps]
    exact isParallelGap_of_plateSetoid hx hd
  rcases w with d | ⟨i, j⟩ | ⟨i, _ | _⟩
  · constructor <;> intro hd
    · have hp : P.IsParallelGap (dartGap ((cutEquiv P).symm d.1)) := by
        rw [← mem_parallelGaps, ← isBundleClosed_parallelGaps.mem_productDarts_iff,
          ← hV.next_mem_productDarts_iff]
        exact hprod hd
      exact (P.plateSetoid D).trans' hd
        (plateSetoid_of_bundleSetoid
          (P.bundleSetoid.symm' (bundleSetoid_dartGap_step hedge hp).1))
    · exact (P.plateSetoid D).trans' hd
        (plateSetoid_of_bundleSetoid
          (bundleSetoid_dartGap_step hedge (isParallelGap_of_plateSetoid hx hd)).1)
  · exact Iff.rfl
  · exact ⟨fun h => h.congr (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)),
      fun h => h.congr (Equiv.Perm.SameCycle.refl _ _).apply_right⟩
  · exact ⟨fun h => h.congr (Equiv.Perm.sameCycle_symm_apply_left.2 (.refl _ _)),
      fun h => h.congr (Equiv.Perm.SameCycle.refl _ _).symm_apply_right⟩

/-- The darts that can be joined to a gap are closed under the gluing after the ungluing. -/
theorem InRest.glue {x : Place P.count} (hx : P.IsParallelGap x) {w : D.PlateDart} :
    P.InRest D x w → P.InRest D x
      (D.dartNumber.symm ((((C.cut P).plated D).unglue hW).glue (D.dartNumber w))) := by
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  classical
  have hprod : ∀ {d}, P.plateSetoid D x (dartGap ((cutEquiv P).symm d)) →
      d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := fun {d} hd => by
    rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps]
    exact isParallelGap_of_plateSetoid hx hd
  rcases w with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, f⟩
  · intro hxd
    by_cases hc : ∃ c, D.IsCorner c d
    · obtain ⟨c, hc⟩ := hc
      rw [glue_unglue_of_isCorner hedge hW hWspec hc (hprod hxd), Equiv.symm_apply_apply]
      exact (isPlateInto_of_isCorner hedge hc (isParallelGap_of_plateSetoid hx hxd)).mono hxd
    · obtain ⟨hin, hout⟩ := PlateData.glue_unglue_of_mem hV hW hWspec hd (hprod hxd) hc
      by_cases hg : (C.cut P).glue d ∈
          (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)
      · obtain ⟨hk, e⟩ := hin hg
        rw [e, Equiv.symm_apply_apply]
        have hs : P.IsBundleClosed (univ.filter fun y => P.plateSetoid D x y) :=
          isBundleClosed_plateClass hx
        exact (mem_filter.1 ((hs.mem_productDarts_iff _).1 (hs.glue_mem_productDarts hedge
          ((hs.mem_productDarts_iff d).2 (mem_filter.2 ⟨mem_univ _, hxd⟩))
          (isParallelGap_glue hV subset_rfl (isParallelGap_of_plateSetoid hx hxd) hg)))).2
      · rw [hout hg, Equiv.symm_apply_apply]
        exact hxd
  · intro hi
    rw [glue_unglue, if_neg (side_notMem_of_isPlateInto hedge hR hWspec hx hi j),
      PlateData.plated_glue_apply]
    rcases D.exists_isCorner_or_none (i, j) with ⟨c, hc⟩ | hn
    · obtain ⟨e, he, rfl⟩ := id hc
      rw [D.plateGlue_side hc, Equiv.symm_apply_apply]
      obtain ⟨hxe, -⟩ := plateSetoid_of_side hR hx hi he
      exact (P.plateSetoid D).trans' hxe
        (plateSetoid_of_bundleSetoid
          (bundleSetoid_dartGap_iterate hedge (isParallelGap_of_plateSetoid hx hxe) _))
    · rw [D.plateGlue_side_none hn, Equiv.symm_apply_apply]
      exact hi
  · intro hi
    have hw : D.dartNumber (.cover i f) ∉ W := fun h => by
      have := hW.kind _ h
      rw [PlateData.plated_kind_apply] at this
      cases this
    rw [glue_unglue, if_neg hw, PlateData.plated_glue_apply, Equiv.symm_apply_apply]
    exact hi

/-- Nothing else is in the component of the base at a vertical that is left. -/
theorem cases_of_mem_restComponent {x : Place P.count} (hx : P.IsParallelGap x)
    (hxk : cutEquiv P (.seg x) ∈ D.kept) {u : Fin (((C.cut P).plated D).unglue hW).size}
    (hu : u ∈ baseComponent (C := ((C.cut P).plated D).unglue hW)
        ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
          (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
        (D.dartNumber (.old ⟨_, hxk⟩))) :
    (∃ y, P.plateSetoid D x y ∧ ∃ hy, u = D.dartNumber (.old ⟨cutEquiv P (.seg y), hy⟩)) ∨
      ∃ i j, P.IsPlateInto D x i ∧ (j = 1 ∨ j = 3) ∧ u = D.dartNumber (.side (i, j)) := by
  classical
  set U := ((C.cut P).plated D).unglue hW
  let Q : Fin ((C.cut P).plated D).size → Prop := fun a => P.InRest D x (D.dartNumber.symm a)
  have hQ : ∀ w, Q (D.dartNumber w) ↔ P.InRest D x w := fun w => by simp [Q]
  have hflip : ∀ a, Q a → Q (U.flip a) := fun a h => by
    obtain ⟨w, rfl⟩ := D.dartNumber.surjective a
    rw [show U.flip (D.dartNumber w) = _ from PlateData.plated_flip_apply w, hQ]
    exact ((hQ w).1 h).flip hedge hx
  have hnext : ∀ a, Q (U.next a) ↔ Q a := fun a => by
    obtain ⟨w, rfl⟩ := D.dartNumber.surjective a
    rw [show U.next (D.dartNumber w) = _ from PlateData.plated_next_apply w, hQ, hQ]
    exact inRest_plateNext_iff hedge hx
  have hglue : ∀ a, Q a → Q (U.glue a) := fun a h => by
    obtain ⟨w, rfl⟩ := D.dartNumber.surjective a
    exact ((hQ w).1 h).glue hedge hR hW hWspec hx
  have key : ∀ a b, Relation.EqvGen (RestStep hW) a b → (Q a ↔ Q b) := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨-, -, rfl | rfl | rfl⟩ := h
      · exact ⟨hflip a, fun h => U.flip_flip a ▸ hflip _ h⟩
      · exact ((hnext _).trans (hnext _)).symm
      · exact ⟨hglue a, fun h => U.glue_glue a ▸ hglue _ h⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  obtain ⟨huV, hrel⟩ := mem_filter.1 hu
  have hxQ : Q (D.dartNumber (.old ⟨_, hxk⟩)) :=
    (hQ _).2 (by simp [InRest, dartGap])
  have hqu := (key _ _ hrel).1 hxQ
  obtain ⟨w, hw, rfl⟩ := mem_map.1 huV
  replace hqu : P.InRest D x w := (hQ w).1 hqu
  simp only [PlateData.verticals, mem_filter, mem_univ, true_and] at hw
  rcases w with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, f⟩
  · obtain ⟨y, -, rfl⟩ := mem_bundleVerticals.1 hw
    simp only [InRest, Equiv.symm_apply_apply] at hqu
    exact .inl ⟨y, hqu, hd, rfl⟩
  · exact .inr ⟨i, j, hqu, hw.1, rfl⟩
  · exact hw.elim

/-- **The component of the base at a bundle vertical that is left**: the components of the bundle
joined by plates to that of the vertical, which are left as wholes, and these plates. -/
theorem exists_restComponent {x : Place P.count} (hx : P.IsParallelGap x)
    (hxk : cutEquiv P (.seg x) ∈ D.kept) :
    (∀ y, P.plateSetoid D x y → cutEquiv P (.seg y) ∈ D.kept) ∧
    ∀ u, u ∈ baseComponent (C := ((C.cut P).plated D).unglue hW)
        ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
          (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)
        (D.dartNumber (.old ⟨_, hxk⟩)) ↔
      (∃ y, P.plateSetoid D x y ∧ ∃ hy, u = D.dartNumber (.old ⟨cutEquiv P (.seg y), hy⟩)) ∨
        ∃ i j, P.IsPlateInto D x i ∧ (j = 1 ∨ j = 3) ∧ u = D.dartNumber (.side (i, j)) := by
  obtain ⟨hkept, hmem⟩ := mem_restComponent hedge hR hW hWspec hx hxk
  exact ⟨hkept, fun u => ⟨cases_of_mem_restComponent hedge hR hW hWspec hx hxk, hmem u⟩⟩

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
