/-
The gluing at the bundle in the complex of a purge.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundlePlates
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.TableGroups
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Plate
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Purge

/-!
# The gluing at the bundle that is left by a purge

A plate glued into the product part meets the parallelity bundle only, by its verticals. So in the
plated and unglued complex a bundle vertical that is left is glued within the bundle or to such a
plate, and a vertical of such a plate to a bundle vertical or to itself.

## Main results

* `PlateData.glue_unglue_of_mem`: the gluing of the product part after the ungluing.
* `Pattern.IsPlateInto`: the plate of a side is glued into a component of the bundle.
* `Pattern.glue_unglue_seg`, `Pattern.glue_unglue_seg_of_isCorner`: the gluing at a bundle vertical.
* `Pattern.glue_unglue_side`: the gluing at a vertical of a plate glued into a component.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Finset StateCircles

variable {C : PatternedComplex}

namespace PlateData

variable {D : C.PlateData}

/-- Equal kept darts have equal numbers. -/
theorem dartNumber_old_congr {c d : Fin C.size} (hc : c ∈ D.kept) (hd : d ∈ D.kept) (e : c = d) :
    D.dartNumber (.old ⟨c, hc⟩) = D.dartNumber (.old ⟨d, hd⟩) := by
  subst e
  rfl

variable {V : Finset (Fin C.size)} (hV : C.IsProductSet V)
  {W : Finset (Fin (C.plated D).size)} (hW : (C.plated D).IsUngluable W)
  (hWspec : ∀ d, d ∈ W ↔ (C.plated D).kind d = .glued ∧
    ¬ (d ∈ (C.plated D).productDarts
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding) ↔
        (C.plated D).glue d ∈ (C.plated D).productDarts
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding)))
include hV hWspec

omit hW in
/-- A kept dart of the product part is unglued exactly when it is glued out of the part and not to
a plate. -/
theorem mem_iff_of_mem_productDarts {d : Fin C.size} (hd : d ∈ D.kept)
    (hdV : d ∈ C.productDarts V) :
    D.dartNumber (.old ⟨d, hd⟩) ∈ W ↔
      C.kind d = .glued ∧ C.glue d ∉ C.productDarts V ∧ ¬ ∃ x, D.IsCorner x d := by
  rw [hWspec, plated_kind_apply, plated_glue_apply]
  by_cases hc : ∃ x, D.IsCorner x d
  · obtain ⟨⟨i, j⟩, hx⟩ := id hc
    obtain ⟨e, he, hed⟩ := id hx
    have heV : e ∈ C.productDarts V := (hV.iterate_next_mem_productDarts_iff e j).1 (by
      rwa [show C.next^[(j : ℕ)] e = d from hed])
    rw [D.plateGlue_corner hx, D.mem_productDarts_old,
      D.mem_productDarts_side _ i (.inl ⟨j, rfl⟩)]
    simp only [hdV, true_iff, hc, not_true_eq_false, and_false, iff_false, not_and, not_not]
    exact fun _ => ⟨i, .refl _ _, e, he, heV⟩
  · rw [D.plateGlue_old hd hc, D.mem_productDarts_old, D.mem_productDarts_old]
    simp [plateKind, hdV, hc]

/-- The gluing of the product part after the ungluing, off the plates. -/
theorem glue_unglue_of_mem {d : Fin C.size} (hd : d ∈ D.kept) (hdV : d ∈ C.productDarts V)
    (hno : ¬ ∃ x, D.IsCorner x d) :
    (C.glue d ∈ C.productDarts V → ∃ hg : C.glue d ∈ D.kept,
      ((C.plated D).unglue hW).glue (D.dartNumber (.old ⟨d, hd⟩)) =
        D.dartNumber (.old ⟨C.glue d, hg⟩)) ∧
    (C.glue d ∉ C.productDarts V →
      ((C.plated D).unglue hW).glue (D.dartNumber (.old ⟨d, hd⟩)) =
        D.dartNumber (.old ⟨d, hd⟩)) := by
  have hmem := mem_iff_of_mem_productDarts hV hWspec hd hdV
  refine ⟨fun hg => ⟨D.glue_mem _ hd fun i e j he hc => hno ⟨(i, j), e, he, hc⟩, ?_⟩,
    fun hg => ?_⟩ <;> rw [glue_unglue]
  · rw [if_neg fun h => (hmem.1 h).2.1 hg, plated_glue_apply, D.plateGlue_old hd hno]
  · rw [if_pos (hmem.2 ⟨?_, hg, hno⟩)]
    by_contra hk
    exact hg ((C.glue_eq_self hk).symm ▸ hdV)

omit hW in
/-- A side is not unglued when its plate is glued into the product part and it itself at a dart
of the part, if at all. -/
theorem side_notMem {i : Fin D.sides} (j : Fin 4)
    (hi : ∃ k, D.succ.SameCycle i k ∧ ∃ e, D.side k = some e ∧ e ∈ C.productDarts V)
    (hrec : ∀ e, D.side i = some e → e ∈ C.productDarts V) :
    D.dartNumber (.side (i, j)) ∉ W := by
  rw [hWspec, plated_kind_apply, plated_glue_apply]
  rintro ⟨-, h⟩
  refine h (iff_of_true ((D.mem_productDarts_side _ i (.inl ⟨j, rfl⟩)).2 hi) ?_)
  rcases D.exists_isCorner_or_none (i, j) with ⟨c, hc⟩ | hn
  · obtain ⟨e, he, rfl⟩ := id hc
    rw [D.plateGlue_side hc, D.mem_productDarts_old]
    exact (hV.iterate_next_mem_productDarts_iff e j).2 (hrec e he)
  · rw [D.plateGlue_side_none hn]
    exact (D.mem_productDarts_side _ i (.inl ⟨j, rfl⟩)).2 hi

end PlateData

/-- An unmarked edge away from the unglued regions, whose two cells have lakes across it, stays
unmarked. -/
theorem IsUngluable.mark_unglue_eq_false {W : Finset (Fin C.size)} (hW : C.IsUngluable W)
    {a : Fin C.size} (haW : a ∉ W) (hm : C.mark a = false) (hl : C.kind (C.flip a) = .lake)
    (hl' : C.kind (C.flip (C.glue a)) = .lake) : (C.unglue hW).mark a = false := by
  rw [Bool.eq_false_iff]
  intro h
  rcases (mark_unglue hW a).1 h with h | ⟨u, -, hu, -, huW, -⟩
  · rw [hm] at h
    cases h
  have hnotW : ∀ z, C.kind z = .lake → z ∉ W := fun z hz hW' => by
    rw [hW.kind _ hW'] at hz
    cases hz
  have hgW : C.glue a ∉ W := fun h => haW ((hW.glue_mem_iff a).1 h)
  have hkept : ∀ z, z ∉ W → hW.keptGlue z = C.glue z := fun z hz => by
    rw [IsUngluable.keptGlue_apply, if_neg hz]
  have hfix : ∀ z, C.kind z = .lake → hW.keptGlue z = z := fun z hz => by
    rw [hkept z (hnotW z hz), C.glue_eq_self (by rw [hz]; decide)]
  let T : Fin C.size → Prop := fun z =>
    z = a ∨ z = C.flip a ∨ z = C.glue a ∨ z = C.flip (C.glue a)
  have key : ∀ z, T z → z ∉ W := by
    rintro z (rfl | rfl | rfl | rfl)
    exacts [haW, hnotW _ hl, hgW, hnotW _ hl']
  have hTf : ∀ z, T z → T (C.flip z) := by
    rintro z (rfl | rfl | rfl | rfl) <;> simp [T, C.flip_flip]
  have hTg : ∀ z, T z → T (hW.keptGlue z) := by
    rintro z (h | h | h | h) <;> rw [h]
    · exact .inr (.inr (.inl (hkept a haW)))
    · exact .inr (.inl (hfix _ hl))
    · exact .inl ((hkept _ hgW).trans (C.glue_glue a))
    · exact .inr (.inr (.inr (hfix _ hl')))
  exact key u (cast (circleSetoid_le (r := Setoid.ker T)
    (fun z => propext ⟨hTf z, fun h => C.flip_flip z ▸ hTf _ h⟩)
    (fun z => propext ⟨hTg z, fun h => hW.keptGlue_keptGlue z ▸ hTg _ h⟩) hu) (Or.inl rfl)) huW

namespace Pattern

variable {P : C.Pattern}

/-- The plate of a side is glued into the component of the bundle with the plates at a gap. -/
def IsPlateInto (P : C.Pattern) (D : (C.cut P).PlateData) (x : Place P.count) (i : Fin D.sides) :
    Prop :=
  ∃ k, D.succ.SameCycle i k ∧ ∃ e, D.side k = some e ∧
    P.plateSetoid D x (dartGap ((cutEquiv P).symm e))

variable {D : (C.cut P).PlateData}

/-- The sides of one plate are glued into the same components. -/
theorem IsPlateInto.congr {x : Place P.count} {i k : Fin D.sides} (h : P.IsPlateInto D x i)
    (hik : D.succ.SameCycle i k) : P.IsPlateInto D x k :=
  let ⟨l, hl, he⟩ := h
  ⟨l, hik.symm.trans hl, he⟩

/-- A plate is glued into all gaps of a component or none. -/
theorem IsPlateInto.mono {x y : Place P.count} {i : Fin D.sides} (h : P.IsPlateInto D x i)
    (hyx : P.plateSetoid D y x) : P.IsPlateInto D y i :=
  let ⟨l, hl, e, he, hxe⟩ := h
  ⟨l, hl, e, he, (P.plateSetoid D).trans' hyx hxe⟩

/-- The component of a parallel gap is in the bundle. -/
theorem isParallelGap_of_bundleSetoid {x y : Place P.count} (hx : P.IsParallelGap x)
    (h : P.bundleSetoid x y) : P.IsParallelGap y := by
  rcases bundleSetoid_eq_or h with rfl | h
  exacts [hx, h.2]

variable (hedge : ∀ d, ∀ i j : Fin (P.count d), P.SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j)
include hedge

/-- The gaps of the darts of one region of a parallel cell and of the edges at them are in one
component. -/
theorem bundleSetoid_dartGap_step {d : Fin (C.cut P).size}
    (hd : P.IsParallelGap (dartGap ((cutEquiv P).symm d))) :
    P.bundleSetoid (dartGap ((cutEquiv P).symm d))
        (dartGap ((cutEquiv P).symm ((C.cut P).next d))) ∧
      P.bundleSetoid (dartGap ((cutEquiv P).symm d))
        (dartGap ((cutEquiv P).symm ((C.cut P).flip d))) := by
  classical
  have hs : P.IsBundleClosed
      (univ.filter fun y => P.bundleSetoid (dartGap ((cutEquiv P).symm d)) y) :=
    isBundleClosed_of_mem_bundleClasses (mem_image.2 ⟨_, mem_filter.2 ⟨mem_univ _, hd⟩, rfl⟩)
  have hsV := hs.isProductSet hedge
  have hmem := (hs.mem_productDarts_iff d).2
    (mem_filter.2 ⟨mem_univ _, P.bundleSetoid.refl' _⟩)
  exact ⟨(mem_filter.1 ((hs.mem_productDarts_iff _).1
      ((hsV.next_mem_productDarts_iff d).2 hmem))).2,
    (mem_filter.1 ((hs.mem_productDarts_iff _).1 (hsV.flip_mem_productDarts hmem))).2⟩

/-- The gaps of a whole region of a parallel cell are in one component. -/
theorem bundleSetoid_dartGap_iterate {d : Fin (C.cut P).size}
    (hd : P.IsParallelGap (dartGap ((cutEquiv P).symm d))) (n : ℕ) :
    P.bundleSetoid (dartGap ((cutEquiv P).symm d))
      (dartGap ((cutEquiv P).symm ((C.cut P).next^[n] d))) := by
  induction n with
  | zero => exact P.bundleSetoid.refl' _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact P.bundleSetoid.trans' ih
      (bundleSetoid_dartGap_step hedge (isParallelGap_of_bundleSetoid hd ih)).1

omit hedge in
/-- A receiver in the bundle is followed by a vertical of it. -/
theorem HasBundlePlates.next_mem (hR : P.HasBundlePlates D) {i : Fin D.sides}
    {e : Fin (C.cut P).size} (he : D.side i = some e)
    (hm : e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    (C.cut P).next e ∈ P.bundleVerticals P.parallelGaps := by
  obtain ⟨⟨p, rfl⟩, -⟩ := hR.receiver he hm
  rw [isBundleClosed_parallelGaps.mem_productDarts_iff, Equiv.symm_apply_apply] at hm
  exact mem_bundleVerticals.2 ⟨(P.arc p).place, hm, by rw [cut_next]; rfl⟩

omit hedge in
/-- A receiver in the bundle is followed by the vertical at its gap. -/
theorem HasBundlePlates.next_receiver (hR : P.HasBundlePlates D) {i : Fin D.sides}
    {e : Fin (C.cut P).size} (he : D.side i = some e)
    (hm : e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    (C.cut P).next e = cutEquiv P (.seg (dartGap ((cutEquiv P).symm e))) := by
  obtain ⟨⟨p, rfl⟩, -⟩ := hR.receiver he hm
  rw [cut_next, Equiv.symm_apply_apply]
  rfl

variable (hR : P.HasBundlePlates D)
include hR

/-- At a region that receives a plate the verticals of the plate meet those of the part. -/
theorem mem_bundleVerticals_iff_of_isCorner {i : Fin D.sides} {j : Fin 4}
    {c : Fin (C.cut P).size} (hc : D.IsCorner (i, j) c)
    (hcV : c ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    c ∈ P.bundleVerticals P.parallelGaps ↔ (j = 1 ∨ j = 3) := by
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  obtain ⟨e, he, rfl⟩ := hc
  have h1 := hR.next_mem he ((hV.iterate_next_mem_productDarts_iff e j).1 hcV)
  have h3 := hV.next_next_mem _ h1
  fin_cases j <;> simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  · exact iff_of_false (fun h => hV.next_not_mem _ h h1) (by decide)
  · exact iff_of_true h1 (by decide)
  · exact iff_of_false (fun h => hV.next_not_mem _ h1 h) (by decide)
  · exact iff_of_true h3 (by decide)

/-- What a plate replaces beside a parallel cell is outside the part. -/
theorem glue_notMem_of_isCorner {x : Fin D.sides × Fin 4} {c : Fin (C.cut P).size}
    (hc : D.IsCorner x c)
    (hcV : c ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    (C.cut P).glue c ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  obtain ⟨e, he, rfl⟩ := hc
  have key : ∀ n, (C.cut P).kind ((C.cut P).next^[n] e) = .glued ∧
      ((C.cut P).glue ((C.cut P).next^[n] e) ∈
          (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ↔
        (C.cut P).glue e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) := by
    intro n
    induction n with
    | zero => exact ⟨D.side_glued _ e he, Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨((C.cut P).kind_next _).trans ih.1,
        (glue_mem_productDarts_iff_next hV ih.1).trans ih.2⟩
  rw [(key _).2]
  exact (hR.receiver he ((hV.iterate_next_mem_productDarts_iff e _).1 hcV)).2

omit hR in
/-- The plate at a region of a parallel cell is glued into its component. -/
theorem isPlateInto_of_isCorner {x : Fin D.sides × Fin 4} {c : Fin (C.cut P).size}
    (hc : D.IsCorner x c) (hp : P.IsParallelGap (dartGap ((cutEquiv P).symm c))) :
    P.IsPlateInto D (dartGap ((cutEquiv P).symm c)) x.1 := by
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  obtain ⟨e, he, rfl⟩ := hc
  refine ⟨x.1, .refl _ _, e, he,
    plateSetoid_of_bundleSetoid (P.bundleSetoid.symm' (bundleSetoid_dartGap_iterate hedge ?_ _))⟩
  rw [← mem_parallelGaps, ← isBundleClosed_parallelGaps.mem_productDarts_iff] at hp ⊢
  exact (hV.iterate_next_mem_productDarts_iff e _).1 hp

omit hedge in
/-- A glued side of a plate glued into a component is glued into it itself: the plate joins the
components of the bundle that it meets. -/
theorem plateSetoid_of_side {x : Place P.count} (hx : P.IsParallelGap x) {i : Fin D.sides}
    (hi : P.IsPlateInto D x i) {e : Fin (C.cut P).size} (he : D.side i = some e) :
    P.plateSetoid D x (dartGap ((cutEquiv P).symm e)) ∧
      e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
  obtain ⟨k, hk, d, hd, hxd⟩ := hi
  have hdV : d ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
    rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps]
    exact isParallelGap_of_plateSetoid hx hxd
  have h := (P.plateSetoid D).trans' hxd (hR.plateSetoid_gap hd hdV hk.symm he)
  refine ⟨h, ?_⟩
  rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps]
  exact isParallelGap_of_plateSetoid hx h

omit hedge hR in
/-- Without receivers in its component of the bundle the gaps joined to a gap are those of it. -/
theorem plateSetoid_iff_of_forall {x : Place P.count}
    (h : ∀ i e, D.side i = some e → ¬ P.bundleSetoid x (dartGap ((cutEquiv P).symm e)))
    (y : Place P.count) : P.plateSetoid D x y ↔ P.bundleSetoid x y := by
  refine ⟨fun hy => ?_, plateSetoid_of_bundleSetoid⟩
  have key : ∀ u v, P.plateSetoid D u v → (P.bundleSetoid x u ↔ P.bundleSetoid x v) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      rcases huv with huv | ⟨-, -, i, k, e, e', -, he, he', rfl, rfl⟩
      · exact ⟨fun hu => P.bundleSetoid.trans' hu (.rel _ _ huv),
          fun hv => P.bundleSetoid.trans' hv (.symm _ _ (.rel _ _ huv))⟩
      · exact iff_of_false (h i e he) (h k e' he')
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  exact (key _ _ hy).1 (P.bundleSetoid.refl' x)

omit hedge hR in
/-- Without receivers in its component of the bundle no plate is glued into it. -/
theorem not_isPlateInto_of_forall {x : Place P.count}
    (h : ∀ i e, D.side i = some e → ¬ P.bundleSetoid x (dartGap ((cutEquiv P).symm e)))
    (i : Fin D.sides) : ¬ P.IsPlateInto D x i :=
  fun ⟨k, _, e, he, hxe⟩ => h k e he ((plateSetoid_iff_of_forall h _).1 hxe)

omit hedge hR in
/-- Without plates into it the gaps joined to a gap are those of its component of the bundle. -/
theorem plateSetoid_iff_of_not_isPlateInto {x : Place P.count} (hno : ∀ i, ¬ P.IsPlateInto D x i)
    (y : Place P.count) : P.plateSetoid D x y ↔ P.bundleSetoid x y :=
  plateSetoid_iff_of_forall
    (fun i e he h => hno i ⟨i, .refl _ _, e, he, plateSetoid_of_bundleSetoid h⟩) y

omit hedge hR in
/-- A plate glued into a component of the bundle is glued into the product part. -/
theorem IsPlateInto.exists_mem {x : Place P.count} (hx : P.IsParallelGap x) {i : Fin D.sides}
    (hi : P.IsPlateInto D x i) : ∃ k, D.succ.SameCycle i k ∧ ∃ e, D.side k = some e ∧
      e ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
  obtain ⟨k, hk, d, hd, hxd⟩ := hi
  refine ⟨k, hk, d, hd, ?_⟩
  rw [isBundleClosed_parallelGaps.mem_productDarts_iff, mem_parallelGaps]
  exact isParallelGap_of_plateSetoid hx hxd

variable {W : Finset (Fin ((C.cut P).plated D).size)} (hW : ((C.cut P).plated D).IsUngluable W)
  (hWspec : ∀ d, d ∈ W ↔ ((C.cut P).plated D).kind d = .glued ∧
    ¬ (d ∈ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
            (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding) ↔
        ((C.cut P).plated D).glue d ∈ ((C.cut P).plated D).productDarts
          ((D.verticals (P.bundleVerticals P.parallelGaps) ((C.cut P).productDarts
            (P.bundleVerticals P.parallelGaps))).map D.dartNumber.toEmbedding)))
include hWspec

/-- The sides of a plate glued into a component are not unglued. -/
theorem side_notMem_of_isPlateInto {x : Place P.count} (hx : P.IsParallelGap x) {i : Fin D.sides}
    (hi : P.IsPlateInto D x i) (j : Fin 4) : D.dartNumber (.side (i, j)) ∉ W :=
  PlateData.side_notMem ((isBundleClosed_parallelGaps (P := P)).isProductSet hedge) hWspec j
    (hi.exists_mem hx) fun _ he => (plateSetoid_of_side hR hx hi he).2

omit hR in
/-- A dart of a parallel cell at a plate is glued to it. -/
theorem glue_unglue_of_isCorner {x : Fin D.sides × Fin 4} {c : Fin (C.cut P).size}
    (hc : D.IsCorner x c)
    (hcV : c ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) :
    (((C.cut P).plated D).unglue hW).glue (D.dartNumber (.old ⟨c, hc.mem⟩)) =
      D.dartNumber (.side x) := by
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  rw [glue_unglue, if_neg fun h =>
      ((PlateData.mem_iff_of_mem_productDarts hV hWspec hc.mem hcV).1 h).2.2 ⟨x, hc⟩,
    PlateData.plated_glue_apply, D.plateGlue_corner hc]

omit hR in
/-- Off the plates the gluing at a bundle vertical that is left is the gluing within the bundle. -/
theorem glue_unglue_seg {y : Place P.count} (hy : P.IsParallelGap y)
    (hyk : cutEquiv P (.seg y) ∈ D.kept) (hno : ¬ ∃ x, D.IsCorner x (cutEquiv P (.seg y))) :
    ∃ hk : cutEquiv P (.seg (P.glueIn y)) ∈ D.kept,
      (((C.cut P).plated D).unglue hW).glue (D.dartNumber (.old ⟨_, hyk⟩)) =
        D.dartNumber (.old ⟨_, hk⟩) := by
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  have hyV : cutEquiv P (.seg y) ∈
      (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) :=
    PatternedComplex.mem_productDarts_iff.2
      (.inl (mem_bundleVerticals.2 ⟨y, mem_parallelGaps.2 hy, rfl⟩))
  obtain ⟨hin, hout⟩ := PlateData.glue_unglue_of_mem hV hW hWspec hyk hyV hno
  classical
  by_cases hc : P.IsParallelGap y ∧ C.kind y.1 = .glued ∧ P.IsParallelGap (P.glueGap y)
  · have hg : (C.cut P).glue (cutEquiv P (.seg y)) = cutEquiv P (.seg (P.glueIn y)) := by
      rw [cut_glue, cutGlue, if_pos hc.2.1, glueIn, if_pos hc]
      rfl
    have hgV : (C.cut P).glue (cutEquiv P (.seg y)) ∈
        (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) := by
      rw [hg, glueIn, if_pos hc]
      exact PatternedComplex.mem_productDarts_iff.2
        (.inl (mem_bundleVerticals.2 ⟨_, mem_parallelGaps.2 hc.2.2, rfl⟩))
    obtain ⟨hk, e⟩ := hin hgV
    exact ⟨hg ▸ hk, e.trans (PlateData.dartNumber_old_congr _ _ hg)⟩
  · rw [glueIn, if_neg hc]
    refine ⟨hyk, ?_⟩
    by_cases hk : C.kind y.1 = .glued
    · refine hout fun hg => hc ⟨hy, hk, ?_⟩
      have := isParallelGap_glue hV subset_rfl (d := cutEquiv P (.seg y)) (by simpa [dartGap]) hg
      rw [cut_glue, cutGlue, if_pos hk, Equiv.symm_apply_apply] at this
      exact this
    · have hg : (C.cut P).glue (cutEquiv P (.seg y)) = cutEquiv P (.seg y) := by
        rw [cut_glue, cutGlue, if_neg hk]
      obtain ⟨hk', e⟩ := hin (hg.symm ▸ hyV)
      exact e.trans (PlateData.dartNumber_old_congr _ _ hg)

/-- **A bundle vertical at a plate** is at one of its verticals, and is glued within the bundle to
itself only. -/
theorem glue_unglue_seg_of_isCorner {y : Place P.count} (hy : P.IsParallelGap y)
    (hyk : cutEquiv P (.seg y) ∈ D.kept) {i : Fin D.sides} {j : Fin 4}
    (hc : D.IsCorner (i, j) (cutEquiv P (.seg y))) :
    P.glueIn y = y ∧ (j = 1 ∨ j = 3) ∧ P.IsPlateInto D y i ∧
      (((C.cut P).plated D).unglue hW).glue (D.dartNumber (.old ⟨_, hyk⟩)) =
        D.dartNumber (.side (i, j)) := by
  have hyV : cutEquiv P (.seg y) ∈ P.bundleVerticals P.parallelGaps :=
    mem_bundleVerticals.2 ⟨y, mem_parallelGaps.2 hy, rfl⟩
  have hyp := PatternedComplex.mem_productDarts_iff.2 (.inl hyV)
  classical
  refine ⟨?_, (mem_bundleVerticals_iff_of_isCorner hedge hR hc hyp).1 hyV, ?_,
    glue_unglue_of_isCorner hedge hW hWspec hc hyp⟩
  · rw [glueIn, ite_eq_right_iff]
    rintro ⟨-, hk, hg⟩
    refine absurd ?_ (glue_notMem_of_isCorner hedge hR hc hyp)
    rw [cut_glue, cutGlue, if_pos hk, isBundleClosed_parallelGaps.mem_productDarts_iff,
      mem_parallelGaps, Equiv.symm_apply_apply]
    exact hg
  · simpa [dartGap] using isPlateInto_of_isCorner hedge hc (by simpa [dartGap] using hy)

/-- **The gluing at a vertical of a plate glued into a component**: to a vertical of the component,
or the side is a lake. -/
theorem glue_unglue_side {x : Place P.count} (hx : P.IsParallelGap x) {i : Fin D.sides}
    (hi : P.IsPlateInto D x i) {j : Fin 4} (hj : j = 1 ∨ j = 3) :
    (D.side i = none ∧ (((C.cut P).plated D).unglue hW).glue (D.dartNumber (.side (i, j))) =
        D.dartNumber (.side (i, j))) ∨
      ∃ y, P.plateSetoid D x y ∧ ∃ hy : cutEquiv P (.seg y) ∈ D.kept, D.side i ≠ none ∧
        (((C.cut P).plated D).unglue hW).glue (D.dartNumber (.side (i, j))) =
          D.dartNumber (.old ⟨_, hy⟩) := by
  have hV := (isBundleClosed_parallelGaps (P := P)).isProductSet hedge
  rw [glue_unglue, if_neg (side_notMem_of_isPlateInto hedge hR hWspec hx hi j),
    PlateData.plated_glue_apply]
  rcases D.exists_isCorner_or_none (i, j) with ⟨c, hc⟩ | hn
  · obtain ⟨e, he, hec⟩ := id hc
    obtain ⟨hxe, heV⟩ := plateSetoid_of_side hR hx hi he
    subst hec
    have hcV := (hV.iterate_next_mem_productDarts_iff e j).2 heV
    obtain ⟨y, -, ey⟩ := mem_bundleVerticals.1
      ((mem_bundleVerticals_iff_of_isCorner hedge hR hc hcV).2 hj)
    refine .inr ⟨y, ?_, ey ▸ hc.mem, fun h => ?_, ?_⟩
    · have := bundleSetoid_dartGap_iterate hedge (isParallelGap_of_plateSetoid hx hxe) (j : ℕ)
      rw [← ey, Equiv.symm_apply_apply] at this
      exact (P.plateSetoid D).trans' hxe (plateSetoid_of_bundleSetoid this)
    · rw [h] at he
      cases he
    · rw [D.plateGlue_side hc]
      exact PlateData.dartNumber_old_congr _ _ ey.symm
  · exact .inl ⟨hn, congrArg _ (D.plateGlue_side_none hn)⟩

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
