/-
The invariants of an opened stage on a closed list of darts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CellSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Opened
import Canon.Lemmas.NormalSurfaces.Knottedness.Restrict

/-!
# Opened stages on closed lists of darts

A closed list of darts is a union of components. The invariants of an opened stage hold on it, as
they are counts that add up over components or are said at single darts.

## Main results

* `PatternedComplex.IsClosedList.circleSetoid_placePerm_iff`: the classes on the list.
* `PatternedComplex.IsSpherical.restrict`, `PatternedComplex.IsOpenedStage.restrict`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex} {L : List (Fin C.size)} (h : C.IsClosedList L)
include h

/-- The place of a listed dart holds the dart. -/
theorem IsClosedList.get_placeEquiv (x : {d // d ∈ L}) : L.get (h.placeEquiv x) = x := by
  rw [← h.placeEquiv_symm, Equiv.symm_apply_apply]

/-- The classes of two maps on a closed list are those of the whole. -/
theorem IsClosedList.circleSetoid_placePerm_iff {σ τ : Perm (Fin C.size)}
    (hσ : ∀ d, σ d ∈ L ↔ d ∈ L) (hτ : ∀ d, τ d ∈ L ↔ d ∈ L) (i j : Fin L.length) :
    circleSetoid (placePerm h σ hσ) (placePerm h τ hτ) i j ↔
      circleSetoid σ τ (L.get i) (L.get j) := by
  constructor
  · refine fun hij => circleSetoid_le (r := (circleSetoid σ τ).comap L.get) (fun x => ?_)
      (fun x => ?_) hij <;> rw [Setoid.comap_rel, get_placePerm]
    exacts [circleSetoid_left σ τ _, circleSetoid_right σ τ _]
  · intro hij
    suffices ∀ x y, circleSetoid σ τ x y → (x ∈ L ↔ y ∈ L) ∧ ∀ (hx : x ∈ L) (hy : y ∈ L),
        circleSetoid (placePerm h σ hσ) (placePerm h τ hτ) (h.placeEquiv ⟨x, hx⟩)
          (h.placeEquiv ⟨y, hy⟩) by
      have h2 := (this _ _ hij).2 (List.get_mem L i) (List.get_mem L j)
      have e : ∀ k : Fin L.length, h.placeEquiv ⟨L.get k, List.get_mem L k⟩ = k := fun k =>
        h.get_injective (h.get_placeEquiv _)
      rwa [e, e] at h2
    intro x y hxy
    induction hxy with
    | rel p q e =>
      rcases e with rfl | rfl
      · refine ⟨(hσ p).symm, fun hp hq => ?_⟩
        rw [show h.placeEquiv ⟨σ p, hq⟩ = placePerm h σ hσ (h.placeEquiv ⟨p, hp⟩) from
          h.get_injective (by rw [get_placePerm, h.get_placeEquiv, h.get_placeEquiv])]
        exact circleSetoid_left _ _ _
      · refine ⟨(hτ p).symm, fun hp hq => ?_⟩
        rw [show h.placeEquiv ⟨τ p, hq⟩ = placePerm h τ hτ (h.placeEquiv ⟨p, hp⟩) from
          h.get_injective (by rw [get_placePerm, h.get_placeEquiv, h.get_placeEquiv])]
        exact circleSetoid_right _ _ _
    | refl p => exact ⟨Iff.rfl, fun _ _ => Setoid.refl' _ _⟩
    | symm p q _ ih => exact ⟨ih.1.symm, fun hp hq => Setoid.symm' _ (ih.2 hq hp)⟩
    | trans p q r _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hp hr =>
        Setoid.trans' _ (ih.2 hp (ih.1.1 hp)) (ih'.2 (ih.1.1 hp) hr)⟩

/-- The next dart along a rim on a closed list. -/
theorem IsClosedList.get_next (i : Fin L.length) :
    L.get ((C.restrict L h).next i) = C.next (L.get i) := by
  exact (get_restrict_rot h _).trans (congrArg C.rot (get_restrict_flip h i))

/-- The regions on a closed list. -/
theorem IsClosedList.sameRegion_iff (i j : Fin L.length) :
    (C.restrict L h).SameRegion i j ↔ C.SameRegion (L.get i) (L.get j) := by
  have key : ∀ n : ℕ, L.get ((C.restrict L h).next^[n] i) = C.next^[n] (L.get i) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      calc L.get ((C.restrict L h).next^[n + 1] i)
          = L.get ((C.restrict L h).next ((C.restrict L h).next^[n] i)) :=
            congrArg L.get (Function.iterate_succ_apply' _ n i)
        _ = C.next (L.get ((C.restrict L h).next^[n] i)) := h.get_next _
        _ = C.next^[n + 1] (L.get i) := by rw [ih, Function.iterate_succ_apply']
  constructor
  · intro hij
    obtain ⟨n, rfl⟩ := hij.exists_nat_pow_eq
    rw [Perm.coe_pow, key]
    exact ⟨n, by rw [zpow_natCast, Perm.coe_pow]⟩
  · intro hij
    obtain ⟨n, hn⟩ := hij.exists_nat_pow_eq
    refine ⟨n, h.get_injective ?_⟩
    rw [zpow_natCast, Perm.coe_pow, key, ← Perm.coe_pow, hn]

/-- The classes on a closed list and off it make up all of them. -/
theorem IsClosedList.card_quotient_eq_add
    {L' : List (Fin C.size)} (hL' : C.IsClosedList L') (hL : ∀ d, d ∈ L' ↔ d ∉ L)
    {s : Setoid (Fin C.size)} {t : Setoid (Fin L.length)} {t' : Setoid (Fin L'.length)}
    (hs : ∀ x y, s x y → (x ∈ L ↔ y ∈ L)) (ht : ∀ i j, t i j ↔ s (L.get i) (L.get j))
    (ht' : ∀ i j, t' i j ↔ s (L'.get i) (L'.get j)) :
    Nat.card (Quotient s) = Nat.card (Quotient t) + Nat.card (Quotient t') := by
  rw [card_quotient_eq_add_of_isSaturated s (K := {d | d ∈ L}) fun x y e hx => (hs x y e).1 hx]
  congr 1
  · refine card_quotient_eq_of_maps (fun x => h.placeEquiv ⟨x.1, x.2⟩)
      (fun i => ⟨L.get i, List.get_mem L i⟩) (fun x y e => ?_) (fun i j e => (ht i j).1 e)
      (fun i => ?_) fun x => ?_
    · rw [ht, h.get_placeEquiv, h.get_placeEquiv]; exact e
    · rw [ht, h.get_placeEquiv]
    · show s (L.get (h.placeEquiv _)) _
      rw [h.get_placeEquiv]
  · refine card_quotient_eq_of_maps (fun x => hL'.placeEquiv ⟨x.1, (hL x.1).2 x.2⟩)
      (fun i => ⟨L'.get i, (hL _).1 (List.get_mem L' i)⟩) (fun x y e => ?_)
      (fun i j e => (ht' i j).1 e) (fun i => ?_) fun x => ?_
    · rw [ht', hL'.get_placeEquiv, hL'.get_placeEquiv]; exact e
    · rw [ht', hL'.get_placeEquiv]
    · show s (L'.get (hL'.placeEquiv _)) _
      rw [hL'.get_placeEquiv]

omit h in
/-- Corners and regions are at most twice the cells and the edges. -/
theorem corners_add_regions_le (C : PatternedComplex) :
    (Nat.card (Quotient (Perm.SameCycle.setoid C.rot)) : ℤ) +
        Nat.card (Quotient (Perm.SameCycle.setoid C.next)) ≤
      2 * numCircles C.rot C.flip + numCircles C.flip C.flip := by
  have := FlagMove.defect_nonneg C.isFlagSurface_cell
  simp only [FlagMove.defect, card_flagSetoid_cell, FlagSurface.eulerChar, numCircles_corner,
    numCircles_edge, numCircles_region] at this
  omega

/-- **Balls stay balls on a closed list.** -/
theorem IsSpherical.restrict (hC : C.IsSpherical) : (C.restrict L h).IsSpherical := by
  classical
  set L' := (List.finRange C.size).filter fun d => decide (d ∉ L) with hdef
  have hL : ∀ d, d ∈ L' ↔ d ∉ L := fun d => by simp [hdef]
  have h' : C.IsClosedList L' :=
    ⟨(List.nodup_finRange _).filter _, fun d hd => (hL _).2 fun e => (hL d).1 hd
      ((h.rot_mem_iff d).1 e), fun d hd => (hL _).2 fun e => (hL d).1 hd ((h.flip_mem_iff d).1 e),
      fun d hd => (hL _).2 fun e => (hL d).1 hd ((h.glue_mem_iff d).1 e)⟩
  have hlen : L.length + L'.length = C.size := by
    have e := Nat.card_congr ((Equiv.sumCongr h.placeEquiv.symm
      (h'.placeEquiv.symm.trans (Equiv.subtypeEquivRight hL))).trans
        (Equiv.sumCompl fun d => d ∈ L))
    simpa [Nat.card_sum] using e
  have hpres : ∀ x y, C.cellSetoid x y → (x ∈ L ↔ y ∈ L) := fun x y e => Iff.of_eq
    (circleSetoid_le (r := Setoid.ker fun d => d ∈ L) (fun d => propext (h.rot_mem_iff d).symm)
      (fun d => propext (h.flip_mem_iff d).symm) e)
  have hreg := h.card_quotient_eq_add h' hL (s := Perm.SameCycle.setoid C.next)
    (t := Perm.SameCycle.setoid (C.restrict L h).next)
    (t' := Perm.SameCycle.setoid (C.restrict L' h').next)
    (fun x y e => hpres x y (by
      obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq (show C.next.SameCycle x y from e)
      clear e
      induction n with
      | zero => exact Setoid.refl' _ _
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, next_apply]
        exact Setoid.trans' _ ih (Setoid.trans' _ (circleSetoid_right C.rot C.flip _)
          (circleSetoid_left C.rot C.flip _))))
    h.sameRegion_iff h'.sameRegion_iff
  have hcell := h.card_quotient_eq_add h' hL (s := C.cellSetoid)
    (t := (C.restrict L h).cellSetoid) (t' := (C.restrict L' h').cellSetoid) hpres
    (h.circleSetoid_placePerm_iff h.rot_mem_iff h.flip_mem_iff)
    (h'.circleSetoid_placePerm_iff h'.rot_mem_iff h'.flip_mem_iff)
  change numCircles C.rot C.flip = numCircles (C.restrict L h).rot (C.restrict L h).flip +
    numCircles (C.restrict L' h').rot (C.restrict L' h').flip at hcell
  change Nat.card (Quotient (Perm.SameCycle.setoid C.next)) =
    Nat.card (@Quotient (Fin (C.restrict L h).size) (Perm.SameCycle.setoid (C.restrict L h).next)) +
      Nat.card (@Quotient (Fin (C.restrict L' h').size)
        (Perm.SameCycle.setoid (C.restrict L' h').next)) at hreg
  have a₁ := size_eq_three_mul_corners (C := C)
  have a₂ := size_eq_two_mul_edges (C := C)
  have b₁ := size_eq_three_mul_corners (C := C.restrict L h)
  have b₂ := size_eq_two_mul_edges (C := C.restrict L h)
  have c₁ := size_eq_three_mul_corners (C := C.restrict L' h')
  have c₂ := size_eq_two_mul_edges (C := C.restrict L' h')
  have hL₁ : (C.restrict L h).size = L.length := rfl
  have hL₂ : (C.restrict L' h').size = L'.length := rfl
  have le₁ := corners_add_regions_le (C.restrict L h)
  have le₂ := corners_add_regions_le (C.restrict L' h')
  unfold IsSpherical at hC ⊢
  omega

/-- An opened bridge is one on a closed list. -/
theorem IsClosedList.openBridge_restrict (i : Fin L.length) :
    (C.restrict L h).openBridge i = C.openBridge (L.get i) := by
  classical
  have key : (∃ e : Fin L.length,
      circleSetoid (C.restrict L h).flip (C.restrict L h).glue i e ∧
        C.kind (L.get e) ≠ .glued) ↔
      ∃ e, circleSetoid C.flip C.glue (L.get i) e ∧ C.kind e ≠ .glued := by
    constructor
    · rintro ⟨e, he, hk⟩
      exact ⟨_, (h.circleSetoid_placePerm_iff h.flip_mem_iff h.glue_mem_iff i e).1 he, hk⟩
    · rintro ⟨e, he, hk⟩
      have hmem : e ∈ L := (Iff.of_eq (circleSetoid_le (r := Setoid.ker fun d => d ∈ L)
        (fun d => propext (h.flip_mem_iff d).symm) (fun d => propext (h.glue_mem_iff d).symm)
        he)).1 (List.get_mem L i)
      refine ⟨h.placeEquiv ⟨e, hmem⟩,
        (h.circleSetoid_placePerm_iff h.flip_mem_iff h.glue_mem_iff i _).2 ?_, ?_⟩ <;>
      · rw [h.get_placeEquiv]
        assumption
  refine Bool.eq_iff_iff.2 ?_
  have hf : (C.restrict L h).kind ((C.restrict L h).flip i) = C.kind (C.flip (L.get i)) :=
    congrArg C.kind (get_restrict_flip h i)
  simp only [openBridge, restrict_kind, restrict_mark, hf, Bool.and_eq_true, decide_eq_true_eq]
  exact and_congr (and_congr_left fun _ => and_congr_left fun _ => decide_eq_true_iff) key

/-- **An opened stage restricted to a closed list is one.** -/
theorem IsOpenedStage.restrict (hC : C.IsOpenedStage) : (C.restrict L h).IsOpenedStage := by
  have hflip : ∀ i : Fin L.length,
      (C.restrict L h).kind ((C.restrict L h).flip i) = C.kind (C.flip (L.get i)) := fun i =>
    congrArg C.kind (get_restrict_flip h i)
  have hrot : ∀ i : Fin L.length,
      L.get ((C.restrict L h).rot ((C.restrict L h).rot i)) = C.rot (C.rot (L.get i)) := fun i =>
    (get_restrict_rot h _).trans (congrArg C.rot (get_restrict_rot h i))
  refine ⟨hC.spherical.restrict h, fun (i : Fin L.length) => ?_, fun (i : Fin L.length) hi => ?_,
    fun (i : Fin L.length) hi => ?_, fun (i : Fin L.length) hi => ?_,
    fun (i : Fin L.length) hi => ?_, fun (i : Fin L.length) hi => ?_,
    fun (i : Fin L.length) hi hki => ?_, fun (i : Fin L.length) hi => ?_⟩
  · change C.kind (L.get i) ≠ .glued ∨ C.kind (L.get ((C.restrict L h).rot i)) ≠ .glued ∨
      C.kind (L.get ((C.restrict L h).rot ((C.restrict L h).rot i))) ≠ .glued
    rw [hrot, get_restrict_rot h i]
    exact hC.capped _
  · have := (h.sameRegion_iff i _).1 hi
    exact hC.bridgeless (L.get i) (by rwa [get_restrict_flip h i] at this)
  · rw [hflip]
    exact hC.marksOnSeams (L.get i) hi
  · rw [hflip]
    exact hC.separateSeams (L.get i) hi
  · have hg : L.get ((C.restrict L h).glue i) = C.glue (L.get i) := get_restrict_glue h i
    erw [hflip i, hflip _, h.openBridge_restrict, h.openBridge_restrict, hg]
    exact hC.kind_flip_glue (L.get i) hi
  · rw [h.openBridge_restrict] at hi
    change C.kind (L.get _) = _
    rw [hrot]
    exact hC.kind_third (L.get i) hi
  · change C.kind (L.get _) ≠ _ at hki
    rw [hrot] at hki
    change C.mark (L.get ((C.restrict L h).rot i)) = true ∨ C.mark (L.get _) = true
    rw [hrot, get_restrict_rot h i]
    exact hC.mark_corner (L.get i) hi hki
  · have hng : L.get ((C.restrict L h).next ((C.restrict L h).glue i)) =
        C.next (C.glue (L.get i)) :=
      (h.get_next _).trans (congrArg C.next (get_restrict_glue h i))
    have hv : ∀ j : Fin L.length, (C.restrict L h).seamValue j = C.seamValue (L.get j) := fun j =>
        by
      change (decide (C.kind (L.get ((C.restrict L h).rot j)) = .glued) ||
        decide (C.kind (L.get ((C.restrict L h).rot ((C.restrict L h).rot j))) = .glued) ||
        C.mark (L.get ((C.restrict L h).rot j))) = _
      rw [hrot, get_restrict_rot h j]
      rfl
    erw [hv, hv, hng]
    exact hC.mark_across (L.get i) hi

end NormalSurfaces.Knottedness.PatternedComplex
