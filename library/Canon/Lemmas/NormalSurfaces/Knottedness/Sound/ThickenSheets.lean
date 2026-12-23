/-
The bands of a thickened complex meet the old cells in a proper surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ThickenSheets.Mates

/-!
# The surface in a thickened complex

The regions of the set and the bands glued to them make a surface in the thickened complex, the
old cells on one side. It is proper also where the set is pinched: at such a bridge the old side
has one run of corners for each run of cells round the bridge, and the other side has the hub.

## Main results

* `PatternedComplex.IsThickenable.sheets_isProper`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex} {W : Finset (Fin C.size)}

namespace IsThickenable

variable (h : C.IsThickenable W)

/-- A corner of the surface is in the run of corners beginning at `r`, with marks as said. -/
def IsRunAt (r : Fin (C.thicken h).size) (marked : Bool) : Prop :=
  h.sheets.mem r = true ∧
    (∀ i, h.sheets.openTurn.SameCycle r i → h.sheets.mem i = true →
      i = r ∨ i = h.sheets.openTurn r) ∧
    {i | h.sheets.openTurn.SameCycle r i ∧ (C.thicken h).mark i = true}.ncard =
      if marked then 1 else 0

/-- A set closed under the turn holds the whole orbit. -/
theorem mem_of_sameCycle {O : Set (Fin (C.thicken h).size)}
    (hO : ∀ i ∈ O, h.sheets.openTurn i ∈ O) {r i : Fin (C.thicken h).size} (hr : r ∈ O)
    (hi : h.sheets.openTurn.SameCycle r i) : i ∈ O := by
  obtain ⟨n, rfl⟩ := hi.exists_nat_pow_eq
  clear hi
  induction n with
  | zero => exact hr
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hO _ ih

/-- An unmarked closed set of corners with two of the surface gives a run. -/
theorem isRunAt_of_unmarked {O : Set (Fin (C.thicken h).size)} {r : Fin (C.thicken h).size}
    (hO : ∀ i ∈ O, h.sheets.openTurn i ∈ O) (hr : r ∈ O) (hmem : h.sheets.mem r = true)
    (hrun : ∀ i ∈ O, h.sheets.mem i = true → i = r ∨ i = h.sheets.openTurn r)
    (hmark : ∀ i ∈ O, (C.thicken h).mark i = false) : h.IsRunAt r false := by
  refine ⟨hmem, fun i hi => hrun i (h.mem_of_sameCycle hO hr hi), ?_⟩
  have he : {i | h.sheets.openTurn.SameCycle r i ∧ (C.thicken h).mark i = true} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi => by
      have := hmark i (h.mem_of_sameCycle hO hr hi.1)
      rw [hi.2] at this
      cases this
  simp [he]

/-- A corner of the surface followed by two others off it, at most the second one marked. -/
theorem isRunAt_of_three {r q s : Fin (C.thicken h).size} {marked : Bool}
    (h₁ : h.sheets.openTurn r = q) (h₂ : h.sheets.openTurn q = s)
    (h₃ : h.sheets.openTurn s = r) (hr : h.sheets.mem r = true) (hq : h.sheets.mem q = false)
    (hs : h.sheets.mem s = false) {a b : Fin (C.thicken h).size}
    (hab : a = q ∧ b = s ∨ a = s ∧ b = q) (ha : (C.thicken h).mark a = marked)
    (hb : (C.thicken h).mark b = false) (hmr : (C.thicken h).mark r = false) :
    h.IsRunAt r marked := by
  have hO : ∀ i ∈ ({r, q, s} : Set _), h.sheets.openTurn i ∈ ({r, q, s} : Set _) := by
    simp [h₁, h₂, h₃]
  refine ⟨hr, fun i hi hmi => Or.inl ?_, ?_⟩
  · rcases h.mem_of_sameCycle hO (Set.mem_insert _ _) hi with rfl | rfl | rfl
    · rfl
    · rw [hq] at hmi; cases hmi
    · rw [hs] at hmi; cases hmi
  have hsa : h.sheets.openTurn.SameCycle r a := by
    rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨(1 : ℕ), by simp [h₁]⟩
    · exact ⟨(2 : ℕ), by simp [sq, h₁, h₂]⟩
  have he : {i | h.sheets.openTurn.SameCycle r i ∧ (C.thicken h).mark i = true} =
      {i | i = a ∧ marked = true} := Set.ext fun i => by
    refine ⟨fun hi => ?_, fun hi => ⟨hi.1 ▸ hsa, by rw [hi.1, ha, hi.2]⟩⟩
    have hin : i = r ∨ i = a ∨ i = b := by
      have e := h.mem_of_sameCycle hO (Set.mem_insert _ _) hi.1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at e
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    rcases hin with e | e | e <;> have hm := hi.2 <;> rw [e] at hm
    · rw [hmr] at hm; cases hm
    · exact ⟨e, ha ▸ hm⟩
    · rw [hb] at hm; cases hm
  rw [he]
  cases marked <;> simp

variable (hc : C.IsVertexCapped)
  (hseam : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
  (hcap : ∀ d ∈ W, C.kind (C.flip d) ≠ .cap)
include hc hseam

omit hc in
/-- No marked edge leaves a bridge. -/
theorem mark_rot_of_glued {d : Fin C.size} (hd : C.kind (C.flip d) = .glued) :
    C.mark (C.rot d) = false := by
  cases hm : C.mark (C.rot d)
  · rfl
  · have := (hseam _ hm).1
    rw [kind_rot, hd] at this
    cases this

omit hc hseam in
/-- The glued bridges passed on the way from the mate of a pinched bridge end at the bridge. -/
private theorem exists_pinchPath (z : {d // C.IsPinchDart W d}) :
    ∃ t, C.flip t = z.1 ∧ ∀ {x},
      Relation.ReflTransGen
        (fun x y => C.flip x ∉ W ∧ C.kind (C.flip x) = .glued ∧ y = C.glue (C.flip x))
        (h.pinchMate z).1 x →
      (C.kind x = .glued ∧ C.kind (C.flip x) = .glued) ∧
        (x = t ∨ C.flip x ∉ W ∧ C.kind (C.flip x) = .glued) := by
  set Step : Fin C.size → Fin C.size → Prop := fun x y =>
    C.flip x ∉ W ∧ C.kind (C.flip x) = .glued ∧ y = C.glue (C.flip x)
  set m := (h.pinchMate z).1 with hm
  have hmz : (C.unglue h.isUngluable).boundaryMate m = z.1 := boundaryMate_boundaryMate (C :=
      C.unglue h.isUngluable) z.1
  have hmW : m ∈ W := (h.pinchMate z).2.1
  obtain ⟨t, ht, htz⟩ : ∃ t, Relation.ReflTransGen Step m t ∧ C.flip t = z.1 := by
    obtain ⟨t, ht, hte⟩ := exists_apply_eq_chainEnd (C.unglue h.isUngluable).flip_flip (C.unglue
        h.isUngluable).flip_ne (C.unglue h.isUngluable).glue_glue
      (glue_eq_self_iff.2 (show (C.unglue h.isUngluable).kind m ≠ .glued by
        rw [kind_unglue_of_mem _ hmW]; exact RegionKind.noConfusion))
      (P := Relation.ReflTransGen Step m) .refl fun x hx hne => by
        have hk := ((C.unglue h.isUngluable).glue_ne_iff (C.flip x)).1 hne
        by_cases hxW : C.flip x ∈ W
        · rw [kind_unglue_of_mem _ hxW] at hk; cases hk
        · rw [kind_unglue_of_not_mem _ hxW] at hk
          refine hx.tail ⟨hxW, hk, ?_⟩
          exact (glue_unglue _ _).trans (if_neg hxW)
    exact ⟨t, ht, hte.trans hmz⟩
  have hfin : ∀ {x}, Relation.ReflTransGen Step m x →
      x = t ∨ C.flip x ∉ W ∧ C.kind (C.flip x) = .glued := by
    intro x hx
    rcases Relation.ReflTransGen.total_of_right_unique
      (fun a b c hab hac => hab.2.2.trans hac.2.2.symm) hx ht with e | e
    · rcases e.cases_head with rfl | ⟨y, hy, -⟩
      exacts [Or.inl rfl, Or.inr ⟨hy.1, hy.2.1⟩]
    · rcases e.cases_head with rfl | ⟨y, hy, -⟩
      exacts [Or.inl rfl, absurd z.2.1 (htz ▸ hy.1)]
  have hglued : ∀ {x}, Relation.ReflTransGen Step m x →
      C.kind x = .glued ∧ C.kind (C.flip x) = .glued := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rcases hx.cases_tail with rfl | ⟨y, -, hy⟩
      · exact h.isUngluable.kind _ hmW
      · rw [hy.2.2, C.kind_glue, hy.2.1]
    · rcases hfin hx with rfl | e
      · rw [htz]; exact h.isUngluable.kind _ z.2.1
      · exact e.2
  exact ⟨t, htz, fun hx => ⟨hglued hx, hfin hx⟩⟩

/-- **At a pinched bridge the old corners make one run**: the two of the surface and then one lake
corner in each cell of the run of cells. -/
theorem isRunAt_old_pinch (z : {d // C.IsPinchDart W d}) :
    h.IsRunAt (thickEquiv h (.old z.1)) false := by
  set Step : Fin C.size → Fin C.size → Prop := fun x y =>
    C.flip x ∉ W ∧ C.kind (C.flip x) = .glued ∧ y = C.glue (C.flip x)
  set m := (h.pinchMate z).1 with hm
  have hmW : m ∈ W := (h.pinchMate z).2.1
  obtain ⟨t, htz, hpath⟩ := h.exists_pinchPath z
  have hfin : ∀ {x}, Relation.ReflTransGen Step m x →
      x = t ∨ C.flip x ∉ W ∧ C.kind (C.flip x) = .glued := fun hx => (hpath hx).2
  have hglued : ∀ {x}, Relation.ReflTransGen Step m x →
      C.kind x = .glued ∧ C.kind (C.flip x) = .glued := fun hx => (hpath hx).1
  let corner : Fin C.size → Fin C.size := fun x => C.rot (C.rot (C.flip x))
  have hcorner : ∀ {x}, Relation.ReflTransGen Step m x → C.kind (corner x) ≠ .glued := by
    intro x hx e
    rcases hc (C.flip x) with e' | e' | e'
    · exact e' (hglued hx).2
    · exact e' (by rw [kind_rot, C.flip_flip]; exact (hglued hx).1)
    · exact e' e
  set w := C.next m with hw
  have hwW : w ∈ W := h.isUngluable.next_mem _ hmW
  have hwp : ¬ C.IsPinchDart W w := h.not_pinch_next hc (h.pinchMate z).2
  set O : Set (Fin (C.thicken h).size) := {i | i = thickEquiv h (.old z.1) ∨
    i = thickEquiv h (.old w) ∨
      ∃ x, Relation.ReflTransGen Step m x ∧ i = thickEquiv h (.old (corner x))}
  have hz : h.sheets.openTurn (thickEquiv h (.old z.1)) = thickEquiv h (.old w) :=
    h.openTurn_old z.1
  refine h.isRunAt_of_unmarked (O := O) (fun i hi => ?_) (Or.inl rfl)
    (by simp [ThickDart.isSheet, z.2.1]) (fun i hi hmi => ?_) fun i hi => ?_
  · rcases hi with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inr (Or.inl hz)
    · refine Or.inr (Or.inr ⟨m, .refl, ?_⟩)
      rw [h.openTurn_old, h.boundaryMate_flip hwW hwp, next_flip]
      rfl
    · have hu := hcorner hx
      have hfu : C.next (C.flip (corner x)) = C.flip x := by
        rw [next_flip]; exact C.rot_rot_rot _
      have hkU : (C.unglue h.isUngluable).kind (corner x) ≠ .glued := by
        rwa [kind_unglue_of_not_mem _ (h.isUngluable.not_mem hu)]
      rw [h.openTurn_old]
      by_cases hxW : C.flip x ∈ W
      · obtain rfl : x = t := (hfin hx).resolve_right fun e => e.1 hxW
        left
        have hfW : C.flip (corner x) ∈ W := (h.isUngluable.next_mem_iff _).1 (by rw [hfu]; exact
            hxW)
        have e₁ : (C.unglue h.isUngluable).boundaryMate (C.flip (corner x)) = corner x := by
          rw [h.boundaryMate_flip hfW fun hp => hu (by simpa [C.flip_flip] using hp.2), C.flip_flip]
        have e₂ : (C.unglue h.isUngluable).boundaryMate (corner x) = C.flip (corner x) := by
          exact (congrArg (C.unglue h.isUngluable).boundaryMate e₁).symm.trans
            (boundaryMate_boundaryMate (C := C.unglue h.isUngluable) (C.flip (corner x)))
        rw [e₂, hfu, htz]
      · refine Or.inr (Or.inr ⟨C.glue (C.flip x), hx.tail ⟨hxW, (hglued hx).2, rfl⟩, ?_⟩)
        have hkf : C.kind (C.flip (corner x)) = .glued := by
          rw [← (hglued hx).2, ← hfu, next_apply, C.kind_next]
        have hg : C.glue (C.flip (corner x)) = C.next (C.glue (C.flip x)) := by
          rw [← hfu]; exact (C.next_glue_next _ hkf).symm
        set v := C.flip (C.next (C.glue (C.flip x))) with hv
        have hnv : C.next v = corner (C.glue (C.flip x)) := by
          rw [hv, next_flip, next_apply]
        have hkv : C.kind v ≠ .glued := fun e =>
          hcorner (hx.tail ⟨hxW, (hglued hx).2, rfl⟩)
            (by rw [← hnv, next_apply, C.kind_next]; exact e)
        have hfW : C.flip (corner x) ∉ W := fun e =>
          hxW (hfu ▸ h.isUngluable.next_mem _ e)
        have hcirc : circleSetoid (C.unglue h.isUngluable).flip (C.unglue h.isUngluable).glue
            (corner x) v := by
          refine Setoid.trans' _ (circleSetoid_left _ _ _) (Setoid.trans' _
            (circleSetoid_right _ _ _) ?_)
          have e : (C.unglue h.isUngluable).glue ((C.unglue h.isUngluable).flip (corner x)) =
              C.next (C.glue (C.flip x)) :=
            ((glue_unglue _ _).trans (if_neg hfW)).trans hg
          rw [e]
          exact circleSetoid_left _ _ _
        have hne : v ≠ corner x := fun e => by
          have : C.glue (C.flip (corner x)) = C.flip (corner x) := by
            rw [hg, ← e, hv, C.flip_flip]
          exact (glue_eq_self_iff.1 this) hkf
        have hkUv : (C.unglue h.isUngluable).kind v ≠ .glued := by
          rwa [kind_unglue_of_not_mem _ (h.isUngluable.not_mem hkv)]
        rw [← (eq_or_eq_boundaryMate (C := C.unglue h.isUngluable) hkU hkUv hcirc).resolve_left
            hne, hnv]
  · rcases hi with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr hz.symm
    · rw [h.sheets_mem] at hmi
      exact absurd (of_decide_eq_true hmi) (h.isUngluable.not_mem (hcorner hx))
  · rcases hi with rfl | rfl | ⟨x, hx, rfl⟩
    · simpa [thickMark] using h.mark_eq _ z.2.1
    · simpa [thickMark] using h.mark_eq _ hwW
    · rw [thicken_mark]
      cases hm : C.mark (corner x)
      · exact hm
      · have := (hseam _ hm).2
        rw [← kind_rot, show C.rot (corner x) = C.flip x from C.rot_rot_rot _,
          (hglued hx).2] at this
        cases this

/-- **At a pinched bridge the corners of the bands make one run**, closed by an upright and the
end of the hub. -/
theorem isRunAt_band_pinch (z : {d // C.IsPinchDart W d}) :
    h.IsRunAt (thickEquiv h (.band ⟨z.1, z.2.1⟩)) false := by
  set m := h.pinchMate z
  set w : {d // d ∈ W} := h.before ⟨m.1, m.2.1⟩
  have hnw : C.next w.1 = m.1 := C.next.apply_symm_apply _
  have hwp : ¬ C.IsPinchDart W w.1 := fun hp => h.not_pinch_next hc hp (hnw ▸ m.2)
  set y : {d // d ∈ W} := h.glued (h.after ⟨z.1, z.2.1⟩)
  have hny : C.next y.1 = C.glue z.1 :=
    congrArg Subtype.val (h.after_glued_after ⟨z.1, z.2.1⟩)
  have hyp : ¬ C.IsPinchDart W y.1 := fun hp =>
    h.not_pinch_next hc hp (hny ▸ h.glue_pinch _ z.2)
  have hap : ¬ C.IsPinchDart W (C.next z.1) := h.not_pinch_next hc z.2
  set q : {d // d ∈ W} := h.after ⟨z.1, z.2.1⟩
  have h₁ : h.sheets.openTurn (thickEquiv h (.band ⟨z.1, z.2.1⟩)) = thickEquiv h (.band w) := by
    rw [Sheets.openTurn_apply, h.openMate_band_pinch z, thicken_next]
    rfl
  have h₂ : h.sheets.openTurn (thickEquiv h (.band w)) = thickEquiv h (.post w) := by
    rw [Sheets.openTurn_apply, h.openMate_band_of_not_pinch w hwp, thicken_next]
    rfl
  have h₃ : h.sheets.openTurn (thickEquiv h (.post w)) = thickEquiv h (.cover z) := by
    rw [Sheets.openTurn_apply, h.openMate_post_of_pinch w hwp (hnw ▸ m.2), thicken_next]
    refine congrArg _ (congrArg ThickDart.cover ?_)
    rw [pinchGlued_pinchGlued]
    exact (congrArg h.pinchMate (Subtype.ext hnw)).trans (h.pinchMate_pinchMate z)
  have h₄ : h.sheets.openTurn (thickEquiv h (.cover z)) = thickEquiv h (.quad q) := by
    have e := h.openMate_post_of_pinch y hyp (hny ▸ h.glue_pinch _ z.2)
    have ez : h.pinchGlued ⟨C.next y.1, hny ▸ h.glue_pinch _ z.2⟩ = z :=
      Subtype.ext ((congrArg C.glue hny).trans (C.glue_glue _))
    rw [ez] at e
    rw [Sheets.openTurn_apply, ← e, Sheets.openMate_openMate, thicken_next]
    simp [thickNext, y, q]
  have h₅ : h.sheets.openTurn (thickEquiv h (.quad q)) = thickEquiv h (.band ⟨z.1, z.2.1⟩) := by
    rw [Sheets.openTurn_apply, h.openMate_quad_of_not_pinch q hap, thicken_next]
    simp [thickNext, q]
  refine h.isRunAt_of_unmarked (O := {thickEquiv h (.band ⟨z.1, z.2.1⟩), thickEquiv h (.band w),
      thickEquiv h (.post w), thickEquiv h (.cover z), thickEquiv h (.quad q)})
    (by simp [h₁, h₂, h₃, h₄, h₅]) (Set.mem_insert _ _) (by simp [ThickDart.isSheet]) ?_ ?_
  · rintro i (rfl | rfl | rfl | rfl | rfl) hmi
    · exact Or.inl rfl
    · exact Or.inr h₁.symm
    all_goals simp [ThickDart.isSheet] at hmi
  · rintro i (rfl | rfl | rfl | rfl | rfl) <;> simp only [thicken_mark, thickMark]
    rw [hnw]
    exact mark_rot_of_glued hseam m.2.2

/-- **Every corner of the surface is in a run**, and the marks round it are those of the edge that
leaves the corner. -/
theorem exists_isRunAt {u : C.ThickDart W} (hu : u.isSheet = true) :
    ∃ r, h.IsRunAt r (match u with
        | .old d => C.mark (C.rot d)
        | .band x => C.mark (C.rot (C.next x.1))
        | _ => false) ∧
      h.sheets.openTurn.SameCycle r (thickEquiv h u) := by
  rcases u with d | ⟨d, hd⟩ | x | x | x | x | x <;> simp [ThickDart.isSheet] at hu <;> dsimp only
  · by_cases hp : C.IsPinchDart W d
    · rw [mark_rot_of_glued hseam hp.2]
      exact ⟨_, h.isRunAt_old_pinch hc hseam ⟨d, hp⟩, Perm.SameCycle.refl _ _⟩
    set p := h.before ⟨d, hu⟩
    have hnp : C.next p.1 = d := C.next.apply_symm_apply _
    by_cases hpp : C.IsPinchDart W p.1
    · rw [show C.mark (C.rot d) = false from hnp ▸ h.mark_pinch _ hpp]
      refine ⟨_, h.isRunAt_old_pinch hc hseam (h.pinchMate ⟨p.1, hpp⟩), ⟨1, ?_⟩⟩
      rw [zpow_one, h.openTurn_old]
      exact congrArg (fun z => thickEquiv h (.old z)) ((congrArg C.next
        (congrArg Subtype.val (h.pinchMate_pinchMate ⟨p.1, hpp⟩))).trans hnp)
    have hk : C.kind (C.flip d) ≠ .glued := fun e => hp ⟨hu, e⟩
    have hk' : C.kind (C.flip p.1) ≠ .glued := fun e => hpp ⟨p.2, e⟩
    have hrr : C.rot (C.rot d) = C.flip p.1 := by
      rw [← hnp, next_apply, C.rot_rot_rot]
    have hk₁ : C.kind (C.rot d) ≠ .glued := by rwa [kind_rot]
    have hk₂ : C.kind (C.flip (C.rot d)) ≠ .glued := by rwa [← kind_rot, hrr]
    have h₁ : h.sheets.openTurn (thickEquiv h (.old d)) = thickEquiv h (.old (C.rot d)) := by
      rw [h.openTurn_old, h.boundaryMate_flip hu hp, next_flip]
    have h₂ : h.sheets.openTurn (thickEquiv h (.old (C.rot d))) =
        thickEquiv h (.old (C.rot (C.rot d))) := by
      rw [h.openTurn_old]
      refine congrArg (fun z => thickEquiv h (.old z)) (.trans (congrArg C.next ?_) (C.next_flip _))
      refine ((eq_or_eq_boundaryMate (C := C.unglue h.isUngluable) (e := C.flip (C.rot d)) ?_ ?_
        (circleSetoid_left _ _ _)).resolve_left (C.flip_ne _)).symm
      · rwa [kind_unglue_of_not_mem _ (h.isUngluable.not_mem hk₁)]
      · rwa [kind_unglue_of_not_mem _ (h.isUngluable.not_mem hk₂)]
    have h₃ : h.sheets.openTurn (thickEquiv h (.old (C.rot (C.rot d)))) =
        thickEquiv h (.old d) := by
      rw [h.openTurn_old, hrr]
      refine congrArg (fun z => thickEquiv h (.old z)) (.trans (congrArg C.next ?_) hnp)
      rw [← h.boundaryMate_flip p.2 hpp]
      exact boundaryMate_boundaryMate (C := C.unglue h.isUngluable) p.1
    refine ⟨_, h.isRunAt_of_three h₁ h₂ h₃ (by simp [ThickDart.isSheet, hu]) ?_ ?_
      (Or.inl ⟨rfl, rfl⟩) (by simp [thickMark]) ?_ (by simp [thickMark, h.mark_eq _ hu]),
      Perm.SameCycle.refl _ _⟩
    · simpa [ThickDart.isSheet] using h.isUngluable.not_mem hk₁
    · simpa [ThickDart.isSheet, hrr] using h.isUngluable.not_mem hk'
    · simp [thickMark, hrr, C.mark_flip, h.mark_eq _ p.2]
  · by_cases hp : C.IsPinchDart W d
    · rw [h.mark_pinch _ hp]
      exact ⟨_, h.isRunAt_band_pinch hc hseam ⟨d, hp⟩, Perm.SameCycle.refl _ _⟩
    by_cases hn : C.IsPinchDart W (C.next d)
    · rw [mark_rot_of_glued hseam hn.2]
      set m := h.pinchMate ⟨C.next d, hn⟩
      refine ⟨_, h.isRunAt_band_pinch hc hseam m, ⟨1, ?_⟩⟩
      rw [zpow_one, Sheets.openTurn_apply, h.openMate_band_pinch m, thicken_next]
      refine congrArg _ (congrArg ThickDart.band (Subtype.ext ?_))
      show C.next.symm (h.pinchMate m).1 = d
      rw [h.pinchMate_pinchMate, Equiv.symm_apply_apply]
    set x : {d // d ∈ W} := ⟨d, hd⟩
    set q : {d // d ∈ W} := h.after x
    have h₁ : h.sheets.openTurn (thickEquiv h (.band x)) = thickEquiv h (.post x) := by
      rw [Sheets.openTurn_apply, h.openMate_band_of_not_pinch x hp, thicken_next]
      rfl
    have h₂ : h.sheets.openTurn (thickEquiv h (.post x)) = thickEquiv h (.quad q) := by
      rw [Sheets.openTurn_apply, h.openMate_post_of_not_pinch x hp hn, thicken_next]
      simp [thickNext, q]
    have h₃ : h.sheets.openTurn (thickEquiv h (.quad q)) = thickEquiv h (.band x) := by
      rw [Sheets.openTurn_apply, h.openMate_quad_of_not_pinch q hn, thicken_next]
      simp [thickNext, q]
    exact ⟨_, h.isRunAt_of_three h₁ h₂ h₃ (by simp [ThickDart.isSheet])
      (by simp [ThickDart.isSheet]) (by simp [ThickDart.isSheet]) (Or.inl ⟨rfl, rfl⟩)
      (by simp [thickMark, x]) (by simp [thickMark]) (by simp [thickMark]),
      Perm.SameCycle.refl _ _⟩

include hcap

omit hc hseam in
/-- Across the rim the surface meets itself at a pinched bridge or else a cell at a lake. -/
private theorem sheets_rim_cases {u : C.ThickDart W} (hu : u.isSheet = true) :
    (∃ (x : {d // C.IsPinchDart W d}),
      u = .old x.1 ∧ h.sheets.openMate (thickEquiv h u) = thickEquiv h (.old (h.pinchMate x)) ∨
      u = .band ⟨x.1, x.2.1⟩ ∧ h.sheets.openMate (thickEquiv h u) =
        thickEquiv h (.band ⟨h.pinchMate x, (h.pinchMate x).2.1⟩)) ∨
    ∃ v : C.ThickDart W, h.sheets.openMate (thickEquiv h u) = thickEquiv h v ∧
      v.isSheet = false ∧ h.thickKind v = .lake := by
  rcases u with d | x | x | x | x | x | x <;> simp [ThickDart.isSheet] at hu
  · by_cases hp : C.IsPinchDart W d
    · exact Or.inl ⟨⟨d, hp⟩, Or.inl ⟨rfl, h.openMate_old d⟩⟩
    · have hk : C.kind (C.flip d) ≠ .glued := fun e => hp ⟨hu, e⟩
      refine Or.inr ⟨.old (C.flip d), ?_, decide_eq_false (h.isUngluable.not_mem hk), ?_⟩
      · rw [h.openMate_old, h.boundaryMate_flip hu hp]
      · cases hkk : C.kind (C.flip d)
        exacts [absurd hkk hk, hkk, absurd hkk (hcap d hu)]
  · by_cases hp : C.IsPinchDart W x.1
    · exact Or.inl ⟨⟨x.1, hp⟩, Or.inr ⟨rfl, h.openMate_band_pinch ⟨x.1, hp⟩⟩⟩
    · exact Or.inr ⟨.quad x, h.openMate_band_of_not_pinch x hp, rfl, by simp [thickKind, hp]⟩

/-- **The surface in the thickened complex is proper.** -/
theorem sheets_isProper : h.sheets.IsProper := by
  have hrim := fun u hu => h.sheets_rim_cases hcap (u := u) hu
  have hmark : ∀ u : C.ThickDart W, u.isSheet = true → h.thickMark u = false := fun u hu => by
    rcases u with d | x | x | x | x | x | x <;> simp [ThickDart.isSheet] at hu
    · exact h.mark_eq d hu
    · rfl
  constructor
  · intro i hi he
    obtain ⟨u, rfl⟩ := (thickEquiv h).surjective i
    rw [h.sheets_mem] at hi
    rcases hrim u hi with ⟨x, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ | ⟨v, e, hv, -⟩
    · rw [e, thicken_glue, thicken_glue, thickGlue, dif_pos x.2.1, thickGlue,
        dif_pos (h.pinchMate x).2.1]
      exact h.openMate_band_pinch x
    · rw [e, thicken_glue, thicken_glue, thickGlue, thickGlue]
      exact h.openMate_old x.1
    · rw [e, h.sheets_mem, hv] at he
      cases he
  · intro i hi he
    obtain ⟨u, rfl⟩ := (thickEquiv h).surjective i
    rw [h.sheets_mem] at hi
    rcases hrim u hi with ⟨x, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ | ⟨v, e, -, hv⟩
    · simp [e, ThickDart.isSheet, (h.pinchMate x).2.1] at he
    · simp [e, ThickDart.isSheet] at he
    · rw [e, thicken_kind, hv]
  · intro i hi he
    obtain ⟨u, rfl⟩ := (thickEquiv h).surjective i
    rw [h.sheets_mem] at hi
    rcases hrim u hi with ⟨x, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ | ⟨v, e, hv, -⟩
    · simp [e, ThickDart.isOld]
    · simp [e, ThickDart.isOld]
    · rw [e, h.sheets_mem, hv] at he
      cases he
  · intro i hi he
    obtain ⟨u, rfl⟩ := (thickEquiv h).surjective i
    cases hm : h.sheets.unglue.mark (thickEquiv h u)
    · rfl
    rcases (mark_unglue _ _).1 hm with hm | ⟨a, b, -, hb, -, hbn, hbk⟩
    · rw [h.sheets_mem] at hi
      rw [thicken_mark, hmark u hi] at hm
      cases hm
    · have hbn' : h.sheets.mem b = false := decide_eq_false hbn
      have hkb : h.sheets.unglue.kind b ≠ .glued := by
        rw [h.sheets.kind_of_not_mem hbn', hbk]; exact RegionKind.noConfusion
      rcases eq_or_eq_boundaryMate (C := h.sheets.unglue) (h.sheets.kind_unglue_ne_glued hi) hkb hb
        with e | e
      · rw [e, hi] at hbn'; cases hbn'
      · rw [show b = h.sheets.openMate (thickEquiv h u) from e, he] at hbn'; cases hbn'
  · intro i hi _
    obtain ⟨u, rfl⟩ := (thickEquiv h).surjective i
    rw [h.sheets_mem] at hi
    rw [thicken_mark]
    exact hmark u hi
  · intro i j hi hj hij
    obtain ⟨u, rfl⟩ := (thickEquiv h).surjective i
    obtain ⟨r, ⟨hr, hrun, -⟩, hcyc⟩ := h.exists_isRunAt hc hseam ((h.sheets_mem u).symm.trans hi)
    have key : ∀ k, h.sheets.openTurn.SameCycle r k → h.sheets.mem k = true → Relation.EqvGen
        (fun x y => h.sheets.mem x = true ∧ h.sheets.mem y = true ∧ y = h.sheets.openTurn x) r k :=
          by
      intro k hk hmk
      rcases hrun k hk hmk with rfl | rfl
      exacts [.refl _, .rel _ _ ⟨hr, hmk, rfl⟩]
    exact .trans _ _ _ (.symm _ _ (key _ hcyc hi)) (key _ (hcyc.trans hij) hj)
  · intro i hi he
    obtain ⟨u, rfl⟩ := (thickEquiv h).surjective i
    have card : ∀ {v : C.ThickDart W} {r} {b : Bool}, h.IsRunAt r b →
        h.sheets.openTurn.SameCycle r (thickEquiv h v) →
        {z | h.sheets.openTurn.SameCycle (thickEquiv h v) z ∧ (C.thicken h).mark z = true}.ncard =
          if b then 1 else 0 := fun {v r b} hr hcyc => by
      rw [← hr.2.2]
      congr 1
      ext z
      exact and_congr_left' ⟨hcyc.trans, hcyc.symm.trans⟩
    rw [h.sheets_mem] at hi
    have hmirror : Sheets.mirrorDart (thickEquiv h u) =
        thickEquiv h (h.thickNext (h.thickGlue u)) := by
      rw [Sheets.mirrorDart, thicken_glue, thicken_next]
    rw [hmirror]
    obtain ⟨r, hr, hcyc⟩ := h.exists_isRunAt hc hseam hi
    rw [card hr hcyc]
    rcases u with d | x | x | x | x | x | x <;> simp [ThickDart.isSheet] at hi
    · simp only [thickGlue, dif_pos hi, thickNext]
      obtain ⟨r', hr', hcyc'⟩ := h.exists_isRunAt hc hseam
        (u := .band (h.before ⟨d, hi⟩)) rfl
      rw [card hr' hcyc']
      simp only [coe_before, Equiv.apply_symm_apply]
    · simp only [thickGlue, thickNext]
      obtain ⟨r', hr', hcyc'⟩ := h.exists_isRunAt hc hseam
        (u := .old (C.next x.1)) (decide_eq_true (h.after x).2)
      rw [card hr' hcyc']

end IsThickenable

end NormalSurfaces.Knottedness.PatternedComplex

