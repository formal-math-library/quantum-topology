/-
The bands and hubs of a thickened complex make useful product parts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Frontier
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.NodeTest
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ThickenVerticals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The base of bands and hubs

The bands and hubs of a thickened complex cut open along its surface are products. Their base is a
graph thickened: a band is an edge of it, and its free ends and the hubs are the vertices. So four
times the Euler characteristic is at most the number of darts at free ends, and a component that is
a disc has two free ends and passes the test. The old darts are the complex cut open along the set.

## Main results

* `PatternedComplex.IsThickenable.isPiUseful_sheets_unglue`: the complex cut open along the set
  useful, so is the thickened one cut open along its surface.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex} {W : Finset (Fin C.size)}

namespace IsThickenable

variable {h : C.IsThickenable W} {T : Finset (Fin C.size)} (hT : h.IsVerticalSet T)
include hT

section Component

variable (i₀ : Fin h.sheets.unglue.size)

/-- The components of the bands and hubs are products. -/
theorem isProductSet_component :
    h.sheets.unglue.IsProductSet (baseComponent (h.verticals T) i₀) :=
  (isProductSet_verticals hT).isProductSet_baseComponent (glue_mem_verticals hT) i₀

/-- A component is glued to itself. -/
theorem glue_mem_component : ∀ i ∈ baseComponent (h.verticals T) i₀,
    h.sheets.unglue.glue i ∈ baseComponent (h.verticals T) i₀ := fun _ hi =>
  IsProductSet.glue_mem_baseComponent (glue_mem_verticals hT) hi

variable (h T) in
/-- The darts of a component picked by their names. -/
noncomputable def componentPart (s : C.ThickDart W → Bool) :
    Finset (baseComponent (C := h.sheets.unglue) (h.verticals T) i₀) :=
  Finset.univ.filter fun v => s ((thickEquiv h).symm v.1) = true

omit hT in
/-- A part, in names. -/
theorem mem_componentPart {s : C.ThickDart W → Bool}
    {v : baseComponent (C := h.sheets.unglue) (h.verticals T) i₀} :
    v ∈ componentPart h T i₀ s ↔ s ((thickEquiv h).symm v.1) = true := by
  simp [componentPart]

omit hT in
/-- A dart of a component has a name that is a band, a quad or a hub. -/
theorem component_cases (v : baseComponent (C := h.sheets.unglue) (h.verticals T) i₀) :
    (∃ x : {d // d ∈ W}, x.1 ∈ T ∧ v.1 = thickEquiv h (.band x)) ∨
      (∃ x : {d // d ∈ W}, x.1 ∈ T ∧ v.1 = thickEquiv h (.quad x)) ∨
      ∃ x, v.1 = thickEquiv h (.hub x) := by
  obtain ⟨u, hu, hv⟩ := exists_of_mem_verticals (IsProductSet.mem_baseComponent.1 v.2).1
  rcases u with d | x | x | x | x | x | x <;> simp [ThickDart.isVertical] at hv
  · exact Or.inl ⟨x, hv, hu.symm⟩
  · exact Or.inr (Or.inl ⟨x, hv, hu.symm⟩)
  · exact Or.inr (Or.inr ⟨x, hu.symm⟩)

variable (h T) in
/-- Bands. -/
noncomputable abbrev bandPart := componentPart h T i₀ fun u => match u with
  | .band _ => true
  | _ => false

variable (h T) in
/-- Quads. -/
noncomputable abbrev quadPart := componentPart h T i₀ fun u => match u with
  | .quad _ => true
  | _ => false

variable (h T) in
/-- Quads at free ends. -/
noncomputable abbrev freePart := componentPart h T i₀ fun u => match u with
  | .quad x => decide (¬ C.IsPinchDart W x.1)
  | _ => false

variable (h T) in
/-- Hubs. -/
noncomputable abbrev hubPart := componentPart h T i₀ fun u => match u with
  | .hub _ => true
  | _ => false

/-- The flip of a component, in names. -/
theorem endPerm_apply' {v : baseComponent (C := h.sheets.unglue) (h.verticals T) i₀}
    {u : C.ThickDart W} (hv : v.1 = thickEquiv h u) :
    ((isProductSet_component hT i₀).endPerm v).1 = thickEquiv h (h.thickFlip u) := by
  rw [IsProductSet.coe_endPerm, hv, sheets_unglue_flip]

/-- The side of a component, in names. -/
theorem sidePerm_apply' {v : baseComponent (C := h.sheets.unglue) (h.verticals T) i₀}
    {u : C.ThickDart W} (hv : v.1 = thickEquiv h u) :
    ((isProductSet_component hT i₀).sidePerm v).1 =
      thickEquiv h (h.thickNext (h.thickNext u)) := by
  rw [IsProductSet.coe_sidePerm, hv, sheets_unglue_next, sheets_unglue_next]

/-- The gluing of a component, in names. -/
theorem gluePerm_apply' {v : baseComponent (C := h.sheets.unglue) (h.verticals T) i₀}
    {u : C.ThickDart W} (hv : v.1 = thickEquiv h u) :
    ((isProductSet_component hT i₀).gluePerm v).1 =
      thickEquiv h (if u.isSheet = true then u else h.thickGlue u) := by
  rw [IsProductSet.coe_gluePerm (glue_mem_component hT i₀), hv, sheets_unglue_glue]

open Classical in
/-- There are as many quads as bands. -/
theorem card_quadPart : (quadPart h T i₀).card = (bandPart h T i₀).card := by
  refine Finset.card_nbij' (isProductSet_component hT i₀).endPerm
    (isProductSet_component hT i₀).endPerm ?_ ?_ ?_ ?_
  all_goals intro v hv
  all_goals first
    | exact Subtype.ext (h.sheets.unglue.flip_flip v.1)
    | skip
  all_goals
    rw [Finset.mem_coe, mem_componentPart] at hv
    rw [Finset.mem_coe, mem_componentPart]
    rcases component_cases i₀ v with ⟨x, -, e⟩ | ⟨x, -, e⟩ | ⟨x, e⟩ <;>
      simp_all [endPerm_apply' hT i₀ e, thickFlip]

open Classical in
/-- The quads are those at free ends and those at hubs, as many as the hubs. -/
theorem card_freePart_add : (freePart h T i₀).card + (hubPart h T i₀).card =
    (quadPart h T i₀).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := quadPart h T i₀)
    (fun v => v ∈ freePart h T i₀)]
  congr 1
  · congr 1
    ext v
    simp only [Finset.mem_filter, freePart, quadPart, mem_componentPart i₀]
    refine ⟨fun hv => ⟨?_, hv⟩, And.right⟩
    rcases component_cases i₀ v with ⟨x, -, e⟩ | ⟨x, -, e⟩ | ⟨x, e⟩ <;> simp_all
  · refine Finset.card_nbij' (isProductSet_component hT i₀).gluePerm
      (isProductSet_component hT i₀).gluePerm ?_ ?_ ?_ ?_
    all_goals intro v hv
    all_goals first
      | exact Subtype.ext (by
          rw [IsProductSet.coe_gluePerm (glue_mem_component hT i₀),
            IsProductSet.coe_gluePerm (glue_mem_component hT i₀)]
          exact h.sheets.unglue.glue_glue v.1)
      | skip
    all_goals
      simp only [Finset.mem_coe, Finset.mem_filter, freePart, quadPart, hubPart,
        mem_componentPart i₀] at hv ⊢
      rcases component_cases i₀ v with ⟨x, -, e⟩ | ⟨x, -, e⟩ | ⟨x, e⟩ <;>
        simp_all [gluePerm_apply' hT i₀ e, thickGlue, ThickDart.isSheet]
    · have := x.2
      simp [this]

open Classical in
/-- Every vertex of the base has two darts fixed by the gluing. -/
theorem two_mul_vertices :
    2 * numCircles (isProductSet_component hT i₀).endPerm
        (isProductSet_component hT i₀).gluePerm =
      (bandPart h T i₀).card + (freePart h T i₀).card := by
  set hK := isProductSet_component hT i₀
  have hgl := glue_mem_component hT i₀
  have hfix : ∀ v, hK.gluePerm v = v ↔ v ∈ bandPart h T i₀ ∪ freePart h T i₀ := fun v => by
    rw [IsProductSet.gluePerm_eq_self_iff hgl, Finset.mem_union, mem_componentPart,
      mem_componentPart i₀]
    rcases component_cases i₀ v with ⟨x, -, e⟩ | ⟨x, -, e⟩ | ⟨x, e⟩ <;>
      rw [e, sheets_unglue_kind] <;>
      simp [ThickDart.isSheet, thickKind]
  have key := two_mul_card_fixed_classes (a := hK.endPerm) (b := hK.gluePerm)
    (fun v => Subtype.ext (h.sheets.unglue.flip_flip v.1))
    (fun v e => h.sheets.unglue.flip_ne v.1 (congrArg Subtype.val e))
    (fun v => Subtype.ext (by
      rw [IsProductSet.coe_gluePerm hgl, IsProductSet.coe_gluePerm hgl]
      exact h.sheets.unglue.glue_glue v.1))
  have hall : ∀ q : Quotient (circleSetoid hK.endPerm hK.gluePerm),
      ∃ v, hK.gluePerm v = v ∧ Quotient.mk _ v = q := fun q => by
    induction q using Quotient.inductionOn with
    | h v =>
      rcases component_cases i₀ v with ⟨x, -, e⟩ | ⟨x, -, e⟩ | ⟨x, e⟩
      · exact ⟨v, (hfix v).2 (Finset.mem_union_left _
          ((mem_componentPart i₀).2 (by rw [e, symm_apply_apply]))), rfl⟩
      · refine ⟨hK.endPerm v, (hfix _).2 (Finset.mem_union_left _
          ((mem_componentPart i₀).2 ?_)), Quotient.sound (Setoid.symm' _
            (circleSetoid_left _ _ v))⟩
        rw [endPerm_apply' hT i₀ e, symm_apply_apply]
        rfl
      · refine ⟨hK.endPerm (hK.gluePerm v), (hfix _).2 (Finset.mem_union_left _
          ((mem_componentPart i₀).2 ?_)), Quotient.sound (Setoid.symm' _ (Setoid.trans' _
            (circleSetoid_right _ _ v) (circleSetoid_left _ _ _)))⟩
        rw [endPerm_apply' hT i₀ (gluePerm_apply' hT i₀ e), symm_apply_apply]
        rfl
  rw [numCircles, ← Nat.card_congr (Equiv.subtypeUnivEquiv hall), key,
    Nat.card_congr (Equiv.subtypeEquivRight hfix), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.2 fun v hv hv' => ?_
  rw [mem_componentPart] at hv hv'
  generalize (thickEquiv h).symm v.1 = u at hv hv'
  rcases u with d | x | x | x | x | x | x <;> simp at hv hv'

open Classical in
/-- An edge of the base has at most two bands and quads. -/
theorem edges_le :
    (bandPart h T i₀).card + (quadPart h T i₀).card ≤
      2 * numCircles (isProductSet_component hT i₀).sidePerm
        (isProductSet_component hT i₀).gluePerm := by
  set hK := isProductSet_component hT i₀
  have hd : Disjoint (bandPart h T i₀) (quadPart h T i₀) :=
      Finset.disjoint_left.2 fun v hv hv' => by
    rw [mem_componentPart] at hv hv'
    generalize (thickEquiv h).symm v.1 = u at hv hv'
    rcases u with d | x | x | x | x | x | x <;> simp at hv hv'
  rw [← Finset.card_union_of_disjoint hd]
  let key : baseComponent (C := h.sheets.unglue) (h.verticals T) i₀ → Finset (C.ThickDart W) :=
    fun v => match (thickEquiv h).symm v.1 with
    | .band x => {.band x, .band (h.after (h.after x))}
    | .quad x => {.quad x, .quad (h.glued x)}
    | .hub x => {.quad ⟨x.1, x.2.1⟩, .quad (h.glued ⟨x.1, x.2.1⟩)}
    | _ => ∅
  have hkey : ∀ v, key (hK.sidePerm v) = key v ∧ key (hK.gluePerm v) = key v := fun v => by
    rcases component_cases i₀ v with ⟨x, hx, e⟩ | ⟨x, hx, e⟩ | ⟨x, e⟩ <;>
      simp only [key, e, sidePerm_apply' hT i₀ e, gluePerm_apply' hT i₀ e, symm_apply_apply,
        thickNext]
    · rw [before_before hT hx]
      refine ⟨?_, by simp [ThickDart.isSheet]⟩
      have h4 : h.after (h.after (h.after (h.after x))) = x := Subtype.ext (hT.rim _ hx)
      rw [h4, Finset.pair_comm]
    · refine ⟨by rw [glued_glued, Finset.pair_comm], ?_⟩
      simp only [ThickDart.isSheet, Bool.false_eq_true, ↓reduceIte, thickGlue]
      split_ifs <;> rfl
    · refine ⟨?_, rfl⟩
      change ({ThickDart.quad (h.glued ⟨x.1, x.2.1⟩),
          ThickDart.quad (h.glued (h.glued ⟨x.1, x.2.1⟩))} : Finset (C.ThickDart W)) = _
      rw [glued_glued, Finset.pair_comm]
  refine (Finset.card_le_mul_card_image (f := fun v => Quotient.mk
    (circleSetoid hK.sidePerm hK.gluePerm) v) _ 2 fun q hq => ?_).trans
      (Nat.mul_le_mul_left 2 ((Finset.card_le_univ _).trans_eq Nat.card_eq_fintype_card.symm))
  obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.1 hq
  refine le_trans (Finset.card_le_card_of_injOn (fun v => (thickEquiv h).symm v.1) ?_
    fun v _ w _ e => Subtype.ext ((thickEquiv h).symm.injective e)) (?_ : (key v₀).card ≤ 2)
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_union, bandPart, quadPart,
      mem_componentPart i₀] at hv
    have e : key v = key v₀ := circleSetoid_le (r := Setoid.ker key)
      (fun w => (hkey w).1.symm) (fun w => (hkey w).2.symm) (Quotient.exact hv.2)
    rw [Finset.mem_coe, ← e]
    simp only [key]
    generalize (thickEquiv h).symm v.1 = u at hv
    rcases u with d | x | x | x | x | x | x <;> simp at hv ⊢
  · simp only [key]
    generalize (thickEquiv h).symm v₀.1 = u
    rcases u with d | x | x | x | x | x | x <;> simp [Finset.card_le_two]

open Classical in
/-- The cell at a band holds four bands. -/
private theorem four_le_card_band {v : baseComponent (C := h.sheets.unglue) (h.verticals T) i₀}
    {x : {d // d ∈ W}} (hx : x.1 ∈ T) (e : v.1 = thickEquiv h (.band x)) :
    4 ≤ ((bandPart h T i₀ ∪ hubPart h T i₀).filter fun w =>
      Quotient.mk (circleSetoid (isProductSet_component hT i₀).endPerm
          (isProductSet_component hT i₀).sidePerm) w =
        Quotient.mk (circleSetoid (isProductSet_component hT i₀).endPerm
          (isProductSet_component hT i₀).sidePerm) v).card := by
  set hK := isProductSet_component hT i₀
  set S := bandPart h T i₀ ∪ hubPart h T i₀
  let r := circleSetoid hK.endPerm hK.sidePerm
  have hl : ∀ v, r v (hK.endPerm v) := circleSetoid_left _ _
  have hr : ∀ v, r v (hK.sidePerm v) := circleSetoid_right _ _
  have hne : ∀ {v w}, v.1 = thickEquiv h w →
      ∀ {v' w'}, v'.1 = thickEquiv h w' → w ≠ w' → (v : baseComponent (C := h.sheets.unglue)
        (h.verticals T) i₀) ≠ v' := fun e _ _ e' hw e'' =>
    hw ((thickEquiv h).injective (e.symm.trans ((congrArg Subtype.val e'').trans e')))
  have hsub : ∀ w, r v w → w ∈ S → w ∈ S.filter fun w => Quotient.mk r w = Quotient.mk r v :=
    fun w hw hwS => Finset.mem_filter.2 ⟨hwS, Quotient.sound (r.symm' hw)⟩
  have hb : ∀ {w y}, w.1 = thickEquiv h (.band y) → w ∈ S := fun ew =>
    Finset.mem_union_left _ ((mem_componentPart i₀).2 (by rw [ew, symm_apply_apply]))
  have e₁ := sidePerm_apply' hT i₀ e
  simp only [thickNext, before_before hT hx] at e₁
  have eq := sidePerm_apply' hT i₀ (endPerm_apply' hT i₀ e)
  simp only [thickNext, thickFlip] at eq
  have e₂ := endPerm_apply' hT i₀ eq
  simp only [thickFlip] at e₂
  have e₃ := sidePerm_apply' hT i₀ e₂
  simp only [thickNext, before_before hT (x := h.glued x) (hT.glue_mem _ hx),
    after_after_glued hT hx] at e₃
  refine le_trans (le_of_eq ?_) (Finset.card_le_card (s := {v, hK.sidePerm v,
    hK.endPerm (hK.sidePerm (hK.endPerm v)),
    hK.sidePerm (hK.endPerm (hK.sidePerm (hK.endPerm v)))}) ?_)
  · rw [eq_comm, Finset.card_eq_four]
    have a₁ : x ≠ h.after (h.after x) := fun a =>
      hT.next_next_ne _ hx (congrArg Subtype.val a).symm
    have a₂ : x ≠ h.glued x := fun a =>
      (C.glue_ne_iff _).2 (h.isUngluable.kind _ x.2) (congrArg Subtype.val a).symm
    have a₃ : h.after (h.after x) ≠ h.glued x := fun a => by
      refine C.glue_not_sameCycle x.1 (h.isUngluable.kind _ x.2) ⟨2, ?_⟩
      rw [zpow_two, Perm.mul_apply]
      exact congrArg Subtype.val a
    have a₄ : x ≠ h.glued (h.after (h.after x)) := fun a =>
      a₃ (by rw [← glued_glued h (h.after (h.after x)), ← a])
    have a₅ : h.after (h.after x) ≠ h.glued (h.after (h.after x)) := fun a =>
      (C.glue_ne_iff _).2 (h.isUngluable.kind _ (h.after (h.after x)).2)
        (congrArg Subtype.val a).symm
    have a₆ : h.glued x ≠ h.glued (h.after (h.after x)) := fun a =>
      a₁ (by simpa using congrArg h.glued a)
    exact ⟨_, _, _, _, hne e e₁ (by simpa using a₁), hne e e₂ (by simpa using a₂),
      hne e e₃ (by simpa using a₄), hne e₁ e₂ (by simpa using a₃),
      hne e₁ e₃ (by simpa using a₅), hne e₂ e₃ (by simpa using a₆), rfl⟩
  · have p₂ : r v (hK.endPerm (hK.sidePerm (hK.endPerm v))) :=
      r.trans' (hl v) (r.trans' (hr _) (hl _))
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hsub _ (r.refl' _) (hb e), hsub _ (hr v) (hb e₁), hsub _ p₂ (hb e₂),
      hsub _ (r.trans' p₂ (hr _)) (hb e₃)⟩

open Classical in
/-- The cell at a hub holds four hubs. -/
private theorem four_le_card_hub {v : baseComponent (C := h.sheets.unglue) (h.verticals T) i₀}
    {x : {d // C.IsPinchDart W d}} (e : v.1 = thickEquiv h (.hub x)) :
    4 ≤ ((bandPart h T i₀ ∪ hubPart h T i₀).filter fun w =>
      Quotient.mk (circleSetoid (isProductSet_component hT i₀).endPerm
          (isProductSet_component hT i₀).sidePerm) w =
        Quotient.mk (circleSetoid (isProductSet_component hT i₀).endPerm
          (isProductSet_component hT i₀).sidePerm) v).card := by
  set hK := isProductSet_component hT i₀
  set S := bandPart h T i₀ ∪ hubPart h T i₀
  let r := circleSetoid hK.endPerm hK.sidePerm
  have hl : ∀ v, r v (hK.endPerm v) := circleSetoid_left _ _
  have hr : ∀ v, r v (hK.sidePerm v) := circleSetoid_right _ _
  have hne : ∀ {v w}, v.1 = thickEquiv h w →
      ∀ {v' w'}, v'.1 = thickEquiv h w' → w ≠ w' → (v : baseComponent (C := h.sheets.unglue)
        (h.verticals T) i₀) ≠ v' := fun e _ _ e' hw e'' =>
    hw ((thickEquiv h).injective (e.symm.trans ((congrArg Subtype.val e'').trans e')))
  have hsub : ∀ w, r v w → w ∈ S → w ∈ S.filter fun w => Quotient.mk r w = Quotient.mk r v :=
    fun w hw hwS => Finset.mem_filter.2 ⟨hwS, Quotient.sound (r.symm' hw)⟩
  have hb : ∀ {w y}, w.1 = thickEquiv h (.hub y) → w ∈ S := fun ew =>
    Finset.mem_union_right _ ((mem_componentPart i₀).2 (by rw [ew, symm_apply_apply]))
  have e₁ := sidePerm_apply' hT i₀ e
  simp only [thickNext] at e₁
  have e₂ := endPerm_apply' hT i₀ e
  simp only [thickFlip] at e₂
  have e₃ := sidePerm_apply' hT i₀ e₂
  simp only [thickNext] at e₃
  refine le_trans (le_of_eq ?_) (Finset.card_le_card (s := {v, hK.sidePerm v,
    hK.endPerm v, hK.sidePerm (hK.endPerm v)}) ?_)
  · rw [eq_comm, Finset.card_eq_four]
    have hg : ∀ y, y ≠ h.pinchGlued y := fun y a =>
      (C.glue_ne_iff _).2 (h.isUngluable.kind _ y.2.1) (congrArg Subtype.val a).symm
    have a₂ : x ≠ h.pinchMate x := (h.pinchMate_ne x).symm
    have a₃ : h.pinchGlued x ≠ h.pinchMate x := fun a =>
      hT.mate_ne_glue _ x.2 (congrArg Subtype.val a).symm
    have a₄ : x ≠ h.pinchGlued (h.pinchMate x) := fun a =>
      a₃ (by simpa using congrArg h.pinchGlued a)
    have a₅ : h.pinchGlued x ≠ h.pinchGlued (h.pinchMate x) := fun a =>
      a₂ (by simpa using congrArg h.pinchGlued a)
    exact ⟨_, _, _, _, hne e e₁ (by simpa using hg x), hne e e₂ (by simpa using a₂),
      hne e e₃ (by simpa using a₄), hne e₁ e₂ (by simpa using a₃),
      hne e₁ e₃ (by simpa using a₅), hne e₂ e₃ (by simpa using hg (h.pinchMate x)), rfl⟩
  · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hsub _ (r.refl' _) (hb e), hsub _ (hr v) (hb e₁), hsub _ (hl v) (hb e₂),
      hsub _ (r.trans' (hl v) (hr _)) (hb e₃)⟩

open Classical in
/-- A cell of the base has at least four bands or hubs. -/
theorem cells_le :
    4 * numCircles (isProductSet_component hT i₀).endPerm
        (isProductSet_component hT i₀).sidePerm ≤
      (bandPart h T i₀).card + (hubPart h T i₀).card := by
  set hK := isProductSet_component hT i₀
  have hd : Disjoint (bandPart h T i₀) (hubPart h T i₀) :=
      Finset.disjoint_left.2 fun v hv hv' => by
    rw [mem_componentPart] at hv hv'
    generalize (thickEquiv h).symm v.1 = u at hv hv'
    rcases u with d | x | x | x | x | x | x <;> simp at hv hv'
  rw [← Finset.card_union_of_disjoint hd]
  set S := bandPart h T i₀ ∪ hubPart h T i₀
  let r := circleSetoid hK.endPerm hK.sidePerm
  have hl : ∀ v, r v (hK.endPerm v) := circleSetoid_left _ _
  have four : ∀ v ∈ S, 4 ≤ (S.filter fun w => Quotient.mk r w = Quotient.mk r v).card := by
    intro v hv
    rcases component_cases i₀ v with ⟨x, hx, e⟩ | ⟨x, hx, e⟩ | ⟨x, e⟩
    · exact four_le_card_band hT i₀ hx e
    · simp only [S, Finset.mem_union, bandPart, hubPart, mem_componentPart i₀, e,
        symm_apply_apply] at hv
      simp at hv
    · exact four_le_card_hub hT i₀ e
  have himg : S.image (fun v => Quotient.mk r v) = Finset.univ :=
    Finset.eq_univ_of_forall fun q => by
      induction q using Quotient.inductionOn with
      | h v =>
        rcases component_cases i₀ v with ⟨x, -, e⟩ | ⟨x, -, e⟩ | ⟨x, e⟩
        · exact Finset.mem_image.2 ⟨v, Finset.mem_union_left _
            ((mem_componentPart i₀).2 (by rw [e, symm_apply_apply])), rfl⟩
        · refine Finset.mem_image.2 ⟨hK.endPerm v, Finset.mem_union_left _
            ((mem_componentPart i₀).2 ?_), Quotient.sound (r.symm' (hl v))⟩
          rw [endPerm_apply' hT i₀ e, symm_apply_apply]
          rfl
        · exact Finset.mem_image.2 ⟨v, Finset.mem_union_right _
            ((mem_componentPart i₀).2 (by rw [e, symm_apply_apply])), rfl⟩
  have := Finset.mul_card_image_le_card (f := fun v => Quotient.mk r v) S 4 fun q hq => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
    exact four v hv
  rwa [himg, Finset.card_univ, ← Nat.card_eq_fintype_card] at this

open Classical in
/-- Four times the Euler characteristic is at most the quads at free ends. -/
theorem four_mul_baseEuler_le :
    4 * baseEuler (isProductSet_component hT i₀) ≤ (freePart h T i₀).card := by
  have h₁ := two_mul_vertices hT i₀
  have h₂ := edges_le hT i₀
  have h₃ := cells_le hT i₀
  have h₄ := card_freePart_add hT i₀
  have h₅ := card_quadPart hT i₀
  rw [baseEuler]
  omega

open Classical in
/-- Each free end gives two marked verticals. -/
theorem two_mul_freePart_le : 2 * (freePart h T i₀).card ≤
    h.sheets.unglue.verticalMarks (baseComponent (h.verticals T) i₀) := by
  set hK := isProductSet_component hT i₀
  set A := (freePart h T i₀).image Subtype.val
  set B := (freePart h T i₀).image fun v => (hK.endPerm v).1
  have hmem : ∀ v ∈ freePart h T i₀, ∃ x, x.1 ∈ T ∧ ¬ C.IsPinchDart W x.1 ∧
      v.1 = thickEquiv h (.quad x) := fun v hv => by
    rw [mem_componentPart] at hv
    rcases component_cases i₀ v with ⟨x, hx, e⟩ | ⟨x, hx, e⟩ | ⟨x, e⟩ <;> simp [e] at hv
    exact ⟨x, hx, hv, e⟩
  have hd : Disjoint A B := Finset.disjoint_left.2 fun i hi hi' => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 hi'
    obtain ⟨x, -, -, ex⟩ := hmem v hv
    obtain ⟨y, -, -, ey⟩ := hmem w hw
    rw [endPerm_apply' hT i₀ ey, ex] at e
    exact absurd ((thickEquiv h).injective e) (by simp [thickFlip])
  have hA : A.card = (freePart h T i₀).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hB : B.card = (freePart h T i₀).card :=
    Finset.card_image_of_injective _ (Subtype.val_injective.comp hK.endPerm.injective)
  rw [two_mul]
  nth_rw 1 [← hA]
  rw [← hB, ← Finset.card_union_of_disjoint hd]
  refine Finset.card_le_card fun i hi => ?_
  rcases Finset.mem_union.1 hi with hi | hi <;>
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi <;>
    obtain ⟨x, -, hp, ex⟩ := hmem v hv
  · refine Finset.mem_filter.2 ⟨v.2, ?_, ?_⟩
    · rw [ex, sheets_unglue_kind]
      simp [ThickDart.isSheet, thickKind, hp]
    · rw [ex, ← h.sheets.unglue.mark_flip, sheets_unglue_flip]
      exact mark_band hp
  · refine Finset.mem_filter.2 ⟨(hK.endPerm v).2, ?_, ?_⟩
    · rw [endPerm_apply' hT i₀ ex, sheets_unglue_kind]
      simp [ThickDart.isSheet, thickFlip]
    · rw [endPerm_apply' hT i₀ ex]
      exact mark_band hp

/-- **Each component of the bands and hubs may be dropped.** -/
theorem isUsefulBase_component (hi₀ : i₀ ∈ h.verticals T) :
    IsUsefulBase _ _ (isProductSet_component hT i₀) := by
  have hc := isBaseConnected_baseComponent (C := h.sheets.unglue) (h.verticals T) i₀
  refine ⟨hc, IsProductSet.hasFullEnds_baseComponent (hasFullEnds_verticals hT) i₀, ?_⟩
  have hb : ∃ d ∈ baseComponent (C := h.sheets.unglue) (h.verticals T) i₀,
      h.sheets.unglue.kind d ≠ .glued := by
    let v : baseComponent (C := h.sheets.unglue) (h.verticals T) i₀ :=
      ⟨i₀, IsProductSet.mem_baseComponent.2 ⟨hi₀, .refl _⟩⟩
    set hK := isProductSet_component hT i₀
    rcases component_cases i₀ v with ⟨x, -, e⟩ | ⟨x, -, e⟩ | ⟨x, e⟩
    · exact ⟨v.1, v.2, by rw [e, sheets_unglue_kind]; simp [ThickDart.isSheet]⟩
    · refine ⟨(hK.endPerm v).1, (hK.endPerm v).2, ?_⟩
      rw [endPerm_apply' hT i₀ e, sheets_unglue_kind]
      simp [ThickDart.isSheet, thickFlip]
    · refine ⟨(hK.endPerm (hK.gluePerm v)).1, (hK.endPerm (hK.gluePerm v)).2, ?_⟩
      rw [endPerm_apply' hT i₀ (gluePerm_apply' hT i₀ e), sheets_unglue_kind]
      simp [ThickDart.isSheet, thickFlip, thickGlue]
  have h₁ := IsProductSet.baseEuler_le_one (h := isProductSet_component hT i₀)
    (glue_mem_component hT i₀) hc hb
  have h₂ := four_mul_baseEuler_le hT i₀
  have h₃ := two_mul_freePart_le hT i₀
  omega

end Component

/-- The darts of the bands and hubs are the new ones. -/
theorem mem_productDarts_verticals (u : C.ThickDart W) :
    thickEquiv h u ∈ h.sheets.unglue.productDarts (h.verticals T) ↔ u.isOld = false := by
  set U := h.sheets.unglue
  have hrot : ∀ v, U.rot (thickEquiv h v) = thickEquiv h (h.thickNext (h.thickFlip v)) :=
    sheets_unglue_rot h
  have hiff : thickEquiv h u ∈ U.productDarts (h.verticals T) ↔ u.isVertical T = true ∨
      (h.thickNext (h.thickFlip (h.thickNext (h.thickFlip u)))).isVertical T = true ∨
      (h.thickNext (h.thickFlip u)).isVertical T = true := by
    simp only [productDarts, Finset.mem_union, Finset.mem_image]
    rw [or_assoc, ← mem_verticals (h := h) (T := T) (u := u),
      ← mem_verticals (h := h) (T := T)
        (u := h.thickNext (h.thickFlip (h.thickNext (h.thickFlip u)))),
      ← mem_verticals (h := h) (T := T) (u := h.thickNext (h.thickFlip u)), ← hrot, ← hrot]
    refine or_congr Iff.rfl (or_congr ⟨?_, fun hv => ⟨_, hv, U.rot_rot_rot _⟩⟩
      ⟨?_, fun hv => ⟨_, hv, U.rot_rot_rot _⟩⟩)
    · rintro ⟨v, hv, e⟩
      rwa [← e, U.rot_rot_rot]
    · rintro ⟨v, hv, e⟩
      rwa [← e, U.rot_rot_rot]
  rw [hiff]
  rcases u with d | x | x | x | x | x | x <;>
    simp [ThickDart.isVertical, ThickDart.isOld, thickNext, thickFlip, -next_apply]
  · exact (hT.next_mem_or _ x.2).imp_right decide_eq_true
  · rcases hT.next_mem_or _ (h.before x).2 with hb | hb
    · exact Or.inr (decide_eq_true hb)
    · rw [coe_before, Equiv.apply_symm_apply] at hb
      exact Or.inl hb
  · exact (hT.next_mem_or _ x.2).imp_right decide_eq_true

omit hT in
/-- The old darts have the kinds of the complex cut open along the set. -/
theorem sheets_unglue_kind_old (d : Fin C.size) : h.sheets.unglue.kind (thickEquiv h (.old d)) =
    (C.unglue h.isUngluable).kind d := by
  rw [sheets_unglue_kind]
  by_cases hd : d ∈ W
  · simp [ThickDart.isSheet, hd, kind_unglue_of_mem]
  · simp [ThickDart.isSheet, hd, kind_unglue_of_not_mem, thickKind]

omit hT in
/-- The caps of the open thickened complex are separate, when those of the complex cut open are. -/
theorem hasSeparateCaps_sheets_unglue (hS : (C.unglue h.isUngluable).HasSeparateCaps) :
    h.sheets.unglue.HasSeparateCaps := by
  intro i hi
  obtain ⟨u, rfl⟩ := (thickEquiv h).surjective i
  cases hu : u.isOld
  · have hk := kind_boundaryMate_ne (C := h.sheets.unglue)
      (d := thickEquiv h u) (by rw [hi]; exact RegionKind.noConfusion)
    obtain ⟨v, hv⟩ := (thickEquiv h).surjective (h.sheets.unglue.boundaryMate (thickEquiv h u))
    rw [← hv] at hk ⊢
    rcases v with d | x | x | x | x | x | x
    · have e := h.openMate_old d
      rw [hv, show h.sheets.openMate (h.sheets.unglue.boundaryMate (thickEquiv h u)) =
        thickEquiv h u from h.sheets.openMate_openMate _] at e
      rw [(thickEquiv h).injective e] at hu
      cases hu
    all_goals rw [sheets_unglue_kind] at hk ⊢
    all_goals simp only [ThickDart.isSheet, thickKind, Bool.false_eq_true, ↓reduceIte] at hk ⊢
    all_goals try split_ifs at hk ⊢
    all_goals first
      | rfl
      | exact absurd rfl hk
  · rcases u with d | x | x | x | x | x | x <;> simp [ThickDart.isOld] at hu
    rw [show h.sheets.unglue.boundaryMate (thickEquiv h (.old d)) = _ from h.openMate_old d]
    exact (sheets_unglue_kind_old _).trans (hS d ((sheets_unglue_kind_old d).symm.trans hi))

/-- **The thickened complex cut open along its surface is useful when the complex cut open along
the set is.** -/
theorem isPiUseful_sheets_unglue (hc : C.IsVertexCapped) (hs : C.HasSteadyBridges)
    (hcap : ∀ d ∈ W, C.kind (C.flip d) ≠ .cap) (hS : (C.unglue h.isUngluable).HasSeparateCaps)
    (hU : (C.unglue h.isUngluable).IsPiUseful) : h.sheets.unglue.IsPiUseful := by
  refine isPiUseful_of_parts (hasSeparateCaps_sheets_unglue hS) (glue_mem_verticals hT)
    (fun i hi => ⟨isProductSet_component hT i, isUsefulBase_component hT i hi⟩)
    h.isClosedList_oldDarts (fun i => ?_) ((h.restrict_oldDarts hc hs hcap).symm ▸ hU)
  obtain ⟨u, rfl⟩ := (thickEquiv h).surjective i
  rw [mem_productDarts_verticals hT, oldDarts]
  rcases u with d | x | x | x | x | x | x <;> simp [ThickDart.isOld]

end IsThickenable

end NormalSurfaces.Knottedness.PatternedComplex
