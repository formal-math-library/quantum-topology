/-
The runs of the arcs of a diagram along the strands.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Upright
import Canon.Lemmas.Supplements.GraphHQFT.Diagram.Angle
import Canon.Lemmas.Supplements.GraphHQFT.Diagram.Box
import Canon.Lemmas.Supplements.GraphHQFT.DiagramPicture.Strands
import Canon.Lemmas.Knot.Stereographic

/-!
# The runs of the arcs of a diagram

An arc of a diagram leaves a coupon and follows the strands to the next box.  As it does not meet
the coupon again, it leaves it outwards, so it runs along its strand in one direction, from the
lower edge of a box to the upper edge of a box, and passes the page between other boxes.

## Main definitions and results

* `Supplements.GraphHQFT.IsPiece`: the pieces of an arc between the edges of the page.
* `Supplements.GraphHQFT.IsRun`: the runs of the strands from box to box.
* `Supplements.GraphHQFT.exists_slot_of_leg`: an end of an arc is in a slot of its coupon.
* `Supplements.GraphHQFT.IsPiece.exists_run`: every piece of an arc is a run.
-/

open Set
open Braid (strandPerm)
open RibbonGraphB (level)
open FieldTheoryResults.SurgeryHQFT (box portPlace spacePoint drawnPoint)
open FieldTheoryResults.SurgeryHQFT.Exact (drawnPoint_of_abs_le)

universe v'

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT

/-- A strand stands in its slot over the page. -/
theorem strandPoint_of_abs_le {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Fin n) {θ : ℝ}
    (hθ : |θ| ≤ Real.pi / 2) : strandPoint w k θ = spacePoint n (k : ℕ) θ := by
  rw [strandPoint, drawnPoint_of_abs_le w k hθ]

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} (Q : SurgeryPresentation P)

/-- The point of the manifold of `Ω̄` over a point of space. -/
def place (p : EuclideanSpace ℝ (Fin 3)) : Q.stabilised.space.W :=
  Q.ofSphere (Knot.stereoInv p)

/-- Space is embedded in the manifold of `Ω̄`. -/
theorem isEmbedding_place : Topology.IsEmbedding (place Q) :=
  Q.ofSphere.toHomeomorph.isEmbedding.comp Knot.isOpenEmbedding_stereoInv.isEmbedding

/-- The point at the height `t` of the arc `r`. -/
abbrev arcPoint (r : Fin Q.stabilised.graph.arcs) (t : ℝ) : Q.stabilised.space.W :=
  Q.stabilised.graph.arc r (1 / 2, t, 0)

/-- The middle of an arc is in its box. -/
theorem mem_box_line {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ box :=
  ⟨by norm_num, ht, by norm_num⟩

/-- An arc is continuous. -/
theorem continuousOn_arcPoint (r) : ContinuousOn (arcPoint Q r) (Icc 0 1) :=
  (Q.stabilised.graph.continuousOn_thick (.inl r)).comp (f := fun t : ℝ => (1 / 2, t, 0))
    (by fun_prop) fun _ => mem_box_line

/-- An arc does not meet itself. -/
theorem injOn_arcPoint (r) : InjOn (arcPoint Q r) (Icc 0 1) := fun _ hs _ ht h =>
  congrArg (fun q : ℝ × ℝ × ℝ => q.2.1)
    (Q.stabilised.graph.injOn_thick (.inl r) (mem_box_line hs) (mem_box_line ht) h)

variable {Q}

/-- **A run.**  A part of an arc that follows the strands from the time `t false` at the lower edge
of the page to the time `t true` at its upper edge, and leaves one of these edges outwards. -/
theorem exists_run_of_follows {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {r : Fin Q.stabilised.graph.arcs} {t : Bool → ℝ} (ht : ∀ top, t top ∈ Icc (0 : ℝ) 1)
    (hne : t false ≠ t true)
    (hf : ∀ s ∈ uIcc (t false) (t true), ∃ k θ, arcPoint Q r s = place Q (strandPoint w k θ))
    {i : Bool → Fin n}
    (hi : ∀ top, arcPoint Q r (t top) = place Q (spacePoint n (i top : ℕ) (edgeAngle top)))
    {top : Bool} (hout : ∀ s ∈ uIoo (t false) (t true), arcPoint Q r s ≠
      place Q (spacePoint n (i top : ℕ) (2 / 3 * edgeAngle top))) :
    ∃ m : ℕ, 0 < m ∧ (strandPerm w ^ m) (i false) = i true ∧
      (∀ s ∈ uIcc (t false) (t true), ∃ θ ∈ Icc (Real.pi / 4) (m * (2 * Real.pi) - Real.pi / 4),
        arcPoint Q r s = place Q (strandPoint w (i false) θ)) ∧
      ∀ θ ∈ Ioo (Real.pi / 4) (m * (2 * Real.pi) - Real.pi / 4), ∃ s ∈ uIoo (t false) (t true),
        arcPoint Q r s = place Q (strandPoint w (i false) θ) := by
  have hpi := Real.pi_pos
  have hinj := (isEmbedding_place Q).injective
  -- the part of the arc as a curve in space
  let τ : ℝ → ℝ := AffineMap.lineMap (t false) (t true)
  have hτ : τ '' Icc 0 1 = uIcc (t false) (t true) := by
    rw [← segment_eq_uIcc, segment_eq_image_lineMap]
  have hτ' : τ '' Ioo 0 1 = uIoo (t false) (t true) := by
    rw [uIoo, ← openSegment_eq_Ioo' hne, openSegment_eq_image_lineMap]
  have hsub : uIcc (t false) (t true) ⊆ Icc 0 1 := uIcc_subset_Icc (ht false) (ht true)
  have hm {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : τ s ∈ uIcc (t false) (t true) :=
    hτ ▸ mem_image_of_mem _ hs
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => Function.invFun (place Q) (arcPoint Q r (τ s))
  have hg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : place Q (g s) = arcPoint Q r (τ s) := by
    obtain ⟨k, θ, h⟩ := hf _ (hm hs)
    exact Function.invFun_eq ⟨_, h.symm⟩
  have hτi : Function.Injective τ := AffineMap.lineMap_injective ℝ hne
  obtain ⟨k, θ, hθ, hmono, he⟩ := exists_monotone_angle (w := w) (g := g) zero_le_one
    ((isEmbedding_place Q).continuousOn_iff.2 (((continuousOn_arcPoint Q r).comp
      (f := τ) (by fun_prop) fun s hs => hsub (hm hs)).congr fun s hs => hg hs))
    (fun s hs s' hs' h => hτi (injOn_arcPoint Q r (hsub (hm hs)) (hsub (hm hs'))
      ((hg hs).symm.trans ((congrArg (place Q) h).trans (hg hs')))))
    fun s hs => by
      obtain ⟨k, θ, h⟩ := hf _ (hm hs)
      exact ⟨k, θ, hinj ((hg hs).trans h)⟩
  have hτ₀ : τ 0 = t false := AffineMap.lineMap_apply_zero _ _
  have hτ₁ : τ 1 = t true := AffineMap.lineMap_apply_one _ _
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  -- the angle starts at the lower edge
  obtain ⟨j, hj, hk⟩ := (strandPoint_eq_iff w (k := k) (k' := i false) (θ := θ 0)
    (θ' := Real.pi / 4)).1 (by
      rw [← he 0 h₀, strandPoint_of_abs_le w _ (by rw [abs_of_pos] <;> linarith), ← edgeAngle_false]
      exact hinj ((hg h₀).trans (hτ₀ ▸ hi false)))
  let ϑ : ℝ → ℝ := fun s => θ s - j * (2 * Real.pi)
  have hϑ : ContinuousOn ϑ (Icc 0 1) := hθ.sub continuousOn_const
  have he' {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      arcPoint Q r (τ s) = place Q (strandPoint w (i false) (ϑ s)) := by
    rw [← hg hs, he s hs, ← hk, ← strandPoint_add, sub_add_cancel]
  have hϑ₀ : ϑ 0 = Real.pi / 4 := by simp only [ϑ, hj]; ring
  -- and ends at the upper edge
  obtain ⟨m, hm₁, hk₁⟩ := (strandPoint_eq_iff w (k := i false) (k' := i true) (θ := ϑ 1)
    (θ' := -(Real.pi / 4))).1 (by
      rw [strandPoint_of_abs_le w (i true) (by rw [abs_neg, abs_of_pos] <;> linarith),
        ← edgeAngle_true]
      exact hinj ((he' h₁).symm.trans (hτ₁ ▸ hi true)))
  have hup : StrictMonoOn ϑ (Icc 0 1) := by
    rcases hmono with h | h
    · exact fun a ha b hb hab => sub_lt_sub_right (h ha hb hab) _
    exfalso
    have hlt : ϑ 1 < ϑ 0 := sub_lt_sub_right (h h₀ h₁ one_pos) _
    have hm₀ : (m : ℝ) < 1 := by nlinarith
    have hm₀ : (m : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast hm₀)
    have key {α : ℝ} (hα : α ∈ Ioo (ϑ 1) (ϑ 0)) : ∃ s ∈ uIoo (t false) (t true),
        arcPoint Q r s = place Q (strandPoint w (i false) α) := by
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo' zero_le_one hϑ hα
      exact ⟨τ s, hτ' ▸ mem_image_of_mem _ hs, he' (Ioo_subset_Icc_self hs)⟩
    cases top
    · obtain ⟨s, hs, h⟩ := key (α := 2 / 3 * edgeAngle false) (by
        rw [hϑ₀, hm₁, edgeAngle_false]
        constructor <;> nlinarith)
      refine hout s hs (h.trans (congrArg (place Q) (strandPoint_of_abs_le w _ ?_)))
      rw [edgeAngle_false, abs_of_pos] <;> linarith
    · obtain ⟨s, hs, h⟩ := key (α := 2 / 3 * edgeAngle true + m * (2 * Real.pi)) (by
        rw [hϑ₀, hm₁, edgeAngle_true]
        constructor <;> nlinarith)
      rw [strandPoint_add, hk₁] at h
      refine hout s hs (h.trans (congrArg (place Q) (strandPoint_of_abs_le w _ ?_)))
      rw [edgeAngle_true, mul_neg, abs_neg, abs_of_pos] <;> linarith
  have hpos : 0 < m := by
    have hlt := hup h₀ h₁ one_pos
    rw [hϑ₀, hm₁] at hlt
    have : (0 : ℝ) < m := by nlinarith
    exact_mod_cast this
  lift m to ℕ using hpos.le
  have hm₂ : ϑ 1 = m * (2 * Real.pi) - Real.pi / 4 := by rw [hm₁]; push_cast; ring
  refine ⟨m, by exact_mod_cast hpos, by simpa using hk₁, fun s hs => ?_, fun α hα => ?_⟩
  · rw [← hτ] at hs
    obtain ⟨s, hs, rfl⟩ := hs
    exact ⟨ϑ s, ⟨hϑ₀ ▸ hup.monotoneOn h₀ hs hs.1, hm₂ ▸ hup.monotoneOn hs h₁ hs.2⟩, he' hs⟩
  · rw [← hm₂, ← hϑ₀] at hα
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo zero_le_one hϑ hα
    exact ⟨τ s, hτ' ▸ mem_image_of_mem _ hs, he' (Ioo_subset_Icc_self hs)⟩

variable (D : ClosedBraidDiagram Q)

/-- The box `c` takes the slot `i` on an edge of the page. -/
def Takes (top : Bool) (c : P.Box Q.components) (i : ℕ) : Prop :=
  ∃ j < boxWidth P top c, i = slotsBefore (boxWidth P top) D.boxes c + j

/-- Every box is on the page. -/
theorem mem_boxes (c) : some c ∈ D.boxes :=
  List.mem_of_getElem? (D.existsUnique_boxes c).choose_spec.1

/-- The slots of a box are slots of the page. -/
theorem slotsBefore_add_le (top : Bool) (c) :
    slotsBefore (boxWidth P top) D.boxes c + boxWidth P top c ≤ D.slots :=
  D.sum_width top ▸ DiagramPicture.slotsBefore_add_le _ (mem_boxes D c)

variable {D} in
/-- The slots of a box are numbers of strands. -/
theorem Takes.lt {top : Bool} {c : P.Box Q.components} {i : ℕ} (h : Takes D top c i) :
    i < D.slots := by
  obtain ⟨j, hj, rfl⟩ := h
  have := slotsBefore_add_le D top c
  omega

variable {D}

/-- Near an edge of the page the points over a slot of a coupon belong to the coupon. -/
theorem exists_coupon_eq {top : Bool} {c : Fin P.graph.coupons ⊕ Fin Q.components} {i : ℕ}
    (h : Takes D top (c.map .inl id) i) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : |u - level top| ≤ 1 / 3) : ∃ q ∈ box, Q.stabilised.graph.coupon (Q.coupon c) q =
      place Q (spacePoint D.slots i (Real.pi / 4 * (1 - 2 * u))) := by
  obtain ⟨j, hj, hi⟩ := h
  have hq : (portPlace (boxWidth P top (c.map .inl id)) j (1 / 2), u, (0 : ℝ)) ∈ box :=
    ⟨portPlace_slot_mem hj, hu, by norm_num⟩
  refine ⟨_, hq, (D.coupon_eq c _ hq).trans ?_⟩
  rw [drawnBox_slot hj hu', hi]
  rfl

/-- An arc meets no coupon between its ends. -/
theorem arcPoint_ne_coupon {r : Fin Q.stabilised.graph.arcs} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {top : Bool} {c : Fin P.graph.coupons ⊕ Fin Q.components} {i : ℕ}
    (h : Takes D top (c.map .inl id) i) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : |u - level top| ≤ 1 / 3) :
    arcPoint Q r s ≠ place Q (spacePoint D.slots i (Real.pi / 4 * (1 - 2 * u))) := fun he => by
  obtain ⟨q, hq, h⟩ := exists_coupon_eq h hu hu'
  obtain ⟨e, -, -, h⟩ := Q.stabilised.graph.arc_coupon r _ _ (mem_box_line (Ioo_subset_Icc_self hs))
    q hq (he.trans h.symm)
  cases e
  exacts [hs.1.ne' h, hs.2.ne h]

variable (D) in
/-- **An end of an arc that stands in a slot** is over this slot. -/
theorem arcPoint_level {r : Fin P.graph.arcs ⊕ Fin Q.components} {e top : Bool} {i : ℕ}
    (h : StandsIn Q D.boxes r e top i) :
    arcPoint Q (Q.arc r) (level e) = place Q (spacePoint D.slots i (edgeAngle top)) := by
  obtain ⟨c, j, h, rfl⟩ := h
  obtain ⟨hl, h⟩ := List.getElem?_eq_some_iff.1 h
  have hj : j < boxWidth P top (c.map .inl id) := hl.trans_eq (DiagramPicture.length_legs top c)
  have H := Q.stabilised.graph.arc_level (Q.coupon c) top ⟨j, hl⟩ (s := 1 / 2) (z := 0)
    (by norm_num) (by norm_num)
  rw [List.get_eq_getElem, h] at H
  have hjoint : joint (Q.stabilised.graph.legs (Q.coupon c) top).length j e top (1 / 2) 0 0 =
      (portPlace (boxWidth P top (c.map .inl id)) j (1 / 2), level top, 0) := by
    refine Eq.trans ?_ (congrArg (fun m => (portPlace m j (1 / 2), level top, (0 : ℝ)))
      (DiagramPicture.length_legs top c))
    rw [joint]
    split_ifs <;> norm_num
  rw [hjoint, D.coupon_eq c _ ⟨portPlace_slot_mem hj, RibbonGraph.level_mem _, by norm_num⟩,
    drawnBox_slot hj (by simp)] at H
  exact H

variable (D) in
/-- **An end of an arc on a coupon** is in a slot of the coupon. -/
theorem exists_slot_of_leg {r : Fin Q.stabilised.graph.arcs} {e top : Bool}
    {c : Fin P.graph.coupons ⊕ Fin Q.components}
    (h : (r, e) ∈ Q.stabilised.graph.legs (Q.coupon c) top) : ∃ i : Fin D.slots,
      Takes D top (c.map .inl id) i ∧
        arcPoint Q r (level e) = place Q (spacePoint D.slots (i : ℕ) (edgeAngle top)) := by
  obtain ⟨r, rfl⟩ := Q.arc.surjective r
  obtain ⟨j, h⟩ := List.mem_iff_getElem?.1 h
  have hj : Takes D top (c.map .inl id) _ :=
    ⟨j, (List.getElem?_eq_some_iff.1 h).1.trans_eq (DiagramPicture.length_legs top c), rfl⟩
  exact ⟨⟨_, hj.lt⟩, hj, arcPoint_level D ⟨c, j, h, rfl⟩⟩

variable (D) in
/-- A **piece** of the arc `r` between the edges of the page: from the time `t false` at the lower
edge to the time `t true` at the upper edge it follows the strands.  At one of these times at least
the arc ends at a coupon. -/
structure IsPiece (r : Fin Q.stabilised.graph.arcs) (t : Bool → ℝ) : Prop where
  mem : ∀ top, t top ∈ Icc (0 : ℝ) 1
  follows : ∀ s ∈ uIcc (t false) (t true), ∃ k θ,
    arcPoint Q r s = place Q (strandPoint D.word k θ)
  exists_end : ∀ top, ∃ (c : P.Box Q.components) (i : Fin D.slots), Takes D top c i ∧
    arcPoint Q r (t top) = place Q (spacePoint D.slots (i : ℕ) (edgeAngle top))
  exists_leg : ∃ top c e, t top = level e ∧ (r, e) ∈ Q.stabilised.graph.legs (Q.coupon c) top
  free : ∀ s ∈ uIoo (t false) (t true), ∀ (top) (c : P.Box Q.components) (i : Fin D.slots),
    Takes D top c i → arcPoint Q r s ≠ place Q (spacePoint D.slots (i : ℕ) (edgeAngle top))

variable (D) in
/-- A **run** of `m` turns from the slot `k`: the strand from the lower edge of a box to the upper
edge of a box, one of which at least is a coupon, with no box in between. -/
structure IsRun (k : Fin D.slots) (m : ℕ) : Prop where
  pos : 0 < m
  start : ∃ c, Takes D false c k
  finish : ∃ c, Takes D true c ((strandPerm D.word ^ m) k)
  exists_coupon : ∃ c : Fin P.graph.coupons ⊕ Fin Q.components, Takes D false (c.map .inl id) k ∨
    Takes D true (c.map .inl id) ((strandPerm D.word ^ m) k)
  free : ∀ j, 0 < j → j < m → ∀ top c, ¬ Takes D top c ((strandPerm D.word ^ j) k)

/-- The points over the edges of a page differ. -/
theorem eq_of_place_edge {i i' : Fin D.slots} {top top' : Bool}
    (h : place Q (spacePoint D.slots (i : ℕ) (edgeAngle top)) =
      place Q (spacePoint D.slots (i' : ℕ) (edgeAngle top'))) : i = i' ∧ top = top' := by
  have hpi := Real.pi_pos
  have hre (i : Fin D.slots) : ((i : ℕ) : ℂ).re < D.slots := by
    rw [Complex.natCast_re]
    exact_mod_cast i.2
  obtain ⟨h₁, j, h₂⟩ := FieldTheoryResults.SurgeryHQFT.eq_of_spacePoint_eq (hre i).le (hre i')
    ((isEmbedding_place Q).injective h)
  refine ⟨Fin.ext (by exact_mod_cast h₁), ?_⟩
  by_contra hne
  obtain rfl : top' = !top := by cases top <;> cases top' <;> simp_all
  have hj : (j : ℝ) * 4 = 1 ∨ (j : ℝ) * 4 = -1 := by
    cases top
    · rw [Bool.not_false, edgeAngle_false, edgeAngle_true] at h₂
      exact .inl (mul_left_cancel₀ hpi.ne' (by linarith))
    · rw [Bool.not_true, edgeAngle_false, edgeAngle_true] at h₂
      exact .inr (mul_left_cancel₀ hpi.ne' (by linarith))
  have hj : j * 4 = 1 ∨ j * 4 = -1 := by exact_mod_cast hj
  omega

/-- **Every piece is a run** and covers the strand on its way. -/
theorem IsPiece.exists_run {r : Fin Q.stabilised.graph.arcs} {t : Bool → ℝ} (h : IsPiece D r t) :
    ∃ k m, IsRun D k m ∧
      (∀ s ∈ uIcc (t false) (t true), ∃ θ ∈ Icc (Real.pi / 4) (m * (2 * Real.pi) - Real.pi / 4),
        arcPoint Q r s = place Q (strandPoint D.word k θ)) ∧
      ∀ θ ∈ Icc (Real.pi / 4) (m * (2 * Real.pi) - Real.pi / 4), ∃ s ∈ uIcc (t false) (t true),
        arcPoint Q r s = place Q (strandPoint D.word k θ) := by
  have hpi := Real.pi_pos
  choose c i hi he using h.exists_end
  obtain ⟨top, c', e, hte, hl⟩ := h.exists_leg
  have hne : t false ≠ t true := fun hne => by
    have := (he false).symm.trans ((congrArg (arcPoint Q r) hne).trans (he true))
    exact Bool.false_ne_true (eq_of_place_edge this).2
  have hsub : uIoo (t false) (t true) ⊆ Ioo 0 1 :=
    Ioo_subset_Ioo (le_inf (h.mem false).1 (h.mem true).1) (sup_le (h.mem false).2 (h.mem true).2)
  -- the coupon at one end
  have hc : Takes D top (c'.map .inl id) (i top) := by
    obtain ⟨i', hi', he'⟩ := exists_slot_of_leg D hl
    rw [← hte, he] at he'
    exact (eq_of_place_edge he').1 ▸ hi'
  obtain ⟨m, hm, hk, h₁, h₂⟩ := exists_run_of_follows h.mem hne h.follows he (top := top)
    fun s hs => by
      have hα : 2 / 3 * edgeAngle top =
          Real.pi / 4 * (1 - 2 * (1 / 6 + 2 / 3 * level top)) := by
        rw [edgeAngle]
        ring
      rw [hα]
      exact arcPoint_ne_coupon (hsub hs) hc (by cases top <;> norm_num [level])
        (by cases top <;> norm_num [level, abs_le])
  refine ⟨i false, m, ⟨hm, ⟨_, hi false⟩, ⟨_, hk ▸ hi true⟩, ⟨c', ?_⟩, fun j hj hjm top c hT => ?_⟩,
    h₁, fun θ hθ => ?_⟩
  · cases top
    exacts [.inl hc, .inr (hk ▸ hc)]
  · have hj : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hjm
    obtain ⟨ha₁, ha₂⟩ := abs_le.1 (abs_edgeAngle top).le
    obtain ⟨s, hs, h⟩ := h₂ (edgeAngle top + (j : ℤ) * (2 * Real.pi)) (by
      push_cast
      constructor <;> nlinarith)
    rw [strandPoint_add, zpow_natCast, strandPoint_of_abs_le _ _ (abs_edgeAngle_le top)] at h
    exact ‹IsPiece D r t›.free s hs top c _ hT h
  · have hend (top) : arcPoint Q r (t top) =
        place Q (strandPoint D.word (i top) (edgeAngle top)) := by
      rw [he, strandPoint_of_abs_le _ _ (abs_edgeAngle_le top)]
    rcases hθ.1.eq_or_lt with rfl | hθ₀
    · exact ⟨t false, left_mem_uIcc, by rw [hend, edgeAngle_false]⟩
    rcases hθ.2.eq_or_lt with rfl | hθ₁
    · refine ⟨t true, right_mem_uIcc, ?_⟩
      rw [hend, edgeAngle_true, ← hk, ← zpow_natCast, ← strandPoint_add]
      congr 2
      push_cast
      ring
    · obtain ⟨s, hs, h⟩ := h₂ θ ⟨hθ₀, hθ₁⟩
      exact ⟨s, uIoo_subset_uIcc_self hs, h⟩

end Supplements.GraphHQFT

end
