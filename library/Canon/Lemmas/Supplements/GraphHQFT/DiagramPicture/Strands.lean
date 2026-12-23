/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.SurgeryPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.FurtherTheory.GraphHQFT.Drawn.Strand
import Canon.Lemmas.FurtherTheory.GraphHQFT.SurgeredSpace

/-!
# The strands of a diagram

A diagram of a surgery presentation is the closure of a braid that passes a page.  Away from the
page, the link and the graph consist of the strands of the braid, each of them as a whole.

## Main definitions

* `Supplements.DiagramPicture.spaceGraph`: the points of space on the link and the graph.

## Main results

* `Supplements.DiagramPicture.mem_spaceGraph_cases`: they lie on strands or flat on the page.
* `Supplements.DiagramPicture.spacePoint_mem_iff`: away from the page they are the strands.
-/

open Set Filter Topology FurtherTheory.GraphHQFT RibbonGraphB
open Braid.ClosedBraid (cyl)
open FieldTheoryResults.SurgeryHQFT (box spacePoint drawnPoint drawnArc drawnAngle)
open scoped Manifold Real

universe v'

noncomputable section

namespace Supplements.DiagramPicture

/-! ### The angle of a point of space -/

/-- The angle of a point of space about the axis, between `0` and `2 * π`. -/
def axisAngle (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Complex.arg (-(p 0 + p 1 * Complex.I)) + π

theorem neg_cyl (r : ℝ × ℝ) (θ : ℝ) : -((cyl r θ 0 : ℝ) + (cyl r θ 1 : ℝ) * Complex.I) =
    r.1 * (Complex.cos (θ - π : ℝ) + Complex.sin (θ - π : ℝ) * Complex.I) := by
  simp [cyl, Complex.cos_sub_pi, Complex.sin_sub_pi]
  ring

theorem axisAngle_cyl {r : ℝ × ℝ} (hr : 0 < r.1) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) :
    axisAngle (cyl r θ) = θ := by
  rw [axisAngle, neg_cyl, Complex.arg_mul_cos_add_sin_mul_I hr
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, sub_add_cancel]

theorem continuousAt_axisAngle {r : ℝ × ℝ} (hr : 0 < r.1) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) :
    ContinuousAt axisAngle (cyl r θ) := by
  refine (ContinuousAt.comp (f := fun p : EuclideanSpace ℝ (Fin 3) =>
    -((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)) (Complex.continuousAt_arg ?_) (by fun_prop)).add_const _
  rw [neg_cyl, Complex.mem_slitPlane_iff_arg, Complex.arg_mul_cos_add_sin_mul_I hr
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
  exact ⟨by linarith [hθ.2], mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
    (Complex.exp_mul_I _ ▸ Complex.exp_ne_zero _)⟩

/-- A point of space is given by its distance from the axis, its height and its angle. -/
theorem cyl_axisAngle (p : EuclideanSpace ℝ (Fin 3)) :
    cyl (‖(p 0 + p 1 * Complex.I : ℂ)‖, p 2) (axisAngle p) = p := by
  have h := Complex.norm_mul_cos_arg (-(p 0 + p 1 * Complex.I : ℂ))
  have h' := Complex.norm_mul_sin_arg (-(p 0 + p 1 * Complex.I : ℂ))
  rw [norm_neg] at h h'
  ext i
  fin_cases i
  · simpa [cyl, axisAngle, Real.cos_add_pi, neg_eq_iff_eq_neg] using h
  · simpa [cyl, axisAngle, Real.sin_add_pi, neg_eq_iff_eq_neg] using h'
  · rfl

theorem axisAngle_spacePoint {n : ℕ} {z : ℂ} (hz : z.re < n) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) :
    axisAngle (spacePoint n z θ) = θ :=
  axisAngle_cyl (by simpa [Braid.ClosedBraid.pagePos] using hz) hθ

/-! ### The boxes of a page -/

section Page

variable {κ : Type*} [DecidableEq κ] (w : κ → ℕ) {page : List (Option κ)} {c : κ}

theorem exists_leftBoxes_append : ∀ {page : List (Option κ)}, some c ∈ page →
    ∃ l, page = leftBoxes page c ++ some c :: l
  | b :: r, h => by
    by_cases hb : b = some c
    · exact ⟨r, by simp [leftBoxes, hb]⟩
    · obtain ⟨l, hl⟩ := exists_leftBoxes_append ((List.mem_cons.1 h).resolve_left (Ne.symm hb))
      refine ⟨l, ?_⟩
      rw [leftBoxes, List.takeWhile_cons_of_pos (by simpa using hb), List.cons_append]
      exact congrArg _ hl

theorem slotsBefore_add_le (h : some c ∈ page) :
    slotsBefore w page c + w c ≤ (page.map fun a => a.elim 1 w).sum := by
  obtain ⟨l, hl⟩ := exists_leftBoxes_append h
  conv_rhs => rw [hl]
  simp [slotsBefore, ← add_assoc]

theorem boxEdge_lt (h : some c ∈ page) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    boxEdge w page c s < (page.map fun a => a.elim 1 w).sum := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.2 (slotsBefore_add_le w h))
  obtain ⟨l, hl⟩ := exists_leftBoxes_append h
  have hL : (leftBoxes page c).length + 1 ≤ page.length := by
    have := congrArg List.length hl
    simp only [List.length_append, List.length_cons] at this
    omega
  have hL : ((leftBoxes page c).length : ℝ) + 1 ≤ page.length := by exact_mod_cast hL
  have h₀ := (leftBoxes page c).length.cast_nonneg (α := ℝ)
  rw [boxEdge, Nat.cast_add, add_lt_add_iff_left]
  cases w c with
  | zero =>
    rw [Nat.cast_zero, sub_lt_iff_lt_add, zero_add, div_lt_iff₀ (by linarith)]
    linarith [hs.2]
  | succ r =>
    push_cast
    nlinarith [hs.2, r.cast_nonneg (α := ℝ)]

end Page

/-! ### The link and the graph in space -/

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} (Q : SurgeryPresentation P)

/-- The points of space on the link and the graph of a surgery presentation. -/
def spaceGraph : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | Q.ofSphere (Knot.stereoInv p) ∈ Q.stabilised.graph.support}

variable {Q}

theorem injective_ofSphere : Function.Injective fun p => Q.ofSphere (Knot.stereoInv p) :=
  Q.ofSphere.injective.comp Knot.stereoInv_injective

theorem isClosed_spaceGraph : IsClosed (spaceGraph Q) :=
  (RibbonGraph.isClosed_support _).preimage (Q.ofSphere.continuous.comp Knot.continuous_stereoInv)

/-- In a manifold without boundary all ends of arcs are on coupons. -/
theorem exists_mem_legs {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    (hW : (𝓡∂ (2 + 1)).boundary W.W = ∅) (r : Fin Γ.arcs) (e : Bool) :
    ∃ c top, (r, e) ∈ Γ.legs c top := by
  by_contra! h
  obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_arc r
  have hl := RibbonGraph.level_mem e
  exact hW.subset ((H (1 / 2, level e, 0)
    ⟨hU ⟨by norm_num, hl, by norm_num⟩, fun _ => hl.1, fun _ => hl.2⟩).2.1.2 ⟨e, h, rfl⟩)

/-- All ends of the arcs of a presented graph are on coupons. -/
theorem exists_mem_legs_graph (Q : SurgeryPresentation P) (r : Fin P.graph.arcs) (e : Bool) :
    ∃ c top, (r, e) ∈ P.graph.legs c top :=
  exists_mem_legs _ (boundary_eq_empty_of_isSurgeryMap Q.isSurgeryMap) r e

/-- All ends of the arcs of the link and the graph are on coupons. -/
theorem exists_mem_legs_stabilised (r : Fin Q.stabilised.graph.arcs) (e : Bool) :
    ∃ c top, (r, e) ∈ Q.stabilised.graph.legs c top := by
  obtain ⟨r | i, rfl⟩ := Q.arc.surjective r
  · obtain ⟨c, top, h⟩ := exists_mem_legs_graph Q r e
    exact ⟨Q.coupon (.inl c), top, by rw [Q.legs_eq]; exact List.mem_map.2 ⟨_, h, rfl⟩⟩
  · exact ⟨Q.coupon (.inr i), !e, by simp [Q.legs_link]⟩

/-- A base of a coupon has a slot for each of its arcs. -/
theorem length_legs (top : Bool) (c : Fin P.graph.coupons ⊕ Fin Q.components) :
    (Q.stabilised.graph.legs (Q.coupon c) top).length = boxWidth P top (c.map .inl id) := by
  rcases c with c | i
  · rw [Q.legs_eq, List.length_map]
    rfl
  · rw [Q.legs_link]
    rfl

/-- An end of an arc of the presented graph that stands in a slot is on a coupon of this graph. -/
theorem exists_leg_of_standsIn {boxes : List (Option (P.Box Q.components))}
    {r : Fin P.graph.arcs} {e top : Bool} {i : ℕ} (h : StandsIn Q boxes (.inl r) e top i) :
    ∃ c j, (P.graph.legs c top)[j]? = some (r, e) ∧
      i = slotsBefore (boxWidth P top) boxes (.inl (.inl c)) + j := by
  obtain ⟨c | c, j, h, rfl⟩ := h
  · rw [Q.legs_eq, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨⟨r', e'⟩, h, he⟩ := h
    obtain ⟨he, rfl⟩ := Prod.ext_iff.1 he
    obtain rfl : r' = r := Sum.inl_injective (Q.arc.injective he)
    exact ⟨c, j, h, rfl⟩
  · have h := List.mem_of_getElem? h
    rw [Q.legs_link, List.mem_singleton] at h
    exact (Sum.inl_ne_inr (Q.arc.injective (congrArg Prod.fst h))).elim

/-- An end of an arc on a base of a coupon stands in a slot of a page that has all boxes. -/
theorem exists_standsIn_of_mem {boxes : List (Option (P.Box Q.components))} {n : ℕ}
    (hb : ∀ c, ∃! i : ℕ, boxes[i]? = some (some c))
    (hn : ∀ top, (boxes.map fun a => a.elim 1 (boxWidth P top)).sum = n)
    {r : Fin P.graph.arcs ⊕ Fin Q.components} {e top : Bool} {c : Fin Q.stabilised.graph.coupons}
    (h : (Q.arc r, e) ∈ Q.stabilised.graph.legs c top) :
    ∃ i : Fin n, StandsIn Q boxes r e top i := by
  obtain ⟨c, rfl⟩ := Q.coupon.surjective c
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
  have hl := (List.getElem?_eq_some_iff.1 hj).1
  have hs := slotsBefore_add_le (boxWidth P top)
    (List.mem_of_getElem? (hb (c.map .inl id)).choose_spec.1)
  rw [length_legs] at hl
  rw [hn] at hs
  exact ⟨⟨_, by omega⟩, c, j, hj, rfl⟩

/-- **Both ends of every arc stand in slots** of a page that has all boxes. -/
theorem exists_standsIn {boxes : List (Option (P.Box Q.components))} {n : ℕ}
    (hb : ∀ c, ∃! i : ℕ, boxes[i]? = some (some c))
    (hn : ∀ top, (boxes.map fun a => a.elim 1 (boxWidth P top)).sum = n) (r) (e : Bool) :
    ∃ (top : Bool) (i : Fin n), StandsIn Q boxes r e top i :=
  let ⟨_, top, h⟩ := exists_mem_legs_stabilised (Q.arc r) e
  ⟨top, exists_standsIn_of_mem hb hn h⟩

variable (D : ClosedBraidDiagram Q)

/-- An end of an arc of the presented graph stands in a slot. -/
theorem exists_standsIn_of_leg {r : Fin P.graph.arcs} {e top : Bool} {c : Fin P.graph.coupons}
    (h : (r, e) ∈ P.graph.legs c top) : ∃ i : Fin D.slots, StandsIn Q D.boxes (.inl r) e top i :=
  exists_standsIn_of_mem D.existsUnique_boxes D.sum_width (c := Q.coupon (.inl c))
    (by rw [Q.legs_eq]; exact List.mem_map.2 ⟨_, h, rfl⟩)

/-- An arc from a bottom base to a top base, or of the link, follows one strand. -/
theorem exists_drawnArc {r : Fin P.graph.arcs ⊕ Fin Q.components}
    (h : ∀ r', r = .inl r' → ∀ e, ∃ c, (r', e) ∈ P.graph.legs c !e) : ∃ i t, ∀ q ∈ box,
      Q.stabilised.graph.arc (Q.arc r) q = Q.ofSphere (Knot.stereoInv (drawnArc D.word i t q)) := by
  have hl (e : Bool) : ∃ i : Fin D.slots, StandsIn Q D.boxes r e (!e) i := by
    rcases r with r | c
    · exact exists_standsIn_of_leg D (h r rfl e).choose_spec
    · exact exists_standsIn_of_mem D.existsUnique_boxes D.sum_width (c := Q.coupon (.inr c))
        (by simp [Q.legs_link])
  obtain ⟨i, hi⟩ := hl true
  obtain ⟨j, hj⟩ := hl false
  obtain ⟨t, -, h⟩ := D.arc_eq r i j hi hj
  exact ⟨i, t, h⟩

/-- An arc from a top base to a bottom base follows one strand backwards. -/
theorem exists_drawnArc_up {r : Fin P.graph.arcs} (h : ∀ e, ∃ c, (r, e) ∈ P.graph.legs c e) :
    ∃ i t, ∀ q ∈ box, Q.stabilised.graph.arc (Q.arc (.inl r)) (1 - q.1, 1 - q.2.1, q.2.2) =
      Q.ofSphere (Knot.stereoInv (drawnArc D.word i t q)) := by
  obtain ⟨i, hi⟩ := exists_standsIn_of_leg D (h false).choose_spec
  obtain ⟨j, hj⟩ := exists_standsIn_of_leg D (h true).choose_spec
  obtain ⟨t, -, h⟩ := D.arc_eq_up _ i j hi hj
  exact ⟨i, t, h⟩

/-- Both ends of an arc that turns stand in slots of the same edge of the page. -/
theorem exists_standsIn_turn (a : P.graph.Turn) : ∃ i : Bool → Fin D.slots,
    ∀ e, StandsIn Q D.boxes (.inl a.1.1) e a.1.2 (i e) :=
  Classical.axiomOfChoice fun e => exists_standsIn_of_leg D (a.2 e).choose_spec

/-- A point of space moved along the framing of a picture. -/
def lifted (p : EuclideanSpace ℝ (Fin 3)) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, p 2 + z / 8]

theorem lifted_zero (p : EuclideanSpace ℝ (Fin 3)) : lifted p 0 = p := by
  ext i
  fin_cases i <;> simp [lifted]

theorem spacePoint_sub_mul_I (n : ℕ) (p : ℂ) (z θ : ℝ) :
    spacePoint n (p - (z / 8 : ℝ) * Complex.I) θ = lifted (spacePoint n p θ) z := by
  ext i
  fin_cases i <;> simp [lifted, spacePoint, cyl, Braid.ClosedBraid.pagePos, neg_add_eq_sub]

/-- A point of a box on the page lies flat, and the box is thickened along the third coordinate. -/
theorem exists_drawnBox_eq (c : P.Box Q.components) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ a : ℝ, a < D.slots ∧ ∃ θ : ℝ, |θ| ≤ π / 4 ∧
      ∀ z, drawnBox D.boxes c D.slots (boxWidth P) (s, t, z) =
        lifted (spacePoint D.slots a θ) z := by
  have hc : some c ∈ D.boxes := by
    obtain ⟨i, hi, -⟩ := D.existsUnique_boxes c
    exact List.mem_of_getElem? hi
  have hl (top : Bool) : boxEdge (boxWidth P top) D.boxes c s ∈ Iio (D.slots : ℝ) := by
    have := boxEdge_lt (boxWidth P top) hc hs
    rwa [D.sum_width] at this
  refine ⟨AffineMap.lineMap (boxEdge (boxWidth P false) D.boxes c s)
    (boxEdge (boxWidth P true) D.boxes c s) (Real.smoothTransition (3 * t - 1)),
    (convex_Iio (D.slots : ℝ)).lineMap_mem (hl false) (hl true)
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    π / 4 * (1 - 2 * t), ?_, fun z => spacePoint_sub_mul_I _ _ _ _⟩
  rw [abs_mul, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)

/-- A point on a coupon lies flat on the page. -/
theorem exists_coupon_eq (c : Fin Q.stabilised.graph.coupons) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ a : ℝ, a < D.slots ∧ ∃ θ : ℝ, |θ| ≤ π / 4 ∧
      ∀ z ∈ Icc (-1 : ℝ) 1, Q.stabilised.graph.coupon c (s, t, z) =
        Q.ofSphere (Knot.stereoInv (lifted (spacePoint D.slots a θ) z)) := by
  obtain ⟨c, rfl⟩ := Q.coupon.surjective c
  obtain ⟨a, ha, θ, hθ, h⟩ := exists_drawnBox_eq D (c.map .inl id) hs ht
  exact ⟨a, ha, θ, hθ, fun z hz => (D.coupon_eq c _ ⟨hs, ht, hz⟩).trans (by rw [h])⟩

/-- A point on the middle line of an arc is on a strand or flat on the page. -/
theorem exists_arc_eq (r : Fin Q.stabilised.graph.arcs) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ p, (∀ z ∈ Icc (-1 : ℝ) 1, Q.stabilised.graph.arc r (1 / 2, t, z) =
        Q.ofSphere (Knot.stereoInv (lifted p z))) ∧
      ((∃ i θ, p = spacePoint D.slots (drawnPoint D.word i θ) θ) ∨
        ∃ a : ℝ, a < D.slots ∧ ∃ θ : ℝ, |θ| ≤ π / 4 ∧ p = spacePoint D.slots a θ) := by
  have hq {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : ((1 / 2, t, z) : ℝ × ℝ × ℝ) ∈ box :=
    ⟨by norm_num, ht, hz⟩
  have ha (i m) (t z : ℝ) : drawnArc D.word i m (1 / 2, t, z) =
      lifted (spacePoint D.slots (drawnPoint D.word i (drawnAngle m (1 - t)))
        (drawnAngle m (1 - t))) z := by
    rw [drawnArc, spacePoint_sub_mul_I, sub_self, zero_div, Complex.ofReal_zero, add_zero]
  obtain ⟨r, rfl⟩ := Q.arc.surjective r
  by_cases h : ∀ r', r = .inl r' → ∀ e, ∃ c, (r', e) ∈ P.graph.legs c !e
  · obtain ⟨i, m, h⟩ := exists_drawnArc D h
    exact ⟨_, fun z hz => (h _ (hq hz)).trans (by rw [ha]), .inl ⟨i, _, rfl⟩⟩
  push Not at h
  obtain ⟨r, rfl, e, h⟩ := h
  obtain ⟨c, top, hc⟩ := exists_mem_legs_graph Q r e
  obtain ⟨c', top', hc'⟩ := exists_mem_legs_graph Q r (!e)
  obtain rfl : top = e := by
    by_contra he
    exact h c (by rwa [← Bool.eq_not_of_ne he])
  by_cases ht' : top' = top
  · subst ht'
    obtain ⟨i, hi⟩ := exists_standsIn_turn D ⟨(r, top'), fun e => by
      by_cases he : e = top'
      · exact ⟨c, he ▸ hc⟩
      · exact ⟨c', Bool.eq_not_of_ne he ▸ hc'⟩⟩
    obtain ⟨τ, hτ, H⟩ := D.turn_eq _ i hi
    obtain ⟨p, h₀, h₁, h₂⟩ := H t ht
    have hs : ∀ e, t ∈ uIcc (level e) (τ e) → ∃ i θ, ∀ z,
        p z = lifted (spacePoint D.slots (drawnPoint D.word i θ) θ) z :=
      fun e he => by
        obtain ⟨θ, rfl⟩ := h₁ e he
        exact ⟨i e, θ, fun z => spacePoint_sub_mul_I _ _ _ _⟩
    rcases le_total t (τ false : ℝ) with h₃ | h₃
    · obtain ⟨i, θ, h⟩ := hs false (mem_uIcc.2 (.inl ⟨ht.1, h₃⟩))
      exact ⟨_, fun z hz => (h₀ z hz).trans (by rw [h]), .inl ⟨i, θ, rfl⟩⟩
    rcases le_total (τ true : ℝ) t with h₄ | h₄
    · obtain ⟨i, θ, h⟩ := hs true (mem_uIcc.2 (.inr ⟨h₄, ht.2⟩))
      exact ⟨_, fun z hz => (h₀ z hz).trans (by rw [h]), .inl ⟨i, θ, rfl⟩⟩
    obtain ⟨s, hs', u, hu, -, rfl⟩ := h₂ ⟨h₃, h₄⟩
    obtain ⟨a, ha, θ, hθ, h⟩ := exists_drawnBox_eq D _ hs' hu
    exact ⟨_, fun z hz => (h₀ z hz).trans (congrArg (fun p => Q.ofSphere (Knot.stereoInv p)) (h z)),
      .inr ⟨a, ha, θ, hθ, rfl⟩⟩
  · obtain ⟨i, m, h⟩ := exists_drawnArc_up D (r := r) fun e => by
      by_cases he : e = top
      · exact ⟨c, he ▸ hc⟩
      · rw [Bool.eq_not_of_ne ht'] at hc'
        exact ⟨c', Bool.eq_not_of_ne he ▸ hc'⟩
    refine ⟨_, fun z hz => ?_, .inl ⟨i, drawnAngle m (1 - (1 - t)), rfl⟩⟩
    have := h (1 / 2, 1 - t, z) ⟨by norm_num, ⟨by linarith [ht.2], by linarith [ht.1]⟩, hz⟩
    rw [ha] at this
    convert this using 2
    norm_num

include D in
/-- **The framing is that of the plane**: the arcs and coupons are thickened along the third
coordinate. -/
theorem exists_thick_eq (e : Q.stabilised.graph.Stratum) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ p, ∀ z ∈ Icc (-1 : ℝ) 1, Q.stabilised.graph.thick e (1 / 2, t, z) =
      Q.ofSphere (Knot.stereoInv (lifted p z)) := by
  rcases e with r | c
  · obtain ⟨p, h, -⟩ := exists_arc_eq D r ht
    exact ⟨p, h⟩
  · obtain ⟨a, -, θ, -, h⟩ := exists_coupon_eq D c (s := 1 / 2) (by norm_num) ht
    exact ⟨_, h⟩

/-- A point of the link and the graph is on a strand or flat on the page. -/
theorem mem_spaceGraph_cases {p : EuclideanSpace ℝ (Fin 3)} (h : p ∈ spaceGraph Q) :
    (∃ i θ, p = spacePoint D.slots (drawnPoint D.word i θ) θ) ∨
      ∃ a : ℝ, a < D.slots ∧ ∃ θ : ℝ, |θ| ≤ π / 4 ∧ p = spacePoint D.slots a θ := by
  rcases h with h | h <;> simp only [mem_iUnion, mem_image] at h <;>
    obtain ⟨e, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, h⟩ := h
  · obtain ⟨a, ha, θ, hθ, h'⟩ := exists_coupon_eq D e hs ht
    have := injective_ofSphere (h.symm.trans (h' 0 (by norm_num)))
    exact .inr ⟨a, ha, θ, hθ, this.trans (lifted_zero _)⟩
  · obtain rfl : s = 1 / 2 := hs
    obtain ⟨p', h', H⟩ := exists_arc_eq D e ht
    have := injective_ofSphere (h.symm.trans (h' 0 (by norm_num)))
    rw [lifted_zero] at this
    rwa [this]

theorem mem_turn {θ : ℝ} (hθ : θ ∈ Ioo (π / 4) (7 * π / 4)) : θ ∈ Ioo 0 (2 * π) :=
  ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩

theorem drawnPoint_re_lt {n : ℕ} (w : List (Fin (n - 1) × Bool)) (i : Fin n) (θ : ℝ) :
    (drawnPoint w i θ).re < n := by
  linarith [(FieldTheoryResults.SurgeryHQFT.Exact.drawnPoint_re_mem w i θ).2]

/-- Angles away from the page. -/
theorem not_abs_le {θ θ' : ℝ} (hθ : θ ∈ Ioo (π / 4) (7 * π / 4)) {j : ℤ}
    (h : θ' = θ + j * (2 * π)) : ¬ |θ'| ≤ π / 4 := fun hθ' => by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hθ'
  have hp := Real.pi_pos
  have hj₀ : (-1 : ℝ) < j := by
    by_contra! hj
    nlinarith [hθ.2]
  have hj₁ : (j : ℝ) < 0 := by
    by_contra! hj
    nlinarith [hθ.1]
  have hj₀ : -1 < j := by exact_mod_cast hj₀
  have hj₁ : j < 0 := by exact_mod_cast hj₁
  omega

variable {z : ℂ} {θ : ℝ} (hz : z.re < D.slots) (hθ : θ ∈ Ioo (π / 4) (7 * π / 4))
include hz hθ

/-- Away from the page a point of the link and the graph is on a strand. -/
theorem exists_strand (h : spacePoint D.slots z θ ∈ spaceGraph Q) :
    ∃ i, z = drawnPoint D.word i θ := by
  rcases mem_spaceGraph_cases D h with ⟨i, θ', h⟩ | ⟨a, ha, θ', hθ', h⟩
  · obtain ⟨rfl, j, rfl⟩ := FieldTheoryResults.SurgeryHQFT.eq_of_spacePoint_eq
      ((FieldTheoryResults.SurgeryHQFT.Exact.drawnPoint_re_mem _ _ _).2.trans (by linarith)) hz h.symm
    exact ⟨_, FieldTheoryResults.SurgeryHQFT.Exact.drawnPoint_add_int_mul _ _ _ _⟩
  · obtain ⟨-, j, hj⟩ := FieldTheoryResults.SurgeryHQFT.eq_of_spacePoint_eq (by simpa using ha.le) hz h.symm
    exact absurd hθ' (not_abs_le hθ hj)

/-- Away from the page a point of the link and the graph is in an arc. -/
theorem exists_arc (h : spacePoint D.slots z θ ∈ spaceGraph Q) : ∃ r, ∃ t ∈ Ioo (0 : ℝ) 1,
    Q.stabilised.graph.arc r (1 / 2, t, 0) =
      Q.ofSphere (Knot.stereoInv (spacePoint D.slots z θ)) := by
  have hc (c) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) (h₀ : q.2.2 = 0) : Q.stabilised.graph.coupon c q ≠
      Q.ofSphere (Knot.stereoInv (spacePoint D.slots z θ)) := fun h => by
    obtain ⟨s, t, z'⟩ := q
    obtain rfl : z' = 0 := h₀
    obtain ⟨a, ha, θ', hθ', h'⟩ := exists_coupon_eq D c hq.1 hq.2.1
    have := injective_ofSphere ((h' 0 (by norm_num)).symm.trans h)
    rw [lifted_zero] at this
    obtain ⟨-, j, hj⟩ := FieldTheoryResults.SurgeryHQFT.eq_of_spacePoint_eq (by simpa using ha.le) hz this
    exact not_abs_le hθ hj hθ'
  rcases h with h | h <;> simp only [mem_iUnion, mem_image] at h <;>
    obtain ⟨e, ⟨s, t, z'⟩, ⟨hs, ht, rfl : z' = 0⟩, h⟩ := h
  · exact absurd h (hc e ⟨hs, ht, by norm_num⟩ rfl)
  · obtain rfl : s = 1 / 2 := hs
    refine ⟨e, t, ?_, h⟩
    by_contra ht'
    obtain ⟨a, rfl⟩ : ∃ a, t = level a := by
      rcases ht.1.eq_or_lt with h₀ | h₀
      · exact ⟨false, h₀.symm⟩
      · exact ⟨true, ht.2.antisymm (not_lt.1 fun h₁ => ht' ⟨h₀, h₁⟩)⟩
    obtain ⟨c, top, hm⟩ := exists_mem_legs_stabilised e a
    obtain ⟨i, hi⟩ := List.get_of_mem hm
    have := Q.stabilised.graph.arc_level c top i (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
    rw [hi] at this
    refine hc c (RibbonGraph.joint_mem i _ top (by norm_num) (by norm_num)) ?_ (this.symm.trans h)
    unfold joint
    split_ifs <;> rfl

omit hz hθ in
/-- A strand runs continuously. -/
theorem continuous_strand (i : Fin D.slots) :
    Continuous fun θ => spacePoint D.slots (drawnPoint D.word i θ) θ := by
  have h := (FieldTheoryResults.SurgeryHQFT.Exact.contDiff_drawnPoint D.word i).continuous
  simp only [spacePoint, cyl, Braid.ClosedBraid.pagePos]
  fun_prop

omit hz in
/-- Near a point of a strand, the link and the graph lie on this strand. -/
theorem eventually_eq_strand (i : Fin D.slots) :
    ∀ᶠ p in 𝓝 (spacePoint D.slots (drawnPoint D.word i θ) θ), ContinuousAt axisAngle p ∧
      (p ∈ spaceGraph Q → p = spacePoint D.slots (drawnPoint D.word i (axisAngle p))
        (axisAngle p)) := by
  have hpi := Real.pi_pos
  have hn := drawnPoint_re_lt D.word i θ
  set p₀ := spacePoint D.slots (drawnPoint D.word i θ) θ with hp₀
  have e : axisAngle p₀ = θ := axisAngle_spacePoint hn (mem_turn hθ)
  have ha : ContinuousAt axisAngle p₀ := continuousAt_axisAngle
    (by simpa [Braid.ClosedBraid.pagePos] using hn) (mem_turn hθ)
  let f (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
    ((D.slots - ‖(p 0 + p 1 * Complex.I : ℂ)‖ : ℝ) : ℂ) - (p 2 : ℝ) * Complex.I
  have hf : Continuous f := by fun_prop
  have hf' (p : EuclideanSpace ℝ (Fin 3)) : p = spacePoint D.slots (f p) (axisAngle p) := by
    conv_lhs => rw [← cyl_axisAngle p]
    simp [spacePoint, Braid.ClosedBraid.pagePos, f]
  have hd : Continuous fun p : EuclideanSpace ℝ (Fin 3) => ‖(p 0 + p 1 * Complex.I : ℂ)‖ := by
    fun_prop
  have h₀ : f p₀ = drawnPoint D.word i θ := by
    have h := (hf' p₀).symm.trans hp₀
    exact (FieldTheoryResults.SurgeryHQFT.eq_of_spacePoint_eq (by simp [f]) hn h).1
  have hpos : 0 < ‖(p₀ 0 + p₀ 1 * Complex.I : ℂ)‖ := by
    have := congrArg Complex.re h₀
    simp [f] at this
    linarith
  have hlt : ContinuousAt (fun p => ‖f p - drawnPoint D.word i (axisAngle p)‖) p₀ :=
    (hf.continuousAt.sub ((FieldTheoryResults.SurgeryHQFT.Exact.contDiff_drawnPoint
      D.word i).continuous.continuousAt.comp ha)).norm
  filter_upwards [ha.eventually (e.symm ▸ Ioo_mem_nhds hθ.1 hθ.2),
    hd.continuousAt.eventually (lt_mem_nhds hpos),
    hlt.eventually (gt_mem_nhds (show _ < (1 : ℝ) by simp [e, h₀]))] with p h₁ h₂ h₃
  refine ⟨?_, fun hp => ?_⟩
  · rw [← cyl_axisAngle p]
    exact continuousAt_axisAngle h₂ (mem_turn h₁)
  · rw [hf' p] at hp
    obtain ⟨j, hj⟩ := exists_strand D (by simpa [f] using h₂) h₁ hp
    obtain rfl : j = i := by
      by_contra hji
      exact h₃.not_ge (hj ▸ FieldTheoryResults.SurgeryHQFT.Exact.one_le_norm_drawnPoint_sub _ hji _)
    rw [← hj]
    exact hf' p

omit hz in
/-- The link and the graph contain an open part of every strand. -/
theorem eventually_mem {i : Fin D.slots}
    (h : spacePoint D.slots (drawnPoint D.word i θ) θ ∈ spaceGraph Q) :
    ∀ᶠ θ' in 𝓝 θ, spacePoint D.slots (drawnPoint D.word i θ') θ' ∈ spaceGraph Q := by
  have hn := drawnPoint_re_lt D.word i θ
  obtain ⟨r, t₀, ht₀, ha⟩ := exists_arc D hn hθ h
  let c (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
    Knot.stereoProj (Q.ofSphere.symm (Q.stabilised.graph.arc r (1 / 2, t, 0)) :
      EuclideanSpace ℝ (Fin 4))
  have hb {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ box :=
    ⟨by norm_num, ht, by norm_num⟩
  have hc₀ {t : ℝ} {p} (h : Q.stabilised.graph.arc r (1 / 2, t, 0) =
      Q.ofSphere (Knot.stereoInv p)) : c t = p := by
    simp only [c, h, Diffeomorph.symm_apply_apply, Knot.stereoProj_stereoInv]
  have hc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Q.stabilised.graph.arc r (1 / 2, t, 0) =
      Q.ofSphere (Knot.stereoInv (c t)) := by
    obtain ⟨p, -, hp⟩ := Q.thick_low (.inl r) _ (hb ht)
    exact (hc₀ hp).symm ▸ hp
  have hK {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : c t ∈ spaceGraph Q := by
    refine .inr (mem_iUnion.2 ⟨r, (1 / 2, t, 0), ⟨rfl, ht, rfl⟩, hc ht⟩)
  have hcont {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ContinuousAt c t := by
    have h₁ : ContinuousAt (fun t => Q.stabilised.graph.arc r (1 / 2, t, 0)) t :=
      ((Q.stabilised.graph.continuousOn_thick (.inl r)).comp
        (f := fun t : ℝ => ((1 / 2, t, 0) : ℝ × ℝ × ℝ)) (by fun_prop) fun _ => hb).continuousAt
          (Icc_mem_nhds ht.1 ht.2)
    refine ContinuousAt.comp (f := fun t => (Q.ofSphere.symm
      (Q.stabilised.graph.arc r (1 / 2, t, 0)) : EuclideanSpace ℝ (Fin 4)))
      (Knot.differentiableAt_stereoProj ?_).continuousAt
      ((continuous_subtype_val.comp Q.ofSphere.symm.continuous).continuousAt.comp h₁)
    rw [hc ⟨ht.1.le, ht.2.le⟩, Diffeomorph.symm_apply_apply]
    exact Knot.stereoInv_apply_three_ne_one _
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo (0 : ℝ) 1 ∧ ContinuousAt axisAngle (c t) ∧
      c t = spacePoint D.slots (drawnPoint D.word i (axisAngle (c t))) (axisAngle (c t)) := by
    filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2, hcont ht₀ (hc₀ ha ▸ eventually_eq_strand D hθ i)]
      with t ht h
    exact ⟨ht, h.1, h.2 (hK ⟨ht.1.le, ht.2.le⟩)⟩
  obtain ⟨l, u, ⟨hl, hu⟩, H⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  obtain ⟨a, hla, hat⟩ := exists_between hl
  obtain ⟨b, htb, hbu⟩ := exists_between hu
  have H {t : ℝ} (ht : t ∈ Icc a b) := H ⟨hla.trans_le ht.1, ht.2.trans_lt hbu⟩
  have hf : ContinuousOn (fun t => axisAngle (c t)) (Icc a b) := fun t ht =>
    ((H ht).2.1.comp (hcont (H ht).1)).continuousWithinAt
  have hi : InjOn (fun t => axisAngle (c t)) (Icc a b) := fun t ht t' ht' e => by
    have h₀ := (H ht).1
    have h₁ := (H ht').1
    have e' : c t = c t' := by
      rw [(H ht).2.2, (H ht').2.2]
      simp only [e]
    have := Q.stabilised.graph.injOn_thick (.inl r) (hb ⟨h₀.1.le, h₀.2.le⟩)
      (hb ⟨h₁.1.le, h₁.2.le⟩)
      ((hc ⟨h₀.1.le, h₀.2.le⟩).trans
        ((congrArg (fun p => Q.ofSphere (Knot.stereoInv p)) e').trans
          (hc ⟨h₁.1.le, h₁.2.le⟩).symm))
    exact congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) this
  have hab : a ≤ b := (hat.trans htb).le
  have key : (fun t => axisAngle (c t)) '' Icc a b ∈ 𝓝 (axisAngle (c t₀)) := by
    have ha' : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hb' : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have ht' : t₀ ∈ Icc a b := ⟨hat.le, htb.le⟩
    rcases hf.strictMonoOn_of_injOn_Icc' hab hi with h | h
    · exact mem_of_superset (Icc_mem_nhds (h ha' ht' hat) (h ht' hb' htb))
        (intermediate_value_Icc hab hf)
    · exact mem_of_superset (Icc_mem_nhds (h ht' hb' htb) (h ha' ht' hat))
        (intermediate_value_Icc' hab hf)
  rw [hc₀ ha, axisAngle_spacePoint hn (mem_turn hθ)] at key
  filter_upwards [key]
  rintro _ ⟨t, ht, rfl⟩
  rw [← (H ht).2.2]
  exact hK ⟨(H ht).1.1.le, (H ht).1.2.le⟩

omit hz in
/-- Away from the page, the strands belong to the link and the graph. -/
theorem strand_mem (i : Fin D.slots) :
    spacePoint D.slots (drawnPoint D.word i θ) θ ∈ spaceGraph Q := by
  have hpi := Real.pi_pos
  refine (isPreconnected_Ioo.subset_left_of_subset_union
    (u := {θ | θ ∈ Ioo (π / 4) (7 * π / 4) ∧ spacePoint D.slots (drawnPoint D.word i θ) θ ∈
      spaceGraph Q}) (isOpen_iff_mem_nhds.2 fun θ hθ => ?_)
    ((isClosed_spaceGraph.preimage (continuous_strand D i)).isOpen_compl)
    (disjoint_left.2 fun θ h h' => h' h.2) (fun θ hθ => ?_)
    ⟨π / 2, ?_, ?_, ?_⟩ hθ).2
  · filter_upwards [Ioo_mem_nhds hθ.1.1 hθ.1.2, eventually_mem D hθ.1 hθ.2] with θ' h h'
      using ⟨h, h'⟩
  · exact or_iff_not_imp_right.2 fun h => ⟨hθ, not_not.1 h⟩
  · constructor <;> linarith
  · constructor <;> linarith
  · rw [FieldTheoryResults.SurgeryHQFT.Exact.drawnPoint_of_abs_le _ _ (by rw [abs_of_pos (by positivity)])]
    exact D.strand_mem i

/-- **Away from the page, the link and the graph are the strands.** -/
theorem spacePoint_mem_iff :
    spacePoint D.slots z θ ∈ spaceGraph Q ↔ ∃ i, z = drawnPoint D.word i θ :=
  ⟨exists_strand D hz hθ, by rintro ⟨i, rfl⟩; exact strand_mem D hθ i⟩

end Supplements.DiagramPicture

end
