/-
The fold event of a moving polygon: in the projection an edge is folded back onto the edge
before it.
-/
import Canon.Lemmas.Reidemeister.EventVertexNear
import Canon.Lemmas.Reidemeister.EventTriple

/-!
# The fold event

In a continuous family of polygonal configurations, seen through a projection onto the plane, two
consecutive edges `g` and `next g` can become parallel with opposite directions, so that the
projection of `next g` is folded back onto the projection of `g`.  This file treats the case in
which the folded edge is the shorter one: its end point, the vertex `next (next g)`, projects to
an interior point of the projected edge `g`.  When the family passes through such a position, the
edge after the folded one acquires or loses a crossing with `g`, and every edge that crosses the
folded edge exchanges the order of its crossings with `g` and with `next g`.

* `Reidemeister.Crosses.of_fold`, `Reidemeister.Crosses.to_fold`: in the folded position the
  edges crossing the folded edge are the edges crossing `g` behind the end point of the folded
  edge.
* `Reidemeister.FoldNear`: what a configuration near a folded position satisfies, and
  `Reidemeister.eventually_foldNear`: all nearby configurations of the family satisfy it.
* `Reidemeister.FoldNear.projRegular`: a nearby configuration whose edge `next g` is not folded
  back exactly is regular.
* `Reidemeister.fold_of_sign_change`: for polygons in space, the crossing patterns shortly before
  and shortly after the folded position differ by `Reidemeister.Pattern.Fold`.
-/

open Set Filter Topology Diagram

namespace Reidemeister

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (z : E →L[ℝ] ℝ)

/-- Two real numbers that have the sign of a third one have the same sign. -/
theorem mul_pos_of_mul_pos_of_mul_pos {a b c : ℝ} (h1 : 0 < a * c) (h2 : 0 < b * c) :
    0 < a * b := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;>
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨hb, hc'⟩ | ⟨hb, hc'⟩
  · exact mul_pos ha hb
  · linarith
  · linarith
  · exact mul_pos_of_neg_of_neg ha hb

/-- A real number of the sign of a third one and a real number of the opposite sign have
opposite signs. -/
theorem mul_neg_of_mul_pos_of_mul_neg {a b c : ℝ} (h1 : 0 < a * c) (h2 : b * c < 0) :
    a * b < 0 := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;>
    rcases mul_neg_iff.mp h2 with ⟨hb, hc'⟩ | ⟨hb, hc'⟩
  · linarith
  · exact mul_neg_of_pos_of_neg ha hb
  · exact mul_neg_of_neg_of_pos ha hb
  · linarith

/-- Two real numbers that have the sign opposite to a third one have the same sign. -/
theorem mul_pos_of_mul_neg_of_mul_neg {a b c : ℝ} (h1 : a * c < 0) (h2 : b * c < 0) :
    0 < a * b := by
  rcases mul_neg_iff.mp h1 with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;>
    rcases mul_neg_iff.mp h2 with ⟨hb, hc'⟩ | ⟨hb, hc'⟩
  · exact mul_pos ha hb
  · linarith
  · linarith
  · exact mul_pos_of_neg_of_neg ha hb

/-- The sign rule behind the field `turn` of a fold. -/
theorem turn_aux {l σ ρ L D : ℝ} (h1 : 0 < l * L) (h2 : L * D < 0) (h3 : 0 < σ * ρ) :
    ((¬ 0 < -(l * σ)) ↔ 0 < D) ↔ ¬ 0 < ρ := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨hl, hL⟩ | ⟨hl, hL⟩
  · have hD : D < 0 := by
      rcases mul_neg_iff.mp h2 with ⟨-, hD⟩ | ⟨hL', -⟩
      · exact hD
      · linarith
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h3 with ⟨hσ, hρ⟩ | ⟨hσ, hρ⟩
    · have := mul_pos hl hσ
      exact iff_of_false (fun hx => absurd (hx.1 (not_lt.mpr (by linarith))) (not_lt.mpr hD.le))
        (not_not.mpr hρ)
    · have := mul_neg_of_pos_of_neg hl hσ
      exact iff_of_true (iff_of_false (not_not.mpr (by linarith)) (not_lt.mpr hD.le))
        (not_lt.mpr hρ.le)
  · have hD : 0 < D := by
      rcases mul_neg_iff.mp h2 with ⟨hL', -⟩ | ⟨-, hD⟩
      · linarith
      · exact hD
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h3 with ⟨hσ, hρ⟩ | ⟨hσ, hρ⟩
    · have := mul_neg_of_neg_of_pos hl hσ
      exact iff_of_false (fun hx => absurd (hx.2 hD) (not_not.mpr (by linarith)))
        (not_not.mpr hρ)
    · have := mul_pos_of_neg_of_neg hl hσ
      exact iff_of_true (iff_of_true (not_lt.mpr (by linarith)) hD) (not_lt.mpr hρ.le)

variable {π z} {next : ι → ι}

/-- The determinant of the projected vectors of an edge and of the next edge is the side of the
end point of the next edge with respect to the line of the edge. -/
theorem planeDet_pdir_next (v : ι → E) (g : ι) :
    planeDet (pdir π next v g) (pdir π next v (next g)) =
      lineSide π next v g (next (next g)) := by
  have h := planeDet_pdir_eq_lineSide (π := π) (next := next) v (next g) g
  rw [lineSide_next, zero_sub] at h
  rw [planeDet_swap, h, neg_neg]

/-- The concurrency determinant of an edge `h` and two consecutive edges: the side of the common
vertex with respect to the line of `h`, times the determinant of the two consecutive edges. -/
theorem edgeTripleDet_next (v : ι → E) (h g : ι) :
    edgeTripleDet π next v h g (next g) =
      lineSide π next v h (next g) * lineSide π next v g (next (next g)) := by
  have h₁ : planeDet (π (v (next g)) - π (v g)) (pdir π next v g) = 0 := planeDet_self _
  have h₂ : planeDet (π (v (next g)) - π (v (next g))) (pdir π next v (next g)) = 0 := by
    rw [sub_self, planeDet_zero_left]
  rw [edgeTripleDet, tripleDet_eq_of_mem h₁ h₂, planeDet_pdir_next]
  congr 1
  rw [lineSide, planeDet_swap, ← planeDet_neg_right, neg_sub]

/-- If the two end points of the edge `a` project strictly to the same side of the line of the
edge `h`, then the projected edges are disjoint. -/
theorem projDisjoint_of_lineSide_mul_pos {v : ι → E} {a h : ι}
    (hpos : 0 < lineSide π next v h a * lineSide π next v h (next a)) :
    ProjDisjoint π next v a h := by
  intro s hs t _ heq
  have e1 : planeDet (pdir π next v h) (π (edgePoint next v a s) - π (v h)) = 0 := by
    rw [heq, map_edgePoint, add_sub_cancel_left, planeDet_smul_right, planeDet_self, mul_zero]
  have e2 : π (edgePoint next v a s) - π (v h) =
      (1 - s) • (π (v a) - π (v h)) + s • (π (v (next a)) - π (v h)) := by
    rw [edgePoint, map_add, map_smul, map_smul]
    module
  rw [e2, planeDet_add_right, planeDet_smul_right, planeDet_smul_right] at e1
  change (1 - s) * lineSide π next v h a + s * lineSide π next v h (next a) = 0 at e1
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · have h1 : 0 ≤ (1 - s) * lineSide π next v h a := mul_nonneg (by linarith [hs.2]) hp.le
    have h2 : 0 ≤ s * lineSide π next v h (next a) := mul_nonneg hs.1 hq.le
    have h3 : s * lineSide π next v h (next a) = 0 := by linarith
    have h4 : (1 - s) * lineSide π next v h a = 0 := by linarith
    have h5 : s = 0 := (mul_eq_zero.mp h3).resolve_right hq.ne'
    have h6 : 1 - s = 0 := (mul_eq_zero.mp h4).resolve_right hp.ne'
    linarith
  · have h1 : (1 - s) * lineSide π next v h a ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.2]) hp.le
    have h2 : s * lineSide π next v h (next a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1 hq.le
    have h3 : s * lineSide π next v h (next a) = 0 := by linarith
    have h4 : (1 - s) * lineSide π next v h a = 0 := by linarith
    have h5 : s = 0 := (mul_eq_zero.mp h3).resolve_right hq.ne
    have h6 : 1 - s = 0 := (mul_eq_zero.mp h4).resolve_right hp.ne
    linarith

/-- At a crossing of the edges `g` and `h`, the end point of `g` lies on the side of the line of
`h` given by the sign of the crossing. -/
theorem Crosses.lineSide_next_mul_neg {v : ι → E} {g h : ι} (hc : Crosses π next v g h) :
    lineSide π next v h (next g) * planeDet (pdir π next v g) (pdir π next v h) < 0 := by
  have hx := xParam_eq_lineSide_div (π := π) (next := next) v g h
  have hd := planeDet_pdir_eq_lineSide (π := π) (next := next) v g h
  have hne := hc.1
  rw [hd] at hne
  rw [eq_div_iff hne] at hx
  have h1 := hc.2.1.2
  rw [hd]
  have h2 : 0 < (lineSide π next v h g - lineSide π next v h (next g)) ^ 2 := by positivity
  have hq : lineSide π next v h (next g) =
      (xParam π next v g h - 1) * (lineSide π next v h g - lineSide π next v h (next g)) := by
    linarith
  have h3 := mul_pos (sub_pos.mpr h1) h2
  have e := congrArg (· * (lineSide π next v h g - lineSide π next v h (next g))) hq
  beta_reduce at e
  nlinarith

/-! ### The folded position -/

section Static

variable {v : ι → E} {g : ι} {s₀ : ℝ}

/-- In the folded position the projected vector of the folded edge is a negative multiple of the
projected vector of the edge before it. -/
theorem pdir_next_of_fold (hm : π (v (next (next g))) = π (edgePoint next v g s₀)) :
    pdir π next v (next g) = -(1 - s₀) • pdir π next v g := by
  have h1 : π (v (next g)) = π (v g) + pdir π next v g := by rw [pdir]; abel
  rw [pdir, hm, map_edgePoint, h1]
  module

/-- In the folded position the projection of the folded edge lies on the projection of the edge
before it. -/
theorem map_edgePoint_next_of_fold (hm : π (v (next (next g))) = π (edgePoint next v g s₀))
    (u : ℝ) :
    π (edgePoint next v (next g) u) = π (edgePoint next v g (1 - (1 - s₀) * u)) := by
  have h1 : π (v (next g)) = π (v g) + pdir π next v g := by rw [pdir]; abel
  rw [map_edgePoint, map_edgePoint, pdir_next_of_fold hm, h1]
  module

/-- The point of the folded edge above or below a point of the edge before it. -/
theorem edgePoint_sub_edgePoint_next (v : ι → E) (g : ι) (s₀ u : ℝ) :
    edgePoint next v g (1 - (1 - s₀) * u) - edgePoint next v (next g) u =
      u • (edgePoint next v g s₀ - v (next (next g))) := by
  simp only [edgePoint]
  module

/-- In the folded position the edge `g` is not degenerate in the projection and the three
vertices after it are different. -/
theorem ne_of_fold (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : π (v (next (next g))) = π (edgePoint next v g s₀))
    (hρ : lineSide π next v g (next (next (next g))) ≠ 0) :
    g ≠ next g ∧ g ≠ next (next g) ∧ next g ≠ next (next g) := by
  have hd : pdir π next v g ≠ 0 := by
    intro h0
    apply hρ
    rw [lineSide, h0, planeDet_zero_left]
  rw [map_edgePoint] at hm
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hd
    rw [pdir, ← h, sub_self]
  · intro h
    rw [← h] at hm
    have h0 : s₀ • pdir π next v g = 0 := by
      have := hm
      nth_rewrite 1 [← add_zero (π (v g))] at this
      exact (add_left_cancel this).symm
    exact hd ((smul_eq_zero.mp h0).resolve_left hs₀.1.ne')
  · intro h
    rw [← h] at hm
    have h1 : π (v (next g)) = π (v g) + pdir π next v g := by rw [pdir]; abel
    rw [h1] at hm
    have h0 : (1 - s₀) • pdir π next v g = 0 := by
      have h2 := add_left_cancel hm
      rw [sub_smul, one_smul, ← h2, sub_self]
    exact hd ((smul_eq_zero.mp h0).resolve_left (by linarith [hs₀.2]))

/-- In the folded position an edge that crosses the folded edge crosses the edge before it, at
the same point. -/
theorem Crosses.of_fold (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : π (v (next (next g))) = π (edgePoint next v g s₀)) {h : ι}
    (hc : Crosses π next v (next g) h) :
    Crosses π next v g h ∧
      xParam π next v g h = 1 - (1 - s₀) * xParam π next v (next g) h ∧
      xParam π next v h g = xParam π next v h (next g) := by
  have hd : planeDet (pdir π next v g) (pdir π next v h) ≠ 0 := by
    intro h0
    apply hc.1
    rw [pdir_next_of_fold hm, planeDet_smul_left, h0, mul_zero]
  have e := hc.map_edgePoint_eq
  rw [map_edgePoint_next_of_fold hm] at e
  obtain ⟨e1, e2⟩ := xParam_of_map_edgePoint_eq hd e
  have h1 := hc.2.1.1
  have h2 := hc.2.1.2
  have h3 : 0 < (1 - s₀) * xParam π next v (next g) h := mul_pos (by linarith [hs₀.2]) h1
  have h4 : (1 - s₀) * xParam π next v (next g) h < 1 - s₀ := by
    have := mul_lt_mul_of_pos_left h2 (by linarith [hs₀.2] : (0 : ℝ) < 1 - s₀)
    linarith
  refine ⟨⟨hd, ?_, ?_⟩, e1.symm, e2.symm⟩
  · rw [← e1]
    exact ⟨by linarith [hs₀.1], by linarith⟩
  · rw [← e2]
    exact hc.2.2

/-- In the folded position an edge that crosses the edge `g` behind the end point of the folded
edge crosses the folded edge. -/
theorem Crosses.to_fold (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : π (v (next (next g))) = π (edgePoint next v g s₀)) {h : ι}
    (hc : Crosses π next v g h) (hlt : s₀ < xParam π next v g h) :
    Crosses π next v (next g) h := by
  have hs1 : (0 : ℝ) < 1 - s₀ := by linarith [hs₀.2]
  have hd : planeDet (pdir π next v (next g)) (pdir π next v h) ≠ 0 := by
    rw [pdir_next_of_fold hm, planeDet_smul_left]
    exact mul_ne_zero (neg_ne_zero.mpr hs1.ne') hc.1
  have e := hc.map_edgePoint_eq
  have hu : 1 - (1 - s₀) * ((1 - xParam π next v g h) / (1 - s₀)) = xParam π next v g h := by
    field_simp
    ring
  rw [← hu, ← map_edgePoint_next_of_fold hm] at e
  obtain ⟨e1, e2⟩ := xParam_of_map_edgePoint_eq hd e
  refine ⟨hd, ?_, ?_⟩
  · rw [← e1]
    constructor
    · exact div_pos (by linarith [hc.2.1.2]) hs1
    · rw [div_lt_one hs1]
      linarith
  · rw [← e2]
    exact hc.2.2

/-- In the folded position, the heights of the edge `g`, the folded edge and an edge `h` that
crosses them, compared over the crossing point. -/
theorem gap_add_gap_of_fold (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : π (v (next (next g))) = π (edgePoint next v g s₀)) {h : ι}
    (hc : Crosses π next v (next g) h) :
    gap π z next v g h + gap π z next v h (next g) =
      -(xParam π next v (next g) h *
        (z (v (next (next g))) - z (edgePoint next v g s₀))) := by
  obtain ⟨-, e1, e2⟩ := hc.of_fold hs₀ hm
  have key := congrArg z (edgePoint_sub_edgePoint_next (next := next) v g s₀
    (xParam π next v (next g) h))
  rw [map_sub, map_smul, map_sub, smul_eq_mul] at key
  simp only [gap]
  rw [e1, e2]
  linarith

/-- In the folded position the edge after the folded one starts on the edge `g`, so the two do
not cross. -/
theorem not_crosses_of_fold (hm : π (v (next (next g))) = π (edgePoint next v g s₀))
    (hρ : lineSide π next v g (next (next (next g))) ≠ 0) :
    ¬ Crosses π next v (next (next g)) g := fun hc => by
  have h0 := hc.2.1.1
  rw [(xParam_of_start v hm hρ).2.1] at h0
  exact lt_irrefl _ h0

/-- In the folded position, two crossings lie at the same place of an edge `a` only if `a`
crosses the folded edge and the edge before it at that place, provided every point of three
projected edges lies on the edge `g` and on the folded edge or the edge after it. -/
theorem fold_only (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : π (v (next (next g))) = π (edgePoint next v g s₀))
    (hρ : lineSide π next v g (next (next (next g))) ≠ 0)
    (honly : ∀ a b c, Crosses π next v a b → Crosses π next v a c → b ≠ c →
      xParam π next v a b = xParam π next v a c →
        (a = g ∨ b = g ∨ c = g) ∧ (a = next g ∨ a = next (next g) ∨ b = next g ∨
          b = next (next g) ∨ c = next g ∨ c = next (next g)))
    {a b c : ι} (hb : Crosses π next v a b) (hc : Crosses π next v a c) (hbc : b ≠ c)
    (heq : xParam π next v a b = xParam π next v a c) :
    Crosses π next v (next g) a ∧ ((b = g ∧ c = next g) ∨ (b = next g ∧ c = g)) := by
  obtain ⟨hge, hge', -⟩ := ne_of_fold hs₀ hm hρ
  obtain ⟨dNew, pNew1, -⟩ := xParam_of_start v hm hρ
  have hdNew : planeDet (pdir π next v (next (next g))) (pdir π next v g) ≠ 0 := by
    rw [dNew]; exact neg_ne_zero.mpr hρ
  have n1 : ¬ Crosses π next v g (next g) := not_crosses_next v g
  have n2 : ¬ Crosses π next v (next (next g)) g := not_crosses_of_fold hm hρ
  -- an edge does not cross `g` and the edge after the folded one at the same place
  have K : ∀ a, Crosses π next v a g → Crosses π next v a (next (next g)) →
      xParam π next v a g ≠ xParam π next v a (next (next g)) := by
    intro a h1 h2 he
    have e1 := h1.map_edgePoint_eq
    have e2 := h2.map_edgePoint_eq
    rw [he] at e1
    have e3 := (xParam_of_map_edgePoint_eq hdNew (e2.symm.trans e1)).1
    rw [pNew1] at e3
    exact h2.2.2.1.ne' e3
  obtain ⟨h1, h2⟩ := honly a b c hb hc hbc heq
  rcases h1 with h1 | h1 | h1
  · -- the edge `a` is `g`
    exfalso
    rw [h1] at hb hc h2
    rcases h2 with h | h | h | h | h | h
    · exact hge h
    · exact hge' h
    · exact n1 (h ▸ hb)
    · exact n2 (h ▸ hb).symm
    · exact n1 (h ▸ hc)
    · exact n2 (h ▸ hc).symm
  · rw [h1] at hb heq
    rcases h2 with h | h | h | h | h | h
    · exact absurd (h ▸ hb).symm n1
    · exact absurd (h ▸ hb) n2
    · exact absurd (h1.symm.trans h) hge
    · exact absurd (h1.symm.trans h) hge'
    · exact ⟨(h ▸ hc).symm, Or.inl ⟨h1, h⟩⟩
    · exact absurd (h ▸ heq) (K a hb (h ▸ hc))
  · rw [h1] at hc heq
    rcases h2 with h | h | h | h | h | h
    · exact absurd (h ▸ hc).symm n1
    · exact absurd (h ▸ hc) n2
    · exact ⟨(h ▸ hb).symm, Or.inr ⟨h, h1⟩⟩
    · exact absurd (h ▸ heq).symm (K a hc (h ▸ hb))
    · exact absurd (h1.symm.trans h) hge
    · exact absurd (h1.symm.trans h) hge'

end Static

/-! ### Near the folded position -/

variable (π z)

/-- The ordered pairs of edges involved in the event in which the edge `next g` is folded back
onto the edge `g`: the pairs `(g, next g)` and `(next (next g), g)` and their transposes. -/
def FoldExc (next : ι → ι) (g a b : ι) : Prop :=
  (a = g ∧ b = next g) ∨ (a = next g ∧ b = g) ∨ (a = next (next g) ∧ b = g) ∨
    (a = g ∧ b = next (next g))

/-- The configuration `w` is near the configuration `v₀`, in which the edge `next g` is folded
back onto the edge `g` and ends at the point of parameter `s` of the projected edge `g`: the
crossing pattern of `w` is that of `v₀` except for the pairs `(g, next g)` and
`(next (next g), g)`, and the crossing of the edge `next (next g)` with `g`, if present, lies
where the folded edge ended. -/
structure FoldNear (next : ι → ι) (v₀ w : ι → E) (g : ι) (s : ℝ) : Prop where
  /-- The pairs not involved in the event are stable. -/
  stable : ∀ a b, ¬ FoldExc next g a b → PairStable π next w a b
  /-- The pairs not involved in the event cross as in `v₀`. -/
  cross : ∀ a b, ¬ FoldExc next g a b → (Crosses π next w a b ↔ Crosses π next v₀ a b)
  /-- Crossings of `v₀` at different places of an edge keep their order. -/
  before : ∀ a b c, Crosses π next v₀ a b → Crosses π next v₀ a c →
    xParam π next v₀ a b ≠ xParam π next v₀ a c →
    (xParam π next w a b < xParam π next w a c ↔ xParam π next v₀ a b < xParam π next v₀ a c)
  /-- The crossings of `v₀` keep their upper strands. -/
  over : ∀ a b, Crosses π next v₀ a b → (0 < gap π z next w a b ↔ 0 < gap π z next v₀ a b)
  /-- The crossings of `v₀` keep their signs. -/
  left : ∀ a b, Crosses π next v₀ a b →
    (0 < planeDet (pdir π next w a) (pdir π next w b) ↔
      0 < planeDet (pdir π next v₀ a) (pdir π next v₀ b))
  /-- The edge after the folded one crosses `g` when its two end points are on opposite sides of
  the line of `g`. -/
  cross_new : Crosses π next w (next (next g)) g ↔
    lineSide π next w g (next (next g)) * lineSide π next v₀ g (next (next (next g))) < 0
  /-- The side of the end of the edge after the folded one is that of `v₀`. -/
  side : 0 < lineSide π next w g (next (next (next g))) *
    lineSide π next v₀ g (next (next (next g)))
  /-- The crossing with `g` comes first on the edge after the folded one. -/
  first : ∀ d, Crosses π next v₀ (next (next g)) d →
    xParam π next w (next (next g)) g < xParam π next w (next (next g)) d
  /-- On `g`, the crossing with the edge after the folded one lies where the folded edge
  ended. -/
  place : ∀ d, Crosses π next v₀ g d →
    (xParam π next w g d < xParam π next w g (next (next g)) ↔ xParam π next v₀ g d < s) ∧
      (xParam π next w g (next (next g)) < xParam π next w g d ↔ s < xParam π next v₀ g d)
  /-- The upper strand of the crossing of the edge after the folded one with `g`. -/
  over_new : 0 < gap π z next w (next (next g)) g *
    (z (v₀ (next (next g))) - z (edgePoint next v₀ g s))
  /-- The sign of the crossing of the edge after the folded one with `g`. -/
  left_new : 0 < planeDet (pdir π next w g) (pdir π next w (next (next g))) *
    lineSide π next v₀ g (next (next (next g)))
  /-- The common vertex of `g` and the folded edge stays on its side of the edges that cross the
  folded edge. -/
  through_side : ∀ h, Crosses π next v₀ (next g) h →
    0 < lineSide π next w h (next g) * lineSide π next v₀ h (next g)

variable {π z}

section Family

variable {X : Type*} [TopologicalSpace X] {v : X → ι → E} {x₀ : X}

/-- **The crossing pattern near a folded position.**  Let `v x₀` be an embedded configuration of
a continuous family in which the end point of the edge `next g` projects to an interior point of
the projected edge `g`, the end point of the following edge does not project onto the line of
`g`, and every pair of edges other than `(g, next g)` and `(next (next g), g)` is stable.  Then
all configurations of the family near `v x₀` are near it in the sense of
`Reidemeister.FoldNear`. -/
theorem eventually_foldNear [Finite ι] (hv : ∀ a, ContinuousAt (fun x => v x a) x₀)
    (hπz : ∀ x y : E, π x = π y → z x = z y → x = y) (hemb : IsEmbedded next (v x₀))
    {g : ι} {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : π (v x₀ (next (next g))) = π (edgePoint next (v x₀) g s₀))
    (hρ : lineSide π next (v x₀) g (next (next (next g))) ≠ 0)
    (hst : ∀ a b, ¬ FoldExc next g a b → PairStable π next (v x₀) a b) :
    ∀ᶠ x in 𝓝 x₀, FoldNear π z next (v x₀) (v x) g s₀ := by
  obtain ⟨hge, hge', hee'⟩ := ne_of_fold hs₀ hm hρ
  obtain ⟨dNew, pNew1, pNew2⟩ := xParam_of_start (v x₀) hm hρ
  have hdNew : planeDet (pdir π next (v x₀) (next (next g))) (pdir π next (v x₀) g) ≠ 0 := by
    rw [dNew]; exact neg_ne_zero.mpr hρ
  have hdNew' : planeDet (pdir π next (v x₀) g) (pdir π next (v x₀) (next (next g))) ≠ 0 := by
    rw [planeDet_swap]; exact neg_ne_zero.mpr hdNew
  have hζ : z (v x₀ (next (next g))) - z (edgePoint next (v x₀) g s₀) ≠ 0 :=
    sub_ne_zero.mpr (height_ne_of_isEmbedded hπz hemb hs₀ hm)
  -- the pairs not involved in the event
  have P1 : ∀ᶠ x in 𝓝 x₀, ∀ a b, ¬ FoldExc next g a b → PairStable π next (v x) a b ∧
      (Crosses π next (v x) a b ↔ Crosses π next (v x₀) a b) := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hE : FoldExc next g a b
    · exact Eventually.of_forall fun x hE' => absurd hE hE'
    · filter_upwards [(hst a b hE).eventually hv] with x hx _
      exact hx
  have P2 : ∀ᶠ x in 𝓝 x₀, ∀ a b c, Crosses π next (v x₀) a b → Crosses π next (v x₀) a c →
      xParam π next (v x₀) a b ≠ xParam π next (v x₀) a c →
      (xParam π next (v x) a b < xParam π next (v x) a c ↔
        xParam π next (v x₀) a b < xParam π next (v x₀) a c) :=
    eventually_all.2 fun a => eventually_all.2 fun b => eventually_all.2 fun c =>
      eventually_order hv a b c
  have P3 : ∀ᶠ x in 𝓝 x₀, ∀ a b, Crosses π next (v x₀) a b →
      (0 < gap π z next (v x) a b ↔ 0 < gap π z next (v x₀) a b) := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hc : Crosses π next (v x₀) a b
    · filter_upwards [eventually_pos_iff_of_ne_zero (continuousAt_gap hv hc.1)
        (hc.gap_ne_zero hπz hemb)] with x hx _
      exact hx
    · exact Eventually.of_forall fun x hc' => absurd hc' hc
  have P4 : ∀ᶠ x in 𝓝 x₀, ∀ a b, Crosses π next (v x₀) a b →
      (0 < planeDet (pdir π next (v x) a) (pdir π next (v x) b) ↔
        0 < planeDet (pdir π next (v x₀) a) (pdir π next (v x₀) b)) := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hc : Crosses π next (v x₀) a b
    · filter_upwards [eventually_pos_iff_of_ne_zero (continuousAt_planeDet_pdir hv a b) hc.1]
        with x hx _
      exact hx
    · exact Eventually.of_forall fun x hc' => absurd hc' hc
  -- the edge after the folded one
  have C := eventually_crosses_iff_of_start hv hs₀ hm hρ
  have S : ∀ᶠ x in 𝓝 x₀, 0 < lineSide π next (v x) g (next (next (next g))) *
      lineSide π next (v x₀) g (next (next (next g))) :=
    ((continuousAt_lineSide (π := π) (next := next) hv g (next (next (next g)))).mul
      continuousAt_const).eventually (Ioi_mem_nhds (mul_self_pos.mpr hρ))
  have F : ∀ᶠ x in 𝓝 x₀, ∀ d, Crosses π next (v x₀) (next (next g)) d →
      xParam π next (v x) (next (next g)) g < xParam π next (v x) (next (next g)) d := by
    refine eventually_all.2 fun d => ?_
    by_cases hc : Crosses π next (v x₀) (next (next g)) d
    · filter_upwards [eventually_xParam_lt hv hdNew hc.1 (by rw [pNew1]; exact hc.2.1.1)]
        with x hx _
      exact hx
    · exact Eventually.of_forall fun x hc' => absurd hc' hc
  -- a crossing of `g` with another edge does not lie at the end of the folded edge
  have hne : ∀ d, Crosses π next (v x₀) g d → xParam π next (v x₀) g d ≠ s₀ := by
    intro d hc
    refine xParam_ne_of_pairRegular hm hc (hst (next (next g)) d ?_).pairRegular
    have hdg : d ≠ g := fun e => not_crosses_self (v x₀) g (e ▸ hc)
    rintro (⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩)
    · exact hge' e.symm
    · exact hee' e.symm
    · exact hdg e
    · exact hge' e.symm
  have A : ∀ᶠ x in 𝓝 x₀, ∀ d, Crosses π next (v x₀) g d →
      (xParam π next (v x) g d < xParam π next (v x) g (next (next g)) ↔
          xParam π next (v x₀) g d < s₀) ∧
        (xParam π next (v x) g (next (next g)) < xParam π next (v x) g d ↔
          s₀ < xParam π next (v x₀) g d) := by
    refine eventually_all.2 fun d => ?_
    by_cases hc : Crosses π next (v x₀) g d
    · rcases (hne d hc).lt_or_gt with hlt | hgt
      · filter_upwards [eventually_xParam_lt hv hc.1 hdNew' (by rw [pNew2]; exact hlt)]
          with x hx _
        exact ⟨iff_of_true hx hlt, iff_of_false (not_lt.mpr hx.le) (not_lt.mpr hlt.le)⟩
      · filter_upwards [eventually_xParam_lt hv hdNew' hc.1 (by rw [pNew2]; exact hgt)]
          with x hx _
        exact ⟨iff_of_false (not_lt.mpr hx.le) (not_lt.mpr hgt.le), iff_of_true hx hgt⟩
    · exact Eventually.of_forall fun x hc' => absurd hc' hc
  have O : ∀ᶠ x in 𝓝 x₀, 0 < gap π z next (v x) (next (next g)) g *
      (z (v x₀ (next (next g))) - z (edgePoint next (v x₀) g s₀)) :=
    ((tendsto_gap_of_start (z := z) hv hm hρ).mul_const _).eventually
      (Ioi_mem_nhds (mul_self_pos.mpr hζ))
  have D : ∀ᶠ x in 𝓝 x₀, 0 < planeDet (pdir π next (v x) g) (pdir π next (v x) (next (next g))) *
      lineSide π next (v x₀) g (next (next (next g))) := by
    have hc : ContinuousAt (fun x =>
        planeDet (pdir π next (v x) g) (pdir π next (v x) (next (next g))) *
          lineSide π next (v x₀) g (next (next (next g)))) x₀ :=
      (continuousAt_planeDet_pdir (π := π) (next := next) hv g (next (next g))).mul
        continuousAt_const
    refine hc.eventually (Ioi_mem_nhds ?_)
    beta_reduce
    rw [planeDet_swap, dNew, neg_neg]
    exact mul_self_pos.mpr hρ
  have T : ∀ᶠ x in 𝓝 x₀, ∀ h, Crosses π next (v x₀) (next g) h →
      0 < lineSide π next (v x) h (next g) * lineSide π next (v x₀) h (next g) := by
    refine eventually_all.2 fun h => ?_
    by_cases hc : Crosses π next (v x₀) (next g) h
    · have h0 : lineSide π next (v x₀) h (next g) ≠ 0 := by
        intro h0
        have := ((crosses_iff_lineSide (v x₀) (next g) h).1 hc).1
        rw [h0, zero_mul] at this
        exact lt_irrefl _ this
      filter_upwards [((continuousAt_lineSide (π := π) (next := next) hv h (next g)).mul
        continuousAt_const).eventually (Ioi_mem_nhds (mul_self_pos.mpr h0))] with x hx _
      exact hx
    · exact Eventually.of_forall fun x hc' => absurd hc' hc
  filter_upwards [P1, P2, P3, P4, C, S, F, A, O, D, T]
    with x hP1 hP2 hP3 hP4 hC hS hF hA hO hD hT
  refine ⟨fun a b hab => (hP1 a b hab).1, fun a b hab => (hP1 a b hab).2, hP2, hP3, hP4, ?_,
    hS, hF, hA, hO, hD, hT⟩
  rw [hC]
  have := mul_neg_iff_mul_neg_of_mul_pos (l := lineSide π next (v x) g (next (next g)))
    (by rw [mul_comm]; exact hS : 0 < lineSide π next (v x₀) g (next (next (next g))) *
      lineSide π next (v x) g (next (next (next g))))
  rw [this, mul_comm]

end Family

/-- **Regularity near a folded position.**  A configuration near a folded position, in which the
end point of the folded edge does not project onto the line of the edge before it, has a regular
projection, provided that in the folded position every point of three projected edges lies on
the edge `g` and on the folded edge or the edge after it. -/
theorem FoldNear.projRegular {v₀ w : ι → E} {g : ι} {s₀ : ℝ}
    (hN : FoldNear π z next v₀ w g s₀) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : π (v₀ (next (next g))) = π (edgePoint next v₀ g s₀))
    (hρ : lineSide π next v₀ g (next (next (next g))) ≠ 0)
    (hst : ∀ a b, ¬ FoldExc next g a b → PairStable π next v₀ a b)
    (honly : ∀ a b c, Crosses π next v₀ a b → Crosses π next v₀ a c → b ≠ c →
      xParam π next v₀ a b = xParam π next v₀ a c →
        (a = g ∨ b = g ∨ c = g) ∧ (a = next g ∨ a = next (next g) ∨ b = next g ∨
          b = next (next g) ∨ c = next g ∨ c = next (next g)))
    (hσ : lineSide π next w g (next (next g)) ≠ 0) : ProjRegular π next w := by
  obtain ⟨hge, hge', hee'⟩ := ne_of_fold hs₀ hm hρ
  have hfold : NoFold π next w g := Or.inl (by rw [planeDet_pdir_next]; exact hσ)
  have hnew : PairRegular π next w (next (next g)) g := by
    by_cases hc : Crosses π next w (next (next g)) g
    · exact hc.pairRegular
    · refine (projDisjoint_of_lineSide_mul_pos ?_).pairRegular
      have h1 : 0 < lineSide π next w g (next (next g)) *
          lineSide π next v₀ g (next (next (next g))) :=
        lt_of_le_of_ne (not_lt.mp fun h => hc (hN.cross_new.2 h))
          (Ne.symm (mul_ne_zero hσ hρ))
      exact mul_pos_of_mul_pos_of_mul_pos h1 hN.side
  -- two crossings of which one is the new crossing
  have aux : ∀ a b c, Crosses π next w a b → Crosses π next w a c → b ≠ c →
      FoldExc next g a b → xParam π next w a b ≠ xParam π next w a c := by
    intro a b c hb hc hbc hE
    rcases hE with ⟨ha, hb'⟩ | ⟨ha, hb'⟩ | ⟨ha, hb'⟩ | ⟨ha, hb'⟩
    · rw [ha, hb'] at hb
      exact absurd hb (not_crosses_next w g)
    · rw [ha, hb'] at hb
      exact absurd hb.symm (not_crosses_next w g)
    · have hEc : ¬ FoldExc next g a c := by
        rw [ha]
        rintro (⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩)
        · exact hge' e.symm
        · exact hee' e.symm
        · exact hbc (hb'.trans e.symm)
        · exact hge' e.symm
      have hc0 := (hN.cross a c hEc).1 hc
      rw [ha] at hc0 ⊢
      rw [hb']
      exact (hN.first c hc0).ne
    · have hEc : ¬ FoldExc next g a c := by
        rw [ha]
        rintro (⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩)
        · rw [ha, e] at hc
          exact not_crosses_next w g hc
        · exact hge e
        · exact hge' e
        · exact hbc (hb'.trans e.symm)
      have hc0 := (hN.cross a c hEc).1 hc
      rw [ha] at hc0 ⊢
      rw [hb']
      have hcg : c ≠ g := fun e => not_crosses_self v₀ g (e ▸ hc0)
      have hne : xParam π next v₀ g c ≠ s₀ := by
        refine xParam_ne_of_pairRegular hm hc0 (hst (next (next g)) c ?_).pairRegular
        rintro (⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩)
        · exact hge' e.symm
        · exact hee' e.symm
        · exact hcg e
        · exact hge' e.symm
      obtain ⟨p1, p2⟩ := hN.place c hc0
      intro heq
      rw [heq] at p1 p2
      rcases hne.lt_or_gt with hlt | hgt
      · exact lt_irrefl _ (p1.2 hlt)
      · exact lt_irrefl _ (p2.2 hgt)
  refine ⟨fun a b => ?_, fun a b c hb hc hbc heq => ?_⟩
  · by_cases hE : FoldExc next g a b
    · rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]
        exact hfold.pairRegular
      · rw [ha, hb]
        exact hfold.pairRegular.symm
      · rw [ha, hb]
        exact hnew
      · rw [ha, hb]
        exact hnew.symm
    · exact (hN.stable a b hE).pairRegular
  · by_cases hEb : FoldExc next g a b
    · exact aux a b c hb hc hbc hEb heq
    by_cases hEc : FoldExc next g a c
    · exact aux a c b hc hb (Ne.symm hbc) hEc heq.symm
    have hb0 := (hN.cross a b hEb).1 hb
    have hc0 := (hN.cross a c hEc).1 hc
    by_cases h00 : xParam π next v₀ a b = xParam π next v₀ a c
    · obtain ⟨hthr, hcase⟩ := fold_only hs₀ hm hρ honly hb0 hc0 hbc h00
      have hl := hN.through_side a hthr
      have hl0 : lineSide π next w a (next g) ≠ 0 := fun h => by
        rw [h, zero_mul] at hl
        exact lt_irrefl _ hl
      have hT : edgeTripleDet π next w a g (next g) ≠ 0 := by
        rw [edgeTripleDet_next]
        exact mul_ne_zero hl0 hσ
      rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1] at heq hb
        rw [e2] at heq hc
        exact hT ((xParam_eq_iff hb.1 hc.1).1 heq)
      · rw [e1] at heq hb
        rw [e2] at heq hc
        exact hT ((xParam_eq_iff hc.1 hb.1).1 heq.symm)
    · have i1 := hN.before a b c hb0 hc0 h00
      have i2 := hN.before a c b hc0 hb0 (Ne.symm h00)
      rw [heq] at i1 i2
      rcases Ne.lt_or_gt h00 with hlt | hgt
      · exact lt_irrefl _ (i1.2 hlt)
      · exact lt_irrefl _ (i2.2 hgt)

/-! ### The change of the crossing pattern -/

/-- Two configurations near a folded position, with the end point of the folded edge on
different sides of the line of the edge before it, have crossing patterns that differ by a
fold: in the second one the edge after the folded one crosses the edge `g`. -/
theorem fold_of_foldNear {next : ι → ι} {v₀ w₁ w₂ : ι → EuclideanSpace ℝ (Fin 3)} {g : ι}
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : shadowL (v₀ (next (next g))) = shadowL (edgePoint next v₀ g s₀))
    (hρ : lineSide shadowL next v₀ g (next (next (next g))) ≠ 0)
    (honly : ∀ a b c, Crosses shadowL next v₀ a b → Crosses shadowL next v₀ a c → b ≠ c →
      xParam shadowL next v₀ a b = xParam shadowL next v₀ a c →
        (a = g ∨ b = g ∨ c = g) ∧ (a = next g ∨ a = next (next g) ∨ b = next g ∨
          b = next (next g) ∨ c = next g ∨ c = next (next g)))
    (h₁ : FoldNear shadowL heightL next v₀ w₁ g s₀)
    (h₂ : FoldNear shadowL heightL next v₀ w₂ g s₀)
    (hσ₁ : 0 < lineSide shadowL next w₁ g (next (next g)) *
      lineSide shadowL next v₀ g (next (next (next g))))
    (hσ₂ : lineSide shadowL next w₂ g (next (next g)) *
      lineSide shadowL next v₀ g (next (next (next g))) < 0) :
    (pattern next w₁).Fold next (pattern next w₂) g := by
  obtain ⟨hge, hge', hee'⟩ := ne_of_fold hs₀ hm hρ
  have hs1 : (0 : ℝ) < 1 - s₀ := by linarith [hs₀.2]
  have n0 : ¬ Crosses shadowL next v₀ (next (next g)) g := not_crosses_of_fold hm hρ
  have n1 : ¬ Crosses shadowL next w₁ (next (next g)) g := fun hc =>
    absurd (h₁.cross_new.1 hc) (not_lt.mpr hσ₁.le)
  -- exceptional pairs do not cross
  have nb0 : ∀ a b, Crosses shadowL next v₀ a b → ¬ FoldExc next g a b := by
    intro a b hc hE
    rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb] at hc
      exact not_crosses_next v₀ g hc
    · rw [ha, hb] at hc
      exact not_crosses_next v₀ g hc.symm
    · rw [ha, hb] at hc
      exact n0 hc
    · rw [ha, hb] at hc
      exact n0 hc.symm
  have nb1 : ∀ a b, Crosses shadowL next w₁ a b → ¬ FoldExc next g a b := by
    intro a b hc hE
    rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb] at hc
      exact not_crosses_next w₁ g hc
    · rw [ha, hb] at hc
      exact not_crosses_next w₁ g hc.symm
    · rw [ha, hb] at hc
      exact n1 hc
    · rw [ha, hb] at hc
      exact n1 hc.symm
  have c10 : ∀ a b, Crosses shadowL next w₁ a b → Crosses shadowL next v₀ a b :=
    fun a b hc => (h₁.cross a b (nb1 a b hc)).1 hc
  have c01 : ∀ a b, Crosses shadowL next v₀ a b → Crosses shadowL next w₁ a b :=
    fun a b hc => (h₁.cross a b (nb0 a b hc)).2 hc
  have c02 : ∀ a b, Crosses shadowL next v₀ a b → Crosses shadowL next w₂ a b :=
    fun a b hc => (h₂.cross a b (nb0 a b hc)).2 hc
  -- dictionary for the two patterns
  have cs1 : ∀ a b, (pattern next w₁).cross a b ↔ Crosses shadowL next v₀ a b :=
    fun a b => cross_iff_crosses.trans ⟨c10 a b, c01 a b⟩
  have cs2 : ∀ a b, (pattern next w₂).cross a b ↔ Crosses shadowL next w₂ a b :=
    fun a b => cross_iff_crosses
  have bs1 : ∀ a b c, (pattern next w₁).before a b c ↔
      xParam shadowL next w₁ a b < xParam shadowL next w₁ a c := by
    intro a b c
    show crossParam next w₁ a b < crossParam next w₁ a c ↔ _
    rw [crossParam_eq_xParam, crossParam_eq_xParam]
  have bs2 : ∀ a b c, (pattern next w₂).before a b c ↔
      xParam shadowL next w₂ a b < xParam shadowL next w₂ a c := by
    intro a b c
    show crossParam next w₂ a b < crossParam next w₂ a c ↔ _
    rw [crossParam_eq_xParam, crossParam_eq_xParam]
  have os1 : ∀ a b, (pattern next w₁).over a b ↔ 0 < gap shadowL heightL next w₁ a b :=
    fun a b => isOver_iff_gap_pos
  have os2 : ∀ a b, (pattern next w₂).over a b ↔ 0 < gap shadowL heightL next w₂ a b :=
    fun a b => isOver_iff_gap_pos
  have ls1 : ∀ a b, (pattern next w₁).left a b ↔
      0 < planeDet (pdir shadowL next w₁ a) (pdir shadowL next w₁ b) :=
    fun a b => isLeft_iff_planeDet_pos
  have ls2 : ∀ a b, (pattern next w₂).left a b ↔
      0 < planeDet (pdir shadowL next w₂ a) (pdir shadowL next w₂ b) :=
    fun a b => isLeft_iff_planeDet_pos
  -- the edges through the fold
  have thr : ∀ h, Crosses shadowL next v₀ (next g) h → Crosses shadowL next v₀ g h ∧
      xParam shadowL next v₀ g h = 1 - (1 - s₀) * xParam shadowL next v₀ (next g) h ∧
      xParam shadowL next v₀ h g = xParam shadowL next v₀ h (next g) :=
    fun h hc => hc.of_fold hs₀ hm
  have hanti : ∀ h, Crosses shadowL next v₀ (next g) h →
      (0 < planeDet (pdir shadowL next w₁ h) (pdir shadowL next w₁ g) ↔
        ¬ 0 < planeDet (pdir shadowL next w₁ h) (pdir shadowL next w₁ (next g))) := by
    intro h he0
    obtain ⟨hg0, -, -⟩ := thr h he0
    rw [h₁.left h g hg0.symm, h₁.left h (next g) he0.symm, pdir_next_of_fold hm,
      planeDet_smul_right]
    have hD := hg0.symm.1
    constructor
    · intro hpos hcon
      nlinarith [mul_pos hs1 hpos]
    · intro hcon
      by_contra hneg
      apply hcon
      have hlt : planeDet (pdir shadowL next v₀ h) (pdir shadowL next v₀ g) < 0 :=
        lt_of_le_of_ne (not_lt.mp hneg) hD
      nlinarith [mul_pos_of_neg_of_neg (neg_neg_of_pos hs1) hlt]
  have hσ₁0 : lineSide shadowL next w₁ g (next (next g)) ≠ 0 := fun h => by
    rw [h, zero_mul] at hσ₁
    exact lt_irrefl _ hσ₁
  refine
    { ne := ⟨hge, hge', hee'⟩
      not_cross := fun hc => n1 (cross_iff_crosses.1 hc)
      cross_new := cross_iff_crosses.2 (h₂.cross_new.2 hσ₂)
      cross := fun c d hc => (cs2 c d).2 (c02 c d ((cs1 c d).1 hc))
      cross_old := ?_
      over := ?_
      left := ?_
      through := fun h hc => (cs1 g h).2 (thr h ((cs1 (next g) h).1 hc)).1
      flip := ?_
      before := ?_
      adj := ?_
      first := fun d hd => (bs2 _ _ _).2 (h₂.first d ((cs1 _ d).1 hd))
      split := ?_
      nested := ?_
      acyclic := ?_
      anti := ?_
      turn := ?_ }
  · -- cross_old
    intro c d hc
    have hc2 := (cs2 c d).1 hc
    by_cases hE : FoldExc next g c d
    · rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb] at hc2
        exact absurd hc2 (not_crosses_next w₂ g)
      · rw [ha, hb] at hc2
        exact absurd hc2.symm (not_crosses_next w₂ g)
      · exact Or.inr (Or.inl ⟨ha, hb⟩)
      · exact Or.inr (Or.inr ⟨ha, hb⟩)
    · exact Or.inl ((cs1 c d).2 ((h₂.cross c d hE).1 hc2))
  · -- over
    intro c d hc
    have hc0 := (cs1 c d).1 hc
    rw [os1, os2]
    exact (h₁.over c d hc0).trans (h₂.over c d hc0).symm
  · -- left
    intro c d hc
    have hc0 := (cs1 c d).1 hc
    rw [ls1, ls2]
    exact (h₁.left c d hc0).trans (h₂.left c d hc0).symm
  · -- flip
    intro h hc
    have he0 := (cs1 (next g) h).1 hc
    obtain ⟨hg0, -, -⟩ := thr h he0
    rw [bs2, bs1]
    refine xParam_lt_iff_of_edgeTripleDet_mul_neg (c01 h g hg0.symm) (c01 h (next g) he0.symm)
      (c02 h g hg0.symm) (c02 h (next g) he0.symm)
      ((h₁.left h g hg0.symm).trans (h₂.left h g hg0.symm).symm)
      ((h₁.left h (next g) he0.symm).trans (h₂.left h (next g) he0.symm).symm) ?_
    rw [edgeTripleDet_next, edgeTripleDet_next]
    have hl := mul_pos_of_mul_pos_of_mul_pos (h₁.through_side h he0) (h₂.through_side h he0)
    have hs := mul_neg_of_mul_pos_of_mul_neg hσ₁ hσ₂
    have e : lineSide shadowL next w₁ h (next g) * lineSide shadowL next w₁ g (next (next g)) *
        (lineSide shadowL next w₂ h (next g) * lineSide shadowL next w₂ g (next (next g))) =
        lineSide shadowL next w₁ h (next g) * lineSide shadowL next w₂ h (next g) *
          (lineSide shadowL next w₁ g (next (next g)) *
            lineSide shadowL next w₂ g (next (next g))) := by ring
    rw [e]
    exact mul_neg_of_pos_of_neg hl hs
  · -- before
    intro c d d' hd hd' hnot
    have hd0 := (cs1 c d).1 hd
    have hd0' := (cs1 c d').1 hd'
    rw [bs1, bs2]
    by_cases hdd : d = d'
    · rw [hdd]
      exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · have hne : xParam shadowL next v₀ c d ≠ xParam shadowL next v₀ c d' := fun heq => by
        obtain ⟨hthr, hcase⟩ := fold_only hs₀ hm hρ honly hd0 hd0' hdd heq
        exact hnot ⟨(cs1 (next g) c).2 hthr, hcase⟩
      exact (h₁.before c d d' hd0 hd0' hne).trans (h₂.before c d d' hd0 hd0' hne).symm
  · -- adj
    intro h hc d hd hdg hde
    have he0 := (cs1 (next g) h).1 hc
    obtain ⟨hg0, -, q⟩ := thr h he0
    have hd0 := (cs1 h d).1 hd
    have m1 : xParam shadowL next v₀ h d ≠ xParam shadowL next v₀ h g := fun heq => by
      obtain ⟨-, hcase⟩ := fold_only hs₀ hm hρ honly hd0 hg0.symm hdg heq
      rcases hcase with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact hdg e1
      · exact hde e1
    have m2 : xParam shadowL next v₀ h d ≠ xParam shadowL next v₀ h (next g) := by
      rw [← q]
      exact m1
    rw [bs1, bs1]
    have i1 := h₁.before h d g hd0 hg0.symm m1
    have i2 := h₁.before h d (next g) hd0 he0.symm m2
    rw [q] at i1
    exact i1.trans i2.symm
  · -- split
    intro d hd
    have hd0 := (cs1 g d).1 hd
    rw [bs2, cs1, (h₂.place d hd0).2]
    constructor
    · intro hlt
      exact hd0.to_fold hs₀ hm hlt
    · intro hc
      obtain ⟨-, e1, -⟩ := thr d hc
      rw [e1]
      have := mul_lt_mul_of_pos_left hc.2.1.2 hs1
      linarith
  · -- nested
    intro h h' hc hc'
    have he0 := (cs1 (next g) h).1 hc
    have he0' := (cs1 (next g) h').1 hc'
    obtain ⟨hg0, e1, -⟩ := thr h he0
    obtain ⟨hg0', e1', -⟩ := thr h' he0'
    rw [bs1, bs1]
    by_cases hh : h = h'
    · rw [hh]
      exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · have m1 : xParam shadowL next v₀ (next g) h ≠ xParam shadowL next v₀ (next g) h' :=
        fun heq => by
          obtain ⟨hthr, -⟩ := fold_only hs₀ hm hρ honly he0 he0' hh heq
          exact not_crosses_self v₀ (next g) hthr
      have m2 : xParam shadowL next v₀ g h ≠ xParam shadowL next v₀ g h' := by
        rw [e1, e1']
        intro heq
        apply m1
        have h0 : (1 - s₀) * (xParam shadowL next v₀ (next g) h -
            xParam shadowL next v₀ (next g) h') = 0 := by linarith
        rcases mul_eq_zero.1 h0 with h0 | h0
        · linarith
        · linarith
      rw [h₁.before g h h' hg0 hg0' m2, h₁.before (next g) h' h he0' he0 (Ne.symm m1), e1, e1']
      constructor
      · intro hlt
        by_contra hcon
        have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hs1.le
        linarith
      · intro hlt
        have := mul_lt_mul_of_pos_left hlt hs1
        linarith
  · -- acyclic
    intro h hc
    have he0 := (cs1 (next g) h).1 hc
    obtain ⟨hg0, -, -⟩ := thr h he0
    have hsum := gap_add_gap_of_fold (z := heightL) hs₀ hm he0
    have hu := he0.2.1.1
    have hO := h₂.over_new
    constructor
    · rintro ⟨a1, a2, a3⟩
      have b1 := (os2 _ _).1 a1
      have b2 := (h₁.over g h hg0).1 ((os1 _ _).1 a2)
      have b3 := (h₁.over h (next g) he0.symm).1 ((os1 _ _).1 a3)
      have hζ := (pos_iff_pos_of_mul_pos hO).1 b1
      have := mul_pos hu hζ
      linarith
    · rintro ⟨a1, a2, a3⟩
      have b1 := (os2 _ _).1 a1
      have b2 := (h₁.over h g hg0.symm).1 ((os1 _ _).1 a2)
      have b3 := (h₁.over (next g) h he0).1 ((os1 _ _).1 a3)
      rw [gap_swap] at b1 b2 b3
      have hζ : heightL (v₀ (next (next g))) - heightL (edgePoint next v₀ g s₀) < 0 := by
        by_contra hcon
        exact absurd hO (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (not_lt.mp hcon)))
      have := mul_neg_of_pos_of_neg hu hζ
      linarith
  · -- anti
    intro h hc
    rw [ls1, ls1]
    exact hanti h ((cs1 (next g) h).1 hc)
  · -- turn
    intro h hc
    have he0 := (cs1 (next g) h).1 hc
    obtain ⟨hg0, -, -⟩ := thr h he0
    have hl := h₁.through_side h he0
    have hl0 : lineSide shadowL next w₁ h (next g) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hl
      exact lt_irrefl _ hl
    have hT1 : edgeTripleDet shadowL next w₁ h (next g) g =
        -(lineSide shadowL next w₁ h (next g) * lineSide shadowL next w₁ g (next (next g))) := by
      rw [edgeTripleDet_swap, edgeTripleDet_next]
    have hT : edgeTripleDet shadowL next w₁ h (next g) g ≠ 0 := by
      rw [hT1]
      exact neg_ne_zero.mpr (mul_ne_zero hl0 hσ₁0)
    have e_lt : xParam shadowL next w₁ h (next g) < xParam shadowL next w₁ h g ↔
        ¬ 0 < -(lineSide shadowL next w₁ h (next g) *
          lineSide shadowL next w₁ g (next (next g))) := by
      rw [xParam_lt_iff_sign (c01 h (next g) he0.symm).1 (c01 h g hg0.symm).1 hT, hT1]
      have := hanti h he0
      tauto
    rw [bs1, ls1, ls2, e_lt, h₁.left g h hg0, pos_iff_pos_of_mul_pos h₂.left_new]
    exact turn_aux hl hg0.lineSide_next_mul_neg hσ₁

/-- **The fold event.**  Let `v τ` be a continuous family of polygonal configurations in space
and `τ₀` a time at which the configuration is embedded and the edge `next g` is folded back onto
the edge `g` in the shadow, ending at an interior point of the shadow of `g`, while the end
point of the following edge does not lie on the line of `g` in the shadow, all pairs of edges
other than `(g, next g)` and `(next (next g), g)` are stable, and every point of three shadows
of edges lies on `g` and on the folded edge or the edge after it.  If the end point of the
folded edge lies on different sides of the line of `g` shortly before and shortly after `τ₀`,
then shortly before and shortly after `τ₀` the configurations are in regular position, and
their crossing patterns differ by a fold at `g`, in one direction or the other. -/
theorem fold_of_sign_change [Finite ι] {next : ι → ι}
    {v : ℝ → ι → EuclideanSpace ℝ (Fin 3)} {τ₀ : ℝ}
    (hv : ∀ a, ContinuousAt (fun τ => v τ a) τ₀) (hemb : IsEmbedded next (v τ₀))
    {g : ι} {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : shadowL (v τ₀ (next (next g))) = shadowL (edgePoint next (v τ₀) g s₀))
    (hρ : lineSide shadowL next (v τ₀) g (next (next (next g))) ≠ 0)
    (hst : ∀ a b, ¬ FoldExc next g a b → PairStable shadowL next (v τ₀) a b)
    (honly : ∀ a b c, Crosses shadowL next (v τ₀) a b → Crosses shadowL next (v τ₀) a c →
      b ≠ c → xParam shadowL next (v τ₀) a b = xParam shadowL next (v τ₀) a c →
        (a = g ∨ b = g ∨ c = g) ∧ (a = next g ∨ a = next (next g) ∨ b = next g ∨
          b = next (next g) ∨ c = next g ∨ c = next (next g)))
    (hsign : ∃ δ > 0, ∀ s t, τ₀ - δ < s → s < τ₀ → τ₀ < t → t < τ₀ + δ →
      lineSide shadowL next (v s) g (next (next g)) *
        lineSide shadowL next (v t) g (next (next g)) < 0) :
    ∃ δ > 0, ∀ s t, τ₀ - δ < s → s < τ₀ → τ₀ < t → t < τ₀ + δ →
      Regular next (v s) ∧ Regular next (v t) ∧
        ((pattern next (v s)).Fold next (pattern next (v t)) g ∨
          (pattern next (v t)).Fold next (pattern next (v s)) g) := by
  have E := eventually_foldNear (z := heightL) hv (fun _ _ => eq_of_shadowL_eq_of_heightL_eq)
    hemb hs₀ hm hρ hst
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 E
  obtain ⟨δ₀, hδ₀, hsgn⟩ := hsign
  refine ⟨min ε δ₀, lt_min hε hδ₀, fun s t hs1 hs2 ht1 ht2 => ?_⟩
  have hm1 := min_le_left ε δ₀
  have hm2 := min_le_right ε δ₀
  have hsd : dist s τ₀ < ε := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have htd : dist t τ₀ < ε := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hNs := hball hsd
  have hNt := hball htd
  have hSS := hsgn s t (by linarith) hs2 ht1 (by linarith)
  have hσs : lineSide shadowL next (v s) g (next (next g)) ≠ 0 := fun h => by
    rw [h, zero_mul] at hSS; exact lt_irrefl _ hSS
  have hσt : lineSide shadowL next (v t) g (next (next g)) ≠ 0 := fun h => by
    rw [h, mul_zero] at hSS; exact lt_irrefl _ hSS
  refine ⟨regular_iff_projRegular.2 (hNs.projRegular hs₀ hm hρ hst honly hσs),
    regular_iff_projRegular.2 (hNt.projRegular hs₀ hm hρ hst honly hσt), ?_⟩
  rcases lt_or_gt_of_ne (mul_ne_zero hσs hρ) with hneg | hpos
  · right
    refine fold_of_foldNear hs₀ hm hρ honly hNt hNs ?_ hneg
    refine mul_pos_of_mul_neg_of_mul_neg (c := lineSide shadowL next (v s) g (next (next g)))
      ?_ ?_
    · rw [mul_comm]; exact hSS
    · rw [mul_comm]; exact hneg
  · left
    refine fold_of_foldNear hs₀ hm hρ honly hNs hNt hpos ?_
    have := mul_neg_of_mul_pos_of_mul_neg (a := lineSide shadowL next (v τ₀) g
      (next (next (next g)))) (c := lineSide shadowL next (v s) g (next (next g)))
      (b := lineSide shadowL next (v t) g (next (next g))) (by rw [mul_comm]; exact hpos)
      (by rw [mul_comm]; exact hSS)
    rw [mul_comm]
    exact this

end Reidemeister
