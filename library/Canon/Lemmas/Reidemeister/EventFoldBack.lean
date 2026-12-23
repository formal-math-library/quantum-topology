/-
The second fold event of a moving polygon: in the projection an edge is folded back onto the edge
after it.
-/
import Canon.Lemmas.Reidemeister.EventFold

/-!
# The fold event at the start of an edge

This is the mirror image of the event treated in `Canon.Lemmas.Reidemeister.EventFold`.  In a
continuous family of polygonal configurations, seen through a projection onto the plane, the
edge `next f` is folded back onto the edge after it, `next (next f)`, and is the shorter one of
the two: its starting point, the vertex `next f`, projects to an interior point of the projected
edge `next (next f)`.  When the family passes through such a position, the edge `f` before the
folded one acquires or loses a crossing with `next (next f)`, and every edge that crosses the
folded edge exchanges the order of its crossings with `next f` and with `next (next f)`.

* `Reidemeister.Crosses.of_foldBack`, `Reidemeister.Crosses.to_foldBack`: in the folded position
  the edges crossing the folded edge are the edges crossing the edge after it ahead of the
  starting point of the folded edge.
* `Reidemeister.FoldBackNear`: what a configuration near a folded position satisfies, and
  `Reidemeister.eventually_foldBackNear`: all nearby configurations of the family satisfy it.
* `Reidemeister.FoldBackNear.projRegular`: a nearby configuration whose edge `next f` is not
  folded back exactly is regular.
* `Reidemeister.foldBack_of_sign_change`: for polygons in space, the crossing patterns shortly
  before and shortly after the folded position differ by `Reidemeister.Pattern.FoldBack`.
-/

open Set Filter Topology Diagram

namespace Reidemeister

/-- The sign rule behind the field `turn` of a fold at the start of an edge. -/
theorem turn_aux' {l σ ρ L D Pl : ℝ} (h1 : 0 < l * L) (h2 : 0 < L * D) (h3 : 0 < σ * ρ)
    (h4 : Pl * ρ < 0) : ((¬ 0 < l * σ) ↔ 0 < D) ↔ 0 < Pl := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨hl, hL⟩ | ⟨hl, hL⟩
  · have hD : 0 < D := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨-, hD⟩ | ⟨hL', -⟩
      · exact hD
      · linarith
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h3 with ⟨hσ, hρ⟩ | ⟨hσ, hρ⟩
    · have := mul_pos hl hσ
      have hP : Pl < 0 := by
        rcases mul_neg_iff.mp h4 with ⟨-, hρ'⟩ | ⟨hP, -⟩
        · linarith
        · exact hP
      exact iff_of_false (fun hx => absurd this (hx.2 hD)) (not_lt.mpr hP.le)
    · have := mul_neg_of_pos_of_neg hl hσ
      have hP : 0 < Pl := by
        rcases mul_neg_iff.mp h4 with ⟨hP, -⟩ | ⟨-, hρ'⟩
        · exact hP
        · linarith
      exact iff_of_true (iff_of_true (not_lt.mpr this.le) hD) hP
  · have hD : D < 0 := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with ⟨hL', -⟩ | ⟨-, hD⟩
      · linarith
      · exact hD
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h3 with ⟨hσ, hρ⟩ | ⟨hσ, hρ⟩
    · have := mul_neg_of_neg_of_pos hl hσ
      have hP : Pl < 0 := by
        rcases mul_neg_iff.mp h4 with ⟨-, hρ'⟩ | ⟨hP, -⟩
        · linarith
        · exact hP
      exact iff_of_false (fun hx => absurd (hx.1 (not_lt.mpr this.le)) (not_lt.mpr hD.le))
        (not_lt.mpr hP.le)
    · have := mul_pos_of_neg_of_neg hl hσ
      have hP : 0 < Pl := by
        rcases mul_neg_iff.mp h4 with ⟨hP, -⟩ | ⟨-, hρ'⟩
        · exact hP
        · linarith
      exact iff_of_true (iff_of_false (not_not.mpr this) (not_lt.mpr hD.le)) hP

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (z : E →L[ℝ] ℝ)

variable {π z} {next : ι → ι}

/-- The side of the end point of the next edge with respect to the line of an edge is the side
of the starting point of the edge with respect to the line of the next edge. -/
theorem lineSide_next_next (v : ι → E) (g : ι) :
    lineSide π next v g (next (next g)) = lineSide π next v (next g) g := by
  have h := planeDet_pdir_eq_lineSide (π := π) (next := next) v g (next g)
  rw [lineSide_self, sub_zero] at h
  rw [← planeDet_pdir_next, h]

/-- At a crossing of the edges `g` and `h`, the starting point of `g` lies on the side of the
line of `h` given by the sign of the crossing. -/
theorem Crosses.lineSide_mul_pos {v : ι → E} {g h : ι} (hc : Crosses π next v g h) :
    0 < lineSide π next v h g * planeDet (pdir π next v g) (pdir π next v h) := by
  have hx := xParam_eq_lineSide_div (π := π) (next := next) v g h
  have hd := planeDet_pdir_eq_lineSide (π := π) (next := next) v g h
  have hne := hc.1
  rw [hd] at hne
  rw [eq_div_iff hne] at hx
  have h1 := hc.2.1.1
  rw [hd]
  have h2 : 0 < (lineSide π next v h g - lineSide π next v h (next g)) ^ 2 := by positivity
  have h3 := mul_pos h1 h2
  have e := congrArg (· * (lineSide π next v h g - lineSide π next v h (next g))) hx
  beta_reduce at e
  nlinarith

/-! ### The folded position -/

section Static

variable {v : ι → E} {g : ι} {s₀ : ℝ}

/-- In the folded position the projected vector of the folded edge is a negative multiple of the
projected vector of the edge after it. -/
theorem pdir_of_foldBack (hm : π (v g) = π (edgePoint next v (next g) s₀)) :
    pdir π next v g = -s₀ • pdir π next v (next g) := by
  rw [pdir, hm, map_edgePoint]
  module

/-- In the folded position the projection of the folded edge lies on the projection of the edge
after it. -/
theorem map_edgePoint_of_foldBack (hm : π (v g) = π (edgePoint next v (next g) s₀)) (u : ℝ) :
    π (edgePoint next v g u) = π (edgePoint next v (next g) (s₀ * (1 - u))) := by
  rw [map_edgePoint, map_edgePoint, pdir_of_foldBack hm, hm, map_edgePoint]
  module

/-- The point of the edge after the folded one above or below a point of the folded edge. -/
theorem edgePoint_next_sub_edgePoint (v : ι → E) (g : ι) (s₀ u : ℝ) :
    edgePoint next v (next g) (s₀ * (1 - u)) - edgePoint next v g u =
      (1 - u) • (edgePoint next v (next g) s₀ - v g) := by
  simp only [edgePoint]
  module

/-- In the folded position an edge that crosses the folded edge crosses the edge after it, at
the same point. -/
theorem Crosses.of_foldBack (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : π (v g) = π (edgePoint next v (next g) s₀)) {h : ι} (hc : Crosses π next v g h) :
    Crosses π next v (next g) h ∧
      xParam π next v (next g) h = s₀ * (1 - xParam π next v g h) ∧
      xParam π next v h (next g) = xParam π next v h g := by
  have hd : planeDet (pdir π next v (next g)) (pdir π next v h) ≠ 0 := by
    intro h0
    apply hc.1
    rw [pdir_of_foldBack hm, planeDet_smul_left, h0, mul_zero]
  have e := hc.map_edgePoint_eq
  rw [map_edgePoint_of_foldBack hm] at e
  obtain ⟨e1, e2⟩ := xParam_of_map_edgePoint_eq hd e
  have h1 := hc.2.1.1
  have h2 := hc.2.1.2
  have h3 : 0 < s₀ * (1 - xParam π next v g h) := mul_pos hs₀.1 (by linarith)
  have h4 : s₀ * (1 - xParam π next v g h) < s₀ := by
    have := mul_lt_mul_of_pos_left h1 hs₀.1
    linarith
  refine ⟨⟨hd, ?_, ?_⟩, e1.symm, e2.symm⟩
  · rw [← e1]
    exact ⟨h3, by linarith [hs₀.2]⟩
  · rw [← e2]
    exact hc.2.2

/-- In the folded position an edge that crosses the edge after the folded one ahead of the
starting point of the folded edge crosses the folded edge. -/
theorem Crosses.to_foldBack (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : π (v g) = π (edgePoint next v (next g) s₀)) {h : ι}
    (hc : Crosses π next v (next g) h) (hlt : xParam π next v (next g) h < s₀) :
    Crosses π next v g h := by
  have hd : planeDet (pdir π next v g) (pdir π next v h) ≠ 0 := by
    rw [pdir_of_foldBack hm, planeDet_smul_left]
    exact mul_ne_zero (neg_ne_zero.mpr hs₀.1.ne') hc.1
  have e := hc.map_edgePoint_eq
  have hu : s₀ * (1 - (1 - xParam π next v (next g) h / s₀)) = xParam π next v (next g) h := by
    have := hs₀.1.ne'
    field_simp
    ring
  rw [← hu, ← map_edgePoint_of_foldBack hm] at e
  obtain ⟨e1, e2⟩ := xParam_of_map_edgePoint_eq hd e
  have h1 : 0 < xParam π next v (next g) h / s₀ := div_pos hc.2.1.1 hs₀.1
  have h2 : xParam π next v (next g) h / s₀ < 1 := by
    rw [div_lt_one hs₀.1]
    exact hlt
  refine ⟨hd, ?_, ?_⟩
  · rw [← e1]
    exact ⟨by linarith, by linarith⟩
  · rw [← e2]
    exact hc.2.2

/-- In the folded position, the heights of the folded edge, the edge after it and an edge `h`
that crosses them, compared over the crossing point. -/
theorem gap_add_gap_of_foldBack (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : π (v g) = π (edgePoint next v (next g) s₀)) {h : ι} (hc : Crosses π next v g h) :
    gap π z next v (next g) h + gap π z next v h g =
      -((1 - xParam π next v g h) * (z (v g) - z (edgePoint next v (next g) s₀))) := by
  obtain ⟨-, e1, e2⟩ := hc.of_foldBack hs₀ hm
  have key := congrArg z (edgePoint_next_sub_edgePoint (next := next) v g s₀
    (xParam π next v g h))
  rw [map_sub, map_smul, map_sub, smul_eq_mul] at key
  simp only [gap]
  rw [e1, e2]
  linarith

end Static

section Static'

variable {v : ι → E} {f : ι} {s₀ : ℝ}

/-- In the folded position the edge after the folded one is not degenerate in the projection and
the three vertices of the two edges before it are different. -/
theorem ne_of_foldBack (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : π (v (next f)) = π (edgePoint next v (next (next f)) s₀))
    (hρ : lineSide π next v (next (next f)) f ≠ 0) :
    f ≠ next f ∧ f ≠ next (next f) ∧ next f ≠ next (next f) := by
  have hd : pdir π next v (next (next f)) ≠ 0 := by
    intro h0
    apply hρ
    rw [lineSide, h0, planeDet_zero_left]
  have h0 : lineSide π next v (next (next f)) (next f) = 0 := by
    rw [lineSide, hm, map_edgePoint, add_sub_cancel_left, planeDet_smul_right, planeDet_self,
      mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact hρ ((congrArg (lineSide π next v (next (next f))) h).trans h0)
  · intro h
    exact hρ ((congrArg (lineSide π next v (next (next f))) h).trans (lineSide_self v _))
  · intro h
    rw [← h, map_edgePoint] at hm
    rw [← h] at hd
    have h1 : s₀ • pdir π next v (next f) = 0 := by
      have := hm
      nth_rewrite 1 [← add_zero (π (v (next f)))] at this
      exact (add_left_cancel this).symm
    exact hd ((smul_eq_zero.mp h1).resolve_left hs₀.1.ne')

/-- In the folded position the edge before the folded one ends on the edge after the folded one,
so the two do not cross. -/
theorem not_crosses_of_foldBack
    (hm : π (v (next f)) = π (edgePoint next v (next (next f)) s₀))
    (hρ : lineSide π next v (next (next f)) f ≠ 0) :
    ¬ Crosses π next v f (next (next f)) := fun hc => by
  have h0 := hc.2.1.2
  rw [(xParam_of_end v hm hρ).2.1] at h0
  exact lt_irrefl _ h0

/-- In the folded position, two crossings lie at the same place of an edge `a` only if `a`
crosses the folded edge and the edge after it at that place, provided every point of three
projected edges lies on the edge after the folded one and on the folded edge or the edge before
it. -/
theorem foldBack_only (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : π (v (next f)) = π (edgePoint next v (next (next f)) s₀))
    (hρ : lineSide π next v (next (next f)) f ≠ 0)
    (honly : ∀ a b c, Crosses π next v a b → Crosses π next v a c → b ≠ c →
      xParam π next v a b = xParam π next v a c →
        (a = next (next f) ∨ b = next (next f) ∨ c = next (next f)) ∧
          (a = f ∨ a = next f ∨ b = f ∨ b = next f ∨ c = f ∨ c = next f))
    {a b c : ι} (hb : Crosses π next v a b) (hc : Crosses π next v a c) (hbc : b ≠ c)
    (heq : xParam π next v a b = xParam π next v a c) :
    Crosses π next v (next f) a ∧
      ((b = next f ∧ c = next (next f)) ∨ (b = next (next f) ∧ c = next f)) := by
  obtain ⟨-, hfe, hge⟩ := ne_of_foldBack hs₀ hm hρ
  obtain ⟨dNew, pNew1, -⟩ := xParam_of_end v hm hρ
  have hdNew : planeDet (pdir π next v f) (pdir π next v (next (next f))) ≠ 0 := by
    rw [dNew]; exact hρ
  have n1 : ¬ Crosses π next v (next f) (next (next f)) := not_crosses_next v (next f)
  have n2 : ¬ Crosses π next v f (next (next f)) := not_crosses_of_foldBack hm hρ
  -- an edge does not cross the edge before the folded one and the edge after it at the same place
  have K : ∀ a, Crosses π next v a (next (next f)) → Crosses π next v a f →
      xParam π next v a (next (next f)) ≠ xParam π next v a f := by
    intro a h1 h2 he
    have e1 := h1.map_edgePoint_eq
    have e2 := h2.map_edgePoint_eq
    rw [he] at e1
    have e3 := (xParam_of_map_edgePoint_eq hdNew (e2.symm.trans e1)).1
    rw [pNew1] at e3
    exact h2.2.2.2.ne e3
  obtain ⟨h1, h2⟩ := honly a b c hb hc hbc heq
  rcases h1 with h1 | h1 | h1
  · -- the edge `a` is the edge after the folded one
    exfalso
    rw [h1] at hb hc h2
    rcases h2 with h | h | h | h | h | h
    · exact hfe h.symm
    · exact hge h.symm
    · exact n2 (h ▸ hb).symm
    · exact n1 (h ▸ hb).symm
    · exact n2 (h ▸ hc).symm
    · exact n1 (h ▸ hc).symm
  · rw [h1] at hb heq
    rcases h2 with h | h | h | h | h | h
    · exact absurd (h ▸ hb) n2
    · exact absurd (h ▸ hb) n1
    · exact absurd (h1.symm.trans h) (Ne.symm hfe)
    · exact absurd (h1.symm.trans h) (Ne.symm hge)
    · exact absurd (h ▸ heq) (K a hb (h ▸ hc))
    · exact ⟨(h ▸ hc).symm, Or.inr ⟨h1, h⟩⟩
  · rw [h1] at hc heq
    rcases h2 with h | h | h | h | h | h
    · exact absurd (h ▸ hc) n2
    · exact absurd (h ▸ hc) n1
    · exact absurd (h ▸ heq).symm (K a hc (h ▸ hb))
    · exact ⟨(h ▸ hb).symm, Or.inl ⟨h, h1⟩⟩
    · exact absurd (h1.symm.trans h) (Ne.symm hfe)
    · exact absurd (h1.symm.trans h) (Ne.symm hge)

end Static'

/-! ### Near the folded position -/

variable (π z)

/-- The ordered pairs of edges involved in the event in which the edge `next f` is folded back
onto the edge `next (next f)`: the pairs `(next f, next (next f))` and `(f, next (next f))` and
their transposes. -/
def FoldBackExc (next : ι → ι) (f a b : ι) : Prop :=
  (a = next f ∧ b = next (next f)) ∨ (a = next (next f) ∧ b = next f) ∨
    (a = f ∧ b = next (next f)) ∨ (a = next (next f) ∧ b = f)

/-- The configuration `w` is near the configuration `v₀`, in which the edge `next f` is folded
back onto the edge `next (next f)` and starts at the point of parameter `s` of the projected
edge `next (next f)`: the crossing pattern of `w` is that of `v₀` except for the pairs
`(next f, next (next f))` and `(f, next (next f))`, and the crossing of the edge `f` with
`next (next f)`, if present, lies where the folded edge started. -/
structure FoldBackNear (next : ι → ι) (v₀ w : ι → E) (f : ι) (s : ℝ) : Prop where
  /-- The pairs not involved in the event are stable. -/
  stable : ∀ a b, ¬ FoldBackExc next f a b → PairStable π next w a b
  /-- The pairs not involved in the event cross as in `v₀`. -/
  cross : ∀ a b, ¬ FoldBackExc next f a b → (Crosses π next w a b ↔ Crosses π next v₀ a b)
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
  /-- The edge before the folded one crosses the edge after it when its two end points are on
  opposite sides of the line of that edge. -/
  cross_new : Crosses π next w f (next (next f)) ↔
    lineSide π next w (next (next f)) (next f) * lineSide π next v₀ (next (next f)) f < 0
  /-- The side of the start of the edge before the folded one is that of `v₀`. -/
  side : 0 < lineSide π next w (next (next f)) f * lineSide π next v₀ (next (next f)) f
  /-- The crossing with the edge after the folded one comes last on the edge before it. -/
  last : ∀ d, Crosses π next v₀ f d → xParam π next w f d < xParam π next w f (next (next f))
  /-- On the edge after the folded one, the crossing with the edge before it lies where the
  folded edge started. -/
  place : ∀ d, Crosses π next v₀ (next (next f)) d →
    (xParam π next w (next (next f)) d < xParam π next w (next (next f)) f ↔
        xParam π next v₀ (next (next f)) d < s) ∧
      (xParam π next w (next (next f)) f < xParam π next w (next (next f)) d ↔
        s < xParam π next v₀ (next (next f)) d)
  /-- The upper strand of the crossing of the edge before the folded one with the edge after
  it. -/
  over_new : 0 < gap π z next w f (next (next f)) *
    (z (v₀ (next f)) - z (edgePoint next v₀ (next (next f)) s))
  /-- The sign of the crossing of the edge before the folded one with the edge after it. -/
  left_new : planeDet (pdir π next w (next (next f))) (pdir π next w f) *
    lineSide π next v₀ (next (next f)) f < 0
  /-- The common vertex of the folded edge and the edge after it stays on its side of the edges
  that cross the folded edge. -/
  through_side : ∀ h, Crosses π next v₀ (next f) h →
    0 < lineSide π next w h (next (next f)) * lineSide π next v₀ h (next (next f))

variable {π z}

section Family

variable {X : Type*} [TopologicalSpace X] {v : X → ι → E} {x₀ : X}

/-- **The crossing pattern near a folded position.**  Let `v x₀` be an embedded configuration of
a continuous family in which the starting point of the edge `next f` projects to an interior
point of the projected edge `next (next f)`, the starting point of the edge `f` does not project
onto the line of `next (next f)`, and every pair of edges other than `(next f, next (next f))`
and `(f, next (next f))` is stable.  Then all configurations of the family near `v x₀` are near
it in the sense of `Reidemeister.FoldBackNear`. -/
theorem eventually_foldBackNear [Finite ι] (hv : ∀ a, ContinuousAt (fun x => v x a) x₀)
    (hπz : ∀ x y : E, π x = π y → z x = z y → x = y) (hemb : IsEmbedded next (v x₀))
    {f : ι} {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : π (v x₀ (next f)) = π (edgePoint next (v x₀) (next (next f)) s₀))
    (hρ : lineSide π next (v x₀) (next (next f)) f ≠ 0)
    (hst : ∀ a b, ¬ FoldBackExc next f a b → PairStable π next (v x₀) a b) :
    ∀ᶠ x in 𝓝 x₀, FoldBackNear π z next (v x₀) (v x) f s₀ := by
  obtain ⟨hfg, hfe, hge⟩ := ne_of_foldBack hs₀ hm hρ
  obtain ⟨dNew, pNew1, pNew2⟩ := xParam_of_end (v x₀) hm hρ
  have hdNew : planeDet (pdir π next (v x₀) f) (pdir π next (v x₀) (next (next f))) ≠ 0 := by
    rw [dNew]; exact hρ
  have hdNew' : planeDet (pdir π next (v x₀) (next (next f))) (pdir π next (v x₀) f) ≠ 0 := by
    rw [planeDet_swap]; exact neg_ne_zero.mpr hdNew
  have hζ : z (v x₀ (next f)) - z (edgePoint next (v x₀) (next (next f)) s₀) ≠ 0 :=
    sub_ne_zero.mpr (height_ne_of_isEmbedded hπz hemb hs₀ hm)
  -- the pairs not involved in the event
  have P1 : ∀ᶠ x in 𝓝 x₀, ∀ a b, ¬ FoldBackExc next f a b → PairStable π next (v x) a b ∧
      (Crosses π next (v x) a b ↔ Crosses π next (v x₀) a b) := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hE : FoldBackExc next f a b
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
  -- the edge before the folded one
  have C := eventually_crosses_iff_of_end hv hs₀ hm hρ
  have S : ∀ᶠ x in 𝓝 x₀, 0 < lineSide π next (v x) (next (next f)) f *
      lineSide π next (v x₀) (next (next f)) f :=
    ((continuousAt_lineSide (π := π) (next := next) hv (next (next f)) f).mul
      continuousAt_const).eventually (Ioi_mem_nhds (mul_self_pos.mpr hρ))
  have L : ∀ᶠ x in 𝓝 x₀, ∀ d, Crosses π next (v x₀) f d →
      xParam π next (v x) f d < xParam π next (v x) f (next (next f)) := by
    refine eventually_all.2 fun d => ?_
    by_cases hc : Crosses π next (v x₀) f d
    · filter_upwards [eventually_xParam_lt hv hc.1 hdNew (by rw [pNew1]; exact hc.2.1.2)]
        with x hx _
      exact hx
    · exact Eventually.of_forall fun x hc' => absurd hc' hc
  -- a crossing of the edge after the folded one does not lie at the start of the folded edge
  have hne : ∀ d, Crosses π next (v x₀) (next (next f)) d →
      xParam π next (v x₀) (next (next f)) d ≠ s₀ := by
    intro d hc
    refine xParam_ne_of_pairRegular hm hc (hst (next f) d ?_).pairRegular
    have hde : d ≠ next (next f) := fun e => not_crosses_self (v x₀) (next (next f)) (e ▸ hc)
    rintro (⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩)
    · exact hde e
    · exact hge e
    · exact hfg e.symm
    · exact hge e
  have A : ∀ᶠ x in 𝓝 x₀, ∀ d, Crosses π next (v x₀) (next (next f)) d →
      (xParam π next (v x) (next (next f)) d < xParam π next (v x) (next (next f)) f ↔
          xParam π next (v x₀) (next (next f)) d < s₀) ∧
        (xParam π next (v x) (next (next f)) f < xParam π next (v x) (next (next f)) d ↔
          s₀ < xParam π next (v x₀) (next (next f)) d) := by
    refine eventually_all.2 fun d => ?_
    by_cases hc : Crosses π next (v x₀) (next (next f)) d
    · rcases (hne d hc).lt_or_gt with hlt | hgt
      · filter_upwards [eventually_xParam_lt hv hc.1 hdNew' (by rw [pNew2]; exact hlt)]
          with x hx _
        exact ⟨iff_of_true hx hlt, iff_of_false (not_lt.mpr hx.le) (not_lt.mpr hlt.le)⟩
      · filter_upwards [eventually_xParam_lt hv hdNew' hc.1 (by rw [pNew2]; exact hgt)]
          with x hx _
        exact ⟨iff_of_false (not_lt.mpr hx.le) (not_lt.mpr hgt.le), iff_of_true hx hgt⟩
    · exact Eventually.of_forall fun x hc' => absurd hc' hc
  have O : ∀ᶠ x in 𝓝 x₀, 0 < gap π z next (v x) f (next (next f)) *
      (z (v x₀ (next f)) - z (edgePoint next (v x₀) (next (next f)) s₀)) :=
    ((tendsto_gap_of_end (z := z) hv hm hρ).mul_const _).eventually
      (Ioi_mem_nhds (mul_self_pos.mpr hζ))
  have D : ∀ᶠ x in 𝓝 x₀, planeDet (pdir π next (v x) (next (next f))) (pdir π next (v x) f) *
      lineSide π next (v x₀) (next (next f)) f < 0 := by
    have hc : ContinuousAt (fun x =>
        planeDet (pdir π next (v x) (next (next f))) (pdir π next (v x) f) *
          lineSide π next (v x₀) (next (next f)) f) x₀ :=
      (continuousAt_planeDet_pdir (π := π) (next := next) hv (next (next f)) f).mul
        continuousAt_const
    refine hc.eventually (Iio_mem_nhds ?_)
    beta_reduce
    rw [planeDet_swap, dNew]
    have := mul_self_pos.mpr hρ
    linarith
  have T : ∀ᶠ x in 𝓝 x₀, ∀ h, Crosses π next (v x₀) (next f) h →
      0 < lineSide π next (v x) h (next (next f)) *
        lineSide π next (v x₀) h (next (next f)) := by
    refine eventually_all.2 fun h => ?_
    by_cases hc : Crosses π next (v x₀) (next f) h
    · have h0 : lineSide π next (v x₀) h (next (next f)) ≠ 0 := by
        intro h0
        have := ((crosses_iff_lineSide (v x₀) (next f) h).1 hc).1
        rw [h0, mul_zero] at this
        exact lt_irrefl _ this
      filter_upwards [((continuousAt_lineSide (π := π) (next := next) hv h (next (next f))).mul
        continuousAt_const).eventually (Ioi_mem_nhds (mul_self_pos.mpr h0))] with x hx _
      exact hx
    · exact Eventually.of_forall fun x hc' => absurd hc' hc
  filter_upwards [P1, P2, P3, P4, C, S, L, A, O, D, T]
    with x hP1 hP2 hP3 hP4 hC hS hL hA hO hD hT
  refine ⟨fun a b hab => (hP1 a b hab).1, fun a b hab => (hP1 a b hab).2, hP2, hP3, hP4, ?_,
    hS, hL, hA, hO, hD, hT⟩
  rw [hC]
  exact (mul_neg_iff_mul_neg_of_mul_pos hS).symm

end Family

/-- **Regularity near a folded position.**  A configuration near a folded position, in which the
starting point of the folded edge does not project onto the line of the edge after it, has a
regular projection, provided that in the folded position every point of three projected edges
lies on the edge after the folded one and on the folded edge or the edge before it. -/
theorem FoldBackNear.projRegular {v₀ w : ι → E} {f : ι} {s₀ : ℝ}
    (hN : FoldBackNear π z next v₀ w f s₀) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : π (v₀ (next f)) = π (edgePoint next v₀ (next (next f)) s₀))
    (hρ : lineSide π next v₀ (next (next f)) f ≠ 0)
    (hst : ∀ a b, ¬ FoldBackExc next f a b → PairStable π next v₀ a b)
    (honly : ∀ a b c, Crosses π next v₀ a b → Crosses π next v₀ a c → b ≠ c →
      xParam π next v₀ a b = xParam π next v₀ a c →
        (a = next (next f) ∨ b = next (next f) ∨ c = next (next f)) ∧
          (a = f ∨ a = next f ∨ b = f ∨ b = next f ∨ c = f ∨ c = next f))
    (hσ : lineSide π next w (next (next f)) (next f) ≠ 0) : ProjRegular π next w := by
  obtain ⟨hfg, hfe, hge⟩ := ne_of_foldBack hs₀ hm hρ
  have hfold : NoFold π next w (next f) :=
    Or.inl (by rw [planeDet_pdir_next, lineSide_next_next]; exact hσ)
  have hnew : PairRegular π next w f (next (next f)) := by
    by_cases hc : Crosses π next w f (next (next f))
    · exact hc.pairRegular
    · refine (projDisjoint_of_lineSide_mul_pos ?_).pairRegular
      have h1 : 0 < lineSide π next w (next (next f)) (next f) *
          lineSide π next v₀ (next (next f)) f :=
        lt_of_le_of_ne (not_lt.mp fun h => hc (hN.cross_new.2 h))
          (Ne.symm (mul_ne_zero hσ hρ))
      exact mul_pos_of_mul_pos_of_mul_pos hN.side h1
  -- two crossings of which one is the new crossing
  have aux : ∀ a b c, Crosses π next w a b → Crosses π next w a c → b ≠ c →
      FoldBackExc next f a b → xParam π next w a b ≠ xParam π next w a c := by
    intro a b c hb hc hbc hE
    rcases hE with ⟨ha, hb'⟩ | ⟨ha, hb'⟩ | ⟨ha, hb'⟩ | ⟨ha, hb'⟩
    · rw [ha, hb'] at hb
      exact absurd hb (not_crosses_next w (next f))
    · rw [ha, hb'] at hb
      exact absurd hb.symm (not_crosses_next w (next f))
    · have hEc : ¬ FoldBackExc next f a c := by
        rw [ha]
        rintro (⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩)
        · exact hfg e
        · exact hfe e
        · exact hbc (hb'.trans e.symm)
        · exact hfe e
      have hc0 := (hN.cross a c hEc).1 hc
      rw [ha] at hc0 ⊢
      rw [hb']
      exact (hN.last c hc0).ne'
    · have hEc : ¬ FoldBackExc next f a c := by
        rw [ha]
        rintro (⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩ | ⟨-, e⟩)
        · exact hge e.symm
        · rw [ha, e] at hc
          exact not_crosses_next w (next f) hc.symm
        · exact hfe e.symm
        · exact hbc (hb'.trans e.symm)
      have hc0 := (hN.cross a c hEc).1 hc
      rw [ha] at hc0 ⊢
      rw [hb']
      have hce : c ≠ next (next f) := fun e => not_crosses_self v₀ (next (next f)) (e ▸ hc0)
      have hne : xParam π next v₀ (next (next f)) c ≠ s₀ := by
        refine xParam_ne_of_pairRegular hm hc0 (hst (next f) c ?_).pairRegular
        rintro (⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩)
        · exact hce e
        · exact hge e
        · exact hfg e.symm
        · exact hge e
      obtain ⟨p1, p2⟩ := hN.place c hc0
      intro heq
      rw [heq] at p1 p2
      rcases hne.lt_or_gt with hlt | hgt
      · exact lt_irrefl _ (p1.2 hlt)
      · exact lt_irrefl _ (p2.2 hgt)
  refine ⟨fun a b => ?_, fun a b c hb hc hbc heq => ?_⟩
  · by_cases hE : FoldBackExc next f a b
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
  · by_cases hEb : FoldBackExc next f a b
    · exact aux a b c hb hc hbc hEb heq
    by_cases hEc : FoldBackExc next f a c
    · exact aux a c b hc hb (Ne.symm hbc) hEc heq.symm
    have hb0 := (hN.cross a b hEb).1 hb
    have hc0 := (hN.cross a c hEc).1 hc
    by_cases h00 : xParam π next v₀ a b = xParam π next v₀ a c
    · obtain ⟨hthr, hcase⟩ := foldBack_only hs₀ hm hρ honly hb0 hc0 hbc h00
      have hl := hN.through_side a hthr
      have hl0 : lineSide π next w a (next (next f)) ≠ 0 := fun h => by
        rw [h, zero_mul] at hl
        exact lt_irrefl _ hl
      have hT : edgeTripleDet π next w a (next f) (next (next f)) ≠ 0 := by
        rw [edgeTripleDet_next, lineSide_next_next]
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

/-- Two configurations near a folded position, with the starting point of the folded edge on
different sides of the line of the edge after it, have crossing patterns that differ by a fold:
in the second one the edge `f` before the folded one crosses the edge after it. -/
theorem foldBack_of_foldBackNear {next : ι → ι} {v₀ w₁ w₂ : ι → EuclideanSpace ℝ (Fin 3)}
    {f : ι} {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : shadowL (v₀ (next f)) = shadowL (edgePoint next v₀ (next (next f)) s₀))
    (hρ : lineSide shadowL next v₀ (next (next f)) f ≠ 0)
    (honly : ∀ a b c, Crosses shadowL next v₀ a b → Crosses shadowL next v₀ a c → b ≠ c →
      xParam shadowL next v₀ a b = xParam shadowL next v₀ a c →
        (a = next (next f) ∨ b = next (next f) ∨ c = next (next f)) ∧
          (a = f ∨ a = next f ∨ b = f ∨ b = next f ∨ c = f ∨ c = next f))
    (h₁ : FoldBackNear shadowL heightL next v₀ w₁ f s₀)
    (h₂ : FoldBackNear shadowL heightL next v₀ w₂ f s₀)
    (hσ₁ : 0 < lineSide shadowL next w₁ (next (next f)) (next f) *
      lineSide shadowL next v₀ (next (next f)) f)
    (hσ₂ : lineSide shadowL next w₂ (next (next f)) (next f) *
      lineSide shadowL next v₀ (next (next f)) f < 0) :
    (pattern next w₁).FoldBack next (pattern next w₂) f := by
  obtain ⟨hfg, hfe, hge⟩ := ne_of_foldBack hs₀ hm hρ
  have n0 : ¬ Crosses shadowL next v₀ f (next (next f)) := not_crosses_of_foldBack hm hρ
  have n1 : ¬ Crosses shadowL next w₁ f (next (next f)) := fun hc =>
    absurd (h₁.cross_new.1 hc) (not_lt.mpr hσ₁.le)
  -- exceptional pairs do not cross
  have nb0 : ∀ a b, Crosses shadowL next v₀ a b → ¬ FoldBackExc next f a b := by
    intro a b hc hE
    rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb] at hc
      exact not_crosses_next v₀ (next f) hc
    · rw [ha, hb] at hc
      exact not_crosses_next v₀ (next f) hc.symm
    · rw [ha, hb] at hc
      exact n0 hc
    · rw [ha, hb] at hc
      exact n0 hc.symm
  have nb1 : ∀ a b, Crosses shadowL next w₁ a b → ¬ FoldBackExc next f a b := by
    intro a b hc hE
    rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb] at hc
      exact not_crosses_next w₁ (next f) hc
    · rw [ha, hb] at hc
      exact not_crosses_next w₁ (next f) hc.symm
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
  have thr : ∀ h, Crosses shadowL next v₀ (next f) h →
      Crosses shadowL next v₀ (next (next f)) h ∧
      xParam shadowL next v₀ (next (next f)) h =
        s₀ * (1 - xParam shadowL next v₀ (next f) h) ∧
      xParam shadowL next v₀ h (next (next f)) = xParam shadowL next v₀ h (next f) :=
    fun h hc => hc.of_foldBack hs₀ hm
  have hanti : ∀ h, Crosses shadowL next v₀ (next f) h →
      (0 < planeDet (pdir shadowL next w₁ h) (pdir shadowL next w₁ (next f)) ↔
        ¬ 0 < planeDet (pdir shadowL next w₁ h) (pdir shadowL next w₁ (next (next f)))) := by
    intro h hg0
    obtain ⟨he0, -, -⟩ := thr h hg0
    rw [h₁.left h (next f) hg0.symm, h₁.left h (next (next f)) he0.symm, pdir_of_foldBack hm,
      planeDet_smul_right]
    have hD := he0.symm.1
    constructor
    · intro hpos hcon
      nlinarith [mul_pos hs₀.1 hcon]
    · intro hcon
      have hlt : planeDet (pdir shadowL next v₀ h) (pdir shadowL next v₀ (next (next f))) < 0 :=
        lt_of_le_of_ne (not_lt.mp hcon) hD
      nlinarith [mul_pos_of_neg_of_neg (neg_neg_of_pos hs₀.1) hlt]
  have hσ₁0 : lineSide shadowL next w₁ (next (next f)) (next f) ≠ 0 := fun h => by
    rw [h, zero_mul] at hσ₁
    exact lt_irrefl _ hσ₁
  have hT : ∀ w : ι → EuclideanSpace ℝ (Fin 3), ∀ h,
      edgeTripleDet shadowL next w h (next f) (next (next f)) =
        lineSide shadowL next w h (next (next f)) *
          lineSide shadowL next w (next (next f)) (next f) := by
    intro w h
    rw [edgeTripleDet_next, lineSide_next_next]
  refine
    { ne := ⟨hfg, hfe, hge⟩
      not_cross := fun hc => n1 (cross_iff_crosses.1 hc)
      cross_new := cross_iff_crosses.2 (h₂.cross_new.2 hσ₂)
      cross := fun c d hc => (cs2 c d).2 (c02 c d ((cs1 c d).1 hc))
      cross_old := ?_
      over := ?_
      left := ?_
      through := fun h hc => (cs1 _ h).2 (thr h ((cs1 (next f) h).1 hc)).1
      flip := ?_
      before := ?_
      adj := ?_
      last := fun d hd => (bs2 _ _ _).2 (h₂.last d ((cs1 _ d).1 hd))
      split := ?_
      nested := ?_
      acyclic := ?_
      anti := ?_
      turn := ?_ }
  · -- cross_old
    intro c d hc
    have hc2 := (cs2 c d).1 hc
    by_cases hE : FoldBackExc next f c d
    · rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb] at hc2
        exact absurd hc2 (not_crosses_next w₂ (next f))
      · rw [ha, hb] at hc2
        exact absurd hc2.symm (not_crosses_next w₂ (next f))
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
    have hg0 := (cs1 (next f) h).1 hc
    obtain ⟨he0, -, -⟩ := thr h hg0
    rw [bs2, bs1]
    refine xParam_lt_iff_of_edgeTripleDet_mul_neg (c01 h (next f) hg0.symm)
      (c01 h (next (next f)) he0.symm) (c02 h (next f) hg0.symm)
      (c02 h (next (next f)) he0.symm)
      ((h₁.left h (next f) hg0.symm).trans (h₂.left h (next f) hg0.symm).symm)
      ((h₁.left h (next (next f)) he0.symm).trans (h₂.left h (next (next f)) he0.symm).symm) ?_
    rw [hT, hT]
    have hl := mul_pos_of_mul_pos_of_mul_pos (h₁.through_side h hg0) (h₂.through_side h hg0)
    have hs := mul_neg_of_mul_pos_of_mul_neg hσ₁ hσ₂
    have e : lineSide shadowL next w₁ h (next (next f)) *
        lineSide shadowL next w₁ (next (next f)) (next f) *
        (lineSide shadowL next w₂ h (next (next f)) *
          lineSide shadowL next w₂ (next (next f)) (next f)) =
        lineSide shadowL next w₁ h (next (next f)) * lineSide shadowL next w₂ h (next (next f)) *
          (lineSide shadowL next w₁ (next (next f)) (next f) *
            lineSide shadowL next w₂ (next (next f)) (next f)) := by ring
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
        obtain ⟨hthr, hcase⟩ := foldBack_only hs₀ hm hρ honly hd0 hd0' hdd heq
        exact hnot ⟨(cs1 (next f) c).2 hthr, hcase⟩
      exact (h₁.before c d d' hd0 hd0' hne).trans (h₂.before c d d' hd0 hd0' hne).symm
  · -- adj
    intro h hc d hd hdg hde
    have hg0 := (cs1 (next f) h).1 hc
    obtain ⟨he0, -, q⟩ := thr h hg0
    have hd0 := (cs1 h d).1 hd
    have m1 : xParam shadowL next v₀ h d ≠ xParam shadowL next v₀ h (next f) := fun heq => by
      obtain ⟨-, hcase⟩ := foldBack_only hs₀ hm hρ honly hd0 hg0.symm hdg heq
      rcases hcase with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact hdg e1
      · exact hde e1
    have m2 : xParam shadowL next v₀ h d ≠ xParam shadowL next v₀ h (next (next f)) := by
      rw [q]
      exact m1
    rw [bs1, bs1]
    have i1 := h₁.before h d (next f) hd0 hg0.symm m1
    have i2 := h₁.before h d (next (next f)) hd0 he0.symm m2
    rw [q] at i2
    exact i1.trans i2.symm
  · -- split
    intro d hd
    have hd0 := (cs1 _ d).1 hd
    rw [bs2, cs1, (h₂.place d hd0).1]
    constructor
    · intro hlt
      exact hd0.to_foldBack hs₀ hm hlt
    · intro hc
      obtain ⟨-, e1, -⟩ := thr d hc
      rw [e1]
      have := mul_lt_mul_of_pos_left hc.2.1.1 hs₀.1
      linarith
  · -- nested
    intro h h' hc hc'
    have hg0 := (cs1 (next f) h).1 hc
    have hg0' := (cs1 (next f) h').1 hc'
    obtain ⟨he0, e1, -⟩ := thr h hg0
    obtain ⟨he0', e1', -⟩ := thr h' hg0'
    rw [bs1, bs1]
    by_cases hh : h = h'
    · rw [hh]
      exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · have m1 : xParam shadowL next v₀ (next f) h ≠ xParam shadowL next v₀ (next f) h' :=
        fun heq => by
          obtain ⟨hthr, -⟩ := foldBack_only hs₀ hm hρ honly hg0 hg0' hh heq
          exact not_crosses_self v₀ (next f) hthr
      have m2 : xParam shadowL next v₀ (next (next f)) h' ≠
          xParam shadowL next v₀ (next (next f)) h := by
        rw [e1, e1']
        intro heq
        apply m1
        have h0 : s₀ * (xParam shadowL next v₀ (next f) h -
            xParam shadowL next v₀ (next f) h') = 0 := by linarith
        rcases mul_eq_zero.1 h0 with h0 | h0
        · exact absurd h0 hs₀.1.ne'
        · linarith
      rw [h₁.before (next f) h h' hg0 hg0' m1, h₁.before (next (next f)) h' h he0' he0 m2, e1,
        e1']
      constructor
      · intro hlt
        have := mul_lt_mul_of_pos_left hlt hs₀.1
        linarith
      · intro hlt
        by_contra hcon
        have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hs₀.1.le
        linarith
  · -- acyclic
    intro h hc
    have hg0 := (cs1 (next f) h).1 hc
    obtain ⟨he0, -, -⟩ := thr h hg0
    have hsum := gap_add_gap_of_foldBack (z := heightL) hs₀ hm hg0
    have hu := hg0.2.1.2
    have hO := h₂.over_new
    constructor
    · rintro ⟨a1, a2, a3⟩
      have b1 := (os2 _ _).1 a1
      have b2 := (h₁.over (next (next f)) h he0).1 ((os1 _ _).1 a2)
      have b3 := (h₁.over h (next f) hg0.symm).1 ((os1 _ _).1 a3)
      have hζ := (pos_iff_pos_of_mul_pos hO).1 b1
      have := mul_pos (sub_pos.mpr hu) hζ
      linarith
    · rintro ⟨a1, a2, a3⟩
      have b1 := (os2 _ _).1 a1
      have b2 := (h₁.over h (next (next f)) he0.symm).1 ((os1 _ _).1 a2)
      have b3 := (h₁.over (next f) h hg0).1 ((os1 _ _).1 a3)
      rw [gap_swap] at b1 b2 b3
      have hζ : heightL (v₀ (next f)) - heightL (edgePoint next v₀ (next (next f)) s₀) < 0 := by
        by_contra hcon
        exact absurd hO (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
          (not_lt.mp hcon)))
      have := mul_neg_of_pos_of_neg (sub_pos.mpr hu) hζ
      linarith
  · -- anti
    intro h hc
    rw [ls1, ls1]
    exact hanti h ((cs1 (next f) h).1 hc)
  · -- turn
    intro h hc
    have hg0 := (cs1 (next f) h).1 hc
    obtain ⟨he0, -, -⟩ := thr h hg0
    have hl := h₁.through_side h hg0
    have hl0 : lineSide shadowL next w₁ h (next (next f)) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hl
      exact lt_irrefl _ hl
    have hT0 : edgeTripleDet shadowL next w₁ h (next f) (next (next f)) ≠ 0 := by
      rw [hT]
      exact mul_ne_zero hl0 hσ₁0
    have e_lt : xParam shadowL next w₁ h (next f) < xParam shadowL next w₁ h (next (next f)) ↔
        ¬ 0 < lineSide shadowL next w₁ h (next (next f)) *
          lineSide shadowL next w₁ (next (next f)) (next f) := by
      rw [xParam_lt_iff_sign (c01 h (next f) hg0.symm).1 (c01 h (next (next f)) he0.symm).1 hT0,
        hT]
      have := hanti h hg0
      tauto
    rw [bs1, ls1, ls2, e_lt, h₁.left (next (next f)) h he0]
    exact turn_aux' hl he0.lineSide_mul_pos hσ₁ h₂.left_new

/-- **The fold event at the start of an edge.**  Let `v τ` be a continuous family of polygonal
configurations in space and `τ₀` a time at which the configuration is embedded and the edge
`next f` is folded back onto the edge `next (next f)` in the shadow, starting at an interior
point of the shadow of `next (next f)`, while the starting point of the edge `f` does not lie on
the line of `next (next f)` in the shadow, all pairs of edges other than
`(next f, next (next f))` and `(f, next (next f))` are stable, and every point of three shadows
of edges lies on `next (next f)` and on the folded edge or the edge before it.  If the starting
point of the folded edge lies on different sides of the line of `next (next f)` shortly before
and shortly after `τ₀`, then shortly before and shortly after `τ₀` the configurations are in
regular position, and their crossing patterns differ by a fold at `f`, in one direction or the
other. -/
theorem foldBack_of_sign_change [Finite ι] {next : ι → ι}
    {v : ℝ → ι → EuclideanSpace ℝ (Fin 3)} {τ₀ : ℝ}
    (hv : ∀ a, ContinuousAt (fun τ => v τ a) τ₀) (hemb : IsEmbedded next (v τ₀))
    {f : ι} {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hm : shadowL (v τ₀ (next f)) = shadowL (edgePoint next (v τ₀) (next (next f)) s₀))
    (hρ : lineSide shadowL next (v τ₀) (next (next f)) f ≠ 0)
    (hst : ∀ a b, ¬ FoldBackExc next f a b → PairStable shadowL next (v τ₀) a b)
    (honly : ∀ a b c, Crosses shadowL next (v τ₀) a b → Crosses shadowL next (v τ₀) a c →
      b ≠ c → xParam shadowL next (v τ₀) a b = xParam shadowL next (v τ₀) a c →
        (a = next (next f) ∨ b = next (next f) ∨ c = next (next f)) ∧
          (a = f ∨ a = next f ∨ b = f ∨ b = next f ∨ c = f ∨ c = next f))
    (hsign : ∃ δ > 0, ∀ s t, τ₀ - δ < s → s < τ₀ → τ₀ < t → t < τ₀ + δ →
      lineSide shadowL next (v s) (next (next f)) (next f) *
        lineSide shadowL next (v t) (next (next f)) (next f) < 0) :
    ∃ δ > 0, ∀ s t, τ₀ - δ < s → s < τ₀ → τ₀ < t → t < τ₀ + δ →
      Regular next (v s) ∧ Regular next (v t) ∧
        ((pattern next (v s)).FoldBack next (pattern next (v t)) f ∨
          (pattern next (v t)).FoldBack next (pattern next (v s)) f) := by
  have E := eventually_foldBackNear (z := heightL) hv
    (fun _ _ => eq_of_shadowL_eq_of_heightL_eq) hemb hs₀ hm hρ hst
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
  have hσs : lineSide shadowL next (v s) (next (next f)) (next f) ≠ 0 := fun h => by
    rw [h, zero_mul] at hSS; exact lt_irrefl _ hSS
  have hσt : lineSide shadowL next (v t) (next (next f)) (next f) ≠ 0 := fun h => by
    rw [h, mul_zero] at hSS; exact lt_irrefl _ hSS
  refine ⟨regular_iff_projRegular.2 (hNs.projRegular hs₀ hm hρ hst honly hσs),
    regular_iff_projRegular.2 (hNt.projRegular hs₀ hm hρ hst honly hσt), ?_⟩
  rcases lt_or_gt_of_ne (mul_ne_zero hσs hρ) with hneg | hpos
  · right
    refine foldBack_of_foldBackNear hs₀ hm hρ honly hNt hNs ?_ hneg
    refine mul_pos_of_mul_neg_of_mul_neg
      (c := lineSide shadowL next (v s) (next (next f)) (next f)) ?_ ?_
    · rw [mul_comm]; exact hSS
    · rw [mul_comm]; exact hneg
  · left
    refine foldBack_of_foldBackNear hs₀ hm hρ honly hNs hNt hpos ?_
    have := mul_neg_of_mul_pos_of_mul_neg
      (a := lineSide shadowL next (v τ₀) (next (next f)) f)
      (c := lineSide shadowL next (v s) (next (next f)) (next f))
      (b := lineSide shadowL next (v t) (next (next f)) (next f)) (by rw [mul_comm]; exact hpos)
      (by rw [mul_comm]; exact hSS)
    rw [mul_comm]
    exact this

end Reidemeister
