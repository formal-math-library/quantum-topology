/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordClear
import Canon.Lemmas.RibbonGraph.EvalLaws.ChordLegs

/-!
# The legs of the mark of a cut on a chord: direction, colour and speeds

A cut `x` of a ribbon diagram `D` puts a mark on an arc of the ribbon `x.r`: the diagram
`x.diagram` has one more coupon, with one leg on each base.  The ribbons of the two legs are
expressed through the ribbon of the cut in `Canon.Lemmas.RibbonGraph.EvalLaws.ChordLegs`.  This
file adds the direction and the colour of the ribbon of the bottom leg, and the speeds of the
two legs when the arc of the cut is the chord of the square run at a height `Q`.

## Main results

* `RibbonGraphB.Diagram.TailSystem.legSpeed_eq_of_deriv_legPath`: the speed of a leg from the
  velocity with which its ribbon reaches the coupon, written in the square of the coupon.
* `RibbonGraphB.Diagram.Cut.outward_dir_legEnd_legBot`, `colour_legEnd_legBot`: the direction
  and the colour of the ribbon attached to the bottom base of the mark.
* `RibbonGraphB.Diagram.Cut.deriv_strand_of_chord`: the velocity of the ribbon of the cut along
  an arc that is a chord of the square.
* `RibbonGraphB.Diagram.Cut.legSpeed_legBot`, `legSpeed_legTop`: the speeds of the two legs of
  the mark through the derivative of the height at the two ends of the arc.
* `RibbonGraphB.Diagram.Cut.contDiff_cutArcParam`, `deriv_cutArcParam_pos`,
  `strictMono_cutArcParam`, `exists_cutArcParam_eq`: the parameter of the ribbon of the cut in
  `D`, as a function of the parameter of that ribbon in the cut diagram, is smooth and
  increasing with positive derivative, and takes every value strictly between `0` and `1` at a
  parameter strictly between `0` and `1`.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The speed of a leg from the velocity with which its ribbon reaches the coupon, written in
the chart of the coupon: if the velocity is the image of the plane vector `v` under the
differential of the square of the coupon, the speed is the second coordinate of `v`, counted
into the coupon. -/
theorem TailSystem.legSpeed_eq_of_deriv_legPath {D : Diagram A B} (τ : D.TailSystem)
    (ℓ : D.graph.Leg) {v : ℝ × ℝ}
    (h : deriv (D.legPath ℓ) 0 = fderiv ℝ (D.plaque ℓ.coupon) (D.legBase ℓ) v) :
    τ.legSpeed ℓ = -outward ℓ.top * v.2 := by
  obtain ⟨-, a, ha⟩ := τ.legSpeed_spec ℓ
  have h1 := (D.hasDerivAt_legPath ℓ 0).deriv
  rw [mul_zero, add_zero] at h1
  rw [← h1, h, τ.fderiv_chart_legBase, ← map_smul, ← map_smul, ← map_add] at ha
  have h2 := D.plaque_immersion ℓ.coupon _ (D.legBase_mem_unitSquare ℓ) ha
  have h3 : v.2 = -outward ℓ.top * τ.legSpeed ℓ := by
    rw [h2]
    simp
  rw [h3, ← mul_assoc, neg_mul_neg, outward_mul_self, one_mul]

namespace Cut

variable {D : Diagram A B} (x : D.Cut)

/-! ### The direction and the colour of the bottom leg of the mark -/

/-- The sense of the bridge: the ribbon of the bottom leg of the mark is directed towards the
mark exactly if the ribbon of the cut is directed along the arc run from the bottom base. -/
theorem outward_dir_legEnd_legBot (hr : D.graph.annular x.r = false) :
    outward (x.diagram.graph.dir (x.diagram.graph.legEnd x.legBot).1 ==
      (x.diagram.graph.legEnd x.legBot).2) = outward x.up * outward (D.graph.dir x.r) := by
  have hp : D.graph.annular (x.rib x.zbot.1) = false := x.rib_zbot ▸ hr
  rw [x.legEnd_legBot, show x.zbot = (x.zbot.1, x.zbot.2) from rfl,
    x.endMap_of_not_annular hp]
  show outward (x.diagram.graph.dir (x.ribbon x.zbot.1) == xor x.zbot.2 (x.flipped x.zbot.1)) = _
  rw [x.dir_ribbon_of_len (x.len_chainOf hp), x.rib_zbot]
  have h2 : x.zbot.2 = x.up := by
    unfold zbot
    cases x.up <;> rfl
  rw [h2]
  cases x.up <;> cases D.graph.dir x.r <;> cases x.flipped x.zbot.1 <;> simp [outward]

/-- The ribbon attached to the bottom base of the mark has the colour of the ribbon of the
cut. -/
theorem colour_legEnd_legBot :
    x.diagram.colouring.ribbon (x.diagram.graph.legEnd x.legBot).1 = D.colouring.ribbon x.r := by
  rw [x.legEnd_legBot]
  exact x.colour_endMap_zbot

/-! ### The speeds of the legs of the mark on a chord -/

/-- **The velocity of the ribbon of the cut on a chord.**  If the arc of the cut is the chord
of the square run at the height `Q`, the velocity of the ribbon along the arc, ends included,
is the image of the direction of the chord under the differential of the square, times the
derivative of the height. -/
theorem deriv_strand_of_chord {Q : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (harc : ∀ t ∈ Icc x.lo x.hi, D.strand x.r t = x.square (chord x.xbot x.xtop (Q t)))
    {θ : ℝ} (hθ : θ ∈ Icc x.lo x.hi) :
    deriv (D.strand x.r) θ =
      deriv Q θ • fderiv ℝ x.square (chord x.xbot x.xtop (Q θ)) (x.xtop - x.xbot, 1) := by
  have hQd : HasDerivAt Q (deriv Q θ) θ := (hQ.differentiable (by simp) θ).hasDerivAt
  have h1 : HasDerivAt (fun t => chord x.xbot x.xtop (Q t))
      (deriv Q θ • ((x.xtop - x.xbot, 1) : ℝ × ℝ)) θ := by
    have h : HasDerivAt (fun t => chord x.xbot x.xtop (Q t))
        (deriv Q θ * (x.xtop - x.xbot), deriv Q θ) θ :=
      ((hQd.mul_const (x.xtop - x.xbot)).const_add x.xbot).prodMk hQd
    rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one]
    exact h
  have h2 : HasDerivAt (fun t => x.square (chord x.xbot x.xtop (Q t)))
      (fderiv ℝ x.square (chord x.xbot x.xtop (Q θ))
        (deriv Q θ • ((x.xtop - x.xbot, 1) : ℝ × ℝ))) θ :=
    (x.square_contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ h1
  have hu : UniqueDiffWithinAt ℝ (Icc x.lo x.hi) θ := uniqueDiffOn_Icc x.lo_lt_hi θ hθ
  have h3 : derivWithin (D.strand x.r) (Icc x.lo x.hi) θ =
      derivWithin (fun t => x.square (chord x.xbot x.xtop (Q t))) (Icc x.lo x.hi) θ :=
    derivWithin_congr harc (harc θ hθ)
  rw [h2.hasDerivWithinAt.derivWithin hu,
    (((D.strand_contDiff x.r).differentiable (by simp)) θ).derivWithin hu, map_smul] at h3
  exact h3

/-- The height of the chord vanishes at the bottom end of the arc. -/
theorem chordHeight_botEnd {Q : ℝ → ℝ} (hlo : Q x.lo = level (!x.up))
    (hhi : Q x.hi = level x.up) : Q x.botEnd = 0 := by
  unfold botEnd
  cases hu : x.up
  · simpa [hu, level] using hhi
  · simpa [hu, level] using hlo

/-- The height of the chord is `1` at the top end of the arc. -/
theorem chordHeight_topEnd {Q : ℝ → ℝ} (hlo : Q x.lo = level (!x.up))
    (hhi : Q x.hi = level x.up) : Q x.topEnd = 1 := by
  unfold topEnd
  cases hu : x.up
  · simpa [hu, level] using hlo
  · simpa [hu, level] using hhi

/-- **The speed of the bottom leg of the mark** when the arc of the cut is the chord of the
square run at the height `Q`: the length of the piece attached to the bottom base times the
rate at which the height leaves the bottom base. -/
theorem legSpeed_legBot (hr : D.graph.annular x.r = false) (τ : x.diagram.TailSystem)
    {Q : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (harc : ∀ t ∈ Icc x.lo x.hi, D.strand x.r t = x.square (chord x.xbot x.xtop (Q t)))
    (hlo : Q x.lo = level (!x.up)) (hhi : Q x.hi = level x.up) :
    τ.legSpeed x.legBot = x.botRate * (outward x.up * deriv Q x.botEnd) := by
  have h1 : x.diagram.legPath x.legBot =
      fun t => D.strand x.r (x.botEnd + outward x.up * x.botRate * t) :=
    funext (x.legPath_legBot hr)
  have hd : HasDerivAt (fun t : ℝ => x.botEnd + outward x.up * x.botRate * t)
      (outward x.up * x.botRate) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (outward x.up * x.botRate)).const_add x.botEnd
  have h2 : HasDerivAt (D.strand x.r)
      (deriv (D.strand x.r) (x.botEnd + outward x.up * x.botRate * 0))
      (x.botEnd + outward x.up * x.botRate * 0) :=
    (((D.strand_contDiff x.r).differentiable (by simp)) _).hasDerivAt
  have h3 := (h2.scomp 0 hd).deriv
  rw [mul_zero, add_zero, x.deriv_strand_of_chord hQ harc x.botEnd_mem,
    x.chordHeight_botEnd hlo hhi, smul_smul, ← map_smul] at h3
  have h4 : x.diagram.legBase x.legBot = chord x.xbot x.xtop 0 := by
    rw [x.legBase_legBot hr]
    simp [chord]
  have h5 : deriv (x.diagram.legPath x.legBot) 0 =
      fderiv ℝ (x.diagram.plaque x.legBot.coupon) (x.diagram.legBase x.legBot)
        ((outward x.up * x.botRate * deriv Q x.botEnd) • ((x.xtop - x.xbot, 1) : ℝ × ℝ)) := by
    rw [h1, h4, show x.diagram.plaque x.legBot.coupon = x.square from x.plaque_coupon]
    exact h3
  rw [τ.legSpeed_eq_of_deriv_legPath x.legBot h5, show x.legBot.top = false from rfl,
    Prod.smul_snd, smul_eq_mul, mul_one]
  simp only [outward, Bool.false_eq_true, if_false]
  ring

/-- **The speed of the top leg of the mark** when the arc of the cut is the chord of the square
run at the height `Q`: the length of the piece attached to the top base times the rate at which
the height reaches the top base. -/
theorem legSpeed_legTop (hr : D.graph.annular x.r = false) (τ : x.diagram.TailSystem)
    {Q : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (harc : ∀ t ∈ Icc x.lo x.hi, D.strand x.r t = x.square (chord x.xbot x.xtop (Q t)))
    (hlo : Q x.lo = level (!x.up)) (hhi : Q x.hi = level x.up) :
    τ.legSpeed x.legTop = x.topRate * (outward x.up * deriv Q x.topEnd) := by
  have h1 : x.diagram.legPath x.legTop =
      fun t => D.strand x.r (x.topEnd + -(outward x.up * x.topRate) * t) := by
    funext t
    rw [x.legPath_legTop hr, neg_mul, sub_eq_add_neg]
  have hd : HasDerivAt (fun t : ℝ => x.topEnd + -(outward x.up * x.topRate) * t)
      (-(outward x.up * x.topRate)) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).const_mul (-(outward x.up * x.topRate))).const_add x.topEnd
  have h2 : HasDerivAt (D.strand x.r)
      (deriv (D.strand x.r) (x.topEnd + -(outward x.up * x.topRate) * 0))
      (x.topEnd + -(outward x.up * x.topRate) * 0) :=
    (((D.strand_contDiff x.r).differentiable (by simp)) _).hasDerivAt
  have h3 := (h2.scomp 0 hd).deriv
  rw [mul_zero, add_zero, x.deriv_strand_of_chord hQ harc x.topEnd_mem,
    x.chordHeight_topEnd hlo hhi, smul_smul, ← map_smul] at h3
  have h4 : x.diagram.legBase x.legTop = chord x.xbot x.xtop 1 := by
    rw [x.legBase_legTop hr]
    simp [chord]
  have h5 : deriv (x.diagram.legPath x.legTop) 0 =
      fderiv ℝ (x.diagram.plaque x.legTop.coupon) (x.diagram.legBase x.legTop)
        ((-(outward x.up * x.topRate) * deriv Q x.topEnd) •
          ((x.xtop - x.xbot, 1) : ℝ × ℝ)) := by
    rw [h1, h4, show x.diagram.plaque x.legTop.coupon = x.square from x.plaque_coupon]
    exact h3
  rw [τ.legSpeed_eq_of_deriv_legPath x.legTop h5, show x.legTop.top = true from rfl,
    Prod.smul_snd, smul_eq_mul, mul_one]
  simp only [outward, if_true]
  ring

/-! ### The parameter of the ribbon of the cut along the cut diagram -/

/-- The parameter of the ribbon of the cut, as a function of the parameter of that ribbon in
the cut diagram, is smooth. -/
theorem contDiff_cutArcParam (τ : x.diagram.TailSystem) : ContDiff ℝ ∞ (x.cutArcParam τ) :=
  (contDiff_rescaleParam _ _).comp ((x.tails τ).contDiff_cutParam x.r)

/-- The parameter of the ribbon of the cut grows along the ribbon of the cut diagram, with
positive derivative. -/
theorem deriv_cutArcParam_pos (τ : x.diagram.TailSystem) (s : ℝ) :
    0 < deriv (x.cutArcParam τ) s := by
  have h1 := (hasDerivAt_rescaleParam (x.rateAt (x.r, false)) (x.rateAt (x.r, true))
    ((x.tails τ).cutParam x.r s)).comp s ((x.tails τ).hasDerivAt_cutParam x.r s)
  have h2 : deriv (x.cutArcParam τ) s = _ := h1.deriv
  rw [h2, ← (hasDerivAt_rescaleParam _ _ _).deriv]
  exact mul_pos (deriv_rescaleParam_pos (x.rateAt_pos _) (x.rateAt_le_one _) (x.rateAt_pos _)
    (x.rateAt_le_one _) _) ((x.tails τ).cutScale_pos x.r)

/-- The parameter of the ribbon of the cut is an increasing function of the parameter of that
ribbon in the cut diagram. -/
theorem strictMono_cutArcParam (τ : x.diagram.TailSystem) : StrictMono (x.cutArcParam τ) :=
  strictMono_of_deriv_pos (x.deriv_cutArcParam_pos τ)

/-- Every parameter of the ribbon of the cut strictly between its ends is the parameter of a
point of that ribbon in the cut diagram, strictly between the ends. -/
theorem exists_cutArcParam_eq (τ : x.diagram.TailSystem) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ s ∈ Ioo (0 : ℝ) 1, x.cutArcParam τ s = θ := by
  have ha := x.rateAt_pos (x.r, false)
  have ha1 := x.rateAt_le_one (x.r, false)
  have hb := x.rateAt_pos (x.r, true)
  have hb1 := x.rateAt_le_one (x.r, true)
  have hm := strictMono_rescaleParam ha ha1 hb hb1
  obtain ⟨u, hu, huθ⟩ := (bijOn_rescaleParam ha ha1 hb hb1).surjOn ⟨hθ.1.le, hθ.2.le⟩
  have hu0 : 0 < u := by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h, rescaleParam_zero] at huθ
      exact absurd huθ hθ.1.ne
    · exact h
  have hu1 : u < 1 := by
    rcases hu.2.eq_or_lt with h | h
    · rw [h, rescaleParam_one] at huθ
      exact absurd huθ.symm hθ.2.ne
    · exact h
  have hk := (x.tails τ).cutScale_pos x.r
  have hL0 := (x.tails τ).endLead_nonneg (x.r, false)
  have hL1 := (x.tails τ).endLead_nonneg (x.r, true)
  have hk' : (x.tails τ).cutScale x.r =
      1 + (x.tails τ).endLead (x.r, false) + (x.tails τ).endLead (x.r, true) := rfl
  refine ⟨(u + (x.tails τ).endLead (x.r, false)) / (x.tails τ).cutScale x.r,
    ⟨div_pos (by linarith) hk, ?_⟩, ?_⟩
  · rw [div_lt_one hk, hk']
    linarith
  · have h3 : (x.tails τ).cutParam x.r
        ((u + (x.tails τ).endLead (x.r, false)) / (x.tails τ).cutScale x.r) = u := by
      show -(x.tails τ).endLead (x.r, false) +
          (u + (x.tails τ).endLead (x.r, false)) / (x.tails τ).cutScale x.r *
            (1 + (x.tails τ).endLead (x.r, false) + (x.tails τ).endLead (x.r, true)) = u
      rw [← hk', div_mul_cancel₀ _ hk.ne']
      ring
    rw [cutArcParam, h3, huθ]

end Cut

end Diagram

end RibbonGraphB

end
