/-
The closed curve of the closure of a vertical strand and its motion onto the round circle.
-/
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Isotopy
import Canon.Lemmas.RibbonGraph.LoopSystem

/-!
# The course of the closure of a vertical strand

The closure of a vertical strand is one closed curve in the direction of the strand.  Moved by
`RibbonDiagramB.UnknotLoop.placeAt`, with the framing `RibbonDiagramB.UnknotLoop.newFraming`, it
is a framed closed curve without double points at every time, it starts with the figure of the
closure and it ends with the figure of the round circle framed by the vertical.

## Main definitions

* `RibbonDiagramB.UnknotLoop.IsCourse γ`: a parametrisation of the loop in its direction.
* `RibbonDiagramB.UnknotLoop.moved`, `RibbonDiagramB.UnknotLoop.movedFraming`: the moved curve.

## Main results

* `RibbonDiagramB.UnknotLoop.IsCourse.isLoopSystem`: the moved curve at every time.
* `RibbonDiagramB.UnknotLoop.IsCourse.curveFigure_moved_one`: its end.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB.UnknotLoop

/-- The moved point of parameter `s` at the time `t` of a parametrisation `γ` of the loop. -/
def moved (γ : ℝ → ℝ × ℝ × ℝ) (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  placeAt z.1 (γ z.2)

/-- The framing of the moved loop. -/
def movedFraming (γ : ℝ → ℝ × ℝ × ℝ) (z : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  newFraming (stage 0 z.1) (stage 1 z.1) (stage 2 z.1) (stage 4 z.1) (γ z.2)

/-- The curve `γ` is a closed parametrisation of the loop, in its direction and without double
points in a period. -/
structure IsCourse (γ : ℝ → ℝ × ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ γ
  periodic : Function.Periodic γ 1
  direction : ∀ s, IsDirection (γ s) (deriv γ s)
  injective : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, γ s = γ s' → s = s' ∨ |s - s'| = 1

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {T : ℝ}
    (h : Function.Periodic f T) : Function.Periodic (deriv f) T := fun s => by
  have e : (fun x => f (x + T)) = f := funext h
  conv_rhs => rw [← e]
  exact (deriv_comp_add_const f T s).symm

theorem contDiff_placeAt : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => placeAt z.1 z.2 :=
  ((contDiff_stage 0).comp contDiff_fst).unknotLoop_target ((contDiff_stage 3).comp contDiff_fst)
    ((contDiff_stage 4).comp contDiff_fst) contDiff_snd

theorem placeAt_zero (p : ℝ × ℝ × ℝ) : placeAt 0 p = p := by
  rw [placeAt, stage_eq_zero (by norm_num), stage_eq_zero (by norm_num),
    stage_eq_zero (by norm_num), target_zero]
  simp [flatX, flatY, mulRe, mulIm]

theorem placeAt_one : placeAt 1 = target 1 1 1 := by
  funext p
  rw [placeAt, stage_eq_one (by norm_num), stage_eq_one (by norm_num),
    stage_eq_one (by norm_num)]

/-- At the end the new framing is the vertical. -/
theorem movedFraming_one (γ : ℝ → ℝ × ℝ × ℝ) (s : ℝ) : movedFraming γ (1, s) = (0, 0, 1) := by
  rw [movedFraming, stage_eq_one (by norm_num), stage_eq_one (by norm_num),
    stage_eq_one (by norm_num), stage_eq_one (by norm_num)]
  simp [newFraming, planeFraming, tilt]

namespace IsCourse

variable {γ : ℝ → ℝ × ℝ × ℝ} (h : IsCourse γ)
include h

theorem onLoop (s : ℝ) : OnLoop (γ s) :=
  (h.direction s).onLoop

theorem fderiv_flatY_direction (s : ℝ) : fderiv ℝ (flatY 1) (γ s) (deriv γ s) = 0 := by
  rw [← fderiv_comp_deriv s (differentiable_flatY 1 _) (h.smooth.differentiable (by simp) s),
    show flatY 1 ∘ γ = fun _ => (0 : ℝ) from funext fun x => (h.onLoop x).flatY_one, deriv_const]

theorem deriv_moved (t s : ℝ) :
    deriv (fun s => moved γ (t, s)) s = fderiv ℝ (placeAt t) (γ s) (deriv γ s) :=
  fderiv_comp_deriv (l := placeAt t) s
    ((contDiff_target (stage 0 t) (stage 3 t) (stage 4 t)).differentiable (by simp) _)
    (h.smooth.differentiable (by simp) s)

theorem contDiff_moved : ContDiff ℝ ∞ (moved γ) :=
  ContDiff.comp (g := fun z : ℝ × ℝ × ℝ × ℝ => placeAt z.1 z.2)
    (f := fun z : ℝ × ℝ => (z.1, γ z.2)) contDiff_placeAt
    (contDiff_fst.prodMk (h.smooth.comp contDiff_snd))

theorem contDiff_movedFraming : ContDiff ℝ ∞ (movedFraming γ) :=
  ((contDiff_stage 0).comp contDiff_fst).unknotLoop_newFraming
    ((contDiff_stage 1).comp contDiff_fst) ((contDiff_stage 2).comp contDiff_fst)
    ((contDiff_stage 4).comp contDiff_fst) (h.smooth.comp contDiff_snd)

/-- The moved loop is a framed closed curve in the open cube without double points. -/
theorem isLoopSystem (t : ℝ) :
    IsLoopSystem (fun _ : Fin 1 => fun s => moved γ (t, s)) fun _ s => movedFraming γ (t, s) where
  strand_contDiff _ := h.contDiff_moved.comp (contDiff_const.prodMk contDiff_id)
  framing_contDiff _ := h.contDiff_movedFraming.comp (contDiff_const.prodMk contDiff_id)
  periodic _ := ⟨fun s => congrArg (placeAt t) (h.periodic s),
    fun s => congrArg (newFraming (stage 0 t) (stage 1 t) (stage 2 t) (stage 4 t)) (h.periodic s)⟩
  independent _ s _ := by
    rw [h.deriv_moved, LinearIndependent.pair_iff]
    intro x y hxy
    exact independent (h.direction s) (stage_mem 0 t) (stage_mem 1 t) (stage_mem 2 t)
      (stage_mem 3 t) (h.fderiv_flatY_direction s) (stage_cases t) hxy
  injective r r' s hs s' hs' e :=
    ⟨Subsingleton.elim r r',
      h.injective s hs s' hs' ((h.onLoop s).placeAt_injective (h.onLoop s') e)⟩
  mem_openCube _ s _ := (h.onLoop s).placeAt_mem_openCube t

/-- The end of the moved loop passes through every point of the round circle. -/
theorem exists_target_eq (x : ℝ) :
    ∃ s ∈ Icc (0 : ℝ) 1, target 1 1 1 (γ s) = roundStrand x := by
  have hc : Continuous fun s => target 1 1 1 (γ s) :=
    (contDiff_target 1 1 1).continuous.comp h.smooth.continuous
  have hcirc : ∀ s, ((target 1 1 1 (γ s)).1 - 1 / 2) * ((target 1 1 1 (γ s)).1 - 1 / 2) +
      ((target 1 1 1 (γ s)).2.1 - 1 / 2) * ((target 1 1 1 (γ s)).2.1 - 1 / 2) = 1 / 16 := by
    intro s
    obtain ⟨s', -, e⟩ := (h.onLoop s).exists_eq_roundStrand
    rw [e]
    simp only [roundStrand, add_sub_cancel_left]
    linear_combination (1 / 16 : ℝ) * Real.sin_sq_add_cos_sq (2 * Real.pi * s')
  obtain ⟨s, hs, e1, e2⟩ := exists_hit (hc.fst.sub continuous_const)
    (hc.snd.fst.sub continuous_const) hcirc
    (by have e0 : γ 0 = γ 1 := by rw [← h.periodic 0, zero_add]
        simp [e0])
    (fun s hs s' hs' eu ev => by
      obtain ⟨a, -, ha⟩ := (h.onLoop s).exists_eq_roundStrand
      obtain ⟨b, -, hb⟩ := (h.onLoop s').exists_eq_roundStrand
      simp only [Pi.sub_apply, ha, hb, sub_left_inj] at eu ev
      refine h.injective s hs s' hs' ((h.onLoop s).placeAt_injective (h.onLoop s') (t := 1) ?_)
      rw [placeAt_one, ha, hb]
      exact Prod.ext eu (Prod.ext ev rfl))
    (a := Real.cos (2 * Real.pi * x) / 4) (b := Real.sin (2 * Real.pi * x) / 4)
    (by linear_combination (1 / 16 : ℝ) * Real.sin_sq_add_cos_sq (2 * Real.pi * x))
  obtain ⟨s', -, e⟩ := (h.onLoop s).exists_eq_roundStrand
  simp only [Pi.sub_apply, e, roundStrand] at e1 e2
  refine ⟨s, hs, e.trans ?_⟩
  simp only [roundStrand]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> linarith

/-- Every point of the loop has a parameter. -/
theorem exists_parameter {p : ℝ × ℝ × ℝ} (hp : OnLoop p) : ∃ s, γ s = p := by
  obtain ⟨x, -, hx⟩ := hp.exists_eq_roundStrand
  obtain ⟨s, -, hs⟩ := h.exists_target_eq x
  refine ⟨s, (h.onLoop s).placeAt_injective hp (t := 1) ?_⟩
  rw [placeAt_one, hs, hx]

/-- At the end the moved loop has the figure of the round circle framed by the vertical. -/
theorem curveFigure_moved_one {C : Type u} [Category.{v} C] (V : C) :
    (curveFigure (fun s => moved γ (1, s)) (fun s => movedFraming γ (1, s)) 1 V).1 =
      (curveFigure roundStrand (fun _ => (0, 0, 1)) 1 V).1 := by
  have hspeed : ∀ s x, target 1 1 1 (γ s) = roundStrand x →
      ∃ w > (0 : ℝ), deriv (fun s => moved γ (1, s)) s = w • deriv roundStrand x := fun s x hx => by
    obtain ⟨w, hw, e⟩ := exists_round_speed (h.direction s) (h.fderiv_flatY_direction s) hx
    exact ⟨w, hw, by rw [h.deriv_moved, placeAt_one, e]⟩
  ext z
  constructor
  · rintro ⟨s, -, a, ha, b, hb, e, rfl⟩
    obtain ⟨x, hx, hx'⟩ := (h.onLoop s).exists_eq_roundStrand
    obtain ⟨w, hw, ew⟩ := hspeed s x hx'
    refine ⟨x, hx, a * w, mul_pos ha hw, b, hb, e * w, ?_⟩
    simp only [moved, placeAt_one, hx', movedFraming_one] at ew ⊢
    rw [ew]
    simp only [smul_smul, mul_one]
  · rintro ⟨x, -, a, ha, b, hb, e, rfl⟩
    obtain ⟨s, hs, hs'⟩ := h.exists_target_eq x
    obtain ⟨w, hw, ew⟩ := hspeed s x hs'
    refine ⟨s, hs, a / w, div_pos ha hw, b, hb, e / w, ?_⟩
    simp only [moved, placeAt_one, hs', movedFraming_one] at ew ⊢
    rw [ew]
    simp only [smul_smul, mul_one, div_mul_cancel₀ _ hw.ne']

end IsCourse

end RibbonDiagramB.UnknotLoop

end
