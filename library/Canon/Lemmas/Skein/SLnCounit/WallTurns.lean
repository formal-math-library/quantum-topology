/-
Turns over two places of the centre line as ribbon diagrams.
-/
import Canon.Lemmas.RibbonGraph.CurveFigure
import Canon.Lemmas.RibbonGraph.Eval.Drawing.PlanarTangle
import Canon.Lemmas.RibbonGraph.EvalLaws.ValFree
import Canon.Lemmas.Skein.SLnCounit.EndRow
import Canon.Lemmas.Skein.SLnCounit.MovedFamily
import Canon.Lemmas.Skein.SLnCounit.ValuesArc

/-!
# Turns over two places of the centre line

A curve from one face of the cube back to it, over two places of the centre line, whose height
has one extremum and whose second coordinate never decreases and increases there, is a ribbon
diagram when it is framed towards the viewer.  It deforms through such curves to a curve in the
plane of the centres with a nondegenerate extremum, which reads as one cup or one cap.  So its
entries are those of the cup matrix or of the cap matrix, wherever the two places are.

## Main definitions

* `Skein.SLnCounit.IsTurnCurve`: such a curve.
* `Skein.SLnCounit.IsTurnCurve.diagram`: its diagram.

## Main results

* `Skein.SLnCounit.exists_turn_top`, `Skein.SLnCounit.exists_turn_bot`: the entries.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous Autonomous.WordCat
open scoped ContDiff Topology

noncomputable section

universe v' u' u

namespace Skein.SLnCounit

/-- A curve from one face back to it: near its ends it stays over two places of the centre line,
its height has one extremum, and its second coordinate does not decrease and increases at the
extremum.  The first coordinate is arbitrary in between. -/
structure IsTurnCurve (top : Bool) (q : Fin 2 → ℝ) (γ : ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ γ
  ends : (γ 0).2.2 = level top ∧ (γ 1).2.2 = level top
  near : ∃ δ > 0, ∀ s, (s ≤ δ → (γ s).1 = 1 / 2 ∧ (γ s).2.1 = q 0) ∧
    (1 - δ ≤ s → (γ s).1 = 1 / 2 ∧ (γ s).2.1 = q 1)
  mem : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ openCube
  across : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ deriv (fun t => (γ t).2.1) s
  turn : ∃ c ∈ Ioo (0 : ℝ) 1, 0 < deriv (fun t => (γ t).2.1) c ∧
    ∀ s ∈ Icc (0 : ℝ) 1, s ≠ c → 0 < outward top * ((s - c) * deriv (fun t => (γ t).2.2) s)

namespace IsTurnCurve

variable {top : Bool} {q : Fin 2 → ℝ} {γ : ℝ → ℝ × ℝ × ℝ} (h : IsTurnCurve top q γ)

include h

/-- The second coordinate is smooth. -/
theorem contDiff_across : ContDiff ℝ ∞ fun t => (γ t).2.1 :=
  h.contDiff.snd.fst

/-- The height is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ fun t => (γ t).2.2 :=
  h.contDiff.snd.snd

/-- The velocity in coordinates. -/
theorem deriv_eq (s : ℝ) : deriv γ s = (deriv (fun t => (γ t).1) s,
    deriv (fun t => (γ t).2.1) s, deriv (fun t => (γ t).2.2) s) :=
  ((h.contDiff.fst.differentiable (by simp) s).hasDerivAt.prodMk
    ((h.contDiff_across.differentiable (by simp) s).hasDerivAt.prodMk
      (h.contDiff_height.differentiable (by simp) s).hasDerivAt)).deriv

/-- Projected to the plane of the centres the velocity is not zero. -/
theorem deriv_snd_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (deriv γ s).2 ≠ 0 := by
  intro e
  rw [h.deriv_eq] at e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨c, -, hc, hturn⟩ := h.turn
  by_cases hsc : s = c
  · exact hc.ne' (hsc ▸ e1)
  · have := hturn s hs hsc
    rw [e2, mul_zero, mul_zero] at this
    exact lt_irrefl _ this

/-- Up to sign the height decreases up to the extremum and increases after it. -/
theorem strictAntiOn_height {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hturn : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ c →
      0 < outward top * ((s - c) * deriv (fun t => (γ t).2.2) s)) :
    StrictAntiOn (fun s => outward top * (γ s).2.2) (Icc 0 c) ∧
      StrictMonoOn (fun s => outward top * (γ s).2.2) (Icc c 1) := by
  have hd : ∀ s, HasDerivAt (fun s => outward top * (γ s).2.2)
      (outward top * deriv (fun t => (γ t).2.2) s) s := fun s =>
    (h.contDiff_height.differentiable (by simp) s).hasDerivAt.const_mul _
  refine ⟨strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_,
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_⟩
  · rw [interior_Icc] at hs
    rw [(hd s).deriv]
    have := hturn s ⟨hs.1.le, by linarith [hs.2, hc.2]⟩ hs.2.ne
    nlinarith [hs.2]
  · rw [interior_Icc] at hs
    rw [(hd s).deriv]
    have := hturn s ⟨by linarith [hs.1, hc.1], hs.2.le⟩ hs.1.ne'
    nlinarith [hs.1]

/-- The extremum is strict. -/
theorem height_lt {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hturn : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ c →
      0 < outward top * ((s - c) * deriv (fun t => (γ t).2.2) s)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hsc : s ≠ c) : outward top * (γ c).2.2 < outward top * (γ s).2.2 := by
  obtain ⟨h1, h2⟩ := h.strictAntiOn_height hc hturn
  rcases lt_or_gt_of_ne hsc with hlt | hgt
  · exact h1 ⟨hs.1, hlt.le⟩ (right_mem_Icc.2 hc.1.le) hlt
  · exact h2 (left_mem_Icc.2 hc.2.le) ⟨hgt.le, hs.2⟩ hgt

/-- The height is stationary at the extremum, and its second derivative has the sign of a
minimum for ends on the top and of a maximum for ends on the bottom, if it is not zero. -/
theorem deriv_height_extremum {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hturn : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ c →
      0 < outward top * ((s - c) * deriv (fun t => (γ t).2.2) s)) :
    deriv (fun t => (γ t).2.2) c = 0 ∧
      0 ≤ outward top * deriv (deriv fun t => (γ t).2.2) c := by
  have hnear : ∀ᶠ s in 𝓝 c, s ∈ Icc (0 : ℝ) 1 := Icc_mem_nhds hc.1 hc.2
  have hmin : IsLocalMin (fun s => outward top * (γ s).2.2) c := hnear.mono fun s hs => by
    rcases eq_or_ne s c with rfl | hsc
    · exact le_rfl
    · exact (h.height_lt hc hturn hs hsc).le
  have h0 := hmin.deriv_eq_zero
  rw [((h.contDiff_height.differentiable (by simp) c).hasDerivAt.const_mul _).deriv] at h0
  have h0 := (mul_eq_zero.1 h0).resolve_left (outward_ne_zero top)
  refine ⟨h0, ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1
    ((((contDiff_infty_iff_deriv.1 h.contDiff_height).2.differentiable (by simp) c)
      ).hasDerivAt.const_mul (outward top))) ?_⟩
  refine eventually_nhdsWithin_iff.2 (hnear.mono fun s hs hsc => ?_)
  have := hturn s hs hsc
  rw [slope_def_field, h0, mul_zero, sub_zero]
  rcases lt_or_gt_of_ne (show s ≠ c from hsc) with hlt | hgt
  · exact div_nonneg_of_nonpos (by nlinarith) (by linarith)
  · exact div_nonneg (by nlinarith) (by linarith)

/-- The second coordinate strictly increases across the extremum. -/
theorem across_lt {c : ℝ} (hc : 0 < deriv (fun t => (γ t).2.1) c) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (h1 : s < c) (h2 : c < s') :
    (γ s).2.1 < (γ s').2.1 := by
  have hmono : MonotoneOn (fun t => (γ t).2.1) (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) h.contDiff_across.continuous.continuousOn
      (h.contDiff_across.differentiable (by simp)).differentiableOn
      fun x hx => h.across x (interior_subset hx)
  refine (hmono hs hs' (h1.trans h2).le).lt_of_ne fun e => hc.ne' ?_
  have hev : (fun t => (γ t).2.1) =ᶠ[𝓝 c] fun _ => (γ s).2.1 :=
    (Ioo_mem_nhds h1 h2 : Ioo s s' ∈ 𝓝 c) |> Filter.mem_of_superset <| fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans ht.1.le, ht.2.le.trans hs'.2⟩
      exact le_antisymm ((hmono ht' hs' ht.2.le).trans_eq e.symm) (hmono hs ht' ht.1.le)
  rw [hev.deriv_eq, deriv_const]

/-- The projection to the plane of the centres is injective. -/
theorem injOn_snd : InjOn (fun s => (γ s).2) (Icc 0 1) := by
  obtain ⟨c, hc, hy, hturn⟩ := h.turn
  obtain ⟨h1, h2⟩ := h.strictAntiOn_height hc hturn
  intro s hs s' hs' e
  have ez : outward top * (γ s).2.2 = outward top * (γ s').2.2 :=
    congrArg (outward top * Prod.snd ·) e
  have ey : (γ s).2.1 = (γ s').2.1 := congrArg Prod.fst e
  rcases le_or_gt s c with a | a <;> rcases le_or_gt s' c with b | b
  · exact h1.injOn ⟨hs.1, a⟩ ⟨hs'.1, b⟩ ez
  · rcases a.lt_or_eq with a | rfl
    · exact absurd ey (h.across_lt hy hs hs' a b).ne
    · exact absurd ez (h.height_lt hc hturn hs' b.ne').ne
  · rcases b.lt_or_eq with b | rfl
    · exact absurd ey (h.across_lt hy hs' hs b a).ne'
    · exact absurd ez (h.height_lt hc hturn hs a.ne').ne'
  · exact h2.injOn ⟨a.le, hs.2⟩ ⟨b.le, hs'.2⟩ ez

/-- A turn flattened into the plane of the centres, its extremum sharpened by a multiple of a
profile. -/
theorem exists_sharpened :
    ∃ γ₁ : ℝ → ℝ × ℝ × ℝ, (∀ s, (γ₁ s).1 = 1 / 2) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsTurnCurve top q fun s => (1 - u) • γ s + u • γ₁ s) ∧
      ∃ c ∈ Ioo (0 : ℝ) 1, 0 < deriv (fun t => (γ₁ t).2.1) c ∧
        (∀ s ∈ Icc (0 : ℝ) 1, s ≠ c →
          0 < outward top * ((s - c) * deriv (fun t => (γ₁ t).2.2) s)) ∧
        0 < outward top * deriv (deriv fun t => (γ₁ t).2.2) c := by
  obtain ⟨δ, hδ, hnr⟩ := h.near
  obtain ⟨c, hc, hy, hturn⟩ := h.turn
  obtain ⟨-, hcurv⟩ := h.deriv_height_extremum hc hturn
  set m := min c (1 - c) / 2 with hm
  have hm0 : 0 < m := half_pos (lt_min hc.1 (by linarith [hc.2]))
  have hr : -m ^ 2 < m ^ 2 := by nlinarith
  let S : ℝ → ℝ := smoothStep (-m ^ 2) (m ^ 2)
  have hS : ContDiff ℝ ∞ S := contDiff_smoothStep _ _
  have hS1 : ∀ x, 0 ≤ deriv S x := fun x => (monotone_smoothStep hr).deriv_nonneg
  have hS0 : 0 < deriv S 0 := by
    have := deriv_smoothStep_midpoint_pos hr
    simpa using this
  let φ : ℝ → ℝ := fun s => S ((s - c) ^ 2) - 1
  have hφ : ContDiff ℝ ∞ φ :=
    (hS.comp ((contDiff_id.sub contDiff_const).pow 2)).sub contDiff_const
  have hφ' : ∀ s, HasDerivAt φ (deriv S ((s - c) ^ 2) * (2 * (s - c))) s := fun s => by
    have h2 : HasDerivAt (fun s => (s - c) ^ 2) (2 * (s - c)) s := by
      simpa using ((hasDerivAt_id s).sub_const c).fun_pow 2
    exact ((hS.differentiable (by simp) _).hasDerivAt.comp s h2).sub_const 1
  have hφ01 : ∀ s, -1 ≤ φ s ∧ φ s ≤ 0 := fun s =>
    ⟨by linarith [smoothStep_nonneg (-m ^ 2) (m ^ 2) ((s - c) ^ 2)],
      by linarith [smoothStep_le_one (-m ^ 2) (m ^ 2) ((s - c) ^ 2)]⟩
  have hφ0 : ∀ s, m ≤ |s - c| → φ s = 0 := fun s hs => by
    have h2 : m ^ 2 ≤ (s - c) ^ 2 := by
      rw [← sq_abs (s - c)]
      exact pow_le_pow_left₀ hm0.le hs 2
    simp [φ, S, smoothStep_of_ge hr h2]
  obtain ⟨ε, hε, hεlow, hεhigh⟩ : ∃ ε > 0, (top = true → ε < (γ c).2.2) ∧
      (top = false → ε < 1 - (γ c).2.2) := by
    obtain ⟨-, hz0, hz1⟩ := h.mem c hc
    cases top
    · exact ⟨(1 - (γ c).2.2) / 2, by linarith [hz1], by simp, fun _ => by linarith [hz1]⟩
    · exact ⟨(γ c).2.2 / 2, by linarith [hz0], fun _ => by linarith [hz0], by simp⟩
  let w : ℝ → ℝ := fun s => (γ s).2.2 + ε * outward top * φ s
  refine ⟨fun s => (1 / 2, (γ s).2.1, w s), fun _ => rfl, fun u hu => ?_, c, hc, hy,
    fun s hs hsc => ?_, ?_⟩
  · have e : (fun s => (1 - u) • γ s + u • ((1 / 2 : ℝ), (γ s).2.1, w s)) = fun s =>
        ((1 - u) * (γ s).1 + u * (1 / 2), (γ s).2.1,
          (γ s).2.2 + u * ε * outward top * φ s) := by
      funext s
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [w] <;> ring
    rw [e]
    refine ⟨((contDiff_const.mul h.contDiff.fst).add contDiff_const).prodMk
      (h.contDiff_across.prodMk (h.contDiff_height.add (contDiff_const.mul hφ))), ?_, ?_, ?_,
      h.across, c, hc, hy, fun s hs hsc => ?_⟩
    · have e0 : φ 0 = 0 := hφ0 0 (by rw [abs_of_neg (by linarith [hc.1])]
                                     linarith [min_le_left c (1 - c)])
      have e1 : φ 1 = 0 := hφ0 1 (by rw [abs_of_pos (by linarith [hc.2])]
                                     linarith [min_le_right c (1 - c)])
      simp [e0, e1, h.ends.1, h.ends.2]
    · refine ⟨δ, hδ, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
      · obtain ⟨a, b⟩ := (hnr s).1 hs
        exact ⟨by show (1 - u) * (γ s).1 + u * (1 / 2) = 1 / 2; rw [a]; ring, b⟩
      · obtain ⟨a, b⟩ := (hnr s).2 hs
        exact ⟨by show (1 - u) * (γ s).1 + u * (1 / 2) = 1 / 2; rw [a]; ring, b⟩
    · intro s hs
      obtain ⟨⟨⟨hx0, hx1⟩, hyy⟩, hz0, hz1⟩ := h.mem s hs
      refine ⟨⟨⟨?_, ?_⟩, hyy⟩, ?_⟩
      · nlinarith [hu.1, hu.2]
      · nlinarith [hu.1, hu.2]
      · obtain ⟨l1, l2⟩ := hφ01 s
        have hle : outward top * (γ c).2.2 ≤ outward top * (γ s).2.2 := by
          rcases eq_or_ne s c with rfl | hsc
          · exact le_rfl
          · exact (h.height_lt hc hturn (Ioo_subset_Icc_self hs) hsc).le
        have hp1 : 0 ≤ u * ε * -φ s := by
          have := hu.1
          positivity [neg_nonneg.2 l2]
        have hp2 : u * ε * -φ s ≤ ε := by
          have := mul_le_of_le_one_left hε.le hu.2
          nlinarith [hu.1]
        cases top
        · have := hεhigh rfl
          simp [outward] at hle ⊢
          constructor <;> nlinarith [hz0, hz1]
        · have := hεlow rfl
          simp [outward] at hle ⊢
          constructor <;> nlinarith [hz0, hz1]
    · rw [show deriv (fun t => (γ t).2.2 + u * ε * outward top * φ t) s =
        deriv (fun t => (γ t).2.2) s + u * ε * outward top * (deriv S ((s - c) ^ 2) * (2 * (s - c)))
        from ((h.contDiff_height.differentiable (by simp) s).hasDerivAt.add
          ((hφ' s).const_mul _)).deriv]
      have hsq : outward top * outward top = 1 := by cases top <;> simp [outward]
      have := hturn s hs hsc
      have := mul_nonneg (mul_nonneg (mul_nonneg hu.1 hε.le) (hS1 ((s - c) ^ 2)))
        (sq_nonneg (s - c))
      nlinarith
  · rw [show deriv w s = deriv (fun t => (γ t).2.2) s +
        ε * outward top * (deriv S ((s - c) ^ 2) * (2 * (s - c)))
        from ((h.contDiff_height.differentiable (by simp) s).hasDerivAt.add
          ((hφ' s).const_mul _)).deriv]
    have hsq : outward top * outward top = 1 := by cases top <;> simp [outward]
    have := hturn s hs hsc
    have := mul_nonneg (mul_nonneg hε.le (hS1 ((s - c) ^ 2))) (sq_nonneg (s - c))
    nlinarith
  · have e : deriv w = fun s => deriv (fun t => (γ t).2.2) s +
        ε * outward top * (deriv S ((s - c) ^ 2) * (2 * (s - c))) := funext fun s =>
      ((h.contDiff_height.differentiable (by simp) s).hasDerivAt.add
        ((hφ' s).const_mul _)).deriv
    have h2 : HasDerivAt (fun s => deriv S ((s - c) ^ 2) * (2 * (s - c)))
        (deriv S 0 * 2) c := by
      have ha : HasDerivAt (fun s => (s - c) ^ 2) 0 c := by
        simpa using ((hasDerivAt_id c).sub_const c).fun_pow 2
      have hb := ((contDiff_infty_iff_deriv.1 hS).2.differentiable (by simp) _).hasDerivAt.comp c ha
      refine (hb.mul (((hasDerivAt_id c).sub_const c).const_mul 2)).congr_deriv ?_
      simp
    show 0 < outward top * deriv (deriv w) c
    rw [e, (((contDiff_infty_iff_deriv.1 h.contDiff_height).2.differentiable
      (by simp) c).hasDerivAt.fun_add (h2.const_mul _)).deriv]
    have hsq : outward top * outward top = 1 := by cases top <;> simp [outward]
    nlinarith [mul_pos hε hS0]

end IsTurnCurve

section Diagram

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C]
variable {top : Bool} {q : Fin 2 → ℝ} {γ : ℝ → ℝ × ℝ × ℝ} {X : C} (k : Bool) {A B : Boundary C}

/-- The graph and the colour of a turn. -/
abbrev turnColouring (top k : Bool) (X : C) :
    (strands 1 fun _ => k ^^ top).Colouring C :=
  { ribbon := fun _ => X, coupon := fun c => c.elim0 }

/-- The diagram of a turn. -/
def IsTurnCurve.diagram (h : IsTurnCurve top q γ) (hfar : (if top then A else B).pts = ∅)
    (hnear : (if top then B else A).pts =
      {(((1 / 2 : ℝ), q 0), ((1 : ℝ), (0 : ℝ)), X, k), ((1 / 2, q 1), (1, 0), X, !k)}) :
    Diagram A B where
  graph := strands 1 fun _ => k ^^ top
  colouring := turnColouring top k X
  strand := fun _ => γ
  framing := fun _ _ => (1, 0, 0)
  plaque := fun c => c.elim0
  boundary_covered := by
    obtain ⟨δ, hδ, hnr⟩ := h.near
    intro top' a ha
    have hcase : top' = top := by
      by_contra hne
      have : (if top' then B else A).pts = ∅ := by
        cases top <;> cases top' <;> simp_all
      rw [this] at ha
      exact ha
    subst hcase
    rw [hnear] at ha
    rcases ha with rfl | rfl
    · exact ⟨((0 : Fin 1), false), strands_isFree _ _ _,
        Prod.ext ((hnr 0).1 hδ.le).1 (Prod.ext ((hnr 0).1 hδ.le).2 h.ends.1)⟩
    · exact ⟨((0 : Fin 1), true), strands_isFree _ _ _,
        Prod.ext ((hnr 1).2 (by linarith)).1 (Prod.ext ((hnr 1).2 (by linarith)).2 h.ends.2)⟩
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun _ => h.contDiff
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun c => c.elim0
  framing_independent := fun r s hs => by
    show LinearIndependent ℝ ![deriv γ s, ((1 : ℝ), (0 : ℝ), (0 : ℝ))]
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h2 : a • (deriv γ s).2 = 0 := by simpa [Prod.mk_zero_zero] using congrArg Prod.snd hab
    obtain rfl := (smul_eq_zero.1 h2).resolve_right (h.deriv_snd_ne_zero hs)
    exact ⟨rfl, by simpa using congrArg Prod.fst hab⟩
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun r hr => by cases hr
  strand_injective := fun r r' s s' hs hs' e =>
    ⟨Subsingleton.elim (α := Fin 1) r r', Or.inl (h.injOn_snd hs hs' (congrArg Prod.snd e))⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := fun r s hs hfree => by
    have h0 : s ≠ 0 := by simpa [level] using hfree false (strands_isFree _ _ _)
    have h1 : s ≠ 1 := by simpa [level] using hfree true (strands_isFree _ _ _)
    exact h.mem s ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    obtain ⟨δ, hδ, hnr⟩ := h.near
    rintro ⟨r, e⟩ -
    refine ⟨top, ?_⟩
    cases e
    · refine ⟨((1 / 2, q 0), (1, 0), X, k), hnear.symm ▸ Or.inl rfl, rfl, ?_, ?_, rfl, ?_⟩
      · show k = ((false == (k ^^ top)) == top)
        cases k <;> cases top <;> rfl
      · show γ 0 = _
        exact Prod.ext ((hnr 0).1 hδ.le).1 (Prod.ext ((hnr 0).1 hδ.le).2 h.ends.1)
      · have h' : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (0 : ℝ), s < δ :=
          nhdsWithin_le_nhds (Iio_mem_nhds hδ)
        simp only [level, Bool.false_eq_true, if_false]
        filter_upwards [h'] with s hs
        exact ⟨((hnr s).1 hs.le).1, ((hnr s).1 hs.le).2, trivial⟩
    · refine ⟨((1 / 2, q 1), (1, 0), X, !k), hnear.symm ▸ Or.inr rfl, rfl, ?_, ?_, rfl, ?_⟩
      · show (!k) = ((true == (k ^^ top)) == top)
        cases k <;> cases top <;> rfl
      · show γ 1 = _
        exact Prod.ext ((hnr 1).2 (by linarith)).1 (Prod.ext ((hnr 1).2 (by linarith)).2 h.ends.2)
      · have h' : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (1 : ℝ), 1 - δ < s :=
          nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
        simp only [level, if_true]
        filter_upwards [h'] with s hs
        exact ⟨((hnr s).2 hs.le).1, ((hnr s).2 hs.le).2, trivial⟩

variable (h : IsTurnCurve top q γ) (hfar : (if top then A else B).pts = ∅)
  (hnear : (if top then B else A).pts =
    {(((1 / 2 : ℝ), q 0), ((1 : ℝ), (0 : ℝ)), X, k), ((1 / 2, q 1), (1, 0), X, !k)})

/-- The figure of the diagram of a turn. -/
theorem IsTurnCurve.figure_diagram :
    (h.diagram k hfar hnear).figure =
      curveFigure γ (fun _ => (1, 0, 0)) (if (k ^^ top) then 1 else -1) X := by
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, e, rfl⟩
      exact ⟨s, hs, a, ha, b, hb, e, rfl⟩
    · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
      exact ⟨(0 : Fin 1), s, hs, a, ha, b, hb, e, rfl⟩
  · exact eq_empty_of_forall_notMem fun _ hz => by
      obtain ⟨c, -⟩ := hz
      exact c.elim0

/-- The generator of a turn. -/
def turnGen (top k : Bool) : Gen TangleB.RibbonCat.sig :=
  if top then Gen.cup (S := TangleB.RibbonCat.sig) k
  else Gen.cap (S := TangleB.RibbonCat.sig) (!k)

include h in
/-- **The word of a turn in the plane of the centres** with a nondegenerate extremum. -/
theorem IsTurnCurve.isMorseWord (hplane : ∀ s, (γ s).1 = 1 / 2) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (hy : 0 < deriv (fun t => (γ t).2.1) c)
    (hturn : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ c →
      0 < outward top * ((s - c) * deriv (fun t => (γ t).2.2) s))
    (hnd : 0 < outward top * deriv (deriv fun t => (γ t).2.2) c)
    (h0 : (h.diagram k hfar hnear).graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred) :
    ((h.diagram k hfar hnear).tangle h0 hA hB).toTangleB.IsMorseWord
      [⟨[], turnGen top k, []⟩] := by
  set D := h.diagram k hfar hnear with hDdef
  set T := (D.tangle h0 hA hB).toTangleB with hT
  have hann : ∀ r, D.graph.annular r = false := fun _ => rfl
  set d : Bool := !(k ^^ top) with hd
  have harc : ∀ i, T.arc i = fun t => toBox (γ (dirParam d t)) := fun _ => rfl
  have hvel : ∀ i t, deriv (T.arc i) t = outward d • toBoxL (deriv γ (dirParam d t)) :=
      fun i t => by
    rw [harc i]
    exact deriv_toBox_comp_dirParam (h.contDiff.differentiable (by simp)) d t
  have hjets : ∀ j ∈ T.jets, ∃ t ∈ Icc (0 : ℝ) 1,
      j = (toBox (γ t), outward d • toBoxL (deriv γ t)) := by
    rintro j (⟨i, t, ht, rfl⟩ | ⟨l, -⟩)
    · exact ⟨dirParam d t, dirParam_mem_Icc ht, by rw [hvel i, harc i]⟩
    · exact (Diagram.InCentrePlane.isEmpty_circles (D := D) hann).elim l
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).2.2 = (γ c).2.2 → t = c := fun t ht e => by
    by_contra hne
    exact (h.height_lt hc hturn ht hne).ne (by rw [e])
  obtain ⟨hcrit, -⟩ := h.deriv_height_extremum hc hturn
  obtain ⟨⟨⟨-, -⟩, hy0, hy1⟩, hz0, hz1⟩ := h.mem c hc
  obtain ⟨i⟩ : Nonempty (Fin D.graph.numArcs) :=
    ⟨D.graph.arcEquiv.symm ⟨(0 : Fin 1), rfl⟩⟩
  refine TangleB.isMorseWord_singleton T (x := (γ c).2.1) (z₀ := (γ c).2.2) ⟨hy0, hy1⟩
    ⟨hz0, hz1⟩ ?_ ?_ ?_
  · have hturn' : T.IsTurn ((γ c).2.1, (γ c).2.2) (!top) d := by
      refine ⟨Sum.inl i, dirParam d c, dirParam_mem_Icc (Ioo_subset_Icc_self hc), ?_, ?_, ?_, ?_,
        ?_, fun j hj hq => ?_⟩
      · show TangleB.proj (T.arc i (dirParam d c)) = _
        rw [harc i]
        simp only [dirParam_dirParam]
        rfl
      · show (deriv (T.arc i) (dirParam d c)).2.2 = 0
        rw [hvel i, dirParam_dirParam, h.deriv_eq, hcrit]
        simp
      · show if (!top) = true then iteratedDeriv 2 (fun τ => (T.arc i τ).2.2) (dirParam d c) < 0
          else 0 < iteratedDeriv 2 (fun τ => (T.arc i τ).2.2) (dirParam d c)
        have e : deriv (fun τ => (T.arc i τ).2.2) =
            fun τ => outward d * deriv (fun t => (γ t).2.2) (dirParam d τ) := funext fun τ => by
          rw [harc i]
          exact deriv_comp_dirParam (h.contDiff_height.differentiable (by simp)) d τ
        rw [iteratedDeriv_succ, iteratedDeriv_one, e, deriv_const_mul_field,
          deriv_comp_dirParam ((contDiff_infty_iff_deriv.1 h.contDiff_height).2.differentiable
            (by simp)) d, dirParam_dirParam, smul_eq_mul, ← mul_assoc]
        have hsq : outward d * outward d = 1 := by cases d <;> simp [outward]
        rw [hsq, one_mul]
        cases top
        · simpa [outward] using hnd
        · simpa [outward] using hnd
      · show (deriv (T.arc i) (dirParam d c)).1 ≠ 0
        rw [hvel i, dirParam_dirParam, h.deriv_eq]
        exact mul_ne_zero (outward_ne_zero d) hy.ne'
      · show d = true ↔ 0 < (deriv (T.arc i) (dirParam d c)).1
        rw [hvel i, dirParam_dirParam, h.deriv_eq]
        cases d <;> simp [outward, hy, hy.le]
      · obtain ⟨t, ht, rfl⟩ := hjets j hj
        show toBox (γ t) = T.arc i (dirParam d c)
        rw [harc i, heq t ht (congrArg Prod.snd hq)]
        simp only [dirParam_dirParam]
    cases top
    · have : d = !k := by simp [hd]
      rw [this] at hturn'
      exact hturn'
    · have : d = k := by simp [hd]
      rw [this] at hturn'
      exact hturn'
  · intro j hj hz
    obtain ⟨t, ht, rfl⟩ := hjets j hj
    rw [heq t ht hz]
    rfl
  · intro j hj hz
    obtain ⟨t, ht, rfl⟩ := hjets j hj
    refine ⟨?_, fun j' hj' hp => TangleB.eq_of_proj_eq_of_depth_eq hp ?_⟩
    · rw [h.deriv_eq]
      refine mul_ne_zero (outward_ne_zero d) fun e => ?_
      simp only [toBoxL_apply] at e
      have := hturn t ht fun e' => hz (by rw [e']; rfl)
      rw [e, mul_zero, mul_zero] at this
      exact lt_irrefl _ this
    · have hD : D.InCentrePlane := fun _ s _ => ⟨hplane s, one_pos⟩
      exact (hD.jets_snd_fst h0 hA hB hann hj').trans (hD.jets_snd_fst h0 hA hB hann hj).symm

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The value of a turn** is the value of a cup or of a cap. -/
theorem IsTurnCurve.presentedVal_diagram (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred)
    (hB : B.IsCentred) :
    (h.diagram k hfar hnear).presentedVal hθ hA hB =
      A.evalObjIso.hom ≫ (TangleB.RibbonCat.genClass (turnGen top k)).cval hθ A.colWord B.colWord ≫
        B.evalObjIso.inv := by
  obtain ⟨γ₁, hplane, hfam, c, hc, hy, hturn, hnd⟩ := h.exists_sharpened
  have h₁ : IsTurnCurve top q γ₁ := by simpa using hfam 1 (right_mem_Icc.2 zero_le_one)
  rw [Diagram.presentedVal_eq_of_combination hθ hA hB (T' := h₁.diagram k hfar hnear)
    (Γ := strands 1 fun _ => k ^^ top) (col := turnColouring top k X) (γ := fun _ => γ)
    (γ' := fun _ => γ₁) (ν := fun _ _ => (1, 0, 0)) (ν' := fun _ _ => (1, 0, 0))
    (κ := fun c => c.elim0) (κ' := fun c => c.elim0) rfl rfl fun u hu =>
      ⟨(hfam u hu).diagram k hfar hnear, ?_⟩]
  · have hann : ∀ r, (h₁.diagram k hfar hnear).graph.annular r = false := fun _ => rfl
    have h0 : (h₁.diagram k hfar hnear).graph.coupons = 0 := rfl
    have hD : (h₁.diagram k hfar hnear).InCentrePlane := fun _ s _ => ⟨hplane s, one_pos⟩
    rw [Diagram.presentedVal_eq_val hθ hA hB hann, Diagram.val_eq_freeVal hθ h0 hA hB]
    exact hD.freeVal_eq_cval_genClass hθ h0 hA hB hann
      (h₁.isMorseWord k hfar hnear hplane hc hy hturn hnd h0 hA hB)
  · show Shape.mk _ _ _ _ _ = Shape.mk _ _ _ _ _
    congr 1
    · funext _ _
      rw [← add_smul, sub_add_cancel, one_smul]
      rfl
    · funext c
      exact c.elim0

end Diagram

/-! ### The entries -/

section Entries

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ) {q : Fin 2 → ℝ} {γ : ℝ → ℝ × ℝ × ℝ}
  (hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1) (hmono : StrictMono q) (k : Bool)

/-- The points of a row of two ends. -/
theorem pts_endRow_pair : (endRow (R := R) (n := n) v ![k, !k] q hq hmono).pts =
    {(((1 / 2 : ℝ), q 0), ((1 : ℝ), (0 : ℝ)), colour v, k),
      ((1 / 2, q 1), (1, 0), colour v, !k)} := by
  ext z
  simp [endRow, Fin.exists_fin_two, eq_comm]

/-- The colours of a row of two ends. -/
theorem colWord_endRow_pair : (endRow (R := R) (n := n) v ![k, !k] q hq hmono).colWord =
    [((colour v : VectorCat R n v), k), (colour v, !k)] := by
  rw [Boundary.colWord, pointList_endRow]
  simp [List.ofFn_succ]

open TangleB.RibbonCat in
/-- **A turn with its ends on the top** has the entries of the cup matrix. -/
theorem exists_turn_top (h : IsTurnCurve true q γ) :
    ∃ E : Diagram (Boundary.empty : Boundary (VectorCat R n v)) (endRow v ![k, !k] q hq hmono),
      E.figure = curveFigure γ (fun _ => (1, 0, 0)) (if k then -1 else 1) (colour v) ∧
        ∀ a b : Fin n, entry (E.presentedVal (VectorCat.isRibbon_twist v)
          Boundary.isCentred_empty isCentred_endRow) [] [a, b] =
            cupMat v PUnit.unit (a, b) := by
  have hfar : (if true then (Boundary.empty : Boundary (VectorCat R n v))
      else endRow v ![k, !k] q hq hmono).pts = ∅ := rfl
  have hnear : (if true then endRow v ![k, !k] q hq hmono
      else (Boundary.empty : Boundary (VectorCat R n v))).pts = _ := pts_endRow_pair v hq hmono k
  refine ⟨h.diagram k hfar hnear,
    (h.figure_diagram k _ _).trans (by cases k <;> rfl), fun a b => ?_⟩
  rw [h.presentedVal_diagram, (Preserves.evalObjIso _).entry_comp_left,
    (Preserves.inv (Preserves.evalObjIso _)).entry_comp_right, Boundary.colWord_empty,
    colWord_endRow_pair]
  exact (congrArg (fun m => entry m [] [a, b])
    (TangleB.FramedHom.cval_cup (VectorCat.isRibbon_twist v) k (colour v : VectorCat R n v))).trans
      (entry_valuation_cup v false k a b)

open TangleB.RibbonCat in
/-- **A turn with its ends on the bottom** has the entries of the cap matrix. -/
theorem exists_turn_bot (h : IsTurnCurve false q γ) :
    ∃ E : Diagram (endRow v ![k, !k] q hq hmono) (Boundary.empty : Boundary (VectorCat R n v)),
      E.figure = curveFigure γ (fun _ => (1, 0, 0)) (if k then 1 else -1) (colour v) ∧
        ∀ a b : Fin n, entry (E.presentedVal (VectorCat.isRibbon_twist v)
          isCentred_endRow Boundary.isCentred_empty) [a, b] [] =
            capMat v (a, b) PUnit.unit := by
  have hfar : (if false then endRow v ![k, !k] q hq hmono
      else (Boundary.empty : Boundary (VectorCat R n v))).pts = ∅ := rfl
  have hnear : (if false then (Boundary.empty : Boundary (VectorCat R n v))
      else endRow v ![k, !k] q hq hmono).pts = _ := pts_endRow_pair v hq hmono k
  refine ⟨h.diagram k hfar hnear,
    (h.figure_diagram k _ _).trans (by cases k <;> rfl), fun a b => ?_⟩
  rw [h.presentedVal_diagram, (Preserves.evalObjIso _).entry_comp_left,
    (Preserves.inv (Preserves.evalObjIso _)).entry_comp_right, Boundary.colWord_empty,
    colWord_endRow_pair]
  have e : [((colour v : VectorCat R n v), k), (colour v, !k)] =
      [((colour v : VectorCat R n v), !(!k)), (colour v, !k)] := by rw [Bool.not_not]
  rw [e]
  exact (congrArg (fun m => entry m [a, b] [])
    (TangleB.FramedHom.cval_cap (VectorCat.isRibbon_twist v) (!k)
      (colour v : VectorCat R n v))).trans
      (entry_valuation_cap v false (!k) a b)

end Entries

end Skein.SLnCounit

end
