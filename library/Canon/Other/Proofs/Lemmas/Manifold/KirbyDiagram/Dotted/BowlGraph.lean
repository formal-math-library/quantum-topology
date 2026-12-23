import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Bowl
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.CornerShift

/-!
# The bowl as a graph over the corner's coordinates

With `a = y + 1 + (|v| - ρ)` and `b = y + 1 - (|v| - ρ)`, for the radius `ρ` of the rim, the corner
`{y = -1, |v| ≤ ρ} ∪ {|v| = ρ, y ≥ -1}` is `b = |a|` and the bowl is `b = g a` in `z = 0`, for a
smooth `g` equal to `|a|` outside `|a| < 5`.

## Main definitions

* `Canon.DottedBirth.diagA R`, `Canon.DottedBirth.diagB R`: the coordinates;
* `Canon.DottedBirth.bowlGraph R`: the function `g`.

## Main results

* `Canon.DottedBirth.mem_bowl_iff_graph`: the bowl is the graph.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace Canon.DottedBirth

variable (R : ℝ)

/-- The coordinate along the corner. -/
def diagA (p : Space) : ℝ := p.1 + 1 + (‖p.2.2‖ - rimRadius R)

/-- The coordinate across the corner. -/
def diagB (p : Space) : ℝ := p.1 + 1 - (‖p.2.2‖ - rimRadius R)

/-- Zero from `-1` on, one up to `-2`. -/
def tailCut (t : ℝ) : ℝ := 1 - smoothTransition (t + 2)

theorem tailCut_eq_zero {t : ℝ} (ht : -1 ≤ t) : tailCut t = 0 := by
  simp [tailCut, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ t + 2 by linarith)]

theorem tailCut_nonneg (t : ℝ) : 0 ≤ tailCut t := sub_nonneg.2 (smoothTransition.le_one _)

/-- The coordinate along the corner of the profile, made linear near `-∞`. -/
def graphParam (t : ℝ) : ℝ :=
  profileHeight R t + 1 + (profileRadius R t - rimRadius R) + tailCut t * t

/-- The coordinate across the corner of the profile, made linear near `-∞`. -/
def graphValue (t : ℝ) : ℝ :=
  profileHeight R t + 1 - (profileRadius R t - rimRadius R) - tailCut t * t

theorem contDiff_tailCut : ContDiff ℝ ∞ tailCut :=
  contDiff_const.sub (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))

theorem contDiff_graphParam (hR : 0 < R) : ContDiff ℝ ∞ (graphParam R) :=
  (((contDiff_profileHeight R).add contDiff_const).add
    ((contDiff_profileRadius R hR).sub contDiff_const)).add (contDiff_tailCut.mul contDiff_id)

theorem contDiff_graphValue (hR : 0 < R) : ContDiff ℝ ∞ (graphValue R) :=
  (((contDiff_profileHeight R).add contDiff_const).sub
    ((contDiff_profileRadius R hR).sub contDiff_const)).sub (contDiff_tailCut.mul contDiff_id)

theorem deriv_graphParam_pos (hR : 0 < R) (t : ℝ) : 0 < deriv (graphParam R) t := by
  set c := deriv smoothTransition (t + 2)
  have hc : 0 ≤ c := smoothTransition.monotone.deriv_nonneg
  have hcut : HasDerivAt tailCut (-c) t :=
    (((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp_add_const
      t 2).const_sub 1
  have h : HasDerivAt (graphParam R) (1 + profileCut R t * ((profileHeight R t ^ 2 - 3) / 2) +
      profileCut R t * profileRadius R t + (-c * t + tailCut t * 1)) t :=
    (((hasDerivAt_profileHeight R t).add_const 1).add
      ((hasDerivAt_profileRadius R hR t).sub_const _)).add (hcut.mul (hasDerivAt_id t))
  rw [h.deriv]
  rcases le_or_gt t 0 with ht | ht
  · linarith [deriv_profileHeight_add_profileRadius_pos R hR t, tailCut_nonneg t,
      mul_nonneg hc (neg_nonneg.2 ht)]
  · have hc0 : c = 0 := by
      have he : smoothTransition =ᶠ[𝓝 (t + 2)] fun _ => 1 :=
        (eventually_gt_nhds (show (1 : ℝ) < t + 2 by linarith)).mono fun u hu =>
          smoothTransition.one_of_one_le hu.le
      simp [c, he.deriv_eq]
    linarith [deriv_profileHeight_add_profileRadius_pos R hR t, tailCut_nonneg t,
      show -c * t = 0 by simp [hc0]]

theorem strictMono_graphParam (hR : 0 < R) : StrictMono (graphParam R) :=
  strictMono_of_deriv_pos (deriv_graphParam_pos R hR)

theorem tendsto_graphParam_atTop (hR : 0 < R) : Tendsto (graphParam R) atTop atTop := by
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun t ht => ?_)
    (tendsto_atTop_add_const_right _ (1 - rimRadius R) (tendsto_profileHeight R hR))
  simp only [graphParam, tailCut_eq_zero (show -1 ≤ t by linarith), zero_mul]
  linarith [profileRadius_pos R hR t]

theorem tendsto_graphParam_atBot (hR : 0 < R) : Tendsto (graphParam R) atBot atBot := by
  refine tendsto_atBot_mono' _ ((eventually_le_atBot (-2)).mono fun t ht => ?_) tendsto_id
  obtain ⟨hy, hr⟩ := profile_of_nonpos R hR.le (show t ≤ 0 by linarith)
  have h1 : tailCut t = 1 := by
    simp [tailCut, smoothTransition.zero_of_nonpos (show t + 2 ≤ 0 by linarith)]
  simp only [graphParam, hy, hr, h1, id]
  nlinarith [le_rimRadius R hR, exp_le_one_iff.2 (show t ≤ 0 by linarith), exp_pos t]

/-- The parameter as a homeomorphism of the line. -/
def graphParamHomeo (hR : 0 < R) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective _ (strictMono_graphParam R hR)
    ((contDiff_graphParam R hR).continuous.surjective (tendsto_graphParam_atTop R hR)
      (tendsto_graphParam_atBot R hR))).toHomeomorph

/-- The function whose graph is the bowl. -/
def bowlGraph (a : ℝ) : ℝ :=
  if hR : 0 < R then graphValue R ((graphParamHomeo R hR).symm a) else |a|

theorem bowlGraph_graphParam (hR : 0 < R) (t : ℝ) :
    bowlGraph R (graphParam R t) = graphValue R t := by
  rw [bowlGraph, dif_pos hR]
  exact congrArg _ ((graphParamHomeo R hR).symm_apply_apply t)

theorem exists_graphParam_eq (hR : 0 < R) (a : ℝ) : ∃ t, graphParam R t = a :=
  ⟨_, (graphParamHomeo R hR).apply_symm_apply a⟩

theorem contDiff_bowlGraph (hR : 0 < R) : ContDiff ℝ ∞ (bowlGraph R) := by
  simp only [funext fun a => show bowlGraph R a = graphValue R ((graphParamHomeo R hR).symm a) by
    rw [bowlGraph, dif_pos hR]]
  refine (contDiff_graphValue R hR).comp ((graphParamHomeo R hR).contDiff_symm_deriv
    (fun t => (deriv_graphParam_pos R hR t).ne') (fun t => ?_) (contDiff_graphParam R hR))
  exact ((contDiff_graphParam R hR).differentiable (by simp) t).hasDerivAt

theorem graphValue_of_nonpos (hR : 0 < R) {t : ℝ} (ht : t ≤ 0) :
    graphValue R t = -graphParam R t := by
  simp only [graphValue, graphParam, (profile_of_nonpos R hR.le ht).1]
  ring

theorem graphParam_zero (hR : 0 < R) : graphParam R 0 = R - rimRadius R := by
  obtain ⟨hy, hr⟩ := profile_of_nonpos R hR.le (le_refl (0 : ℝ))
  simp [graphParam, hy, hr, tailCut_eq_zero (show (-1 : ℝ) ≤ 0 by norm_num)]

/-- Up to the end of the plateau the graph is the diagonal. -/
theorem bowlGraph_of_le (hR : 0 < R) {a : ℝ} (ha : a ≤ R - rimRadius R) :
    bowlGraph R a = -a := by
  obtain ⟨t, rfl⟩ := exists_graphParam_eq R hR a
  rw [bowlGraph_graphParam R hR, graphValue_of_nonpos R hR]
  rwa [← (strictMono_graphParam R hR).le_iff_le, graphParam_zero R hR]

theorem rimRadius_le_add_one (hR : 0 < R) : rimRadius R ≤ R + 1 := by
  nlinarith [rimRadius_sq_le R hR, le_rimRadius R hR]

/-- The graph is the corner outside `|a| < 5`, and stays small inside. -/
theorem bowlGraph_bounds (hR : 0 < R) (a : ℝ) :
    (5 ≤ |a| → bowlGraph R a = |a|) ∧ (|a| ≤ 6 → |bowlGraph R a| ≤ 6) := by
  have h1 := rimRadius_le_add_one R hR
  obtain ⟨t, rfl⟩ := exists_graphParam_eq R hR a
  rw [bowlGraph_graphParam R hR]
  rcases le_or_gt t 0 with ht | ht
  · have hle : graphParam R t ≤ graphParam R 0 := (strictMono_graphParam R hR).monotone ht
    rw [graphParam_zero R hR] at hle
    have hle' : R - rimRadius R ≤ 0 := sub_nonpos.2 (le_rimRadius R hR)
    rw [graphValue_of_nonpos R hR ht, abs_of_nonpos (hle.trans hle'), abs_neg,
      abs_of_nonpos (hle.trans hle')]
    exact ⟨fun _ => rfl, id⟩
  have hge : R - rimRadius R ≤ graphParam R t :=
    (graphParam_zero R hR).symm.le.trans ((strictMono_graphParam R hR).monotone ht.le)
  have hy : -1 ≤ profileHeight R t :=
    (profile_of_nonpos R hR.le le_rfl).1.symm.le.trans (monotone_profileHeight R hR ht.le)
  have hr : R ≤ profileRadius R t := by
    simpa [(profile_of_nonpos R hR.le le_rfl).2] using monotone_profileRadius R hR ht.le
  have hr' := profileRadius_le_rimRadius R hR t
  have hv : graphValue R t = profileHeight R t + 1 - (profileRadius R t - rimRadius R) := by
    simp [graphValue, tailCut_eq_zero (show -1 ≤ t by linarith)]
  have hp : graphParam R t = profileHeight R t + 1 + (profileRadius R t - rimRadius R) := by
    simp [graphParam, tailCut_eq_zero (show -1 ≤ t by linarith)]
  rw [hv, hp]
  rcases le_or_gt 3 (profileHeight R t) with h3 | h3
  · rw [profileRadius_eq_rimRadius R hR (by linarith) (by nlinarith), sub_self, add_zero,
      sub_zero]
    exact ⟨fun _ => (abs_of_nonneg (by linarith)).symm, id⟩
  · refine ⟨fun h5 => ?_, fun _ => abs_le.2 ⟨by linarith, by linarith⟩⟩
    have := abs_le.2 (⟨by linarith, by linarith⟩ :
      -(4 : ℝ) ≤ profileHeight R t + 1 + (profileRadius R t - rimRadius R) ∧
        profileHeight R t + 1 + (profileRadius R t - rimRadius R) ≤ 4)
    linarith

/-- The bowl is the graph in `z = 0`. -/
theorem mem_bowl_iff_graph (hR : 0 < R) (p : Space) :
    p ∈ bowl R ↔ p.2.1 = 0 ∧ diagB R p = bowlGraph R (diagA R p) := by
  rw [mem_bowl_iff_profile R hR]
  constructor
  · rintro (rfl | ⟨hz, t, hy, hr⟩)
    · refine ⟨rfl, ?_⟩
      rw [bowlGraph_of_le R hR (by simpa [diagA] using hR.le)]
      simp [diagA, diagB]
    refine ⟨hz, ?_⟩
    rcases le_or_gt t 0 with ht | ht
    · obtain ⟨hy0, hr0⟩ := profile_of_nonpos R hR.le ht
      rw [bowlGraph_of_le R hR]
      · simp [diagA, diagB, hy, hy0]
      · simp only [diagA, hy, hy0, hr, hr0]
        nlinarith [exp_le_one_iff.2 ht]
    · have e := bowlGraph_graphParam R hR t
      simp only [graphParam, graphValue, tailCut_eq_zero (show -1 ≤ t by linarith), zero_mul,
        add_zero, sub_zero] at e
      simp only [diagA, diagB, hy, hr]
      exact e.symm
  · rintro ⟨hz, hb⟩
    obtain ⟨t, ht⟩ := exists_graphParam_eq R hR (diagA R p)
    rw [← ht, bowlGraph_graphParam R hR] at hb
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [graphValue_of_nonpos R hR ht0, ht] at hb
      have hle : diagA R p ≤ R - rimRadius R := by
        rw [← ht, ← graphParam_zero R hR]
        exact (strictMono_graphParam R hR).monotone ht0
      simp only [diagA, diagB] at hb hle
      have hy : p.1 = -1 := by linarith
      rcases eq_or_ne p.2.2 0 with h0 | h0
      · exact .inl (Prod.ext hy (Prod.ext hz h0))
      have hs : log (‖p.2.2‖ / R) ≤ 0 :=
        log_nonpos (by positivity) ((div_le_one hR).2 (by linarith))
      refine .inr ⟨hz, log (‖p.2.2‖ / R), ?_, ?_⟩
      · rw [(profile_of_nonpos R hR.le hs).1, hy]
      · rw [(profile_of_nonpos R hR.le hs).2, exp_log (by positivity), div_mul_cancel₀ _ hR.ne']
    · have hc := tailCut_eq_zero (show -1 ≤ t by linarith)
      simp only [graphParam, graphValue, hc, zero_mul, add_zero, sub_zero, diagA, diagB] at ht hb
      exact .inr ⟨hz, t, by linarith, by linarith⟩

end Canon.DottedBirth

end
