/-
Phases over the cylinder as gauge transformations.
-/
import Canon.Lemmas.MonopoleFloer.Push.NormalTerm

/-!
# Gauge transformations for phases

A phase `η` over the cylinder gives gauge transformations `exp (i η)` of the slices and of the
cylinder.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.expTurn`: the gauge transformation `exp (i f)`.
* `FurtherProofs.MonopoleKnot.SliceDatum.Phase.turn`: the gauge transformation at a time.
* `FurtherProofs.MonopoleKnot.SliceDatum.Phase.gauge`: the one of the cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

private theorem contDiff_exp : ContDiff ℝ ∞ fun x : ℝ => Complex.exp (x * Complex.I) :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

/-- The gauge transformation `exp (i f)` of the slice. -/
def expTurn {f : D.Slice → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) : D.turns :=
  ⟨fun y => Circle.exp (f y), (contDiff_exp.comp_contMDiff hf).congr fun y => Circle.coe_exp (f y)⟩

namespace Phase

variable (η : D.Phase)

theorem contMDiff_slice (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (η.toFun t) :=
  η.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- The gauge transformation at the time `t`. -/
def turn (t : ℝ) : D.turns := expTurn (η.contMDiff_slice t)

/-- The form of a phase which does not depend on the time for a while. -/
private theorem gaugeForm_eq {t r : ℝ} (h : ∀ᶠ s in 𝓝 t, η.toFun s = η.toFun r) (y : D.Slice) :
    gaugeForm D.metric.cylinder (fun p : ℝ × D.Slice => (Circle.exp (η.toFun p.1 p.2) : ℂ)) (t, y) =
      gaugeForm D.metric.cylinder (fun p => ((D.constantTurn (η.turn r)).1 p : ℂ)) (t, y) := by
  have h1 : (fun p : ℝ × D.Slice => (Circle.exp (η.toFun p.1 p.2) : ℂ)) =ᶠ[𝓝 (t, y)]
      fun p => ((D.constantTurn (η.turn r)).1 p : ℂ) :=
    (continuous_fst.continuousAt.eventually h).mono fun p hp =>
      congrArg (fun f : D.Slice → ℝ => (Circle.exp (f p.2) : ℂ)) hp
  refine WithLp.ofLp_injective 2 (funext fun i => ?_)
  have h2 := h1.eq_of_nhds
  have h3 := h1.mfderiv_eq (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (I' := 𝓘(ℝ, ℂ))
  simp only [gaugeForm, frameDeriv]
  rw [h3]
  exact congrArg (fun z : ℂ => (z⁻¹ * _).im) h2

/-- The gauge transformation `exp (i η)` of the cylinder. -/
def gauge : boundedGaugeGroup D.metric.cylinder :=
  ⟨fun p => Circle.exp (η.toFun p.1 p.2), by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × D.Slice =>
        (Circle.exp (η.toFun p.1 p.2) : ℂ) :=
      (contDiff_exp.comp_contMDiff η.contMDiff).congr fun p => Circle.coe_exp _
    refine ⟨h1, ?_⟩
    have h2 := (isSmooth_gaugeForm (T := D.metric.cylinder) h1 fun p =>
      (Circle.exp (η.toFun p.1 p.2)).norm_coe).continuous_norm
    obtain ⟨r, hr⟩ := eventually_atBot.1 η.eventually_early
    obtain ⟨R, hR⟩ := eventually_atTop.1 η.eventually_late
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := r) (b := R)).prod isCompact_univ).bddAbove_image
      h2.continuousOn
    obtain ⟨C', hC'⟩ := (D.constantTurn (η.turn r)).2.2
    obtain ⟨C'', hC''⟩ := (D.constantTurn (η.turn R)).2.2
    refine ⟨max C (max C' C''), fun ⟨t, y⟩ => ?_⟩
    rcases lt_or_ge t r with ht | ht
    · rw [gaugeForm_eq η (r := r) ((eventually_lt_nhds ht).mono fun s hs =>
        (hr s hs.le).trans (hr r le_rfl).symm)]
      exact (hC' _).trans ((le_max_left _ _).trans (le_max_right _ _))
    rcases lt_or_ge R t with ht' | ht'
    · rw [gaugeForm_eq η (r := R) ((eventually_gt_nhds ht').mono fun s hs =>
        (hR s hs.le).trans (hR R le_rfl).symm)]
      exact (hC'' _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hC ⟨(t, y), ⟨⟨ht, ht'⟩, mem_univ y⟩, rfl⟩).trans (le_max_left _ _)⟩

end Phase

end FurtherProofs.MonopoleKnot.SliceDatum
