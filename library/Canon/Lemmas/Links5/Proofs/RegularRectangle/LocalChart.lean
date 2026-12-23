/-
The frame of a chart family along a rectangle at one point.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.LocalLinearisation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartData

/-!
# Charts along rectangles at one point

Pulled back by a map of the plane into the rectangle that is constant at late times and on the
edges, or far from a point, a chart family along a rectangle is one along a disc.  So what is known
at a point of a disc holds at a point of a rectangle: on an edge the fibre derivatives carry the
real vectors to the tangent vectors of the torus, and at an inner point the representative of a
solution is linearised there.

## Main results

* `Links5.isDiscChart_comp`: the chart family pulled back.
* `Links5.fibreDeriv_image_realVectors`: the frame on the edges.
* `Links5.isLinearizedAt_chartRep_of_rectangleChart`: the linearised equation.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis
open FarFloer.Signs (fibreDeriv_comp_base mem_stripSections_of_support)

noncomputable section

namespace Links5

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The linearised equation at a point depends only on the representative and the section near
it. -/
theorem isLinearizedAt_congr {r r' : StripRep d X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {η η' : ℝ × ℝ → Fin d → ℂ} {p : ℝ × ℝ} (hp : p ∈ strip)
    (hm : r.map =ᶠ[𝓝 p] r'.map) (hf : r.frame =ᶠ[𝓝 p] r'.frame) (hcf : r.coframe p = r'.coframe p)
    (hb : r.potential p = r'.potential p) (hη : η =ᶠ[𝓝 p] η')
    (h : Orientation.IsLinearizedAt r J η p) : Orientation.IsLinearizedAt r' J η' p := by
  have hF : (fun q => r.frameInChart (r'.map p) q (η q)) =ᶠ[𝓝 p]
      fun q => r'.frameInChart (r'.map p) q (η' q) := by
    filter_upwards [hm, hf, hη] with q h₁ h₂ h₃
    simp only [StripRep.frameInChart, h₂, h₃]
    rw [h₁]
  have hM : (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p) (r.map q)) =ᶠ[𝓝 p]
      fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p) (r'.map q) := hm.mono fun q hq => by
    simp only [hq]
  have hO : r.operator J η p = r'.operator J η' p := by
    simp only [StripRep.operator, if_pos hp, hcf, hb, hf.self_of_nhds, hη.self_of_nhds,
      (hη.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hη.self_of_nhds]
    rw [hm.self_of_nhds]
  rw [Orientation.IsLinearizedAt] at h ⊢
  rwa [hO, hf.self_of_nhds, hm.self_of_nhds, hF.fderiv_eq, hM.fderiv_eq, hη.self_of_nhds] at h

variable {Ta Tb Tc Td : Set X} {h : ℝ} {x y z v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} (hc : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
include hc

/-- A chart family along a rectangle, pulled back by a smooth map into the rectangle that is
constant at late times, is one along a disc. -/
theorem isDiscChart_comp {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ g)
    (hm : ∀ q, g q ∈ FloerAnalysis.rectangleStrip h) {p : ℝ × ℝ} {N : ℝ} (hN : 0 ≤ N)
    (hfar : ∀ q : ℝ × ℝ, N < |q.2| → g q = p) {T : Set X}
    (hT : ∀ s t : ℝ, s = 0 ∨ s = 1 → ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      Φ (g (s, t), w) ∈ T ↔ w ∈ realVectors d) :
    TR.IsDiscChart T T (Φ (p, 0)) (Φ (p, 0)) (fun a => Φ (g a.1, a.2)) (fun a => Ψ (g a.1, a.2))
      {a | (g a.1, a.2) ∈ V} {a | (g a.1, a.2) ∈ W} ρ N where
  radius_pos := hc.radius_pos
  time_nonneg := hN
  isOpen_source := hc.isOpen_source.preimage ((hg.continuous.comp continuous_fst).prodMk
    continuous_snd)
  isOpen_target := hc.isOpen_target.preimage ((hg.continuous.comp continuous_fst).prodMk
    continuous_snd)
  subset_source := fun a ha => hc.subset_source ⟨hm a.1, ha.2⟩
  contMDiffOn := hc.contMDiffOn.comp
    ((hg.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn fun a ha => ha
  isInvertible := fun a ha => by
    rw [fibreDeriv_comp_base hg
      ((hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds ha)).mdifferentiableAt (by simp))]
    exact hc.isInvertible _ ha
  contMDiffOn_inverse := hc.contMDiffOn_inverse.comp
    ((hg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun a ha => ha
  left_inv := fun a ha => hc.left_inv _ ha
  right_inv := fun a ha => hc.right_inv _ ha
  static_pos := fun a t ha h₁ h₂ => by
    have e : g (a.1.1, t) = g a.1 := (hfar _ (h₂.trans_le (le_abs_self _))).trans
      (hfar _ (h₁.trans_le (le_abs_self _))).symm
    simp only [mem_ofPred_eq, e]
    exact ⟨ha, trivial⟩
  static_neg := fun a t ha h₁ h₂ => by
    have hneg : ∀ t' : ℝ, t' < -N → N < |t'| := fun t' ht' =>
      (lt_neg.2 ht').trans_le (neg_le_abs t')
    have e : g (a.1.1, t) = g a.1 :=
      (hfar (a.1.1, t) (hneg t h₂)).trans (hfar a.1 (hneg a.1.2 h₁)).symm
    simp only [mem_ofPred_eq, e]
    exact ⟨ha, trivial⟩
  zero_pos := fun q _ hq => by rw [hfar q (hq.trans_le (le_abs_self _))]
  zero_neg := fun q _ hq => by rw [hfar q ((lt_neg.2 hq).trans_le (neg_le_abs _))]
  edge_zero := fun t w hw => hT 0 t (.inl rfl) w hw
  edge_one := fun t w hw => hT 1 t (.inr rfl) w hw

/-- **The frame on the edges.**  Where a subset is the real vectors, the fibre derivative carries
the real vectors to its tangent vectors. -/
theorem fibreDeriv_image_realVectors {p : ℝ × ℝ} (hp : p ∈ FloerAnalysis.rectangleStrip h)
    {w : Fin d → ℂ} (hw : ‖w‖ < ρ) (hreal : w ∈ realVectors d) {T : Set X}
    (hT : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (p, w) ∈ T ↔ w ∈ realVectors d) :
    GLUB.fibreDeriv Φ (p, w) '' realVectors d = tangentVectors T (Φ (p, w)) := by
  have hd := isDiscChart_comp hc (g := fun _ => p) contDiff_const (fun _ => hp) le_rfl
    (fun _ _ => rfl) fun _ _ _ => hT
  have h := Transverse.frame_image_chartRep (J := fun _ _ => 0) (ξ := fun _ => w) hd (p := p)
    hp.1 hw hreal hT
  have hF : (Transverse.chartRep (fun a : (ℝ × ℝ) × (Fin d → ℂ) => Φ (p, a.2)) (fun _ _ => 0)
      fun _ => w).frame p = GLUB.fibreDeriv Φ (p, w) :=
    (Transverse.frame_chartRep _ _ _ _).trans (fibreDeriv_comp_base contDiff_const
      ((hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds (hc.subset_source
        ⟨hp, mem_ball_zero_iff.2 hw⟩))).mdifferentiableAt (by simp)))
  rw [hF] at h
  exact h

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **The linearised equation.**  At an inner point where a smooth section solves the equation of a
path in the chart, the representative of the section is linearised there. -/
theorem isLinearizedAt_chartRep_of_rectangleChart {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {f η : ℝ × ℝ → Fin d → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ioo (0 : ℝ) 1 ×ˢ univ))
    (hsmall : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖f q‖ < ρ)
    (hη : ContDiffOn ℝ ∞ η (Ioo (0 : ℝ) 1 ×ˢ univ)) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (heq : fderiv ℝ f p (1, 0) + GLUB.chartA Φ J (p, f p) (fderiv ℝ f p (0, 1)) +
      GLUB.chartB Φ J (p, f p) = 0) :
    Orientation.IsLinearizedAt (Transverse.chartRep Φ J f) J η p := by
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen p hp
  let χ : ContDiffBump p := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hcl : closedBall p (ε / 2) ⊆ Ioo (0 : ℝ) 1 ×ˢ univ :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hχ0 : ∀ q ∉ closedBall p (ε / 2), χ q = 0 := fun q hq =>
    χ.zero_of_le_dist (le_of_not_ge fun h => hq (mem_closedBall.2 h))
  -- a map into a small disc that is the identity near the point and constant far away
  set g : ℝ × ℝ → ℝ × ℝ := fun q => p + χ q • (q - p) with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_const.add (χ.contDiff.smul (contDiff_id.sub contDiff_const))
  have hgfar : ∀ q ∉ closedBall p (ε / 2), g q = p := fun q hq => by simp [hg, hχ0 q hq]
  have hgin : ∀ q, g q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun q => hcl <| by
    by_cases hq : q ∈ closedBall p (ε / 2)
    · rw [mem_closedBall, dist_eq_norm, hg]
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      rw [mem_closedBall, dist_eq_norm] at hq
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) χ.le_one) hq
    · rw [hgfar q hq]
      exact mem_closedBall_self (by positivity)
  have hgp : ∀ᶠ q in 𝓝 p, g q = q := χ.eventuallyEq_one.mono fun q hq => by simp [hg, hq]
  have hI : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), q ∈ FloerAnalysis.rectangleStrip h := fun q hq =>
    ⟨⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩, fun e => by
      rcases e with e | e <;> exact hq.1.1.ne' (by rw [e]; try rfl)⟩
  have hV : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (p, w) ∈ V := fun w hw =>
    hc.subset_source ⟨hI p hp, hw⟩
  have hdisc := isDiscChart_comp hc hgs (fun q => hI _ (hgin q)) (p := p) (N := |p.2| + ε)
    (by positivity) (fun q hq => hgfar q fun h' => by
      rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h'
      have := abs_sub_abs_le_abs_sub q.2 p.2
      linarith [le_max_right |q.1 - p.1| |q.2 - p.2|])
    (T := {z | ∃ w ∈ ball (0 : Fin d → ℂ) ρ, w ∈ realVectors d ∧ Φ (p, w) = z})
    fun s t hs w hw => by
      rw [hgfar (s, t) fun h' => by rcases hs with rfl | rfl <;> simpa using (hcl h').1]
      refine ⟨fun ⟨w', hw', hr, e⟩ => ?_, fun hr => ⟨w, hw, hr, rfl⟩⟩
      have e₁ := (hc.left_inv _ (hV w hw)).2
      rw [← e] at e₁
      have e₂ : w = w' := e₁.symm.trans (hc.left_inv _ (hV w' hw')).2
      exact e₂ ▸ hr
  set Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X := fun a => Φ (g a.1, a.2)
  have hη' : ContDiff ℝ ∞ fun q => χ q • η q := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ closedBall p (ε / 2)
    · exact χ.contDiff.contDiffAt.smul (hη.contDiffAt (hopen.mem_nhds (hcl hq)))
    · refine (contDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hq] with q' hq'
      simp [hχ0 q' hq']
  have hfe : f ∘ g =ᶠ[𝓝 p] f := hgp.mono fun q hq => by simp [hq]
  -- near the point the two charts agree
  have hnear : ∀ᶠ q in 𝓝 p, ∀ w, Φ' =ᶠ[𝓝 (q, w)] Φ :=
    hgp.eventually_nhds.mono fun q hq w =>
      ((continuous_fst.tendsto (q, w)).eventually hq).mono fun a ha => by simp only [Φ', ha]
  have hD : ∀ {q : ℝ × ℝ} {w}, (Φ' =ᶠ[𝓝 (q, w)] Φ) →
      GLUB.flatDeriv (E := Fin d → ℂ) Φ' (q, w) = GLUB.flatDeriv Φ (q, w) := fun hq => hq.mfderiv_eq
  have hA : ∀ w, GLUB.chartA Φ' J (p, w) = GLUB.chartA Φ J (p, w) := fun w => by
    have e := hnear.self_of_nhds w
    simp only [GLUB.chartA, GLUB.fibreDeriv, hD e, e.eq_of_nhds]
  have hB : ∀ w, GLUB.chartB Φ' J (p, w) = GLUB.chartB Φ J (p, w) := fun w => by
    have e := hnear.self_of_nhds w
    simp only [GLUB.chartB, GLUB.fibreDeriv, GLUB.baseDeriv, hD e, e.eq_of_nhds]
  refine isLinearizedAt_congr ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩ ?_ ?_ ?_ ?_
    (χ.eventuallyEq_one.mono fun q hq => by simp [hq])
    (Transverse.isLinearizedAt_chartRep hdisc hJ
      (contDiff_iff_contDiffAt.2 fun q => (hf.contDiffAt (hopen.mem_nhds (hgin q))).comp q
        hgs.contDiffAt).contDiffOn (fun q _ => hsmall _ (hgin q))
      (mem_stripSections_of_support hη' (isCompact_closedBall p (ε / 2)) hcl
        fun q hq => by simp [hχ0 q hq]) hp
      (by rw [hfe.fderiv_eq, hfe.self_of_nhds, hA, hB]; exact heq))
  · filter_upwards [hnear, hfe] with q hq hq'
    rw [Transverse.map_chartRep, Transverse.map_chartRep, hq', (hq _).eq_of_nhds]
  · filter_upwards [hnear, hfe] with q hq hq'
    rw [Transverse.frame_chartRep, Transverse.frame_chartRep, hq', GLUB.fibreDeriv, hD (hq _),
      GLUB.fibreDeriv]
  · show (GLUB.fibreDeriv Φ' (p, (f ∘ g) p)).inverse = (GLUB.fibreDeriv Φ (p, f p)).inverse
    rw [hfe.self_of_nhds, GLUB.fibreDeriv, hD (hnear.self_of_nhds _), GLUB.fibreDeriv]
  · rw [Transverse.potential_chartRep, Transverse.potential_chartRep, Transverse.chartPotential,
      Transverse.chartPotential, (hfe.filter_mono nhdsWithin_le_nhds).fderivWithin_eq
        hfe.self_of_nhds, hfe.self_of_nhds, funext hA, funext hB]

end Links5

end
