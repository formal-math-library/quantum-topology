import Canon.Bridge.Proofs.Skein.Thicken
import Canon.CyclicExpansion.Proofs.Existence.SectorValue
import Canon.Lemmas.Links3.Skein.ArcTimesCircle
import Canon.Published3.Skein.FramedFibre

/-!
# Framed fibres of a surface times the circle

The proofs frame the fibre over a point of a surface by a tangent vector, as a curve with a vector
field. Thickened along this field it is the official framed fibre of the vector.

## Main statements

* `Published3.Links.FramedFibre.linkClass_fibreBand`: the two framed knots are isotopic.
* `Published3.Links.FramedFibre.exists_isFramedFibre`: every vector but zero has a framed fibre.
-/

noncomputable section

open Set Function Skein Skein.OtherBridge
open scoped Manifold ContDiff

namespace Published3.Links.FramedFibre

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {v : TangentBundle (𝓡 2) X}

/-- Through every point of a surface runs a smooth embedded arc with any given velocity but
zero. -/
theorem exists_arc (hv : v.2 ≠ 0) : ∃ c : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c ∧
    ⟨c 0, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c 0 (1 : ℝ)⟩ = v ∧ Injective c ∧
      ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) c t ≠ 0 := by
  obtain ⟨x, w⟩ := v
  let w' : EuclideanSpace ℝ (Fin 2) := w
  have hw : 0 < ‖w'‖ := norm_pos_iff.2 hv
  let φ := extChartAt (𝓡 2) x
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓡 2) x) (φ x)
    (mem_extChartAt_target x)
  -- in the chart the arc is a part of a line, run through with bounded speed
  let δ := r / (2 * ‖w'‖)
  have hδ : 0 < δ := by positivity
  let ρ (t : ℝ) : ℝ := δ * Real.arctan (t / δ)
  have hρ (t : ℝ) : HasDerivAt ρ (1 / (1 + (t / δ) ^ 2)) t := by
    refine ((((hasDerivAt_id t).div_const δ).arctan).const_mul δ).congr_deriv ?_
    field_simp
    simp
  let g (t : ℝ) : EuclideanSpace ℝ (Fin 2) := φ x + ρ t • w'
  have hg (t : ℝ) : g t ∈ φ.target := hrt (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hδ]
    have h1 : |Real.arctan (t / δ)| < 2 := by
      have := Real.pi_lt_four
      exact abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan (t / δ)],
        by linarith [Real.arctan_lt_pi_div_two (t / δ)]⟩
    calc δ * |Real.arctan (t / δ)| * ‖w'‖ < δ * 2 * ‖w'‖ := by gcongr
      _ = r := by simp only [δ]; field_simp)
  have hgs : ContDiff ℝ ∞ g := by
    have := Real.contDiff_arctan (n := ∞)
    exact contDiff_const.add ((contDiff_const.mul (this.comp (contDiff_id.div_const δ))).smul
      contDiff_const)
  have hgd (t : ℝ) : HasDerivAt g ((1 / (1 + (t / δ) ^ 2)) • w') t :=
    ((hρ t).smul_const w').const_add (φ x)
  let c (t : ℝ) : X := φ.symm (g t)
  have hφc (t : ℝ) : φ (c t) = g t := φ.right_inv (hg t)
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c :=
    (contMDiffOn_extChartAt_symm x).comp_contMDiff hgs.contMDiff hg
  have hc0 : c 0 = x := by simp [c, g, ρ, φ]
  refine ⟨c, hc, Bundle.TotalSpace.ext hc0 (heq_of_eq ?_), fun s t h => ?_, fun t h0 => ?_⟩
  · have hw0 : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 2) 0 c = g := funext fun t => by
      simp only [writtenInExtChartAt, mfld_simps, hc0]
      exact hφc t
    have h : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) c 0 (ContinuousLinearMap.toSpanSingleton ℝ w') := by
      refine ⟨hc.continuous.continuousAt, ?_⟩
      rw [hw0]
      exact ((hgd 0).congr_deriv (by simp)).hasFDerivAt.hasFDerivWithinAt
    exact (DFunLike.congr_fun h.mfderiv (1 : ℝ)).trans (one_smul ℝ w')
  · have h1 : ρ s • w' = ρ t • w' := add_left_cancel (a := φ x) (by
      show g s = g t
      rw [← hφc, h, hφc])
    have h2 := Real.arctan_injective
      (mul_left_cancel₀ hδ.ne' (smul_left_injective ℝ (norm_pos_iff.1 hw) h1))
    exact (div_left_inj' hδ.ne').1 h2
  · have hs : c t ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x).source := by
      rw [← extChartAt_source (𝓡 2)]
      exact φ.map_target (hg t)
    have h1 := (mdifferentiableAt_extChartAt (I := 𝓡 2) hs).hasMFDerivAt.comp t
      (hc.mdifferentiableAt (x := t) (by simp)).hasMFDerivAt
    rw [h0, ContinuousLinearMap.comp_zero, show (φ ∘ c) = g from funext hφc] at h1
    have h2 : HasFDerivAt g (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) t := h1.hasFDerivAt
    exact smul_ne_zero (by positivity) (norm_pos_iff.1 hw) ((hgd t).unique h2.hasDerivAt)

variable [T2Space X]

/-- On a surface without boundary every tangent vector but zero has a framed fibre. -/
theorem exists_isFramedFibre (hv : v.2 ≠ 0) :
    ∃ L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle), IsFramedFibre v L := by
  obtain ⟨c, hc, hcv, hinj, hne⟩ := exists_arc hv
  obtain ⟨L, hL⟩ := ArcTimesCircle.exists_framedLink hc hinj.injOn (fun t _ => hne t)
    fun _ _ => BoundarylessManifold.isInteriorPoint
  exact ⟨L, c, hc, hcv, hinj.injOn, fun t _ => hne t, hL⟩

/-- **Framed fibres.** The fibre of the proofs, thickened along its framing, is isotopic to every
official framed fibre of the vector. -/
theorem linkClass_fibreBand
    (h : Canon.IsFramedLinkBand fun _ : Fin 1 => Canon.FibreMarks.fibreBand v)
    {L : FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)} (hL : IsFramedFibre v L) :
    linkClass (⟨1, _, h⟩ : Canon.FramedLink ((𝓡 2).prod (𝓡 1)) (X × Circle)) =
      Quotient.mk _ L := by
  obtain ⟨c, hc, rfl, hinj, hne, hLc⟩ := hL
  have hb := ArcTimesCircle.isBandFamily_band hc hinj hne fun _ _ =>
    BoundarylessManifold.isInteriorPoint
  refine (linkClass_eq_germClass ⟨hb.isBandGerm, fun i t => ?_⟩).trans
    (germClass_eq_of_isBandFamily hb L (hLc.trans (ArcTimesCircle.bandSet_band c).symm))
  refine (tangentMap_core_eq_iff _ i t _).2 ⟨rfl, ?_⟩
  exact ((ArcTimesCircle.mfderiv_band hc i t 0).2 _).trans (Prod.ext rfl (map_zero _))

end Published3.Links.FramedFibre
