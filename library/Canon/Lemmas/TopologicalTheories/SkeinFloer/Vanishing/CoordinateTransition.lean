/-
The comparison of Morse coordinates with another square root of the generating function.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.MorseCoordinates
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.Transition

/-!
# Comparison of coordinates at a critical point

Let `η` be a holomorphic map with `∑ i, (η i) ^ 2` the generating function near a critical point
and zero at the nearby critical points: another Morse coordinate, or one pulled back along a map
of families.  It is a function `G` of Morse coordinates centred at the point which vanishes with
`y` and has the same sum of squares, so its derivative there is the derivative of `y` times an
orthogonal matrix `P`, and its vanishing classes are those of `y` times the determinant of `P`.

## Main results

* `FarTopology.SkeinFloer.MorseCoordinates.exists_det_vanishingClass`: the classes.
-/

open Matrix Set Filter Topology Metric

universe w

noncomputable section

namespace FarTopology.SkeinFloer

namespace MorseCoordinates

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V}
  {c : ChartFamily L} {l m : ℕ} (M : MorseCoordinates c l m)

/-- The map `η` in the coordinates of `M` centred at `p₀`. -/
def transition (η : Coord c.paramDim × Coord L.halfDim → Fin m → ℂ)
    (p₀ p : (Fin l → ℂ) × (Fin m → ℂ)) : Fin m → ℂ :=
  η (M.chart (p + p₀))

variable {η : Coord c.paramDim × Coord L.halfDim → Fin m → ℂ}
  {w₀ : Coord c.paramDim × Coord L.halfDim}

/-- **The change of coordinates** at a critical point. -/
theorem exists_transition (hw₀ : w₀ ∈ M.chart.target) (hc : coordGradient c.gen w₀ = 0)
    (hη : AnalyticAt ℂ η w₀) (hgen : ∀ᶠ w in 𝓝 w₀, c.gen w = ∑ i, η w i ^ 2)
    (hzero : ∀ᶠ w in 𝓝 w₀, coordGradient c.gen w = 0 → η w = 0) :
    (M.chart.symm w₀).2 = 0 ∧ ∃ r > 0,
      (∀ p ∈ ball 0 r, p + M.chart.symm w₀ ∈ M.chart.source ∧
        AnalyticAt ℂ (M.transition η (M.chart.symm w₀)) p) ∧
      (∀ p : (Fin l → ℂ) × (Fin m → ℂ), p ∈ ball 0 r → p.2 = 0 →
        M.transition η (M.chart.symm w₀) p = 0) ∧
      (∀ p : (Fin l → ℂ) × (Fin m → ℂ), p ∈ ball 0 r →
        ∑ i, M.transition η (M.chart.symm w₀) p i ^ 2 = ∑ i, p.2 i ^ 2) ∧
      ∀ P : Matrix (Fin m) (Fin m) ℂ,
        (∀ v, fderiv ℂ (M.transition η (M.chart.symm w₀)) 0 ((0 : Fin l → ℂ), v) = P *ᵥ v) →
          coordDerivMatrix η w₀ = P * M.derivMatrix w₀ := by
  set p₀ := M.chart.symm w₀ with hp₀
  have hp₀s : p₀ ∈ M.chart.source := M.chart.map_target hw₀
  have hback : M.chart p₀ = w₀ := M.chart.right_inv hw₀
  have h2 : p₀.2 = 0 := M.coord_eq_zero hw₀ hc
  refine ⟨h2, ?_⟩
  obtain ⟨N, hN, hNo, hw₀N⟩ := _root_.mem_nhds_iff.1
    (inter_mem hη.eventually_analyticAt (inter_mem hgen hzero))
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1
    ((M.chart.isOpen_inter_preimage hNo).preimage (continuous_add_const p₀)) 0
    (by simpa [hp₀s, hback] using hw₀N)
  have hG : ∀ p ∈ ball (0 : (Fin l → ℂ) × (Fin m → ℂ)) r,
      AnalyticAt ℂ (M.transition η p₀) p := fun p hp =>
    ((hN (hsub hp).2).1.comp (M.analyticOn_chart _ (hsub hp).1)).comp
      (f := fun q => q + p₀) (analyticAt_id.add analyticAt_const)
  have hG0 : ∀ p : (Fin l → ℂ) × (Fin m → ℂ), p ∈ ball 0 r → p.2 = 0 →
      M.transition η p₀ p = 0 := fun p hp h =>
    (hN (hsub hp).2).2.2 ((M.crit_iff _ (hsub hp).1).2 (by simp [h, h2]))
  refine ⟨r, hr, fun p hp => ⟨(hsub hp).1, hG p hp⟩, hG0, fun p hp => ?_, fun P hP => ?_⟩
  · have h : c.gen (M.chart (p + p₀)) = _ := (hN (hsub hp).2).2.1
    rw [M.gen_eq _ (hsub hp).1] at h
    simpa [h2, transition] using h.symm
  · set D := fderiv ℂ (M.transition η p₀) 0
    have hDd : HasFDerivAt (M.transition η p₀) D 0 :=
      (hG 0 (mem_ball_self hr)).differentiableAt.hasFDerivAt
    -- the change kills the first coordinate
    have hfst : ∀ w : Fin l → ℂ, D (w, 0) = 0 := fun w => by
      have hin : HasFDerivAt (fun w : Fin l → ℂ => ((w, 0) : (Fin l → ℂ) × (Fin m → ℂ)))
          (ContinuousLinearMap.inl ℂ (Fin l → ℂ) (Fin m → ℂ)) 0 :=
        (ContinuousLinearMap.inl ℂ (Fin l → ℂ) (Fin m → ℂ)).hasFDerivAt
      have hev : (fun w : Fin l → ℂ => M.transition η p₀ (w, 0)) =ᶠ[𝓝 0] fun _ => 0 :=
        (Continuous.tendsto' (f := fun w : Fin l → ℂ => ((w, 0) : _ × (Fin m → ℂ)))
          (by fun_prop) 0 0 rfl).eventually (ball_mem_nhds 0 hr) |>.mono fun w hw => hG0 _ hw rfl
      have hcomp := HasFDerivAt.comp (g := M.transition η p₀)
        (f := fun w : Fin l → ℂ => ((w, 0) : (Fin l → ℂ) × (Fin m → ℂ))) (0 : Fin l → ℂ)
        (g' := D) hDd hin
      exact DFunLike.congr_fun (hcomp.unique
        ((hasFDerivAt_const (0 : Fin m → ℂ) 0).congr_of_eventuallyEq hev)) w
    have hs0 : M.chart.symm w₀ - p₀ = 0 := by rw [← hp₀, sub_self]
    have hs : HasFDerivAt (fun u => M.chart.symm u - p₀) (fderiv ℂ M.chart.symm w₀) w₀ :=
      (M.analyticOn_symm _ hw₀).differentiableAt.hasFDerivAt.sub_const p₀
    have hev : η =ᶠ[𝓝 w₀] fun u => M.transition η p₀ (M.chart.symm u - p₀) :=
      (M.chart.open_target.eventually_mem hw₀).mono fun u hu => by
        simp only [transition, sub_add_cancel, M.chart.right_inv hu]
    have hd' : fderiv ℂ η w₀ = D.comp (fderiv ℂ M.chart.symm w₀) :=
      ((hs0.symm ▸ hDd : HasFDerivAt _ D (M.chart.symm w₀ - p₀)).comp w₀ hs
        |>.congr_of_eventuallyEq hev).fderiv
    have h1 : fderiv ℂ M.coord w₀ =
        (ContinuousLinearMap.snd ℂ (Fin l → ℂ) (Fin m → ℂ)).comp (fderiv ℂ M.chart.symm w₀) :=
      ((M.analyticOn_symm _ hw₀).differentiableAt.hasFDerivAt.snd).fderiv
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, coordDerivMatrix_mulVec, derivMatrix_mulVec, hd', h1, ← hP]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
    set q := fderiv ℂ M.chart.symm w₀ ((0 : Coord c.paramDim), Pi.single j 1)
    conv_lhs => rw [show q = ((q.1, 0) : (Fin l → ℂ) × (Fin m → ℂ)) + (0, q.2) by simp,
      map_add, hfst, zero_add]

end MorseCoordinates

namespace MorseCoordinates

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V}
  {c : ChartFamily L} {l d : ℕ} (M : MorseCoordinates c l (d + 1))
  {η : Coord c.paramDim × Coord L.halfDim → Fin (d + 1) → ℂ}

/-- **The vanishing classes differ by the determinant** on the small sets at a critical point. -/
theorem exists_det_vanishingClass (z : c.crit) (hz : z.1.1 ∈ M.chart.target)
    (hη : AnalyticAt ℂ η z.1.1) (hgen : ∀ᶠ w in 𝓝 z.1.1, c.gen w = ∑ i, η w i ^ 2)
    (hzero : ∀ᶠ w in 𝓝 z.1.1, coordGradient c.gen w = 0 → η w = 0) :
    ∃ P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ, Pᵀ * P = 1 ∧ (P.det = 1 ∨ P.det = -1) ∧
      coordDerivMatrix η z.1.1 = P * M.derivMatrix z.1.1 ∧
      ∃ N ∈ 𝓝 z.1, ∀ W ⊆ N, ∀ (R : Type w) [CommRing R] (y y' : C(W, SplitCoord d))
        (hy : ∀ u, splitSquare (y u) = c.gen u.1.1)
        (hy' : ∀ u, splitSquare (y' u) = c.gen u.1.1),
        (∀ u, y u = splitOfComplex (M.coord u.1.1)) → (∀ u, y' u = splitOfComplex (η u.1.1)) →
        (P.det = 1 → vanishingClass R y' hy' - vanishingClass R y hy ∈
          pointClasses R (logLocus (fun u : c.base => c.gen u.1) W) d) ∧
        (P.det = -1 → vanishingClass R y' hy' + vanishingClass R y hy ∈
          pointClasses R (logLocus (fun u : c.base => c.gen u.1) W) d) := by
  obtain ⟨h2, r, hr, hG, hG0, hsq, hder⟩ := M.exists_transition hz z.2 hη hgen hzero
  obtain ⟨P, hP, hd, hclass⟩ :=
    FarTopology.SkeinFloer.exists_det_vanishingClass.{w} hr (fun p hp => (hG p hp).2) hG0 hsq
  have hdet : P.det = 1 ∨ P.det = -1 := by
    have h := congrArg Matrix.det (show Pᵀ * P = 1 from hP)
    rw [det_mul, det_transpose, det_one, ← sq] at h
    exact sq_eq_one_iff.1 h
  refine ⟨P, hP, hdet, hder P hd, {u : c.base | u.1 ∈ M.chart.target ∧
    M.chart.symm u.1 - M.chart.symm z.1.1 ∈ ball 0 r}, ?_, ?_⟩
  · have hc : ContinuousAt (fun u : c.base => M.chart.symm u.1 - M.chart.symm z.1.1) z.1 :=
      ((M.chart.continuousAt_symm hz).comp (f := Subtype.val) continuous_subtype_val.continuousAt
        ).sub continuousAt_const
    exact (continuous_subtype_val.continuousAt.eventually_mem (M.chart.open_target.mem_nhds hz)).and
      (hc.eventually_mem (isOpen_ball.mem_nhds (by simpa using hr)))
  · intro W hW R _ y y' hy hy' hyc hy'c
    let cmap : C(W, (Fin l → ℂ) × (Fin (d + 1) → ℂ)) :=
      ⟨fun u => M.chart.symm u.1.1 - M.chart.symm z.1.1,
        (M.chart.continuousOn_symm.comp_continuous (by fun_prop) fun u => (hW u.2).1).sub
          continuous_const⟩
    refine hclass R c.base (fun u : c.base => c.gen u.1) W cmap y y' hy hy'
      (fun u => (hW u.2).2) (fun u => ?_) fun u => ?_
    · rw [hyc]
      congr 1
      simp [cmap, h2, coord]
    · rw [hy'c]
      congr 1
      simp [cmap, transition, M.chart.right_inv (hW u.2).1]

end MorseCoordinates

end FarTopology.SkeinFloer
