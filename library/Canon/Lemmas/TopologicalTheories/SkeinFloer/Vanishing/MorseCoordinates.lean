/-
Morse coordinates of a family of charts and their orienting roots.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.CoordDerivMatrix

/-!
# Morse coordinates of a family of charts

Morse coordinates of a family are coordinates `(u, y)` on the base with generating function
`∑ i, (y i) ^ 2`, critical set `y = 0` and `y` submersive in the coordinate directions.  At a
critical point the derivative `Y` of `y` has half the Hessian as Gram matrix, so an orienting form
gives a square root of the projection ratio there, and this root extends continuously.

## Main results

* `FarTopology.SkeinFloer.MorseCoordinates`: the coordinates;
  `FarTopology.SkeinFloer.exists_morseCoordinates`: they exist at clean points.
* `FarTopology.SkeinFloer.MorseCoordinates.hessian_eq`.
* `FarTopology.SkeinFloer.MorseCoordinates.exists_orientedRoot`: the continuous root.
-/

open Matrix Set Filter Topology

noncomputable section

namespace FarTopology.SkeinFloer

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V}

/-- The projection ratio of a family is continuous. -/
theorem ChartFamily.continuousOn_projectionRatio [CompleteSpace V] (c : ChartFamily L) :
    ContinuousOn (projectionRatio L c.map c.gen) (zeroSection c.domain) := by
  intro w hw
  refine ContinuousAt.continuousWithinAt ?_
  have hz0 : ∀ᶠ w' in 𝓝 w, w' ∈ zeroSection c.domain := c.isOpen_zeroSection.eventually_mem hw
  have hg := c.analyticAt_coordGradient hw
  have hmap : ∀ (F : Coord c.paramDim × Coord L.halfDim →
        Coord c.paramDim × Coord L.halfDim × Coord L.halfDim)
      (G : Fin L.halfDim → Coord c.paramDim × Coord L.halfDim →
        Coord c.paramDim × Coord L.halfDim × Coord L.halfDim),
      ContinuousAt F w → (∀ j, ContinuousAt (G j) w) → (∀ᶠ w' in 𝓝 w, F w' ∈ c.domain) →
      ∀ (vol : V → V [⋀^Fin L.halfDim]→ₗ[ℂ] ℂ) (S : Set V),
        ContinuousOn (fun p : V × (Fin L.halfDim → V) => vol p.1 p.2) (S ×ˢ univ) →
        (∀ᶠ w' in 𝓝 w, c.map (F w') ∈ S) →
        ContinuousAt (fun w' => vol (c.map (F w')) fun j => fderiv ℂ c.map (F w') (G j w')) w := by
    intro F G hF hG hdom vol S hvol hS
    have hFw : F w ∈ c.domain := hdom.self_of_nhds
    have hin : ContinuousAt
        (fun w' => (c.map (F w'), fun j => fderiv ℂ c.map (F w') (G j w'))) w :=
      ((c.analyticOn_map _ hFw).continuousAt.comp hF).prodMk (continuousAt_pi.2 fun j =>
        ((c.analyticOn_map _ hFw).fderiv.continuousAt.comp hF).clm_apply (hG j))
    exact Tendsto.comp (f := fun w' => (c.map (F w'), fun j => fderiv ℂ c.map (F w') (G j w')))
      (hvol (c.map (F w), _) ⟨hS.self_of_nhds, mem_univ _⟩)
      (tendsto_nhdsWithin_iff.2 ⟨hin.tendsto, hS.mono fun w' hw' => ⟨hw', mem_univ _⟩⟩)
  refine ContinuousAt.div ?_ ?_ fun h0 => c.ratio_ne_zero w hw ?_
  · exact hmap (fun w' => (w'.1, w'.2, 0)) (fun j _ => (0, Pi.single j 1, 0)) (by fun_prop)
      (fun j => continuousAt_const) hz0 _ _ L.fstVolume_continuousOn
      (hz0.mono fun w' hw' => (c.mem_fst_iff _ _ _ hw').2 rfl)
  · exact hmap (fun w' => (w'.1, w'.2, coordGradient c.gen w'))
      (fun j w' => (0, Pi.single j 1, fderiv ℂ (coordGradient c.gen) w' (0, Pi.single j 1)))
      (continuousAt_fst.prodMk (continuousAt_snd.prodMk hg.continuousAt))
      (fun j => continuousAt_const.prodMk (continuousAt_const.prodMk
        (hg.fderiv.continuousAt.clm_apply continuousAt_const)))
      (hz0.mono fun w' hw' => c.graph_mem w' hw') _ _ L.sndVolume_continuousOn
      (hz0.mono fun w' hw' => (c.mem_snd_iff _ _ _ (c.graph_mem w' hw')).2 ⟨hw', rfl⟩)
  · rw [projectionRatio, h0, div_zero]

/-- **The second derivative in Morse coordinates.** -/
theorem ChartFamily.hessian_eq_two_smul {c : ChartFamily L} {m : ℕ}
    {η : Coord c.paramDim × Coord L.halfDim → Fin m → ℂ} {z : c.crit}
    (hη : AnalyticAt ℂ η z.1.1) (hgen : ∀ᶠ u in 𝓝 z.1.1, c.gen u = ∑ i, η u i ^ 2)
    (h0 : η z.1.1 = 0) :
    c.hessian z = (2 : ℂ) • ((coordDerivMatrix η z.1.1)ᵀ * coordDerivMatrix η z.1.1) := by
  set D : Coord c.paramDim × Coord L.halfDim →L[ℂ] (Fin m → ℂ) := fderiv ℂ η z.1.1 with hD
  have hgrad : ∀ j, (fun u => coordGradient c.gen u j) =ᶠ[𝓝 z.1.1] fun u =>
      ∑ i, (2 * η u i) * fderiv ℂ η u ((0 : Coord c.paramDim), Pi.single j 1) i := by
    intro j
    filter_upwards [hη.eventually_analyticAt, hgen.eventually_nhds] with u hu hgu
    have h : HasFDerivAt (fun w => ∑ i, η w i ^ 2)
        (∑ i, (2 * η u i) • ((ContinuousLinearMap.proj i).comp (fderiv ℂ η u))) u := by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      simpa using (hasFDerivAt_pi'.1 hu.differentiableAt.hasFDerivAt i).pow 2
    show fderiv ℂ c.gen u (0, Pi.single j 1) = _
    rw [(h.congr_of_eventuallyEq hgu).fderiv]
    simp
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [c.hessian_mulVec]
  funext l
  have hE : HasFDerivAt (fun u => coordGradient c.gen u l)
      (∑ i, fderiv ℂ η z.1.1 ((0 : Coord c.paramDim), Pi.single l 1) i •
        ((2 : ℂ) • (ContinuousLinearMap.proj i).comp D)) z.1.1 := by
    refine HasFDerivAt.congr_of_eventuallyEq (HasFDerivAt.fun_sum fun i _ => ?_) (hgrad l)
    have h1 : HasFDerivAt (fun u => 2 * η u i)
        ((2 : ℂ) • (ContinuousLinearMap.proj i).comp D) z.1.1 :=
      (hasFDerivAt_pi'.1 hη.differentiableAt.hasFDerivAt i).const_mul 2
    have h2 := (hη.fderiv.differentiableAt.hasFDerivAt.clm_apply
      (hasFDerivAt_const ((0 : Coord c.paramDim), (Pi.single l 1 : Coord L.halfDim)) z.1.1))
    refine (h1.mul (hasFDerivAt_pi'.1 h2 i)).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp [h0]
  have hpi : fderiv ℂ (coordGradient c.gen) z.1.1 (0, Pi.single j 1) l =
      fderiv ℂ (fun u => coordGradient c.gen u l) z.1.1 (0, Pi.single j 1) := by
    rw [fderiv_apply (c.analyticAt_coordGradient z.1.2).differentiableAt]
    rfl
  rw [hpi, hE.fderiv, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, coordDerivMatrix_mulVec]
  simp [Matrix.mulVec, dotProduct, coordDerivMatrix, LinearMap.toMatrix'_apply, hD,
    Finset.mul_sum, mul_left_comm]

/-- Morse coordinates of a family. -/
structure MorseCoordinates (c : ChartFamily L) (l m : ℕ) where
  /-- The coordinates, inverted. -/
  chart : OpenPartialHomeomorph ((Fin l → ℂ) × (Fin m → ℂ)) (Coord c.paramDim × Coord L.halfDim)
  /-- They lie in the base. -/
  target_subset : chart.target ⊆ zeroSection c.domain
  /-- They are holomorphic. -/
  analyticOn_chart : AnalyticOnNhd ℂ chart chart.source
  /-- So is the inverse. -/
  analyticOn_symm : AnalyticOnNhd ℂ chart.symm chart.target
  /-- The generating function is the sum of squares. -/
  gen_eq : ∀ p ∈ chart.source, c.gen (chart p) = ∑ i, p.2 i ^ 2
  /-- The critical set is `y = 0`. -/
  crit_iff : ∀ p ∈ chart.source, coordGradient c.gen (chart p) = 0 ↔ p.2 = 0
  /-- The coordinate `y` is submersive in the coordinate directions. -/
  surjective : ∀ w ∈ chart.target, Function.Surjective
    ((fderiv ℂ (fun u => (chart.symm u).2) w).comp
      (ContinuousLinearMap.inr ℂ (Coord c.paramDim) (Coord L.halfDim)))

/-- Morse coordinates exist at clean points. -/
theorem exists_morseCoordinates [FiniteDimensional ℂ V] (c : ChartFamily L) {k : ℕ} (z : c.crit)
    (hx : IsCleanAt L k (c.critPoint z)) :
    ∃ (m : ℕ) (M : MorseCoordinates c (c.paramDim + k) m),
      k + m = L.halfDim ∧ z.1.1 ∈ M.chart.target := by
  obtain ⟨m, e, hdim, h0, he0, htgt, han, hsymm, he, hsurj⟩ :=
    c.exists_morseSubmersion hx z.1.2 z.2 rfl
  exact ⟨m, ⟨e, htgt, han, hsymm, fun p hp => (he p hp).1, fun p hp => (he p hp).2, hsurj⟩, hdim,
    he0 ▸ e.map_source h0⟩

namespace MorseCoordinates

variable {c : ChartFamily L} {l m : ℕ} (M : MorseCoordinates c l m)

/-- The coordinate `y`. -/
def coord (w : Coord c.paramDim × Coord L.halfDim) : Fin m → ℂ := (M.chart.symm w).2

/-- The coordinate is holomorphic on the target. -/
theorem analyticAt_coord {w : Coord c.paramDim × Coord L.halfDim} (hw : w ∈ M.chart.target) :
    AnalyticAt ℂ M.coord w :=
  analyticAt_snd.comp (M.analyticOn_symm w hw)

/-- The derivative of `y` in the coordinate directions. -/
def derivMatrix (w : Coord c.paramDim × Coord L.halfDim) : Matrix (Fin m) (Fin L.halfDim) ℂ :=
  coordDerivMatrix M.coord w

/-- It is the matrix of `coordDerivMatrix`. -/
theorem _root_.FarTopology.SkeinFloer.coordDerivMatrix_coord
    (w : Coord c.paramDim × Coord L.halfDim) : coordDerivMatrix M.coord w = M.derivMatrix w :=
  rfl

/-- The derivative of `y`, evaluated. -/
theorem derivMatrix_mulVec (w : Coord c.paramDim × Coord L.halfDim) (a : Coord L.halfDim) :
    M.derivMatrix w *ᵥ a = fderiv ℂ M.coord w (0, a) :=
  coordDerivMatrix_mulVec M.coord w a

/-- The generating function is the sum of the squares of the coordinate near the target. -/
theorem eventually_gen_eq {w : Coord c.paramDim × Coord L.halfDim} (hw : w ∈ M.chart.target) :
    ∀ᶠ u in 𝓝 w, c.gen u = ∑ i, M.coord u i ^ 2 := by
  filter_upwards [M.chart.open_target.eventually_mem hw] with u hu
  exact (congrArg c.gen (M.chart.right_inv hu)).symm.trans (M.gen_eq _ (M.chart.map_target hu))

/-- The coordinate vanishes at critical points. -/
theorem coord_eq_zero {w : Coord c.paramDim × Coord L.halfDim} (hw : w ∈ M.chart.target)
    (hc : coordGradient c.gen w = 0) : M.coord w = 0 :=
  (M.crit_iff _ (M.chart.map_target hw)).1 (by rw [M.chart.right_inv hw, hc])

/-- **At a critical point half the Hessian is the Gram matrix of the derivative of `y`.** -/
theorem hessian_eq (z : c.crit) (hz : z.1.1 ∈ M.chart.target) :
    c.hessian z = (2 : ℂ) • ((M.derivMatrix z.1.1)ᵀ * M.derivMatrix z.1.1) :=
  ChartFamily.hessian_eq_two_smul (M.analyticAt_coord hz) (M.eventually_gen_eq hz)
    (M.coord_eq_zero hz z.2)

variable {k : ℕ} (e : Fin L.halfDim ≃ Fin m ⊕ Fin k) {ν : V → V [⋀^Fin k]→ₗ[ℂ] ℂ} {X : Set V}

/-- The rows `[Y; W]` complete to an invertible matrix whose inverse splits `Y`. -/
theorem hasSplitting_inverse {Y : Matrix (Fin m) (Fin L.halfDim) ℂ}
    {W : Matrix (Fin k) (Fin L.halfDim) ℂ}
    (h : ((fromRows Y W).submatrix e id).det ≠ 0) :
    ChartFamily.HasSplitting Y
      (((fromRows Y W).submatrix e id)⁻¹.submatrix id (e.symm ∘ Sum.inl), W,
        ((fromRows Y W).submatrix e id)⁻¹.submatrix id (e.symm ∘ Sum.inr)) := by
  set B := (fromRows Y W).submatrix e id with hB
  have hBi := mul_nonsing_inv B (isUnit_iff_ne_zero.2 h)
  have key : ∀ (i : Fin m ⊕ Fin k) (j : Fin L.halfDim),
      (fromRows Y W * B⁻¹) i j = if e.symm i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun hBi (e.symm i)) j
    rw [Matrix.one_apply] at this
    rw [← this]
    simp [hB, Matrix.mul_apply]
  refine ⟨?_, ?_, ?_⟩ <;> ext i j
  · have := key (Sum.inl i) (e.symm (Sum.inl j))
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · have := key (Sum.inl i) (e.symm (Sum.inr j))
    simpa [Matrix.mul_apply] using this
  · have := key (Sum.inr i) (e.symm (Sum.inr j))
    simpa [Matrix.mul_apply, Matrix.one_apply] using this

/-- A surjection has a completion of its rows. -/
theorem exists_completion {Y : Matrix (Fin m) (Fin L.halfDim) ℂ}
    (hY : Function.Surjective Y.mulVec) (e : Fin L.halfDim ≃ Fin m ⊕ Fin k) :
    ∃ W : Matrix (Fin k) (Fin L.halfDim) ℂ, ((fromRows Y W).submatrix e id).det ≠ 0 := by
  classical
  have hn : L.halfDim = m + k := by simpa using Fintype.card_congr e
  let f : (Fin L.halfDim → ℂ) →ₗ[ℂ] (Fin m → ℂ) := Y.mulVecLin
  obtain ⟨P, hP⟩ := (LinearMap.ker f).exists_isCompl
  have hk : Module.finrank ℂ (LinearMap.ker f) = k := by
    have h := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hY, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h
    omega
  let b : LinearMap.ker f ≃ₗ[ℂ] (Fin k → ℂ) := LinearEquiv.ofFinrankEq _ _ (by simp [hk])
  let g : (Fin L.halfDim → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    b.toLinearMap ∘ₗ (LinearMap.ker f).projectionOnto P hP
  refine ⟨LinearMap.toMatrix' g, fun h => ?_⟩
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h
  have hv' : ∀ i, (fromRows Y (LinearMap.toMatrix' g) *ᵥ v) i = 0 := fun i => by
    have := congrFun hv (e.symm i)
    simpa [Matrix.mulVec, dotProduct] using this
  rw [fromRows_mulVec] at hv'
  have h1 : v ∈ LinearMap.ker f := funext fun i => hv' (Sum.inl i)
  have h2 : g v = 0 := funext fun i => by
    simpa [LinearMap.toMatrix'_mulVec] using hv' (Sum.inr i)
  refine hv0 ?_
  have h3 : (LinearMap.ker f).projectionOnto P hP v = ⟨v, h1⟩ :=
    Submodule.projectionOnto_apply_left hP ⟨v, h1⟩
  simp only [g, LinearMap.comp_apply, h3, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff] at h2
  exact congrArg Subtype.val h2

/-- **The continuous root.**  Near a critical point over `X` there is a continuous square root of
the projection ratio equal to the orienting root at critical points. -/
theorem exists_orientedRoot [CompleteSpace V] (hν : IsOrientingForm L e X ν) (z : c.crit)
    (hz : z.1.1 ∈ M.chart.target)
    (hzX : ∀ᶠ z' in 𝓝 z, c.critPoint z' ∈ X) :
    ∃ s : c.base → ℂ, (∀ᶠ w in 𝓝 z.1, ContinuousAt s w ∧ s w ≠ 0 ∧
        s w ^ 2 = projectionRatio L c.map c.gen w.1) ∧
      ∀ᶠ z' in 𝓝 z, z'.1.1 ∈ M.chart.target ∧
        s z'.1 = c.orientingRoot e ν z' (M.derivMatrix z'.1.1) := by
  obtain ⟨W, hW⟩ := exists_completion
    (e := e) (Y := M.derivMatrix z.1.1) (fun v => by
      obtain ⟨a, ha⟩ := M.surjective _ hz v
      exact ⟨a, (M.derivMatrix_mulVec _ a).trans ha⟩)
  have hYc : ContinuousAt (fun z' : c.crit => M.derivMatrix z'.1.1) z := by
    refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
    have h : ContinuousAt (fun w => fderiv ℂ M.coord w (0, Pi.single j 1) i) z.1.1 :=
      (continuous_apply i).continuousAt.comp
        ((M.analyticAt_coord hz).fderiv.continuousAt.clm_apply continuousAt_const)
    have h' := h.comp (f := fun z' : c.crit => z'.1.1) (by fun_prop)
    simpa [derivMatrix, coordDerivMatrix, LinearMap.toMatrix'_apply, Function.comp_def] using h'
  let B : c.crit → Matrix (Fin L.halfDim) (Fin L.halfDim) ℂ := fun z' =>
    (fromRows (M.derivMatrix z'.1.1) W).submatrix e id
  have hBc : ContinuousAt B z := by
    refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
    rcases h : e i with i' | i'
    · have h' : ContinuousAt (fun z' : c.crit => M.derivMatrix z'.1.1 i' j) z :=
        (continuous_id.matrix_elem i' j).continuousAt.comp hYc
      simpa [B, h] using h'
    · simpa [B, h] using continuousAt_const
  have hgood : ∀ᶠ z' in 𝓝 z, z'.1.1 ∈ M.chart.target ∧ (B z').det ≠ 0 ∧ c.critPoint z' ∈ X :=
    ((Continuous.continuousAt (by fun_prop : Continuous fun z' : c.crit => z'.1.1)).eventually_mem
      (M.chart.open_target.mem_nhds hz)).and
      (((continuous_id.matrix_det.continuousAt.comp hBc).eventually_ne hW).and hzX)
  -- the value on the inverse of the completed rows is continuous
  let val : c.crit → ℂ := fun z' => c.orientingValue e ν z' (M.derivMatrix z'.1.1) W
    ((B z')⁻¹.submatrix id (e.symm ∘ Sum.inr))
  have hval : ∀ᶠ z' in 𝓝 z, val z' = c.orientingRoot e ν z' (M.derivMatrix z'.1.1) ∧
      val z' ^ 2 = projectionRatio L c.map c.gen z'.1.1 := by
    filter_upwards [hgood] with z' ⟨ht, hd, hx'⟩
    obtain ⟨h1, h2, h3⟩ := hasSplitting_inverse e hd
    have he := ChartFamily.orientingRoot_eq (c := c) (e := e) (ν := ν) (z := z') h1 h2 h3
    refine ⟨he.symm, ?_⟩
    exact (congrArg (· ^ 2) he).symm.trans
      (ChartFamily.orientingRoot_sq hν hx' (M.hessian_eq z' ht) h1 h2 h3)
  have hpt : Continuous fun z' : c.crit => ((z'.1.1.1, z'.1.1.2, 0) :
      Coord c.paramDim × Coord L.halfDim × Coord L.halfDim) := by fun_prop
  have hcP : ContinuousAt c.critPoint z :=
    (c.analyticOn_map _ z.1.2).continuousAt.comp (f := fun z' : c.crit => (z'.1.1.1, z'.1.1.2, 0))
      hpt.continuousAt
  have hD : ContinuousAt (fun z' : c.crit => fderiv ℂ c.map (z'.1.1.1, z'.1.1.2, 0)) z :=
    (c.analyticOn_map _ z.1.2).fderiv.continuousAt.comp
      (f := fun z' : c.crit => (z'.1.1.1, z'.1.1.2, 0)) hpt.continuousAt
  have hH : ContinuousAt (fun z' : c.crit => fderiv ℂ (coordGradient c.gen) z'.1.1) z :=
    (c.analyticAt_coordGradient z.1.2).fderiv.continuousAt.comp (f := fun z' : c.crit => z'.1.1)
      (by fun_prop)
  have hJ : ∀ z' : c.crit, c.sndJacobian z' ≠ 0 := fun z' h => c.ratio_ne_zero _ z'.1.2
    (by rw [c.projectionRatio_crit z', h, div_zero])
  have hcval : ContinuousAt val z := by
    have hinv : ContinuousAt (fun z' => (B z')⁻¹) z :=
      (continuousAt_matrix_inv _ (by
        rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
        exact continuousAt_inv₀ hW)).comp hBc
    refine ContinuousAt.div (ContinuousAt.mul (continuousAt_const.mul ?_)
      (continuous_id.matrix_det.continuousAt.comp hBc)) ?_ (hJ z)
    · have hin : ContinuousAt (fun z' : c.crit => (c.critPoint z',
          fun j => c.fstTangent z' (((B z')⁻¹.submatrix id (e.symm ∘ Sum.inr)).col j))) z := by
        refine hcP.prodMk (continuousAt_pi.2 fun j => hD.clm_apply
          (continuousAt_const.prodMk (ContinuousAt.prodMk ?_ continuousAt_const)))
        exact continuousAt_pi.2 fun i => (((continuous_apply (e.symm (Sum.inr j))).comp
          (continuous_apply i)).continuousAt.comp hinv :)
      exact Tendsto.comp
        (f := fun z' : c.crit => (c.critPoint z',
          fun j => c.fstTangent z' (((B z')⁻¹.submatrix id (e.symm ∘ Sum.inr)).col j)))
        (hν.continuousOn _ ⟨hzX.self_of_nhds, mem_univ _⟩)
        (tendsto_nhdsWithin_iff.2 ⟨hin.tendsto, hzX.mono fun z' h => ⟨h, mem_univ _⟩⟩)
    · have hin : ContinuousAt (fun z' : c.crit => (c.critPoint z',
          fun j => c.sndTangent z' (Pi.single j 1))) z := by
        refine hcP.prodMk (continuousAt_pi.2 fun j => ?_)
        simp only [ChartFamily.sndTangent_apply, ChartFamily.hessian_mulVec]
        exact hD.clm_apply (continuousAt_const.prodMk
          (continuousAt_const.prodMk (hH.clm_apply continuousAt_const)))
      exact Tendsto.comp
        (f := fun z' : c.crit => (c.critPoint z', fun j => c.sndTangent z' (Pi.single j 1)))
        (L.sndVolume_continuousOn _ ⟨(c.map_mem_inter z).2, mem_univ _⟩)
        (tendsto_nhdsWithin_iff.2 ⟨hin.tendsto,
          Eventually.of_forall fun z' => ⟨(c.map_mem_inter z').2, mem_univ _⟩⟩)
  have hr0 : val z ≠ 0 := fun h => c.ratio_ne_zero _ z.1.2
    (by rw [← hval.self_of_nhds.2, h]; ring)
  let θ : c.base → ℂ := fun w => projectionRatio L c.map c.gen w.1
  have hθ : Continuous θ :=
    c.continuousOn_projectionRatio.comp_continuous continuous_subtype_val fun w => w.2
  refine ⟨fun w => val z * (θ w / val z ^ 2) ^ (1 / 2 : ℂ), ?_, ?_⟩
  · have h1 : θ z.1 / val z ^ 2 = 1 := by
      rw [show θ z.1 = val z ^ 2 from hval.self_of_nhds.2.symm, div_self (pow_ne_zero 2 hr0)]
    have hc1 : ContinuousAt (fun w => θ w / val z ^ 2) z.1 := (hθ.div_const _).continuousAt
    filter_upwards [hc1.eventually_mem (Complex.isOpen_slitPlane.mem_nhds
      (by rw [h1]; exact Complex.one_mem_slitPlane))] with w hw
    have hne := Complex.slitPlane_ne_zero hw
    refine ⟨continuousAt_const.mul
      ((hθ.div_const _).continuousAt.cpow continuousAt_const hw),
      mul_ne_zero hr0 (by simp [Complex.cpow_eq_zero_iff, hne]), ?_⟩
    rw [mul_pow, ← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by norm_num,
      Complex.cpow_one, mul_div_cancel₀ _ (pow_ne_zero 2 hr0)]
  · let s : c.crit → ℂ := fun z' => val z * (θ z'.1 / val z ^ 2) ^ (1 / 2 : ℂ)
    have h1 : θ z.1 / val z ^ 2 = 1 := by
      rw [show θ z.1 = val z ^ 2 from hval.self_of_nhds.2.symm, div_self (pow_ne_zero 2 hr0)]
    have hs0 : s z = val z := by simp [s, h1]
    have hsc : ContinuousAt s z := continuousAt_const.mul
      (((hθ.comp continuous_subtype_val).div_const _).continuousAt.cpow continuousAt_const
        (by rw [Function.comp_apply, h1]; exact Complex.one_mem_slitPlane))
    have hsum : ∀ᶠ z' in 𝓝 z, s z' + val z' ≠ 0 :=
      (hsc.add hcval).eventually_ne (by rw [Pi.add_apply, hs0, ← two_mul]; simp [hr0])
    filter_upwards [hgood, hval, hsum] with z' ⟨ht, _, _⟩ ⟨he, hsq⟩ hne
    refine ⟨ht, ?_⟩
    rw [← he]
    have hs2 : s z' ^ 2 = val z' ^ 2 := by
      rw [hsq, mul_pow, ← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2) = 1 by norm_num,
        Complex.cpow_one, mul_div_cancel₀ _ (pow_ne_zero 2 hr0)]
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 hs2).resolve_right fun h => hne (by rw [h, neg_add_cancel])

end MorseCoordinates

end FarTopology.SkeinFloer
