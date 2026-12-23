/-
A top puncture triple is isotopic to two straight ends in a fixed chart with their resolutions.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Ends
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Germ
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Shrink
import Canon.Lemmas.Skein.RogerYang.Stack.Isotopy
import Canon.Lemmas.Skein.RogerYang.Transfer.Spread
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# A top triple in a fixed chart

A standard ball around a puncture is first made the identity on the heights by a change of
heights, and then linear near the axis in a fixed chart by an isotopy of the surface fixing the
punctures.  So the two top ends of a triple become straight, and its resolutions become the
resolutions in the small chart balls.

## Main definitions and statements

* `Skein.RogerYang.Quantum.IsNormalPair`: two straight top ends in standard position.
* `Skein.RogerYang.Quantum.exists_isNormalPair`: from a top triple.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Skein.RogerYang.Quantum

open Straighten Merge

/-- A height change which is inverse to `h` on `[-3, 3]`. -/
theorem exists_heightInverse {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ z, 0 < deriv h z) :
    ∃ g : ℝ → ℝ, TangleB.IsIncrDiffeo g ∧ ∀ z, |z| ≤ 3 → g (h z) = z := by
  set k := compressLine 1 with hk
  have hkd : ∀ z, HasDerivAt k (deriv k z) z := fun z =>
    ((contDiff_compressLine 1).differentiable (by simp) z).hasDerivAt
  have hk1 : ∀ z, deriv k z ≤ 1 := by
    have hU : ∀ v, deriv unitSquash v ≤ 1 := fun v => by
      rcases le_or_gt v 0 with hv | hv
      · rw [deriv_unitSquash_of_nonpos hv]
      · rw [(hasDerivAt_unitSquash v).deriv,
          div_le_one (pow_pos (one_add_mul_expNegInvGlue_pos v) 2)]
        nlinarith [expNegInvGlue.nonneg v, mul_nonneg hv.le (expNegInvGlue.nonneg v),
          sq_nonneg (v * expNegInvGlue v)]
    intro z
    rw [(hasDerivAt_compressLine one_pos z).deriv]
    rcases le_or_gt z 3 with hz | hz
    · rw [deriv_unitSquash_of_nonpos (v := (z - 3) / 1) (by rw [div_one]; linarith)]
      linarith [hU ((-z - 3) / 1)]
    · rw [deriv_unitSquash_of_nonpos (v := (-z - 3) / 1) (by rw [div_one]; linarith)]
      linarith [hU ((z - 3) / 1)]
  set G : ℝ → ℝ := fun z => h (k z) + z - k z with hG
  have hGd : ∀ z, HasDerivAt G (deriv h (k z) * deriv k z + 1 - deriv k z) z := fun z =>
    ((((hh.differentiable (by simp) (k z)).hasDerivAt.comp z (hkd z)).add (hasDerivAt_id z)).sub
      (hkd z))
  have hGc : ContDiff ℝ ∞ G :=
    ((hh.comp (contDiff_compressLine 1)).add contDiff_id).sub (contDiff_compressLine 1)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-4 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    hh.continuous.continuousOn
  have hkI : ∀ z, k z ∈ Icc (-4 : ℝ) 4 := fun z =>
    abs_le.1 ((abs_compressLine_lt one_pos z).le.trans (by norm_num))
  have hb : ∀ z, |G z - z| ≤ M + 4 := fun z => by
    have h1 := hM _ (hkI z)
    rw [Real.norm_eq_abs] at h1
    simp only [G]
    rw [show h (k z) + z - k z - z = h (k z) - k z by ring]
    exact (abs_sub _ _).trans (add_le_add h1 (abs_le.2 (hkI z)))
  have hGi : TangleB.IsIncrDiffeo G := by
    refine ⟨hGc, fun z => ?_, fun y => ?_⟩
    · rw [(hGd z).deriv]
      nlinarith [mul_pos (hd (k z)) (deriv_compressLine_pos one_pos z), hk1 z]
    · have h0 := abs_le.1 (hb (y - (M + 4)))
      have h1 := abs_le.1 (hb (y + (M + 4)))
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show y - (M + 4) ≤ y + (M + 4) by linarith)
        hGc.continuous.continuousOn (show y ∈ Icc (G (y - (M + 4))) (G (y + (M + 4))) from
          ⟨by linarith [h0.2], by linarith [h1.1]⟩)
      exact ⟨x, hx⟩
  refine ⟨Function.invFun G, hGi.invFun, fun z hz => ?_⟩
  have e : G z = h z := by simp [G, k, compressLine_of_abs_le one_pos hz]
  rw [← e, hGi.invFun_apply]

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {v : Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- **Heights made standard.**  A change of heights carries a standard ball to one which keeps
the heights of `[-3, 3]`. -/
theorem exists_push_isPunctureBall (hB : IsPunctureBall o V v φ) :
    ∃ g : ℝ → ℝ, TangleB.IsIncrDiffeo g ∧ IsPunctureBall o V v (Prod.map id g ∘ φ) ∧
      ∀ p, |p 2| ≤ 3 → (Prod.map id g (φ p)).2 = p 2 := by
  obtain ⟨⟨hsm, hpres, hinj⟩, ψ, h, hmono, hψ0, hval, hmem⟩ := id hB
  set ι : ℝ → EuclideanSpace ℝ (Fin 3) := fun z => !₂[0, 0, z] with hι
  have hιs : ContDiff ℝ ∞ ι :=
    (contDiff_piLp (p := 2)).2 fun k => by fin_cases k <;> simp [ι] <;> fun_prop
  have hh2 : ∀ z, h z = (φ (ι z)).2 := fun z => by simp [hval, ι]
  have hs2 : ContDiff ℝ ∞ fun p => (φ p).2 :=
    contMDiff_iff_contDiff.1 (contMDiff_snd.comp hsm)
  have hh : ContDiff ℝ ∞ h := by
    rw [show h = fun z => (φ (ι z)).2 from funext hh2]
    exact hs2.comp hιs
  have hd : ∀ z, 0 < deriv h z := fun z => by
    refine (hmono.monotone.deriv_nonneg).lt_of_ne fun e => ?_
    have e0 : fderiv ℝ (fun p => (φ p).2) (ι z) = 0 := by
      have hc : HasFDerivAt (fun p => (φ p).2)
          ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (ι z) := by
        have hcomp := (hh.differentiable (by simp) z).hasDerivAt.comp_hasFDerivAt_of_eq
          (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2) (ι z) (hasFDerivAt_coord 2 (ι z))
          (by simp [ι])
        rw [← e] at hcomp
        refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
        simp [hval]
      simp [hc.fderiv]
    obtain ⟨w, hw⟩ := (hB.1.bijective_mfderiv (ι z)).2 ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)
    have hcomp := mfderiv_comp (ι z) (mdifferentiableAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)))
      (hsm.mdifferentiableAt (by simp) (x := ι z))
    rw [show (Prod.snd ∘ φ) = fun p => (φ p).2 from rfl, mfderiv_eq_fderiv, e0, mfderiv_snd]
      at hcomp
    have h2 : (0 : ℝ) = ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ).2 := by
      rw [← hw]
      exact DFunLike.congr_fun hcomp w
    exact zero_ne_one h2
  obtain ⟨g, hg, hgh⟩ := exists_heightInverse hh hd
  refine ⟨g, hg, ⟨hB.1.comp (Height.contMDiff_prodMap_id hg.1)
    (injective_id.prodMap hg.strictMono.injective)
    (thickenedOrientation_preserves_prodMap_id o (hg.1.differentiable (by simp)) hg.2.1),
    ψ, g ∘ h, hg.strictMono.comp hmono, hψ0, fun p => by simp [hval], hmem⟩, fun p hp => ?_⟩
  simp [hval, hgh _ hp]

variable [T2Space Sbar]

/-- A link moved by a change of heights is a link of the same class. -/
theorem exists_link_push {g : ℝ → ℝ} (hg : TangleB.IsIncrDiffeo g) (L : Link V) :
    ∃ L' : Link V, L'.1 = Prod.map id g '' L.1 ∧ LinkClass.mk L' = LinkClass.mk L := by
  obtain ⟨n, m, c, a, hP, e⟩ := L.2
  refine ⟨⟨Prod.map id g '' L.1, n, m, _, _, hP.prodMap_id hg.1 hg.2.1, ?_⟩, rfl, ?_⟩
  · rw [TangleStack.bandSystemSet_comp, e]
  symm
  refine Quot.sound (Link.isotopicB_push L L _
    (Hf := fun u t => t + (g t - t) * Real.smoothTransition u) ?_ (fun u t => ?_) ?_ ?_)
  · exact contDiff_snd.add (((hg.1.comp contDiff_snd).sub contDiff_snd).mul
      (Real.smoothTransition.contDiff.comp contDiff_fst))
  · have h := hg.lerp_id (Real.smoothTransition.nonneg u) (Real.smoothTransition.le_one u)
    simpa [mul_comm] using h.2.1 t
  · simp [Real.smoothTransition.zero, ← Function.id_def]
  · simp [Real.smoothTransition.one]

/-- A link moved by the last stage of a spread family is a link of the same class. -/
theorem exists_link_spread (H : Holes V) {Θ : ℝ → ℂ → ℂ}
    (hΘ : Manifold.IsSupportedFamily (Metric.ball 0 4) Θ) (h0 : ∀ t, Θ t 0 = 0) (L : Link V) :
    ∃ L' : Link V, L'.1 = Prod.map (H.spread Θ 1) id '' L.1 ∧
      LinkClass.mk L' = LinkClass.mk L := by
  obtain ⟨n, m, c, a, hP, e⟩ := L.2
  refine ⟨⟨Prod.map (H.spread Θ 1) id '' L.1, n, m, _, _, H.isLinkParam_spread hΘ h0 hP 1, ?_⟩,
    rfl, (Quot.sound (H.spread_isotopicB hΘ h0 hP e ?_)).symm⟩
  · rw [TangleStack.bandSystemSet_comp, e]
  · change Prod.map (H.spread Θ 1) id '' L.1 = _
    rw [e]

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The coordinates `σ x` and `y` of the plane as one complex number. -/
theorem mk_signed (σ x y : ℝ) : (⟨σ * x, y⟩ : ℂ) = ((σ * x : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

omit [T2Space Sbar] in
/-- **Linearisation in the chart.**  The last stage of an isotopy of the surface fixing the
punctures carries a standard ball which keeps the heights to one which is linear in the chart
near the axis. -/
theorem exists_linearise (H : Holes V) (v : V) {σ r : ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} (hb : IsBaseBall o (H.chart v) σ r φ₀)
    (hB : IsPunctureBall o V v φ) (hsnd : ∀ p, |p 2| ≤ 3 → (φ p).2 = p 2) :
    ∃ (Θ : ℝ → ℂ → ℂ) (ε : ℝ), Manifold.IsSupportedFamily (Metric.ball 0 4) Θ ∧
      (∀ t, Θ t 0 = 0) ∧ 0 < ε ∧ ∀ p : EuclideanSpace ℝ (Fin 3), |p 0| ≤ ε → |p 1| ≤ ε →
        (H.radius v : ℂ) * ⟨σ * p 0, p 1⟩ ∈ (H.chart v).target ∧
        H.spread Θ 1 (φ p).1 = (H.chart v).symm ((H.radius v : ℂ) * ⟨σ * p 0, p 1⟩) := by
  obtain ⟨⟨hsm, hpres, hinj⟩, ψ, h, hmono, hψ0, hval, hmem⟩ := id hB
  set χ := H.chart v with hχdef
  set R := H.radius v with hRdef
  have hR : 0 < R := H.radius_pos v
  have hχ : IsEndChart V χ v := H.isEndChart v
  have h2σ : σ * σ = 1 := by rw [← sq, ← sq_abs, hb.abs_sign, one_pow]
  set ι : ℂ → EuclideanSpace ℝ (Fin 3) := fun z => !₂[σ * z.re, z.im, 0] with hι
  have hιs : ContDiff ℝ ∞ ι := (contDiff_piLp (p := 2)).2 fun k => by
    fin_cases k <;> simp [ι] <;>
      first | exact contDiff_const.mul Complex.reCLM.contDiff | exact Complex.imCLM.contDiff |
        exact contDiff_const
  set P : ℂ → Sbar := fun z => (φ (ι z)).1 with hPdef
  have hP : ∀ p : EuclideanSpace ℝ (Fin 3), P ⟨σ * p 0, p 1⟩ = (φ p).1 := fun p => by
    simp [P, ι, hval, ← mul_assoc, h2σ]
  have hPs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ P := contMDiff_fst.comp (hsm.comp hιs.contMDiff)
  have hP0 : P 0 = v := by simp [P, ι, hval, hψ0]
  set W := P ⁻¹' χ.source
  have hW : IsOpen W := χ.open_source.preimage hPs.continuous
  have h0W : (0 : ℂ) ∈ W := by
    change P 0 ∈ χ.source
    rw [hP0]
    exact hχ.mem_source
  set G : ℂ → ℂ := fun z => χ (P z) / (R : ℂ) with hGdef
  have hG : ContDiffOn ℝ ∞ G W := (contMDiffOn_iff_contDiffOn.1
    (hχ.contMDiffOn.comp hPs.contMDiffOn fun z hz => hz)).div_const (R : ℂ)
  have hG0 : G 0 = 0 := by simp [G, hP0, hχ.map_self]
  -- the germ preserves the orientation of the plane
  have hdet : 0 < (fderiv ℝ G 0).det := by
    set e : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
      σ • Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 3)) +
        ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp
          (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 3))) with hedef
    have he : ∀ p : EuclideanSpace ℝ (Fin 3), e p = ⟨σ * p 0, p 1⟩ := fun p => by
      rw [mk_signed]
      simp [hedef, mul_comm]
    set J : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
      !₂[σ * R / r * (G (e p)).re, R / r * (G (e p)).im, p 2] with hJdef
    have hd : HasFDerivAt (fun p => G (e p)) ((fderiv ℝ G 0).comp e) 0 := by
      have hG' := ((hG.contDiffAt (hW.mem_nhds h0W)).differentiableAt (by simp)).hasFDerivAt
      have hG'' : HasFDerivAt G (fderiv ℝ G 0) (e 0) := by rw [map_zero]; exact hG'
      exact hG''.comp (0 : EuclideanSpace ℝ (Fin 3)) e.hasFDerivAt
    have d0 := (Complex.reCLM.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 3)) hd).const_mul
      (σ * R / r)
    have d1 := (Complex.imCLM.hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 3)) hd).const_mul (R / r)
    have d2 := hasFDerivAt_coord 2 (0 : EuclideanSpace ℝ (Fin 3))
    have hJd : DifferentiableAt ℝ J 0 := differentiableAt_piLp 2 |>.2 fun k => by
      fin_cases k
      · simpa [J, comp_def] using d0.differentiableAt
      · simpa [J, comp_def] using d1.differentiableAt
      · simpa [J] using d2.differentiableAt
    have hJ0 : J 0 = 0 := by
      ext k
      fin_cases k <;> simp [J, hG0]
    have hev : φ =ᶠ[𝓝 0] φ₀ ∘ J := by
      have hc : ∀ k : Fin 3, ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), |J p k| < 3 := fun k => by
        refine (((PiLp.continuous_apply 2 _ k).continuousAt.comp hJd.continuousAt).abs).eventually_lt
          continuousAt_const ?_
        simp [hJ0]
      have hW' : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), e p ∈ W :=
        e.continuous.continuousAt.eventually_mem (by rw [map_zero]; exact hW.mem_nhds h0W)
      have h3 : ∀ᶠ p in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), |p 2| < 3 :=
        ((PiLp.continuous_apply 2 _ 2).abs.continuousAt).eventually_lt continuousAt_const
          (by simp)
      filter_upwards [hc 0, hc 1, hW', h3] with p j0 j1 hpW hp2
      rw [comp_apply]
      obtain ⟨-, hval₀⟩ := hb.apply_eq (J p) j0.le j1.le
      rw [hval₀]
      have hz : (⟨r * σ * J p 0, r * J p 1⟩ : ℂ) = χ (φ p).1 := by
        rw [← hP p, ← he p]
        have : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
        rw [show χ (P (e p)) = (R : ℂ) * G (e p) by simp [G, mul_div_cancel₀ _ this]]
        apply Complex.ext <;> simp [J]
        · field_simp [hb.radius_pos.ne']
          linear_combination (G (e p)).re * h2σ
        · field_simp [hb.radius_pos.ne']
      rw [hz, χ.left_inv (by rw [← hP p, ← he p]; exact hpW)]
      exact Prod.ext rfl ((hsnd p hp2.le).trans (by simp [J]))
    have hJm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J 0 := hJd.mdifferentiableAt
    have hpJ := Manifold.Orientation.PreservesAt.of_comp_left (g := φ₀) (f := J)
      (hb.isOrientedBall.2.1 _) ((hpres 0).congr_of_eventuallyEq hev)
      (hb.isOrientedBall.1.mdifferentiableAt (by simp)) hJm
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
      Matrix.det_fin_three] at hpJ
    have hproj : ∀ k : Fin 3, HasFDerivAt (fun p => J p k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ J 0)) 0 := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp 0 hJd.hasFDerivAt
    have g0 := (hproj 0).unique (d0.congr_of_eventuallyEq
      (Eventually.of_forall fun p => by simp [J]))
    have g1 := (hproj 1).unique (d1.congr_of_eventuallyEq
      (Eventually.of_forall fun p => by simp [J]))
    have g2 := (hproj 2).unique (d2.congr_of_eventuallyEq
      (Eventually.of_forall fun p => by simp [J]))
    have k0 := fun w => DFunLike.congr_fun g0 w
    have k1 := fun w => DFunLike.congr_fun g1 w
    have k2 := fun w => DFunLike.congr_fun g2 w
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at k0 k1 k2
    simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, k0, k1, k2] at hpJ
    have e0 : e (EuclideanSpace.single (0 : Fin 3) 1) = σ • (1 : ℂ) := by simp [hedef]
    have e1 : e (EuclideanSpace.single (1 : Fin 3) 1) = Complex.I := by simp [hedef]
    have e2 : e (EuclideanSpace.single (2 : Fin 3) 1) = 0 := by simp [hedef]
    simp [e0, e1, e2] at hpJ
    set L := fderiv ℝ G 0
    have hLdet : L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
        Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI]
    rw [hLdet]
    have hLσ : L (σ : ℂ) = σ • L 1 := by rw [← map_smul, Complex.real_smul, mul_one]
    rw [hLσ] at hpJ
    field_simp at hpJ
    rw [div_lt_div_iff_of_pos_right (pow_pos hb.radius_pos 2)] at hpJ
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] at hpJ
    have e' : ∀ x y : ℝ, σ * x * (σ * y) = x * y := fun x y => by
      linear_combination (x * y) * h2σ
    have e'' : ∀ x y : ℝ, σ * (σ * x) * y = x * y := fun x y => by
      linear_combination (x * y) * h2σ
    rw [e', e''] at hpJ
    linarith
  obtain ⟨Θ', hΘ', hΘ'0, hΘ'G⟩ :=
    Manifold.exists_supportedFamily_germ hW h0W hG hG0 hdet (R := 4) (by norm_num)
  obtain ⟨Θ, hΘ, hinv⟩ := hΘ'.exists_inverse
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hΘ'G.and (hW.eventually_mem h0W))
  refine ⟨Θ, min (η / 3) 1, hΘ, fun t => ?_, by positivity, fun p hp0 hp1 => ?_⟩
  · have := (hinv t 0).1
    rwa [hΘ'0] at this
  set z : ℂ := ⟨σ * p 0, p 1⟩ with hz
  have hzn : ‖z‖ ≤ 2 * min (η / 3) 1 := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    simp only [hz, abs_mul, hb.abs_sign, one_mul]
    linarith
  obtain ⟨hzG, hzW⟩ := hball (y := z) (by
    rw [dist_zero_right]; linarith [min_le_left (η / 3) (1 : ℝ)])
  have hsrc : (φ p).1 ∈ χ.source := by rw [← hP p]; exact hzW
  refine ⟨H.closedBall_subset v ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_right (η / 3) (1 : ℝ)]) hR.le
  · rw [H.spread_of_mem hsrc]
    congr 2
    rw [← hP p, ← hz]
    change Θ 1 (G z) = z
    rw [← hzG]
    exact (hinv 1 z).1

/-- The two ends `q₁` and `q₂` are straight in the chart and highest at `v`, in the directions
`∓ turnDir σ r 0` with the speeds `A`, over `[3/4, 5/4]` and `[-5/4, -3/4]`, and all other ends at
`v` lie below `-3`. -/
structure IsNormalPair (v : Sbar) (χ : OpenPartialHomeomorph Sbar ℂ) (σ r δ A : ℝ) {m : ℕ}
    (a : Fin m → ℝ × ℝ → Sbar × ℝ) (q₁ q₂ : Fin m × Bool) : Prop where
  length_le : δ ≤ 1 / 2
  speed_pos : 0 < A
  upper : IsStraightEnd χ (a q₁.1 ∘ endFlip q₁.2) δ ((-(A / r) : ℝ) * turnDir σ r 0) 1 (1 / 4)
  lower : IsStraightEnd χ (a q₂.1 ∘ endFlip q₂.2) δ ((A / r : ℝ) * turnDir σ r 0) (-1) (1 / 4)
  isTopEnds : IsTopEnds v a q₁ q₂
  below : ∀ k, ∀ p ∈ bandRect, (a k p).1 = v →
    (k = q₁.1 ∧ (endFlip q₁.2 p).1 = 0) ∨ (k = q₂.1 ∧ (endFlip q₂.2 p).1 = 0) ∨ (a k p).2 < -3

/-- **A top triple in a fixed chart.**  It is isotopic to two ends in standard position, whose
resolutions in all small chart balls have the classes of those of the triple. -/
theorem exists_isNormalPair (H : Holes V) (v : V) {σ r : ℝ}
    {φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} (hb : IsBaseBall o (H.chart v) σ r φ₀)
    (hB : IsPunctureBall o V v φ) {L Kl Kr : Link V}
    (hL : L.1 ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall))
    (hl : Kl.1 ∩ φ '' standardBall = φ '' (punctureResolution 1 ∩ standardBall))
    (hr : Kr.1 ∩ φ '' standardBall = φ '' (punctureResolution (-1) ∩ standardBall))
    (hl' : L.1 \ φ '' standardBall = Kl.1 \ φ '' standardBall)
    (hr' : L.1 \ φ '' standardBall = Kr.1 \ φ '' standardBall) (htop : IsTop (v : Sbar) φ L) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ)
      (q₁ q₂ : Fin m × Bool) (δ A : ℝ) (hP : IsLinkParam V c a),
      LinkClass.mk (linkOf hP) = LinkClass.mk L ∧
      IsNormalPair (v : Sbar) (H.chart v) σ r δ A a q₁ q₂ ∧
      ResolvesTo (sideBall φ₀ r 0 A 0 A id) (bandSystemSet c a) 1 (LinkClass.mk Kl) ∧
      ResolvesTo (sideBall φ₀ r 0 A 0 A id) (bandSystemSet c a) (-1) (LinkClass.mk Kr) := by
  -- the heights
  obtain ⟨g, hg, hB₁, hsnd⟩ := exists_push_isPunctureBall hB
  set φ₁ := Prod.map id g ∘ φ
  have hgi : Injective (Prod.map (id : Sbar → Sbar) g) :=
    injective_id.prodMap hg.strictMono.injective
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), φ₁ '' S = Prod.map id g '' (φ '' S) :=
    fun S => image_comp _ _ S
  obtain ⟨L₁, hL₁, eL⟩ := exists_link_push hg L
  obtain ⟨Kl₁, hKl₁, eKl⟩ := exists_link_push hg Kl
  obtain ⟨Kr₁, hKr₁, eKr⟩ := exists_link_push hg Kr
  have hset₁ : L₁.1 ∩ φ₁ '' standardBall = φ₁ '' (punctureStrands ∩ standardBall) := by
    rw [hL₁, himg, himg, ← image_inter hgi, hL]
  have htop₁ : ∀ y, ((v : Sbar), y) ∈ L₁.1 → y ≤ 3 := by
    intro y hy
    rw [hL₁] at hy
    obtain ⟨⟨x, z⟩, hxz, e⟩ := hy
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine (hg.strictMono.monotone (htop z hxz)).trans (le_of_eq ?_)
    simpa using hsnd !₂[0, 0, 3] (by simp)
  -- straight strands
  obtain ⟨n, m, c, a₀, hP₀, e₀⟩ := L₁.2
  obtain ⟨a, j₁, j₂, η₁, η₂, lam, hlam, hne, hP, hset, hs₁, hs₂⟩ :=
    exists_isStrandEnd hB₁ hP₀ (e₀ ▸ hset₁)
  have hLa : L₁.1 = bandSystemSet c a := e₀.trans hset.symm
  have hres : ∀ {e : ℝ}, |e| = 1 → ∀ K K₁ : Link V, K₁.1 = Prod.map id g '' K.1 →
      K.1 ∩ φ '' standardBall = φ '' (punctureResolution e ∩ standardBall) →
      L.1 \ φ '' standardBall = K.1 \ φ '' standardBall →
      ResolvesTo (fun s p => φ₁ (squeeze id s p)) L₁.1 e (LinkClass.mk K₁) := by
    intro e he K K₁ hK₁ hin hout
    refine resolvesTo_squeeze hB₁ hP hLa hset₁ hne hlam hs₁ hs₂ he ?_ ?_
    · rw [hK₁, himg, himg, ← image_inter hgi, hin]
    · rw [hL₁, hK₁, himg, ← image_sdiff hgi, ← image_sdiff hgi, hout]
  -- the chart
  obtain ⟨Θ, ε, hΘ, hΘ0, hε, hlin⟩ := exists_linearise H v hb hB₁ hsnd
  set Φ : Sbar × ℝ → Sbar × ℝ := Prod.map (H.spread Θ 1) id
  have hΦi : Injective Φ := (H.injective_spread hΘ 1).prodMap injective_id
  have hP₂ := H.isLinkParam_spread hΘ hΘ0 hP 1
  set a₂ : Fin m → ℝ × ℝ → Sbar × ℝ := fun j => Φ ∘ a j with ha₂
  have hS₂ : bandSystemSet (fun i => Φ ∘ c i) a₂ = Φ '' L₁.1 := by
    rw [TangleStack.bandSystemSet_comp, hLa]
  set τ := 5 / 2 / lam with hτ
  have hτ0 : 0 < τ := div_pos (by norm_num) hlam.1
  set R := H.radius v with hRdef
  have hR : 0 < R := H.radius_pos v
  have hrad := hb.radius_pos
  set δ := min lam (ε / τ) with hδdef
  have hδ : 0 < δ := lt_min hlam.1 (div_pos hε hτ0)
  have hend : ∀ (e : ℝ), (e = 1 ∨ e = -1) → ∀ (q : Fin m × Bool),
      IsStrandEnd φ₁ e lam (a q.1 ∘ endFlip q.2) →
      IsStraightEnd (H.chart v) (a₂ q.1 ∘ endFlip q.2) δ
        ((-(e * (R * τ / r)) : ℝ) * turnDir σ r 0) e (1 / 4) := by
    intro e he q hq
    have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
    refine ⟨⟨hδ, (min_le_left _ _).trans_lt (by linarith [hlam.2])⟩, ?_, by norm_num,
      fun p hp => ?_⟩
    · refine mul_ne_zero (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 (mul_ne_zero he0
        (div_ne_zero (mul_pos hR hτ0).ne' hrad.ne')))) fun h => ?_
      have := norm_turnDir (σ := σ) hb.abs_sign hrad 0
      rw [h, norm_zero] at this
      exact hrad.ne this
    have hx : |e * (τ * p.1)| ≤ ε := by
      rw [abs_mul, show |e| = 1 by rcases he with rfl | rfl <;> simp, one_mul,
        abs_of_nonneg (mul_nonneg hτ0.le hp.1.1)]
      exact (le_div_iff₀' hτ0).1 (hp.1.2.trans (min_le_right _ _))
    have hy : |strandPoint e (τ * p.1, p.2) 2| ≤ 3 := by
      rw [strandPoint_two, abs_le]
      rcases he with rfl | rfl <;> constructor <;> linarith [hp.2.1, hp.2.2]
    obtain ⟨htgt, hval⟩ := hlin (strandPoint e (τ * p.1, p.2)) (by simpa [abs_neg] using hx)
      (by simpa using hε.le)
    have hfst : straightFst ((-(e * (R * τ / r)) : ℝ) * turnDir σ r 0) p =
        (R : ℂ) * ⟨σ * strandPoint e (τ * p.1, p.2) 0, strandPoint e (τ * p.1, p.2) 1⟩ := by
      apply Complex.ext <;> simp [straightFst, turnDir]
      field_simp
    rw [hfst]
    refine ⟨htgt, ?_⟩
    have hpe := hq p ⟨⟨hp.1.1, by linarith [hp.1.2, min_le_left lam (ε / τ), hlam.2]⟩, hp.2⟩
      (hp.1.2.trans (min_le_left _ _))
    simp only [ha₂, comp_apply] at hpe ⊢
    rw [hpe]
    refine Prod.ext hval ((hsnd _ hy).trans ?_)
    simp [straightSnd]
    ring
  have h₁ := hend 1 (Or.inl rfl) (j₁, η₁) hs₁
  have h₂ := hend (-1) (Or.inr rfl) (j₂, η₂) hs₂
  -- the axis is fixed
  have haxis : ∀ y, ((v : Sbar), y) ∈ bandSystemSet (fun i => Φ ∘ c i) a₂ →
      y ≤ 3 ∧ (-3 ≤ y → |y - 1| ≤ 1 / 4 ∨ |y + 1| ≤ 1 / 4) := by
    intro y hy
    have hfix : Φ ((v : Sbar), y) = ((v : Sbar), y) :=
      Prod.ext (H.spread_of_mem_set hΘ0 v.2 1) rfl
    rw [hS₂, ← hfix, hΦi.mem_set_image] at hy
    refine ⟨htop₁ y hy, fun h3 => ?_⟩
    have hin : (!₂[0, 0, y] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun k => by
      fin_cases k <;> simp [abs_le]
      exact ⟨h3, htop₁ y hy⟩
    have hax : φ₁ !₂[0, 0, y] = ((v : Sbar), y) := by
      refine Prod.ext ?_ ((hsnd _ (by simp [abs_le]; exact ⟨h3, htop₁ y hy⟩)).trans (by simp))
      obtain ⟨ψ, h, -, hψ, hval, -⟩ := hB₁.2
      simp [hval, hψ]
    obtain ⟨q, ⟨hqs, hq⟩, e⟩ := hset₁.subset ⟨hy, _, hin, hax⟩
    rw [hB₁.1.2.2 hq hin (e.trans hax.symm)] at hqs
    rcases hqs with ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  have hbelow : ∀ k, ∀ p ∈ bandRect, (a₂ k p).1 = v →
      (k = j₁ ∧ (endFlip η₁ p).1 = 0) ∨ (k = j₂ ∧ (endFlip η₂ p).1 = 0) ∨ (a₂ k p).2 < -3 := by
    intro k p hp hpv
    by_cases hlt : (a₂ k p).2 < -3
    · exact Or.inr (Or.inr hlt)
    have hmem : ((v : Sbar), (a₂ k p).2) ∈ bandSystemSet (fun i => Φ ∘ c i) a₂ :=
      Or.inr (mem_iUnion.2 ⟨k, p, hp, Prod.ext hpv rfl⟩)
    obtain ⟨-, hor⟩ := haxis _ hmem
    have hfin : ∀ (q : Fin m × Bool) (e : ℝ) (ζ : ℂ),
        IsStraightEnd (H.chart v) (a₂ q.1 ∘ endFlip q.2) δ ζ e (1 / 4) →
        |(a₂ k p).2 - e| ≤ 1 / 4 → k = q.1 ∧ (endFlip q.2 p).1 = 0 := by
      intro q e ζ hS hye
      set s := 4 * ((a₂ k p).2 - e)
      have hs : s ∈ Icc (-1 : ℝ) 1 := by
        obtain ⟨u1, u2⟩ := abs_le.1 hye
        constructor <;> simp only [s] <;> linarith
      have hpt : a₂ q.1 (endFlip q.2 (0, s)) = a₂ k p := Prod.ext
        ((fst_apply_end hP₂ q hs).trans
          ((hS.endPoint_eq (H.isEndChart v)).trans hpv.symm))
        ((hS.height_zero hs).trans (by simp only [s]; ring))
      obtain ⟨hk, hp'⟩ := hP₂.2.2.2.2.1 _ _ _ (endFlip_zero_mem_bandRect q.2 hs) _ hp hpt
      exact ⟨hk.symm, by rw [← hp', endFlip_endFlip]⟩
    rcases hor (not_lt.1 hlt) with h | h
    · exact Or.inl (hfin (j₁, η₁) 1 _ h₁ h)
    · exact Or.inr (Or.inl (hfin (j₂, η₂) (-1) _ h₂ (by simpa using h)))
  have hends : IsTopEnds (v : Sbar) a₂ (j₁, η₁) (j₂, η₂) := by
    refine ⟨h₁.endPoint_eq (H.isEndChart v), h₂.endPoint_eq (H.isEndChart v),
      by rw [h₁.endCentre_eq, h₂.endCentre_eq]; norm_num, fun q hq => ?_⟩
    by_cases e1 : q = (j₁, η₁)
    · exact Or.inl e1
    by_cases e2 : q = (j₂, η₂)
    · exact Or.inr (Or.inl e2)
    refine Or.inr (Or.inr ?_)
    have hlow : ∀ s ∈ Icc (-1 : ℝ) 1, (a₂ q.1 (endFlip q.2 (0, s))).2 < -3 := by
      intro s hs
      rcases hbelow q.1 _ (endFlip_zero_mem_bandRect q.2 hs) ((fst_apply_end hP₂ q hs).trans hq)
        with ⟨ek, h0⟩ | ⟨ek, h0⟩ | h
      · refine absurd (Prod.ext ek ?_) e1
        generalize q.2 = b at h0 ⊢
        cases b <;> cases η₁ <;> simp [endFlip] at h0 ⊢
      · refine absurd (Prod.ext ek ?_) e2
        generalize q.2 = b at h0 ⊢
        cases b <;> cases η₂ <;> simp [endFlip] at h0 ⊢
      · exact h
    rw [h₂.endCentre_eq, endCentre]
    linarith [hlow 1 (by norm_num), hlow (-1) (by norm_num)]
  -- the resolutions in the small chart balls
  have hball : ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ p ∈ standardBall,
      sideBall φ₀ r 0 (R * τ) 0 (R * τ) id γ p = Φ (φ₁ (squeeze id (γ * τ) p)) := by
    have hpos : 0 < min (ε / (3 * τ)) (3 * r / (8 * (R * τ))) := by positivity
    filter_upwards [Ioc_mem_nhdsGT hpos] with γ hγ p hp
    have hk : γ * (R * τ) / r ∈ Ioc (0 : ℝ) (3 / 8) := by
      refine ⟨by have := hγ.1; positivity, ?_⟩
      have := (le_div_iff₀ (by positivity)).1 (hγ.2.trans (min_le_right _ _))
      rw [div_le_iff₀ hrad]
      linarith
    have hd : IsTurnData (blend (γ * (R * τ) / r) (γ * (R * τ) / r)) (blend 0 0) id :=
      isTurnData_blend 0 0 hk hk contDiff_id fun z => by simp
    obtain ⟨t0, t1⟩ := hd.abs_apply_le p
    rw [sideBall, chartBall, (hb.apply_eq _ t0 t1).2, axisSquash_of_le
      (by nlinarith [abs_le.1 (hp 0), abs_le.1 (hp 1)])]
    have hsε : γ * τ * 3 ≤ ε := by
      have := (le_div_iff₀ (by positivity)).1 (hγ.2.trans (min_le_left _ _))
      linarith
    have hq : ∀ k : Fin 3, |γ * τ * p k| ≤ ε := fun k => by
      rw [abs_mul, abs_of_pos (mul_pos hγ.1 hτ0)]
      exact (mul_le_mul_of_nonneg_left (hp k) (mul_pos hγ.1 hτ0).le).trans hsε
    obtain ⟨-, hval⟩ := hlin (squeeze id (γ * τ) p) (by simpa [squeeze] using hq 0)
      (by simpa [squeeze] using hq 1)
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ hval.symm
      change (H.chart v).symm _ = _
      congr 1
      apply Complex.ext <;> simp [axisTurn, squeeze, blend] <;> field_simp
    · refine Eq.trans ?_ (hsnd (squeeze id (γ * τ) p) (by simpa [squeeze] using hp 2)).symm
      simp [axisTurn, squeeze, blend]
  have hfinal : ∀ e K₁ K, ResolvesTo (fun s p => φ₁ (squeeze id s p)) L₁.1 e (LinkClass.mk K₁) →
      LinkClass.mk K₁ = LinkClass.mk K → ResolvesTo (sideBall φ₀ r 0 (R * τ) 0 (R * τ) id)
        (bandSystemSet (fun i => Φ ∘ c i) a₂) e (LinkClass.mk (V := V) K) := by
    intro e K₁ K hK eK
    have h0 : Tendsto (fun γ : ℝ => γ * τ) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const τ
    have htend : Tendsto (fun γ => γ * τ) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h0.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun γ hγ => mul_pos (mem_Ioi.1 hγ) hτ0⟩
    filter_upwards [htend.eventually hK, hball] with γ ⟨X, hX, hXK⟩ hγ
    obtain ⟨X', hX', eX⟩ := exists_link_spread H hΘ hΘ0 X
    refine ⟨X', ?_, eX.trans (hXK.trans eK)⟩
    rw [hX', hX, image_union, image_sdiff hΦi, hS₂, ← image_comp, ← image_comp,
      EqOn.image_eq (show EqOn (sideBall φ₀ r 0 (R * τ) 0 (R * τ) id γ)
        (Φ ∘ fun p => φ₁ (squeeze id (γ * τ) p)) standardBall from hγ),
      EqOn.image_eq (show EqOn (sideBall φ₀ r 0 (R * τ) 0 (R * τ) id γ)
        (Φ ∘ fun p => φ₁ (squeeze id (γ * τ) p)) (punctureResolution e ∩ standardBall) from
          fun p hp => hγ p hp.2)]
  refine ⟨n, m, _, a₂, (j₁, η₁), (j₂, η₂), δ, R * τ, hP₂, ?_,
    ⟨(min_le_left _ _).trans (by linarith [hlam.2]), mul_pos hR hτ0, ?_, ?_, hends, hbelow⟩,
    hfinal 1 Kl₁ Kl (hres (by norm_num) Kl Kl₁ hKl₁ hl hl') eKl,
    hfinal (-1) Kr₁ Kr (hres (by norm_num) Kr Kr₁ hKr₁ hr hr') eKr⟩
  · rw [← eL]
    refine (Quot.sound (H.spread_isotopicB hΘ hΘ0 hP hLa (L' := linkOf hP₂) ?_)).symm
    change bandSystemSet (fun i => Φ ∘ c i) a₂ = _
    rw [hS₂, hLa]
  · simpa using h₁
  · simpa using h₂

end Skein.RogerYang.Quantum
