import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.Filling
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.IsotopicTube
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CircleWinding

/-!
# Zero surgery on the unknot does not give the three-sphere

The direction of the second complex coordinate of the sphere is a map of the complement of the
unit circle to the circle. Along a tube with framing zero it does not wind on the longitude, so it
extends over the result of surgery; a lift of the extension to `ℝ`, as exists on a simply
connected manifold, shows that it does not wind on the meridian either, which is absurd.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Complex Real

namespace Canon.CircleSurgery

open SphereThree HopfPair

/-! ### Tubes of the unknot -/

variable {τ : Fin (Link.unlink 1).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

lemma core_unlink_one (hτ : (Link.unlink 1).IsOpenTubeFamily τ)
    (i : Fin (Link.unlink 1).numComponents) (t : ℝ) : τ i (t, 0) = circleTube 0 (t, 0) := by
  obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
  rw [hτ.core, circleTube_zero]

lemma sq_add_sq_core_pos (hτ : (Link.unlink 1).IsOpenTubeFamily τ)
    (i : Fin (Link.unlink 1).numComponents) (t : ℝ) :
    0 < τ i (t, 0) 0 ^ 2 + τ i (t, 0) 1 ^ 2 := by
  rw [core_unlink_one hτ]; exact sq_add_sq_circleTube_pos 0 _

lemma wCoord_tube_ne_zero (hτ : (Link.unlink 1).IsOpenTubeFamily τ)
    (i : Fin (Link.unlink 1).numComponents) {t : ℝ} {z : ℂ} (hz : z ≠ 0) :
    (toSphereThree (τ i (t, z))).wCoord ≠ 0 := fun h => by
  obtain ⟨y, hy, e⟩ :=
    (sphereImage_unlink_one.symm ▸ h : toSphereThree (τ i (t, z)) ∈ (Link.unlink 1).sphereImage)
  obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
  have e' := toSphereThree_injective e
  rw [← hτ.core j s] at e'
  exact hz (hτ.eq_imp _ _ _ _ e').2.1.symm

/-- The longitude of a tube with framing zero does not wind around the circle. -/
lemma hasLogShift_longitude (hf : (Link.unlink 1).HasTubeFramings τ fun _ => 0)
    (i : Fin (Link.unlink 1).numComponents) :
    HasLogShift (fun t => (toSphereThree (τ i (t, 1))).wCoord) 0 := by
  obtain ⟨hd, hlk⟩ := hf.2 i
  have hτ := hf.1
  have hcur : (Link.unlink 1).curve i = horizontalCircle := by
    obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
    exact curve_unlink_one
  have hsm : ContDiff ℝ 1 (τ i) := (hτ.smooth i).of_le (by simp)
  let D : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun a t => τ i (t, (Real.exp a : ℂ))
  have hDc : ContDiff ℝ 1 (Function.uncurry D) :=
    hsm.comp (contDiff_snd.prodMk (ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_fst)))
  have hne : ∀ a t, (toSphereThree (D a t)).wCoord ≠ 0 := fun a t =>
    wCoord_tube_ne_zero hτ i (ofReal_ne_zero.2 (Real.exp_pos a).ne')
  have hper : ∀ a, Function.Periodic (D a) 1 := fun a t => hτ.periodic i t _
  have hD0 : ∀ t, D 0 t = τ i (t, 1) := fun t => by simp [D]
  obtain ⟨k, hk⟩ := exists_hasLogShift (f := fun t => (toSphereThree (D 0 t)).wCoord)
    (continuous_wCoord.comp (continuous_toSphereThree.comp
      (hDc.continuous.comp (continuous_const.prodMk continuous_id))))
    ((hper 0).comp (fun x => (toSphereThree x).wCoord)) (hne 0)
  suffices k = 0 by simpa only [this, hD0] using hk
  have hdis : ∀ a, AreDisjointLoops horizontalCircle (D a) := fun a =>
    ⟨contDiff_horizontalCircle, hDc.comp (contDiff_const.prodMk contDiff_id),
      periodic_horizontalCircle, hper a, fun s t e => by
        rw [← hcur, ← hτ.core i s] at e
        exact ofReal_ne_zero.2 (Real.exp_pos a).ne' (hτ.eq_imp _ _ _ _ e).2.1.symm⟩
  have hgauss : ∀ a, gaussLinkingIntegral horizontalCircle (D a) = 0 := fun a => by
    have hD' : Continuous fun q : ℝ × ℝ => deriv (D q.1) q.2 := by
      have e : (fun q : ℝ × ℝ => deriv (D q.1) q.2) =
          fun q => fderiv ℝ (Function.uncurry D) q (0, 1) := by
        funext q
        exact ((hDc.differentiable one_ne_zero (q.1, q.2)).hasFDerivAt.comp_hasDerivAt q.2
          ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
      rw [e]
      exact (hDc.continuous_fderiv one_ne_zero).clm_apply continuous_const
    rw [gaussLinkingIntegral_eq_of_homotopy (Γ := fun _ : ℝ => horizontalCircle) (Δ := D)
      (contDiff_horizontalCircle.continuous.comp continuous_snd)
      ((contDiff_horizontalCircle.continuous_deriv le_rfl).comp continuous_snd)
      hDc.continuous hD' hdis a 0, show D 0 = fun t => τ i (t, 1) from funext hD0, ← hcur,
      ← linkingNumber_cast hd, hlk, Int.cast_zero]
  -- a radius at which the longitude stays near the circle
  let U : ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun t => {x | 0 < x 0 ^ 2 + x 1 ^ 2 ∧
    (circleTubeInverse x).1 / Complex.exp ((2 * π * t : ℝ) * I) ∈ slitPlane}
  have hev : ∀ᶠ (ε : ℝ) in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, τ i (t, (ε : ℂ)) ∈ U t := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun q : ℝ × ℝ => τ i (q.2, (q.1 : ℂ)) :=
      hsm.continuous.comp (continuous_snd.prodMk (continuous_ofReal.comp continuous_fst))
    have hpos : 0 < τ i (t, ((0 : ℝ) : ℂ)) 0 ^ 2 + τ i (t, ((0 : ℝ) : ℂ)) 1 ^ 2 := by
      rw [ofReal_zero]; exact sq_add_sq_core_pos hτ i t
    have hsq : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2 := by fun_prop
    have hc1 : ContinuousAt (fun q : ℝ × ℝ => τ i (q.2, (q.1 : ℂ)) 0 ^ 2 +
        τ i (q.2, (q.1 : ℂ)) 1 ^ 2) (0, t) := (hsq.comp hc).continuousAt
    have hcI : ContinuousAt (circleTubeInverse ∘ fun q : ℝ × ℝ => τ i (q.2, (q.1 : ℂ))) (0, t) :=
      ContinuousAt.comp (differentiableAt_circleTubeInverse hpos).continuousAt hc.continuousAt
    have hce : Continuous fun q : ℝ × ℝ => Complex.exp ((2 * π * q.2 : ℝ) * I) := by fun_prop
    have hc2 : ContinuousAt (fun q : ℝ × ℝ => (circleTubeInverse (τ i (q.2, (q.1 : ℂ)))).1 /
        Complex.exp ((2 * π * q.2 : ℝ) * I)) (0, t) :=
      (continuous_fst.continuousAt.comp hcI).div hce.continuousAt (Complex.exp_ne_zero _)
    refine (hc1.eventually_mem (Ioi_mem_nhds hpos)).and
      (hc2.eventually_mem (isOpen_slitPlane.mem_nhds ?_))
    simp [ofReal_zero, core_unlink_one hτ, circleTubeInverse_circleTube, twistCoord]
  have hev' : ∀ᶠ (ε : ℝ) in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, τ i (t, (ε : ℂ)) ∈ U t :=
    nhdsWithin_le_nhds hev
  obtain ⟨ε, hεU, hε⟩ := (hev'.and self_mem_nhdsWithin).exists
  have hDε : ∀ t, D (Real.log ε) t = τ i (t, (ε : ℂ)) := fun t => by simp only [D, Real.exp_log hε]
  have hall : ∀ t, D (Real.log ε) t ∈ U t := fun t => by
    have h := hεU (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [← hDε] at h
    have e1 : D (Real.log ε) (Int.fract t) = D (Real.log ε) t := by
      have := (hper (Real.log ε)).sub_int_mul_eq (n := ⌊t⌋) (x := t)
      rwa [mul_one] at this
    have e2 : Complex.exp ((2 * π * Int.fract t : ℝ) * I) =
        Complex.exp ((2 * π * t : ℝ) * I) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-⌊t⌋, by rw [Int.fract]; push_cast; ring⟩
    simp only [U, mem_ofPred_eq, e1, e2] at h
    exact h
  have hkε := hasLogShift_of_homotopy (F := fun a t => (toSphereThree (D a t)).wCoord)
    (continuous_wCoord.comp (continuous_toSphereThree.comp hDc.continuous))
    (fun a => (hper a).comp (fun x => (toSphereThree x).wCoord)) hne hk (Real.log ε)
  have hb : HasLogShift (fun t => (circleTubeInverse (D (Real.log ε) t)).2) k := by
    have hcD : Continuous (D (Real.log ε)) :=
      hDc.continuous.comp (continuous_const.prodMk continuous_id)
    have hw := hasLogShift_pos_mul hkε (c := fun t => (wFactor (D (Real.log ε) t))⁻¹)
      ((continuous_wFactor.comp hcD).inv₀ fun t => (wFactor_pos (hall t).1).ne')
      (fun t => by simp [hper _ t]) fun t => inv_pos.2 (wFactor_pos (hall t).1)
    convert hw using 2 with t
    rw [wCoord_toSphereThree (hall t).1, ofReal_inv, inv_mul_cancel_left₀
      (ofReal_ne_zero.2 (wFactor_pos (hall t).1).ne')]
  have := (gaussLinkingIntegral_eq_of_hasLogShift
    (hDc.comp (contDiff_const.prodMk contDiff_id)) (hper _) (fun t => (hall t).1)
    (fun t => (hall t).2) hb).symm.trans (hgauss _)
  exact_mod_cast this

/-- The meridian of a tube of the unknot winds around the circle. -/
lemma not_hasLogShift_meridian (hτ : (Link.unlink 1).IsOpenTubeFamily τ)
    (i : Fin (Link.unlink 1).numComponents) :
    ¬ HasLogShift
      (fun t => (toSphereThree (τ i (0, Complex.exp ((2 * π * t : ℝ) * I)))).wCoord) 0 := by
  intro h1
  let Φ : ℂ → ℂ := fun z => (circleTubeInverse (τ i (0, z))).2
  have hp := sq_add_sq_core_pos hτ i 0
  have hC := (differentiableAt_circleTubeInverse hp).hasFDerivAt
  set C := fderiv ℝ circleTubeInverse (τ i (0, 0)) with hCd
  have hT := ((hτ.smooth i).differentiable (by simp) (0, 0)).hasFDerivAt
  set T := fderiv ℝ (τ i) (0, 0)
  have hS := ((contDiff_circleTube 0).differentiable (by simp) (0, 0)).hasFDerivAt
  set S := fderiv ℝ (circleTube 0) (0, 0)
  have hΦ : HasFDerivAt Φ ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      (C.comp (T.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)))) 0 :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp 0
      (HasFDerivAt.comp (g := circleTubeInverse) (f := τ i ∘ Prod.mk (0 : ℝ)) (0 : ℂ) hC
        (hT.comp (0 : ℂ) (hasFDerivAt_prodMk_right 0 0)))
  have hCS : (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (C.comp S) = ContinuousLinearMap.snd ℝ ℝ ℂ := by
    refine HasFDerivAt.unique ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp _
      ((core_unlink_one hτ i 0 ▸ hC).comp _ hS)) (hasFDerivAt_snd.congr_of_eventuallyEq
      (.of_forall fun p => ?_))
    simp [circleTubeInverse_circleTube, twistCoord]
  have hTS : T.comp (ContinuousLinearMap.inl ℝ ℝ ℂ) = S.comp (ContinuousLinearMap.inl ℝ ℝ ℂ) := by
    refine HasFDerivAt.unique (hT.comp (0 : ℝ) (hasFDerivAt_prodMk_left 0 0))
      ((hS.comp (0 : ℝ) (hasFDerivAt_prodMk_left 0 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => ?_))
    exact core_unlink_one hτ i t
  set A := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (C.comp (T.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)))
  have hA : Function.Injective A := (injective_iff_map_eq_zero _).2 fun z hz => by
    obtain ⟨⟨s, w⟩, hsw⟩ := (fderiv_circleTube_bijective 0 (0, 0)).2 (T (0, z))
    have hw : w = 0 := by
      have := DFunLike.congr_fun hCS (s, w)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at this
      rw [← this, hsw]
      exact hz
    subst hw
    have : T (0, z) = T (s, 0) := hsw.symm.trans (DFunLike.congr_fun hTS s).symm
    exact congrArg Prod.snd ((hτ.deriv_bijective i (0, 0)).1 this)
  obtain ⟨K, hK, hAK⟩ :=
    (A : ℂ →ₗ[ℝ] ℂ).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hA)
  have hK0 : (0 : ℝ) < K := hK
  have hΦ0 : Φ 0 = 0 := by
    simp [Φ, core_unlink_one hτ, circleTubeInverse_circleTube, twistCoord]
  have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖Φ z - A z‖ ≤ (2 * (K : ℝ))⁻¹ * ‖z‖ := by
    simpa [hΦ0] using hΦ.isLittleO.def (inv_pos.2 (mul_pos two_pos hK0))
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < τ i (0, z) 0 ^ 2 + τ i (0, z) 1 ^ 2 :=
    (((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 0 ^ 2 + x 1 ^ 2).comp
      ((hτ.smooth i).continuous.comp (continuous_const.prodMk continuous_id))).continuousAt (x :=
        (0 : ℂ))).eventually_mem
      (Ioi_mem_nhds hp)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hsmall.and hnear)
  set e : ℝ → ℂ := fun t => Complex.exp ((2 * π * t : ℝ) * I)
  have hec : Continuous e := by fun_prop
  have hep : Function.Periodic e 1 := fun t => by
    simp only [e]; rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨1, by push_cast; ring⟩
  let F : ℝ → ℝ → ℂ := fun a t => (toSphereThree (τ i (0, (Real.exp a : ℂ) * e t))).wCoord
  have hFc : Continuous (Function.uncurry F) :=
    continuous_wCoord.comp (continuous_toSphereThree.comp
      ((hτ.smooth i).continuous.comp (by fun_prop)))
  have h2 : HasLogShift (F (Real.log (η / 2))) 0 := by
    refine hasLogShift_of_homotopy hFc (fun a t => by simp [F, hep t])
      (fun a t => wCoord_tube_ne_zero hτ i (mul_ne_zero
        (ofReal_ne_zero.2 (Real.exp_pos a).ne') (Complex.exp_ne_zero _))) (a := 0) ?_ _
    have hF0 : F 0 = fun t => (toSphereThree (τ i (0, e t))).wCoord := by funext t; simp [F]
    rw [hF0]
    exact h1
  rw [show F (Real.log (η / 2)) = fun t => (toSphereThree (τ i (0, (η / 2 : ℝ) * e t))).wCoord by
    funext t; simp only [F, Real.exp_log (half_pos hη)]] at h2
  have hin : ∀ t, ((η / 2 : ℝ) : ℂ) * e t ∈ Metric.ball (0 : ℂ) η := fun t => by
    simp [e, Complex.norm_exp, abs_of_pos hη]; linarith
  let q : ℝ → ℂ := fun t =>
    A (((η / 2 : ℝ) : ℂ) * e t) / (toSphereThree (τ i (0, (η / 2 : ℝ) * e t))).wCoord
  have hslit : ∀ t, q t ∈ slitPlane := fun t => by
    obtain ⟨hs, hr⟩ := hball _ (hin t)
    set z := ((η / 2 : ℝ) : ℂ) * e t
    have hz : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 (half_pos hη).ne') (Complex.exp_ne_zero _)
    have hAz : ‖z‖ ≤ K * ‖A z‖ := by simpa using hAK.le_mul_dist z 0
    have hA0 : A z ≠ 0 := fun h => hz (hA (h.trans (map_zero A).symm))
    have hd : ‖Φ z / A z - 1‖ ≤ 1 / 2 := by
      rw [div_sub_one hA0, norm_div, div_le_iff₀ (norm_pos_iff.2 hA0)]
      refine hs.trans ?_
      rw [inv_mul_le_iff₀ (mul_pos two_pos hK0)]
      linarith
    have hre : 0 < (Φ z / A z).re := by
      have := (abs_le.1 ((abs_re_le_norm _).trans hd)).1
      simp at this
      linarith
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have : q t = ((wFactor (τ i (0, z)))⁻¹ : ℝ) * (Φ z / A z)⁻¹ := by
      show A z / _ = _
      rw [wCoord_toSphereThree hr]
      push_cast
      field_simp
      rfl
    rw [this, re_ofReal_mul, inv_re]
    exact mul_pos (inv_pos.2 (wFactor_pos hr))
      (div_pos hre (normSq_pos.2 fun h => by simp [h] at hre))
  have hq : Continuous q := (A.continuous.comp (by fun_prop)).div
    (continuous_wCoord.comp (continuous_toSphereThree.comp
      ((hτ.smooth i).continuous.comp (by fun_prop))))
    fun t => wCoord_tube_ne_zero hτ i
      (mul_ne_zero (ofReal_ne_zero.2 (half_pos hη).ne') (Complex.exp_ne_zero _))
  have h3 := h2.mul_slitPlane hq (fun t => by simp [q, hep t]) hslit
  rw [show (fun t => q t * (toSphereThree (τ i (0, ((η / 2 : ℝ) : ℂ) * e t))).wCoord) =
      fun t => A (((η / 2 : ℝ) : ℂ) * e t) from funext fun t => div_mul_cancel₀ _
    (wCoord_tube_ne_zero hτ i
      (mul_ne_zero (ofReal_ne_zero.2 (half_pos hη).ne') (Complex.exp_ne_zero _)))] at h3
  refine not_hasLogShift_zero_of_antiperiodic (fun t => ?_) h3
  rw [← map_neg, ← mul_neg]
  congr 2
  simp only [e]
  rw [show ((2 * π * (t + 1 / 2) : ℝ) : ℂ) * I = (2 * π * t : ℝ) * I + π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- A filling of the only boundary torus, indexed by a one-element type. -/
lemma _root_.Canon.IsDehnFillingBy.unit_of_unique {ι M N : Type*} [Unique ι] [TopologicalSpace M]
    [TopologicalSpace N]
    {e : ι → Torus → M} {s : ι → Slope} {j : M → N} {h : ι → SolidTorus → N}
    (H : IsDehnFillingBy e s j h) :
    IsDehnFillingBy (fun _ : Unit => e default) (fun _ => s default) j fun _ => h default where
  isEmbedding _ := H.isEmbedding _
  isClosedEmbedding := H.isClosedEmbedding
  isClosedEmbedding_solidTorus _ := H.isClosedEmbedding_solidTorus _
  disjoint := Subsingleton.pairwise
  union_eq_univ := by
    have := H.union_eq_univ
    rw [iUnion, iSup_unique] at this
    rwa [iUnion_const]
  inter_eq _ := H.inter_eq _
  image_torus _ := H.image_torus _
  meridian_slope _ := H.meridian_slope _

/-- Surgery with framing zero on a knot isotopic to the unit circle does not give a simply
connected manifold. -/
theorem not_isIntegralSurgery_zero_of_simplyConnected {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [SimplyConnectedSpace M] (o : ManifoldOrientation (𝓡 3) M)
    {L : Link} (hL : (Link.unlink 1).IsIsotopic L) :
    ¬ L.IsIntegralSurgery (fun _ => 0) o := by
  rintro ⟨τ₀, ψ₀, σ, hf₀, g⟩
  have hτ₀ := g.tubes
  obtain ⟨e, ψ, ρ, H⟩ := hL
  obtain ⟨hT, j, k, hjk⟩ := g.isLinkSurgery
  let : Unique (Fin (Link.unlink 1).numComponents) :=
    inferInstanceAs (Unique (Fin 1))
  let : Unique (Fin L.numComponents) := e.symm.unique
  have hjk' := hjk.unit_of_unique
  set i : Fin L.numComponents := default
  set i₀ : Fin (Link.unlink 1).numComponents := e.symm i
  have hi : e i₀ = i := e.apply_symm_apply i
  set τ := Link.pulledTube e ψ ρ τ₀ with hτdef
  have hτ : (Link.unlink 1).IsOpenTubeFamily τ := hτ₀.pulledTube H
  have hf : (Link.unlink 1).HasTubeFramings τ fun _ => 0 := hf₀.pulledTube H
  let Φ := ψ.sphereHomeomorph
  have hw : ∀ q : tubeExterior (Link.IsOpenTubeFamily.closedTube τ₀),
      (Φ.symm (q : SphereThree)).wCoord ≠ 0 := fun q h => by
    obtain ⟨x, hx, ex⟩ : Φ.symm (q : SphereThree) ∈ (Link.unlink 1).sphereImage := by
      rw [sphereImage_unlink_one]; exact h
    obtain ⟨i', t, rfl⟩ := mem_iUnion.1 hx
    have hq : (q : SphereThree) ∈ L.sphereImage := ⟨L.curve (e i') ((ρ i').toFun t),
      mem_iUnion.2 ⟨_, _, rfl⟩, by
        rw [← H, ← AmbientIsotopy.sphereHomeomorph_toSphereThree, ex]
        exact Φ.apply_symm_apply _⟩
    obtain ⟨j, a, e'⟩ := hτ₀.mem_sphereImage_iff.1 hq
    exact q.2 (mem_iUnion.2 ⟨j, SolidTorus.core a, by
      simp [SolidTorus.openPart, SolidTorus.core], e'⟩)
  let P : C(tubeExterior (Link.IsOpenTubeFamily.closedTube τ₀), Circle) :=
    ⟨fun q => ⟨(Φ.symm (q : SphereThree)).wCoord / (‖(Φ.symm (q : SphereThree)).wCoord‖ : ℂ),
        mem_sphere_zero_iff_norm.2 (by simp [hw q])⟩,
      (Continuous.div (continuous_wCoord.comp (Φ.symm.continuous.comp continuous_subtype_val))
        (continuous_ofReal.comp
          (continuous_wCoord.comp (Φ.symm.continuous.comp continuous_subtype_val)).norm)
        fun q => by simp [hw q]).subtype_mk _⟩
  have hbd : ∀ a b : Circle, Φ.symm (hT.boundaryTorus i (a, b) : SphereThree) =
      toSphereThree (τ i₀ ((ρ i₀).symm.toFun (Complex.arg a / (2 * π)), b)) := fun a b => by
    rw [Homeomorph.symm_apply_eq, AmbientIsotopy.sphereHomeomorph_toSphereThree]
    simp only [hτdef, Link.pulledTube, ψ.right_inv, hi]
    show _ = toSphereThree (τ₀ i ((ρ i₀).toFun ((ρ i₀).toOrderIso.symm _), _))
    rw [CircleReparam.toFun_symm]
    rfl
  have hP : ∀ q : tubeExterior (Link.IsOpenTubeFamily.closedTube τ₀), ∀ c : ℂ,
    (Complex.exp c = (Φ.symm (q : SphereThree)).wCoord) →
      P q = Circle.exp c.im := fun q c hc => by
    apply Circle.ext
    show _ / _ = _
    rw [Circle.coe_exp, ← hc, Complex.norm_exp, ofReal_exp, ← Complex.exp_sub]
    congr 1
    apply Complex.ext <;> simp
  -- the longitude
  have hlong : ((P.comp ⟨hT.boundaryTorus i, (hjk'.isEmbedding ()).continuous⟩).comp
      (torusCurve 0 1)).Nullhomotopic := by
    obtain ⟨θ, hθ, eθ, pθ⟩ := hasLogShift_longitude hf i₀
    let l : C(Circle, ℝ) := ⟨fun z => Link.onSolidTorus (fun p => (θ ((ρ i₀).symm.toFun p.1)).im)
      (z, 0),
      (Link.continuous_onSolidTorus (fun t _ => by simp [(ρ i₀).symm.map_add_one, pθ])
        (continuous_im.comp (hθ.comp ((ρ i₀).symm.smooth.continuous.comp continuous_fst)))).comp
        (continuous_id.prodMk continuous_const)⟩
    obtain ⟨c, hc⟩ := id_nullhomotopic ℝ
    refine ⟨Circle.exp c, ?_⟩
    have hh := ((ContinuousMap.Homotopic.refl (Circle.exp : C(ℝ, Circle))).comp hc).comp
      (ContinuousMap.Homotopic.refl l)
    rw [show (P.comp ⟨hT.boundaryTorus i, (hjk'.isEmbedding ()).continuous⟩).comp
        (torusCurve 0 1) = ((Circle.exp : C(ℝ, Circle)).comp (ContinuousMap.id ℝ)).comp l from
      ContinuousMap.ext fun z => hP _ _ ((eθ _).trans (by
        show _ = SphereThree.wCoord (Φ.symm (hT.boundaryTorus i (torusCurve 0 1 z) : SphereThree))
        simp [hbd, torusCurve]))]
    exact hh
  obtain ⟨R, hR⟩ := IsDehnFillingBy.exists_extension hjk' P hlong
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts R
    (j ⟨_, hT.boundary_mem i ((1 : Circle), (1 : Circle))⟩) _ (Circle.exp_arg _)
  -- the meridian
  let pt : ℝ → tubeExterior (Link.IsOpenTubeFamily.closedTube τ₀) := fun t =>
    hT.boundaryTorus i (Circle.exp (2 * π * (ρ i₀).toFun 0), Circle.exp (2 * π * t))
  have hpt : Continuous pt := (hjk'.isEmbedding ()).continuous.comp (by fun_prop)
  have hval : ∀ t, Φ.symm (pt t : SphereThree) =
      toSphereThree (τ i₀ (0, Complex.exp ((2 * π * t : ℝ) * I))) := fun t => by
    simp only [pt, hbd, Circle.coe_exp]
    obtain ⟨-, m, hm⟩ := Link.exists_int_of_tubeCover_eq (z := (0 : ℂ)) (w := (0 : ℂ))
      ((Link.tubeCover_arg (Circle.exp (2 * π * (ρ i₀).toFun 0)) 0).trans
        (rfl : (Circle.exp (2 * π * (ρ i₀).toFun 0), (0 : ℂ)) = Link.tubeCover ((ρ i₀).toFun 0, 0)))
    simp only [Circle.coe_exp] at hm
    have hρ : (ρ i₀).toFun 0 = (ρ i₀).toFun ((ρ i₀).symm.toFun
        (Complex.arg (Complex.exp ((2 * π * (ρ i₀).toFun 0 : ℝ) * I)) / (2 * π)) + m) := by
      rw [(ρ i₀).map_add_int]
      show _ = (ρ i₀).toFun ((ρ i₀).toOrderIso.symm _) + _
      rw [CircleReparam.toFun_symm, ← hm]
    refine congrArg toSphereThree ?_
    have hper : Function.Periodic (fun s => τ i₀ (s, Complex.exp ((2 * π * t : ℝ) * I))) 1 :=
      fun s => hτ.periodic i₀ s _
    refine (hper.int_mul m _).symm.trans ?_
    rw [mul_one]
    exact congrArg (fun s => τ i₀ (s, Complex.exp ((2 * π * t : ℝ) * I)))
      ((ρ i₀).strictMono.injective hρ).symm
  refine not_hasLogShift_meridian hτ i₀ ⟨fun t =>
    (Real.log ‖(Φ.symm (pt t : SphereThree)).wCoord‖ : ℝ) + (L (j (pt t)) : ℝ) * I, ?_, fun t => ?_,
    fun t => ?_⟩
  · exact (continuous_ofReal.comp
      (((continuous_wCoord.comp (Φ.symm.continuous.comp (continuous_subtype_val.comp
      hpt))).norm).log fun t => norm_ne_zero_iff.2 (hw _))).add
      ((continuous_ofReal.comp (L.continuous.comp (hjk.isClosedEmbedding.continuous.comp
        hpt))).mul continuous_const)
  · show Complex.exp
      ((Real.log ‖(Φ.symm (pt t : SphereThree)).wCoord‖ : ℂ) + (L (j (pt t)) : ℂ) * I) =
      (toSphereThree (τ i₀ (0, Complex.exp ((2 * π * t : ℝ) * I)))).wCoord
    rw [← hval t, Complex.exp_add, ← Circle.coe_exp, show Circle.exp (L (j (pt t))) = P (pt t) from
      (congr_fun hL _).trans (hR _), ← ofReal_exp,
      Real.exp_log (norm_pos_iff.2 (hw _))]
    exact mul_div_cancel₀ _ (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hw _)))
  · have : pt (t + 1) = pt t := by
      simp only [pt]
      rw [show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi,
        mul_one]
    simp [this]

/-- Surgery with framing zero on a knot isotopic to the unit circle does not give the
three-sphere. -/
theorem not_isIntegralSurgery_zero_of_isIsotopic {L : Link} (hL : (Link.unlink 1).IsIsotopic L) :
    ¬ L.IsIntegralSurgery (fun _ => 0) (ManifoldOrientation.sphere 3) :=
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  not_isIntegralSurgery_zero_of_simplyConnected _ hL

/-- Surgery on the unknot with framing zero does not give the three-sphere. -/
theorem not_isIntegralSurgery_unlink_one_zero :
    ¬ (Link.unlink 1).IsIntegralSurgery (fun _ => 0) (ManifoldOrientation.sphere 3) :=
  not_isIntegralSurgery_zero_of_isIsotopic
    ⟨Equiv.refl _, .refl, fun _ => .id, fun _ _ => rfl⟩

end Canon.CircleSurgery
