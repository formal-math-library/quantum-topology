/-
Capped tori at the corners of a family of Whitney discs.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordCorner
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CliffordGeneric

/-!
# Capped tori at the corners

At each corner a meridian disc continues by an annulus in the corner coordinates down to a torus
so thin that no meridian disc comes near it.  So the capped tori meet one another and the Whitney
discs only over smaller caps, each torus apart, which its own disc crosses once.

## Main results

* `SimplyConnectedFour.exists_cappedTori`: the capped tori.
-/

open Set Function Filter Topology Metric Module Manifold Canon HandleCalculus.Wall
open scoped Manifold ContDiff Real

noncomputable section

namespace SimplyConnectedFour

/-- The cut-off which moves from zero to one between the two radii. -/
private def collarCut (δ : ℝ) (q : ℂ) : ℝ :=
  Real.smoothTransition ((Complex.normSq q - (1 + δ / 2) ^ 2) / ((1 + δ) ^ 2 - (1 + δ / 2) ^ 2))

/-- It is smooth. -/
private theorem contDiff_collarCut (δ : ℝ) : ContDiff ℝ ∞ (collarCut δ) := by
  have hn : ContDiff ℝ ∞ Complex.normSq := by
    rw [show (Complex.normSq : ℂ → ℝ) = fun z => z.re * z.re + z.im * z.im from
      funext Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact Real.smoothTransition.contDiff.comp ((hn.sub contDiff_const).div_const _)

/-- The shrinking of the first factor over the collar, the second stretched. -/
private def collarMap (δ L : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (Real.exp (-L * collarCut δ ((1 + δ) • z.2)) • z.1, (1 + δ) • z.2)

/-- It is a diffeomorphism. -/
private theorem isLocalDiffeomorph_collarMap {δ : ℝ} (hδ : 0 < δ) (L : ℝ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (collarMap δ L) := by
  have hb : (1 + δ) ≠ 0 := by linarith
  have hf : ContDiff ℝ ∞ fun w : ℂ => Real.exp (-L * collarCut δ w) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_collarCut δ))
  have hf' : ContDiff ℝ ∞ fun w : ℂ => Real.exp (L * collarCut δ w) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_collarCut δ))
  have hs : ContDiff ℝ ∞ fun z : ℂ × ℂ => (1 + δ) • z.2 := contDiff_snd.const_smul _
  let D : (ℂ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ ℂ × ℂ :=
    { toFun := collarMap δ L
      invFun := fun z => (Real.exp (L * collarCut δ z.2) • z.1, (1 + δ)⁻¹ • z.2)
      left_inv := fun z => by
        refine Prod.ext ?_ (inv_smul_smul₀ hb _)
        show Real.exp (L * collarCut δ ((1 + δ) • z.2)) •
          Real.exp (-L * collarCut δ ((1 + δ) • z.2)) • z.1 = z.1
        rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
      right_inv := fun z => by
        refine Prod.ext ?_ (smul_inv_smul₀ hb _)
        show Real.exp (-L * collarCut δ ((1 + δ) • (1 + δ)⁻¹ • z.2)) •
          Real.exp (L * collarCut δ z.2) • z.1 = z.1
        rw [smul_inv_smul₀ hb, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
          one_smul]
      contMDiff_toFun := ((((hf.comp hs)).smul contDiff_fst).prodMk hs).contMDiff
      contMDiff_invFun :=
        (((hf'.comp contDiff_snd).smul contDiff_fst).prodMk (contDiff_snd.const_smul _)).contMDiff }
  exact D.isLocalDiffeomorph

/-- It is one to one. -/
private theorem injective_collarMap {δ : ℝ} (hδ : 0 < δ) (L : ℝ) :
    Injective (collarMap δ L) := fun z z' h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h2' : z.2 = z'.2 := smul_right_injective ℂ (show (1 + δ) ≠ 0 by linarith) h2
  simp only [collarMap, h2'] at h1
  exact Prod.ext (smul_right_injective ℂ (Real.exp_pos _).ne' h1) h2'

/-- The derivative of the parametrised torus at `(1, 1)`. -/
theorem hasFDerivAt_eastBranch_zero :
    HasFDerivAt (fun w => eastBranch w 0)
      ((((π : ℝ) • Complex.imCLM).smulRight Complex.I).prod
        (Complex.reCLM.smulRight Complex.I)) 0 := by
  have hn : ∀ c : ℂ → ℝ, DifferentiableAt ℝ c 0 → c 0 = 1 → ∀ g : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w : ℂ => (c w : ℝ) • g w) g 0 := fun c hc hc0 g => by
    have h := hc.hasFDerivAt.smul (g.hasFDerivAt (x := (0 : ℂ)))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [hc0]
  have hsq : DifferentiableAt ℝ (fun w : ℂ => (√(1 + Complex.normSq w))⁻¹) 0 := by
    have hd : DifferentiableAt ℝ (fun w : ℂ => 1 + Complex.normSq w) 0 := by
      simp only [Complex.normSq_apply]
      exact (((Complex.reCLM.differentiableAt.mul Complex.reCLM.differentiableAt)).add
        (Complex.imCLM.differentiableAt.mul Complex.imCLM.differentiableAt)).const_add 1
    exact (hd.sqrt (by simp)).inv (by simp)
  have hθ := hn _ hsq (by simp) (((π : ℝ) • Complex.imCLM).smulRight Complex.I)
  have h1 : HasFDerivAt (fun w => (eastBranch w 0).1)
      (((π : ℝ) • Complex.imCLM).smulRight Complex.I) 0 := by
    have h := hθ.cexp
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    · simp only [eastBranch]
      congr 1
      simp [div_eq_inv_mul]
      ring
    · simp
  have h2 : HasFDerivAt (fun w => (eastBranch w 0).2) (Complex.reCLM.smulRight Complex.I) 0 := by
    have hc : DifferentiableAt ℝ (fun w : ℂ => (√(1 + w.re ^ 2))⁻¹) 0 :=
      (((Complex.reCLM.differentiableAt.pow 2).const_add 1).sqrt (by simp)).inv (by simp)
    have hg := hn _ hc (by simp) (Complex.reCLM.smulRight Complex.I)
    have hone : HasFDerivAt (fun w : ℂ => (√(1 + w.re ^ 2))⁻¹ • (1 : ℂ)) (0 : ℂ →L[ℝ] ℂ) 0 := by
      have hmax : IsLocalMax (fun w : ℂ => (√(1 + w.re ^ 2))⁻¹) 0 :=
        Eventually.of_forall fun w => by
          simp only [Complex.zero_re, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            add_zero, Real.sqrt_one, inv_one]
          exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [sq_nonneg w.re]))
      have h0 := hc.hasFDerivAt.smul_const (1 : ℂ)
      rw [hmax.fderiv_eq_zero] at h0
      simpa using h0
    refine ((hone.add hg).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_fderiv
      (by simp)
    simp only [eastBranch]
    rw [show (0 : ℝ) ^ 2 * (1 + Complex.normSq w) + 1 + w.re ^ 2 = 1 + w.re ^ 2 by ring]
    refine Complex.ext ?_ ?_ <;> simp
  exact h1.prodMk h2

variable {X : ClosedFour} {S : Set X.carrier} {κ : Type}
  {F G : κ → SphereModel → X.carrier} {Φ : κ → ℂ × ℂ → X.carrier} {U N : κ → Set (ℂ × ℂ)}

/-- The open disc of a model is smooth and immersed. -/
theorem modelDisc_properties {Φ₀ : ℂ × ℂ → X.carrier} {F₀ G₀ : SphereModel → X.carrier}
    {U₀ N₀ : Set (ℂ × ℂ)} (h : IsFullModel S F₀ G₀ Φ₀ U₀ N₀) :
    ContMDiff (𝓡 2) (𝓡∂ 4) 1 (modelDisc Φ₀) ∧
      ∀ v, Injective (mfderiv (𝓡 2) (𝓡∂ 4) (modelDisc Φ₀) v) := by
  set g : EuclideanSpace ℝ (Fin 2) → ℂ × ℂ := fun v =>
    (discPoint (Complex.orthonormalBasisOneI.repr.symm v), 0) with hg
  have hgd : ContDiff ℝ ∞ g :=
    (contDiff_discPoint.comp Complex.orthonormalBasisOneI.repr.symm.contDiff).prodMk contDiff_const
  have hN : ∀ v, g v ∈ N₀ := fun v =>
    h.disc_subset ⟨whitneyInterior_subset (discPoint_mem _), rfl⟩
  have hΦ := fun v => h.isLocalDiffeomorphAt (g v) (hN v)
  refine ⟨fun v => ((hΦ v).contMDiffAt.comp v hgd.contMDiff.contMDiffAt).of_le (by simp),
    fun v => ?_⟩
  have hinj : Injective (fderiv ℝ g v) := by
    have hr := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.hasFDerivAt (x := v)
    have hd := (((contDiff_discPoint.differentiable (by simp)) _).hasFDerivAt.comp v hr).prodMk
      (hasFDerivAt_const (0 : ℂ) v)
    rw [show fderiv ℝ g v = _ from hd.fderiv]
    intro a b e
    exact Complex.orthonormalBasisOneI.repr.symm.injective
      (injective_fderiv_discPoint _ (congrArg Prod.fst e :))
  show Injective (mfderiv (𝓡 2) (𝓡∂ 4) (Φ₀ ∘ g) v)
  rw [mfderiv_comp v ((hΦ v).contMDiffAt.mdifferentiableAt (by simp))
    (hgd.differentiable (by simp) v).mdifferentiableAt, mfderiv_eq_fderiv]
  exact ((hΦ v).mfderivToContinuousLinearEquiv (by simp)).injective.comp hinj

/-- **The disc crosses the thin torus transversely.** -/
theorem surjective_sumDeriv_east {e : ℂ × ℂ → X.carrier}
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e)
    {f : EuclideanSpace ℝ (Fin 2) → X.carrier} (hf : ContMDiff (𝓡 2) (𝓡∂ 4) 1 f)
    {v : EuclideanSpace ℝ (Fin 2)} (hfi : Injective (mfderiv (𝓡 2) (𝓡∂ 4) f v))
    (hinc : ∀ u z, f u = e z → z.1.im = 0 ∧ z.2.im = 0) {s b : ℝ} (hs : s ≠ 0) (hb : b ≠ 0)
    {Γ : ℂ × ℂ → X.carrier}
    (hΓ : (fun w => Γ (eastBranch w 0)) =ᶠ[𝓝 0]
      fun w => e (s • (eastBranch w 0).1, b • (eastBranch w 0).2))
    (hv : f v = eastMap Γ 0) :
    Surjective (sumDeriv (𝓡 2) 𝓘(ℝ, ℂ) (𝓡∂ 4) f (eastMap Γ) v 0) := by
  set β : ℂ → ℂ × ℂ := fun w => (s • (eastBranch w 0).1, b • (eastBranch w 0).2) with hβ
  set T : ℂ →L[ℝ] ℂ × ℂ := (s • ((π : ℝ) • Complex.imCLM).smulRight Complex.I).prod
    (b • Complex.reCLM.smulRight Complex.I) with hT
  have hβd : HasFDerivAt β T 0 :=
    (hasFDerivAt_eastBranch_zero.fst.const_smul s).prodMk
      (hasFDerivAt_eastBranch_zero.snd.const_smul b)
  have hv' : f v = e (β 0) := hv.trans hΓ.self_of_nhds
  obtain ⟨φ, hzφ, hφ⟩ := he (β 0)
  have hfv : f v ∈ φ.target := by
    rw [hv', hφ hzφ]; exact φ.toPartialEquiv.map_source hzφ
  set γ : EuclideanSpace ℝ (Fin 2) → ℂ × ℂ := fun u => φ.symm (f u) with hγ
  have hev : ∀ᶠ u in 𝓝 v, f u ∈ φ.target :=
    hf.continuous.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds hfv)
  have hfe : f =ᶠ[𝓝 v] e ∘ γ := hev.mono fun u hu => by
    exact (φ.toPartialEquiv.right_inv hu).symm.trans (hφ (φ.toPartialEquiv.map_target hu)).symm
  have hγd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ × ℂ) γ v :=
    ((φ.symm.mdifferentiableAt (by simp) hfv)).comp v
      (hf.mdifferentiableAt one_ne_zero)
  have hγ0 : γ v = β 0 := by
    show φ.symm (f v) = β 0
    rw [hv', hφ hzφ]
    exact φ.toPartialEquiv.left_inv hzφ
  have hγf := mdifferentiableAt_iff_differentiableAt.1 hγd
  have hreal : ∀ u, (fderiv ℝ γ v u).1.im = 0 ∧ (fderiv ℝ γ v u).2.im = 0 := by
    have h0 : ∀ g : ℂ × ℂ →L[ℝ] ℝ, (∀ᶠ u in 𝓝 v, g (γ u) = 0) → ∀ u, g (fderiv ℝ γ v u) = 0 := by
      intro g hg u
      have h1 := (g.hasFDerivAt.comp v hγf.hasFDerivAt).congr_of_eventuallyEq
        (hg.mono fun w hw => hw.symm)
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L u)
        (h1.unique (hasFDerivAt_const (0 : ℝ) v))
    have hz : ∀ᶠ u in 𝓝 v, (γ u).1.im = 0 ∧ (γ u).2.im = 0 :=
      hfe.mono fun u hu => hinc u _ hu
    exact fun u => ⟨h0 (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
        (hz.mono fun _ h => h.1) u,
      h0 (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (hz.mono fun _ h => h.2) u⟩
  -- the sum of the differentials
  set D : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) e (β 0) with hD
  have hDi : Injective D := ((he (β 0)).mfderivToContinuousLinearEquiv (by simp)).injective
  have hdf : ∀ u, mfderiv (𝓡 2) (𝓡∂ 4) f v u = D (fderiv ℝ γ v u) := fun u => by
    rw [hfe.mfderiv_eq, mfderiv_comp v ((he _).contMDiffAt.mdifferentiableAt (by simp)) hγd,
      mfderiv_eq_fderiv, hγ0]
    rfl
  have hdg : ∀ w, mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) (eastMap Γ) 0 w = D (T w) := fun w => by
    rw [show eastMap Γ = fun w => Γ (eastBranch w 0) from rfl, hΓ.mfderiv_eq,
      show (fun w => e (s • (eastBranch w 0).1, b • (eastBranch w 0).2)) = e ∘ β from rfl,
      mfderiv_comp (0 : ℂ) ((he _).contMDiffAt.mdifferentiableAt (by simp))
        hβd.hasMFDerivAt.mdifferentiableAt, hβd.hasMFDerivAt.mfderiv]
    rfl
  have hinj : Injective (sumDeriv (𝓡 2) 𝓘(ℝ, ℂ) (𝓡∂ 4) f (eastMap Γ) v 0) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨u, w⟩ hp
    have hp' : D (fderiv ℝ γ v u + T w) = 0 :=
      ((map_add D _ _).trans (congrArg₂ (· + ·) (hdf u).symm (hdg w).symm)).trans hp
    have h0 := hDi (hp'.trans (map_zero D).symm)
    obtain ⟨hr1, hr2⟩ := hreal u
    have e1 := congrArg (fun z : ℂ × ℂ => z.1.im) h0
    have e2 := congrArg (fun z : ℂ × ℂ => z.2.im) h0
    simp [T, hr1, hr2, hs, hb, Real.pi_ne_zero] at e1 e2
    have hw : w = 0 := Complex.ext e2 e1
    subst hw
    rw [map_zero, add_zero] at h0
    have hu : mfderiv (𝓡 2) (𝓡∂ 4) f v u = mfderiv (𝓡 2) (𝓡∂ 4) f v 0 := by
      rw [map_zero]
      exact (hdf u).trans (by rw [h0]; exact map_zero D)
    rw [hfi hu]
    rfl
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by
      show finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 4))
      simp [Complex.finrank_real_complex])).1 hinj

/-- **A height avoided by the meridian discs.** -/
private theorem exists_thin {e : ℂ × ℂ → X.carrier}
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e) (hmem : ∀ z, e z ∈ S ↔ z.1 ≠ 0 ∧ z.2 ≠ 0)
    {C : Set X.carrier} (hC : IsCompact C) (hCS : C ⊆ S) :
    ∃ η, 0 < η ∧ η < 1 ∧ ∀ z : ℂ × ℂ, ‖z.1‖ ≤ η → ‖z.2‖ ≤ 2 → e z ∉ C := by
  set P := (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 2) ∩ e ⁻¹' C with hP
  have hPc : IsCompact P := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_closedBall (0 : ℂ) 2)).inter_right (hC.isClosed.preimage he.contMDiff.continuous)
  obtain ⟨η, hη, hηP⟩ : ∃ η, 0 < η ∧ ∀ z ∈ P, η < ‖z.1‖ := by
    rcases P.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z, hz, hmin⟩ := hPc.exists_isMinOn h
        (f := fun z : ℂ × ℂ => ‖z.1‖) (by fun_prop)
      have hz0 : 0 < ‖z.1‖ := norm_pos_iff.2 ((hmem z).1 (hCS hz.2)).1
      exact ⟨‖z.1‖ / 2, by linarith, fun w hw =>
        lt_of_lt_of_le (half_lt_self hz0) (hmin hw)⟩
  refine ⟨min η (1 / 2), lt_min hη (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun z h1 h2 hz => ?_⟩
  have h := hηP z ⟨⟨mem_closedBall_zero_iff.2 (h1.trans ((min_le_right _ _).trans (by norm_num))),
    mem_closedBall_zero_iff.2 h2⟩, hz⟩
  exact absurd (h1.trans (min_le_left _ _)) (not_le.2 h)

/-- A collar about the meridian in an open set. -/
private theorem exists_collar {W : Set (ℂ × ℂ)} (hW : IsOpen W)
    (hθ : ∀ θ : Circle, ((-1 : ℂ), (θ : ℂ)) ∈ W) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∀ q : ℂ, |‖q‖ - 1| ≤ δ → ((-1 : ℂ), q) ∈ W := by
  set V : Set ℂ := (fun q : ℂ => ((-1 : ℂ), q)) ⁻¹' W
  have hV : IsOpen V := hW.preimage (by fun_prop)
  have hc : IsCompact ((closedBall (0 : ℂ) 2) \ V) := (isCompact_closedBall (0 : ℂ) 2).diff hV
  obtain ⟨δ, hδ, hP⟩ : ∃ δ > 0, ∀ q ∈ closedBall (0 : ℂ) 2 \ V, δ < |‖q‖ - 1| := by
    rcases (closedBall (0 : ℂ) 2 \ V).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨q, hq, hmin⟩ := hc.exists_isMinOn h (f := fun q : ℂ => |‖q‖ - 1|) (by fun_prop)
      have hq0 : 0 < |‖q‖ - 1| := by
        refine abs_pos.2 fun h0 => hq.2 ?_
        exact hθ (⟨q, mem_sphere_zero_iff_norm.2 (sub_eq_zero.1 h0)⟩ : Submonoid.unitSphere ℂ)
      exact ⟨|‖q‖ - 1| / 2, by linarith, fun w hw => lt_of_lt_of_le (half_lt_self hq0) (hmin hw)⟩
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun q hq => ?_⟩
  by_contra hqV
  have h2 : ‖q‖ ≤ 2 := by linarith [(abs_le.1 (hq.trans (min_le_right _ _))).2]
  exact (hP q ⟨mem_closedBall_zero_iff.2 h2, hqV⟩).not_ge (hq.trans (min_le_left _ _))

/-- The capped torus of one corner. -/
private def cornerTorus (e E : ℂ × ℂ → X.carrier) (δ L : ℝ) : ℂ × ℂ → X.carrier :=
  capGlue ((1 + δ / 4) / (1 + δ)) (E ∘ collarMap δ 0) (e ∘ collarMap δ L)

/-- **The capped torus of one corner**: where it is a local diffeomorphism, into the set, and
where it reads the corner coordinates near their axis. -/
private theorem cornerTorus_properties {e E : ℂ × ℂ → X.carrier}
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ e) (hmem : ∀ z, e z ∈ S ↔ z.1 ≠ 0 ∧ z.2 ≠ 0)
    (hE : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ E) (hES : range E ⊆ S)
    {W : Set (ℂ × ℂ)} (hW : IsOpen W) (hEW : EqOn E e W) {δ : ℝ} (hδ : 0 < δ)
    (hδW : ∀ q : ℂ, |‖q‖ - 1| ≤ δ → ((-1 : ℂ), q) ∈ W) (L : ℝ) :
    (∀ w ∈ cappedTorus,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (cornerTorus e E δ L) w) ∧
    MapsTo (cornerTorus e E δ L) cappedTorus S := by
  have hb : 0 < 1 + δ := by linarith
  set ρ := (1 + δ / 4) / (1 + δ) with hρ
  have hρ1 : ρ < 1 := (div_lt_one hb).2 (by linarith)
  set WT : Set (ℂ × ℂ) := {z | ‖(1 + δ) • z.2‖ < 1 + δ / 2} ∩ collarMap δ 0 ⁻¹' W
  have hWT : IsOpen WT := (isOpen_lt ((continuous_snd.const_smul (1 + δ)).norm) continuous_const).inter
    (hW.preimage (isLocalDiffeomorph_collarMap hδ 0).contMDiff.continuous)
  have heq : EqOn (E ∘ collarMap δ 0) (e ∘ collarMap δ L) WT := fun z ⟨hz, hzW⟩ => by
    have hcut : collarCut δ ((1 + δ) • z.2) = 0 := by
      refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by nlinarith))
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [show ‖(1 + δ) • z.2‖ < 1 + δ / 2 from hz, norm_nonneg ((1 + δ) • z.2)]
    show E (collarMap δ 0 z) = e (collarMap δ L z)
    rw [hEW hzW]
    simp only [collarMap, hcut]
    simp
  refine ⟨fun w hw => isLocalDiffeomorphAt_capGlue hρ1 hWT heq (fun q hq => ?_)
    (fun z => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_collarMap hδ L z) (he _))
    (fun z => IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_collarMap hδ 0 z) (hE _)) hw,
    fun w hw => ?_⟩
  · have hn : ‖(1 + δ) • q‖ = 1 + δ / 4 := by
      rw [norm_smul, Real.norm_of_nonneg hb.le, hq, hρ]
      field_simp
    refine ⟨show ‖(1 + δ) • q‖ < 1 + δ / 2 by linarith, ?_⟩
    show collarMap δ 0 (-1, q) ∈ W
    simp only [collarMap, neg_zero, zero_mul, Real.exp_zero, one_smul]
    refine hδW _ ?_
    rw [hn, abs_of_pos (by linarith)]
    linarith
  · show capGlue ρ (E ∘ collarMap δ 0) (e ∘ collarMap δ L) w ∈ S
    by_cases h : ‖w.2‖ < ρ
    · rw [capGlue, if_pos h]
      exact hES (mem_range_self _)
    · rw [capGlue, if_neg h]
      refine (hmem _).2 ⟨smul_ne_zero (Real.exp_pos _).ne' ?_, smul_ne_zero hb.ne' ?_⟩
      · rcases hw with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact fun h0 => by simp [h0] at h1
        · rw [show w.1 = -1 from h1]; norm_num
      · intro h0
        rw [h0, norm_zero] at h
        exact h (div_pos (by linarith) hb)

/-- A radius beyond which the caps are thin. -/
private theorem exists_thinRadius [Finite κ] {δ : κ → ℝ} (hδ : ∀ k, 0 < δ k) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ (∀ k, (1 + δ k / 4) / (1 + δ k) ≤ ρ) ∧
      ∀ k (q : ℂ), ρ ≤ ‖q‖ → ‖q‖ ≤ 1 → 1 / 2 ≤ collarCut (δ k) ((1 + δ k) • q) := by
  have hb : ∀ k, 0 < 1 + δ k := fun k => by linarith [hδ k]
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r ∧ r < 1 ∧ ∀ k, (1 + δ k / 4) / (1 + δ k) ≤ r ∧
      1 / 2 < collarCut (δ k) ((1 + δ k) • ((r : ℝ) : ℂ)) := by
    refine Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds one_pos))
      (Filter.Eventually.and self_mem_nhdsWithin (eventually_all.2 fun k => ?_))
    have hlt : (1 + δ k / 4) / (1 + δ k) < 1 := (div_lt_one (hb k)).2 (by linarith [hδ k])
    refine Filter.Eventually.and (nhdsWithin_le_nhds (Ici_mem_nhds hlt)) (nhdsWithin_le_nhds ?_)
    have hc : ContinuousAt (fun r : ℝ => collarCut (δ k) ((1 + δ k) • ((r : ℝ) : ℂ))) 1 :=
      ((contDiff_collarCut (δ k)).continuous.comp
        (Complex.continuous_ofReal.const_smul (1 + δ k))).continuousAt
    refine hc.eventually_const_lt (show (1 : ℝ) / 2 < _ from ?_)
    show (1 : ℝ) / 2 < collarCut (δ k) ((1 + δ k) • ((1 : ℝ) : ℂ))
    rw [Complex.ofReal_one, collarCut, Real.smoothTransition.one_of_one_le ?_]
    · norm_num
    rw [Complex.real_smul, mul_one, Complex.normSq_ofReal, one_le_div (by nlinarith [hδ k])]
    nlinarith
  obtain ⟨r, hr0, hr1, hr⟩ := hev.exists
  refine ⟨r, hr0, hr1, fun k => (hr k).1, fun k q hq hq1 => (hr k).2.le.trans ?_⟩
  refine Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right ?_ _)
    (by nlinarith [hδ k]))
  simp only [Complex.normSq_eq_norm_sq, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg (hb k).le]
  have := hb k
  gcongr

/-- **Capped tori at the corners.** -/
theorem exists_cappedTori [Finite κ] (hS : IsOpen S) [SimplyConnectedSpace ↥S]
    (hΦ : ∀ k, IsFullModel S (F k) (G k) (Φ k) (U k) (N k))
    (hdisj : Pairwise (Disjoint on fun k => Φ k '' U k))
    (hgood : ∀ k, ∀ z ∈ U k, z ∈ sheet' → z ∉ sheet →
      IsSpinOn X.orientation S → IsSpinNear X S (Φ k z)) :
    ∃ (Γ : κ → ℂ × ℂ → X.carrier) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
      IsCappedSystem (fun l => modelDisc (Φ l)) Γ ρ ∧ (∀ k, MapsTo (Γ k) cappedTorus S) ∧
      (∀ k, ∃! v, modelDisc (Φ k) v = Γ k (1, 1)) ∧
      ∀ k l v, modelDisc (Φ l) v = Γ k (1, 1) → l = k := by
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨e, he, hei, hmem, hsp, hedisj, hinc, huniq⟩ := exists_cornerCharts hΦ hdisj hgood
  choose E W hE hEi hES hW hθ hEW using fun k =>
    exists_meridianDisc hS (he k) (hei k) (hmem k) (hsp k)
  choose δ hδ hδ1 hδW using fun k => exists_collar (hW k) (hθ k)
  set C : Set X.carrier := ⋃ k, E k '' ({(-1 : ℂ)} ×ˢ closedBall (0 : ℂ) 2) with hC
  have hCc : IsCompact C := isCompact_iUnion fun k =>
    (isCompact_singleton.prod (isCompact_closedBall _ _)).image (hE k).contMDiff.continuous
  have hCS : C ⊆ S := iUnion_subset fun k => (image_subset_range _ _).trans (hES k)
  choose η hη hη1 hηC using fun k => exists_thin (he k) (hmem k) hCc hCS
  set L : κ → ℝ := fun k => -2 * Real.log (η k) with hL
  set Γ : κ → ℂ × ℂ → X.carrier := fun k => cornerTorus (e k) (E k) (δ k) (L k) with hΓ
  have hb : ∀ k, 0 < 1 + δ k := fun k => by linarith [hδ k]
  obtain ⟨ρ, hρ0, hρ1, hρg, hρχ⟩ := exists_thinRadius hδ
  have hprop := fun k => cornerTorus_properties (he k) (hmem k) (hE k) (hES k) (hW k) (hEW k)
    (hδ k) (hδW k) (L k)
  -- the parts of a capped torus
  have hcap : ∀ k (w : ℂ × ℂ), ‖w.2‖ < (1 + δ k / 4) / (1 + δ k) → w.1 = -1 →
      Γ k w ∈ C := fun k w h h1 => by
    refine mem_iUnion.2 ⟨k, ⟨collarMap (δ k) 0 w, ⟨?_, ?_⟩, (if_pos h).symm⟩⟩
    · simp [collarMap, h1]
    · rw [mem_closedBall_zero_iff]
      show ‖(1 + δ k) • w.2‖ ≤ 2
      rw [norm_smul, Real.norm_of_nonneg (hb k).le]
      rw [lt_div_iff₀ (hb k)] at h
      nlinarith [hδ1 k]
  have hout : ∀ k (w : ℂ × ℂ), (1 + δ k / 4) / (1 + δ k) ≤ ‖w.2‖ →
      Γ k w = e k (collarMap (δ k) (L k) w) := fun k w h => if_neg (not_lt.2 h)
  have hthin : ∀ k, ∀ w ∈ cappedTorus, ¬(w.1 = -1 ∧ ‖w.2‖ < ρ) →
      (1 + δ k / 4) / (1 + δ k) ≤ ‖w.2‖ ∧ ‖(collarMap (δ k) (L k) w).1‖ ≤ η k ∧
        ‖(collarMap (δ k) (L k) w).2‖ ≤ 2 := fun k w hw hout' => by
    have hn : ‖w.1‖ = 1 ∧ ρ ≤ ‖w.2‖ ∧ ‖w.2‖ ≤ 1 := by
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [mem_sphere_zero_iff_norm] at h1 h2
        exact ⟨h1, h2 ▸ hρ1.le, h2.le⟩
      · exact ⟨by simp [show w.1 = -1 from h1], not_lt.1 fun h => hout' ⟨h1, h⟩,
          mem_closedBall_zero_iff.1 h2⟩
    refine ⟨(hρg k).trans hn.2.1, ?_, ?_⟩
    · show ‖Real.exp (-L k * collarCut (δ k) ((1 + δ k) • w.2)) • w.1‖ ≤ η k
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hn.1, mul_one,
        ← Real.le_log_iff_exp_le (hη k)]
      have := Real.log_neg (hη k) (hη1 k)
      simp only [hL]
      nlinarith [hρχ k w.2 hn.2.1 hn.2.2]
    · show ‖(1 + δ k) • w.2‖ ≤ 2
      rw [norm_smul, Real.norm_of_nonneg (hb k).le]
      nlinarith [norm_nonneg w.2, hn.2.2, hδ1 k, hb k]
  have hone : ∀ k, Γ k (1, 1) = e k ((Real.exp (-L k) : ℝ), ((1 + δ k : ℝ) : ℂ)) := fun k => by
    rw [hout k (1, 1) (by simpa using ((div_lt_one (hb k)).2 (by linarith [hδ k])).le)]
    have h1 : collarCut (δ k) ((1 + δ k) • (1 : ℂ)) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [Complex.real_smul, mul_one, Complex.normSq_ofReal, one_le_div (by nlinarith [hδ k])]
      nlinarith
    simp only [collarMap, h1]
    simp [Complex.real_smul]
  have hsd := fun l => modelDisc_properties (hΦ l)
  refine ⟨Γ, ρ, hρ0, hρ1, ⟨fun k => (hprop k).1, ?_, fun l => (hsd l).1, ?_, ?_⟩,
    fun k => (hprop k).2, fun k => ?_, fun k l v h => (hinc k l v _ (h.trans (hone k))).1⟩
  · -- meetings
    have key : ∀ k l, ∀ w ∈ cappedTorus, ∀ w' ∈ cappedTorus, ¬(w.1 = -1 ∧ ‖w.2‖ < ρ) →
        Γ k w = Γ l w' → k = l ∧ w = w' := fun k l w hw w' hw' hno heq => by
      obtain ⟨hg, h1, h2⟩ := hthin k w hw hno
      rw [hout k w hg] at heq
      by_cases hin : ‖w'.2‖ < (1 + δ l / 4) / (1 + δ l)
      · have h' : w'.1 = -1 := by
          rcases hw' with ⟨-, h'⟩ | ⟨h', -⟩
          · rw [mem_sphere_zero_iff_norm] at h'
            linarith [(div_lt_one (hb l)).2 (by linarith [hδ l] : 1 + δ l / 4 < 1 + δ l)]
          · exact h'
        exact absurd (heq ▸ hcap l w' hin h') (hηC k _ h1 h2)
      · rw [hout l w' (not_lt.1 hin)] at heq
        have hkl : k = l := by
          by_contra hkl
          exact disjoint_left.1 (hedisj hkl) ⟨_, rfl⟩ ⟨_, heq.symm⟩
        subst hkl
        exact ⟨rfl, injective_collarMap (hδ k) (L k) (hei k heq)⟩
    intro k l w hw w' hw' heq
    by_cases h : w.1 = -1 ∧ ‖w.2‖ < ρ
    · by_cases h' : w'.1 = -1 ∧ ‖w'.2‖ < ρ
      · exact Or.inr ⟨h, h'⟩
      · obtain ⟨h1, h2⟩ := key l k w' hw' w hw h' heq.symm
        exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inl (key k l w hw w' hw' h heq)
  · -- meetings with the discs
    intro k l a w hw heq
    by_cases hno : w.1 = -1 ∧ ‖w.2‖ < ρ
    · exact Or.inr hno
    refine Or.inl ?_
    obtain ⟨hg, -, -⟩ := hthin k w hw hno
    rw [hout k w hg] at heq
    obtain ⟨-, ⟨h1, h1'⟩, h2, h2'⟩ := hinc k l a _ heq
    simp only [collarMap, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      mul_pos_iff_of_pos_left (Real.exp_pos _), mul_pos_iff_of_pos_left (hb k), mul_eq_zero,
      (Real.exp_pos _).ne', (hb k).ne', false_or] at h1 h1' h2 h2'
    have hu : ∀ u : ℂ, ‖u‖ = 1 → 0 < u.re → u.im = 0 → u = 1 := fun u hu hre him => by
      have hre1 : u.re = 1 := by
        have hh := Complex.sq_norm u
        rw [Complex.normSq_apply, him, hu] at hh
        nlinarith
      exact Complex.ext hre1 him
    rcases hw with ⟨ha, hb'⟩ | ⟨ha, -⟩
    · exact Prod.ext (hu _ (mem_sphere_zero_iff_norm.1 ha) h1 h1')
        (hu _ (mem_sphere_zero_iff_norm.1 hb') h2 h2')
    · rw [show w.1 = -1 from ha] at h1
      norm_num at h1
  · -- transversality at the point over `(1, 1)`
    intro k l a heq
    have h0 : eastBranch 0 0 = ((1 : ℂ), (1 : ℂ)) := by simp [eastBranch, Complex.ext_iff]
    have heq' : modelDisc (Φ l) a = e k ((Real.exp (-L k) : ℝ), ((1 + δ k : ℝ) : ℂ)) := by
      rw [← hone k, ← h0]; exact heq
    obtain ⟨hlk, -⟩ := hinc k l a _ heq'
    subst hlk
    refine surjective_sumDeriv_east (he l) (hsd l).1 ((hsd l).2 a)
      (fun u z hz => ⟨(hinc l l u z hz).2.1.2, (hinc l l u z hz).2.2.2⟩)
      (Real.exp_pos (-L l)).ne' (hb l).ne' (Eventually.of_forall fun w => ?_) heq
    have hw := (eastBranch_zero_mem w).2
    rw [mem_sphere_zero_iff_norm] at hw
    have h1 : collarCut (δ l) ((1 + δ l) • (eastBranch w 0).2) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [Complex.normSq_eq_norm_sq, norm_smul, Real.norm_of_nonneg (hb l).le, hw, mul_one,
        one_le_div (by nlinarith [hδ l])]
    show Γ l (eastBranch w 0) = _
    rw [hout l _ (by rw [hw]; exact ((div_lt_one (hb l)).2 (by linarith [hδ l])).le)]
    simp only [collarMap, h1, mul_one]
  · simp only [hone]
    exact huniq k _ _ (Real.exp_pos _) (hb k)

end SimplyConnectedFour
