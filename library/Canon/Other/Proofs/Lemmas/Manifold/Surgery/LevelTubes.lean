import Canon.Other.Proofs.Lemmas.Analysis.FibreLevel
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Tubes about a link on regular levels of a function

Where each component of a link lies on a regular level of a function, the velocity crossed with
the gradient frames it along the level, and there are tubes with these framings that meet the
level in their real lines, the half planes of their discs lying on the two sides of it.

## Main definitions

* `Canon.gradientFrame`: the velocity crossed with the gradient.

## Main results

* `Canon.isFraming_gradientFrame`
* `Canon.Link.exists_levelTubes`
-/

noncomputable section

open Set Filter Topology Real InnerProductSpace
open scoped ContDiff Gradient

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The velocity of a curve crossed with the gradient of a function. -/
def gradientFrame (F : E → ℝ) (γ : ℝ → E) (t : ℝ) : E := normalVector (deriv γ t) (∇ F (γ t))

theorem inner_normalVector_left (a b : E) : ⟪a, normalVector a b⟫_ℝ = 0 := by
  simp [normalVector, cross_apply, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem inner_normalVector_right (a b : E) : ⟪b, normalVector a b⟫_ℝ = 0 := by
  simp [normalVector, cross_apply, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem inner_normalVector_normalVector (a b : E) :
    ⟪b, normalVector a (normalVector a b)⟫_ℝ = ⟪a, b⟫_ℝ ^ 2 - ⟪a, a⟫_ℝ * ⟪b, b⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three]
  simp [normalVector, cross_apply]
  ring

variable {F : E → ℝ} {U : Set E} {γ : ℝ → E} {c : ℝ}

theorem inner_deriv_gradient (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (h : ContDiff ℝ ∞ γ)
    (hγU : ∀ t, γ t ∈ U) (hc : ∀ t, F (γ t) = c) (t : ℝ) : ⟪deriv γ t, ∇ F (γ t)⟫_ℝ = 0 := by
  have h₁ : HasDerivAt (F ∘ γ) (fderiv ℝ F (γ t) (deriv γ t)) t :=
    ((hF.contDiffAt (hU.mem_nhds (hγU t))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t (h.differentiable (by simp) t).hasDerivAt
  rw [real_inner_comm, inner_gradient_left]
  exact h₁.unique (by rw [show F ∘ γ = fun _ => c from funext hc]; exact hasDerivAt_const t c)

theorem gradient_ne_zero_of_fderiv {x : E} (h : fderiv ℝ F x ≠ 0) : ∇ F x ≠ 0 := by
  simpa [gradient] using h

/-- The velocity crossed with the gradient frames a curve on a regular level. -/
theorem isFraming_gradientFrame (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (h : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ 1) (hγ : ∀ t, deriv γ t ≠ 0) (hγU : ∀ t, γ t ∈ U)
    (hc : ∀ t, F (γ t) = c) (hdF : ∀ t, fderiv ℝ F (γ t) ≠ 0) :
    IsFraming γ (gradientFrame F γ) where
  smooth := by
    have hg : ContDiff ℝ ∞ fun t => ∇ F (γ t) := by
      have hd : ContDiff ℝ ∞ fun t => fderiv ℝ F (γ t) := contDiff_iff_contDiffAt.2 fun t =>
        ((hF.contDiffAt (hU.mem_nhds (hγU t))).fderiv_right (by simp)).comp t h.contDiffAt
      exact (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hd
    exact contDiff_normalVector h hg
  periodic t := by
    have hd : deriv γ (t + 1) = deriv γ t := by
      rw [← deriv_comp_add_const, show (fun x => γ (x + 1)) = γ from funext hper]
    rw [gradientFrame, gradientFrame, hd, hper]
  ne_smul_deriv t a ha := by
    have h₁ := inner_normalVector_left (deriv γ t) (∇ F (γ t))
    rw [← gradientFrame, ha, inner_smul_right, mul_eq_zero,
      or_iff_left (real_inner_self_eq_norm_sq (deriv γ t) ▸ by simpa using hγ t)] at h₁
    rw [h₁, zero_smul] at ha
    have h₂ : ∀ b : ℝ, ∇ F (γ t) ≠ b • deriv γ t := fun b hb => by
      have h₃ := inner_deriv_gradient hF hU h hγU hc t
      rw [hb, inner_smul_right, mul_eq_zero] at h₃
      rcases h₃ with h₃ | h₃
      · exact gradient_ne_zero_of_fderiv (hdF t) (by rw [hb, h₃, zero_smul])
      · exact hγ t (inner_self_eq_zero.1 h₃)
    exact one_ne_zero (frame_independent (hγ t) h₂ (a := 0) (b := 0) (c := 1)
      (by simpa [gradientFrame] using ha)).2.2

/-- The derivative of the framed coordinates at the curve on a vector across it. -/
theorem fderiv_tubeCoordinates_apply {v : ℝ → E} (h : ContDiff ℝ ∞ γ) (hv : ContDiff ℝ ∞ v)
    (t : ℝ) (z : ℂ) : fderiv ℝ (tubeCoordinates γ v) (t, 0) (0, z) =
      z.re • v t + z.im • normalVector (deriv γ t) (v t) := by
  rw [(hasStrictFDerivAt_tubeCoordinates h hv t).hasFDerivAt.fderiv]
  simp

/-- **Tubes from a level function.** -/
theorem Link.exists_levelTubes (L : Link) (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (hLU : ∀ i t, L.curve i t ∈ U) {c : Fin L.numComponents → ℝ}
    (hc : ∀ i t, F (L.curve i t) = c i) (hdF : ∀ i t, fderiv ℝ F (L.curve i t) ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ (hW : ∀ i, IsFraming (L.curve i) (gradientFrame F (L.curve i)))
      (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)),
      L.HasTubeFramings τ
          (⟨L, fun i => gradientFrame F (L.curve i), hW⟩ : SpatialFramedLink).framingNumber ∧
        (∀ i p, τ i p ∈ U ∧ |F (τ i p) - c i| < η) ∧
        (∀ i p, F (τ i p) ≤ c i ↔ p.2.im ≤ 0) ∧ (∀ i p, c i ≤ F (τ i p) ↔ 0 ≤ p.2.im) ∧
        ∀ i, ∃ s > (0 : ℝ), ∀ t, Link.tubeVector τ i t = s • gradientFrame F (L.curve i) t := by
  have hW := fun i => isFraming_gradientFrame hF hU (L.smooth i) (L.periodic i) (L.deriv_ne_zero i)
    (hLU i) (hc i) (hdF i)
  set G := fun i => tubeCoordinates (L.curve i) (gradientFrame F (L.curve i)) with hG
  have hGs : ∀ i, ContDiff ℝ ∞ (G i) := fun i =>
    contDiff_tubeCoordinates (L.smooth i) (hW i).smooth
  set H := fun i p => F (G i p) - c i with hH
  have hG0 : ∀ i (t : ℝ), G i (t, 0) = L.curve i t := fun i t => by simp [hG, tubeCoordinates]
  have hGper : ∀ i (m : ℤ) (p : ℝ × ℂ), G i (p.1 + m, p.2) = G i p := by
    intro i m p
    have h : ∀ z, Function.Periodic (fun t => G i (t, z)) 1 := fun z t => by
      have hd : deriv (L.curve i) (t + 1) = deriv (L.curve i) t := by
        rw [← deriv_comp_add_const, show (fun x => L.curve i (x + 1)) = L.curve i from
          funext (L.periodic i)]
      simp [hG, tubeCoordinates, L.periodic i t, (hW i).periodic t, hd]
    simpa using (h p.2).int_mul m p.1
  have hA : ∀ i, ∃ ε > (0 : ℝ), ∀ p : ℝ × ℂ, p.2 ∈ Metric.ball 0 ε →
      G i p ∈ U ∧ fderiv ℝ (H i) p (0, Complex.I) ≠ 0 := by
    intro i
    have hO : IsOpen (G i ⁻¹' U) := hU.preimage (hGs i).continuous
    have hHs : ContDiffOn ℝ ∞ (H i) (G i ⁻¹' U) :=
      (hF.comp (hGs i).contDiffOn fun p hp => hp).sub contDiffOn_const
    refine exists_ball_subset_of_periodic (A := {p | G i p ∈ U ∧
        fderiv ℝ (H i) p (0, Complex.I) ≠ 0}) ?_ ?_ ?_
    · exact ((hHs.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply
        continuousOn_const).isOpen_inter_preimage hO isOpen_compl_singleton
    · intro m t z hz
      refine ⟨(hGper i m (t, z)).symm ▸ hz.1, ?_⟩
      have e : (fun q : ℝ × ℂ => H i (q + ((m : ℝ), 0))) = H i := funext fun q => by
        have hq : q + ((m : ℝ), 0) = (q.1 + m, q.2) := by ext <;> simp
        simp [hH, hq, hGper]
      have := fderiv_comp_add_right (𝕜 := ℝ) (f := H i) ((m : ℝ), (0 : ℂ)) (x := (t, z))
      rw [e, Prod.mk_add_mk, add_zero] at this
      rw [← this]
      exact hz.2
    · intro t
      have hmem : G i (t, 0) ∈ U := (hG0 i t).symm ▸ hLU i t
      have hd : HasFDerivAt (H i) ((fderiv ℝ F (G i (t, 0))).comp (fderiv ℝ (G i) (t, 0))) (t, 0) :=
        (((hF.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt.comp _
          ((hGs i).differentiable (by simp) _).hasFDerivAt).sub_const _
      refine ⟨hmem, ?_⟩
      rw [hd.fderiv, ContinuousLinearMap.comp_apply, hG,
        fderiv_tubeCoordinates_apply (L.smooth i) (hW i).smooth, ← hG, hG0, Complex.I_re,
        Complex.I_im, zero_smul, one_smul, zero_add, ← inner_gradient_left, gradientFrame,
        inner_normalVector_normalVector, inner_deriv_gradient hF hU (L.smooth i) (hLU i) (hc i)]
      simp [gradient_ne_zero_of_fderiv (hdF i t), L.deriv_ne_zero i t]
  choose ε hε hεA using hA
  obtain ⟨ε₀, hε₀, hε₀le⟩ : ∃ ε₀ > (0 : ℝ), ∀ i, ε₀ ≤ ε i :=
    ⟨(insert 1 (Finset.univ.image ε)).min' (Finset.insert_nonempty _ _), by
      rw [gt_iff_lt, Finset.lt_min'_iff]
      simp [hε], fun i => Finset.min'_le _ _ (by simp)⟩
  obtain ⟨δ, f, hδ, hδε, hf, hfv, -, hg⟩ := L.exists_tubeMaps_along
    (v := fun i => gradientFrame F (L.curve i)) (fun i => (hW i).smooth) (fun i => (hW i).periodic)
    (fun i => (hW i).ne_smul_deriv) hε₀
  have hball : ∀ i (p : ℝ × ℂ), p.2 ∈ Metric.ball (0 : ℂ) δ →
      G i p ∈ U ∧ fderiv ℝ (H i) p (0, Complex.I) ≠ 0 := fun i p hp =>
    hεA i p (Metric.ball_subset_ball (hδε.trans (hε₀le i)) hp)
  have hHs : ∀ i, ContDiffOn ℝ ∞ (H i) (univ ×ˢ Metric.ball (0 : ℂ) δ) := fun i =>
    (hF.comp (hGs i).contDiffOn fun p hp => (hball i p hp.2).1).sub contDiffOn_const
  choose s σ hs hsη hσs hσi hσd hσp hσ0 hσ using fun i =>
    exists_fibreLevel (hHs i) hδ (fun t z => by
      have := hGper i 1 (t, z)
      simp only [Int.cast_one] at this
      simp [hH, this]) (fun t => by simp [hH, hG0, hc]) (fun p hp => (hball i p hp).2) hη
  let b := OpenPartialHomeomorph.univBall (0 : ℂ) δ
  have hbt : ∀ z ∈ Metric.ball (0 : ℂ) δ, b (b.symm z) = z := fun z hz =>
    b.right_inv (by rwa [OpenPartialHomeomorph.univBall_target _ hδ])
  have hGf : ∀ i (p : ℝ × ℂ), p.2 ∈ Metric.ball (0 : ℂ) δ →
      G i p = f i (Circle.exp (2 * π * p.1), b.symm p.2) := fun i p hp => by
    rw [hfv i (p.1, b.symm p.2)]
    simp [hG, b, hbt p.2 hp]
  have hGd : ∀ i (p : ℝ × ℂ), p.2 ∈ Metric.ball (0 : ℂ) δ →
      Function.Bijective (fderiv ℝ (G i) p) := by
    intro i p hp
    obtain ⟨g, -, hg₂, hg₃⟩ := hg i
    have hd : HasFDerivAt (fun q : ℝ × ℂ => (q.1, b q.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((fderiv ℝ b (b.symm p.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ))) (p.1, b.symm p.2) :=
      hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := b) (f := Prod.snd) (p.1, b.symm p.2)
        ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable one_ne_zero
          (b.symm p.2)).hasFDerivAt hasFDerivAt_snd)
    have hG' : HasFDerivAt (G i) (fderiv ℝ (G i) p) (p.1, b (b.symm p.2)) := by
      rw [hbt p.2 hp]
      exact ((hGs i).differentiable (by simp) p).hasFDerivAt
    have hc' := hG'.comp (f := fun q : ℝ × ℂ => (q.1, b q.2)) (p.1, b.symm p.2) hd
    have hb := hg₃ (p.1, b.symm p.2)
    rw [show g = G i ∘ fun q : ℝ × ℂ => (q.1, b q.2) from
      funext fun q => ((hg₂ q).symm.trans (hfv i q)), hc'.fderiv] at hb
    rw [ContinuousLinearMap.coe_comp] at hb
    have hsurj : Function.Surjective (fderiv ℝ (G i) p) := hb.2.of_comp
    have hdim : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ E := by
      simp [Complex.finrank_real_complex]
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (fderiv ℝ (G i) p).toLinearMap)).2 hsurj, hsurj⟩
  have hGσ : ∀ i p, G i (σ i p) ∈ U ∧ F (G i (σ i p)) - c i = (squeeze (s i) p.2).im := fun i p =>
    ⟨(hball i _ (hσ i p).2.1).1, (hσ i p).2.2.2⟩
  set τ := fun i p => G i (σ i p) with hτdef
  have hτ : L.IsOpenTubeFamily τ :=
    { smooth := fun i => (hGs i).comp (hσs i)
      periodic := fun i t z => by
        have := hGper i 1 (σ i (t, z))
        simp only [Int.cast_one] at this
        show G i (σ i (t + 1, z)) = G i (σ i (t, z))
        rw [hσp i t z, ← this]
        exact congrArg (G i) (Prod.ext rfl (add_zero _))
      deriv_bijective := fun i p => by
        show Function.Bijective (fderiv ℝ (G i ∘ σ i) p)
        rw [fderiv_comp p ((hGs i).differentiable (by simp) _)
          ((hσs i).differentiable (by simp) _)]
        exact (hGd i _ (hσ i p).2.1).comp (hσd i p)
      eq_imp := fun i j p q h => by
        simp only [hτdef] at h
        rw [hGf i _ (hσ i p).2.1, hGf j _ (hσ j q).2.1] at h
        have hpq := hf.injective (a₁ := (i, _, _)) (a₂ := (j, _, _)) h
        simp only [Prod.mk.injEq] at hpq
        obtain ⟨rfl, he, hz⟩ := hpq
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he.symm
        have hz' : (σ i p).2 = (σ i q).2 := by
          rw [← hbt _ (hσ i p).2.1, ← hbt _ (hσ i q).2.1, hz]
        have hq : q.1 = p.1 + m := by
          rw [(hσ i q).1, (hσ i p).1] at hm
          exact mul_left_cancel₀ two_pi_pos.ne' (by linear_combination hm)
        have hshift : ∀ (z : ℂ) (t : ℝ), (σ i (t + m, z)).2 = (σ i (t, z)).2 := fun z t => by
          have hP : Function.Periodic (fun t => (σ i (t, z)).2) 1 := fun t => by simp [hσp]
          simpa using hP.int_mul m t
        refine ⟨rfl, ?_, m, hq⟩
        have h' : σ i (p.1, p.2) = σ i (p.1, q.2) :=
          Prod.ext ((hσ i (p.1, p.2)).1.trans (hσ i (p.1, q.2)).1.symm)
            (by rw [hz', ← hshift q.2 p.1, ← hq])
        exact (congrArg Prod.snd (hσi i h') :)
      core := fun i t => by simp [hτdef, hσ0, hG0] }
  have hvec : ∀ i t, Link.tubeVector τ i t = s i • gradientFrame F (L.curve i) t := by
    intro i t
    set d := fderiv ℝ (σ i) (t, 0) (0, 1) with hd
    have hx : HasDerivAt (fun x : ℝ => σ i (t, (x : ℂ))) d 0 :=
      ((hσs i).differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp) (by simp)
    have hd₁ : d.1 = 0 := by
      refine ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 hx).unique ?_
      simp only [Function.comp_def, ContinuousLinearMap.coe_fst', (hσ i _).1]
      exact hasDerivAt_const _ _
    have hd₂ : d.2.re = s i := by
      refine ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt 0
        hx).unique ?_
      simp only [Function.comp_def, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd',
        Complex.reCLM_apply, (hσ i _).2.2.1]
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_squeeze_ofReal (hs i))
    have hG'd : ∀ z : ℂ, fderiv ℝ (G i) (t, 0) (0, z) = z.re • gradientFrame F (L.curve i) t +
        z.im • normalVector (deriv (L.curve i) t) (gradientFrame F (L.curve i) t) := fun z =>
      fderiv_tubeCoordinates_apply (L.smooth i) (hW i).smooth t z
    have hv : Link.tubeVector τ i t = fderiv ℝ (G i) (t, 0) (0, d.2) := by
      show fderiv ℝ (G i ∘ σ i) (t, 0) (0, 1) = _
      rw [fderiv_comp _ ((hGs i).differentiable (by simp) _)
        ((hσs i).differentiable (by simp) _), ContinuousLinearMap.comp_apply, ← hd, hσ0,
        ← hd₁]
    -- the level keeps the derivative in the real direction at zero
    have hd₃ : d.2.im = 0 := by
      have hHd : HasFDerivAt (fun p => F (G i p))
          ((fderiv ℝ F (L.curve i t)).comp (fderiv ℝ (G i) (t, 0))) (t, 0) := by
        have := ((hF.contDiffAt (hU.mem_nhds (hLU i t))).differentiableAt (by simp)).hasFDerivAt
        exact HasFDerivAt.comp (g := F) (t, 0) (by rw [hG0]; exact this)
          ((hGs i).differentiable (by simp) _).hasFDerivAt
      have h₁ := (hHd.sub_const (c i)).comp_hasDerivAt_of_eq 0 hx (by simp [hσ0])
      have h₂ : HasDerivAt (fun x : ℝ => F (G i (σ i (t, (x : ℂ)))) - c i) 0 0 := by
        have e : ∀ x : ℝ, F (G i (σ i (t, (x : ℂ)))) - c i = 0 := fun x => by
          rw [(hGσ i _).2, squeeze_eq (hs i), Complex.smul_im, Complex.ofReal_im, smul_zero]
        simp only [e]
        exact hasDerivAt_const _ _
      have h₃ := h₁.unique h₂
      rw [ContinuousLinearMap.comp_apply, show d = (0, d.2) from Prod.ext hd₁ rfl, hG'd,
        map_add, map_smul, map_smul, ← inner_gradient_left, ← inner_gradient_left] at h₃
      simp only [gradientFrame] at h₃
      rw [inner_normalVector_right, inner_normalVector_normalVector,
        inner_deriv_gradient hF hU (L.smooth i) (hLU i) (hc i)] at h₃
      simpa [gradient_ne_zero_of_fderiv (hdF i t), L.deriv_ne_zero i t] using h₃
    rw [hv, hG'd, hd₂, hd₃, zero_smul, add_zero]
  refine ⟨hW, τ, Link.hasTubeFramings_of_hasPushOffLinking hτ fun i => ?_, fun i p => ?_,
    fun i p => ?_, fun i p => ?_, fun i => ⟨s i, hs i, hvec i⟩⟩
  · rw [show Link.tubeVector τ i = _ from funext (hvec i)]
    exact ((⟨L, fun i => gradientFrame F (L.curve i), hW⟩ :
      SpatialFramedLink).hasPushOffLinking_framingNumber i).smul_pos (hs i)
  · refine ⟨(hGσ i p).1, ?_⟩
    simp only [hτdef, (hGσ i p).2]
    exact ((Complex.abs_im_le_norm _).trans_lt (norm_squeeze_lt (hs i) _)).trans_le (hsη i)
  · simp only [hτdef]
    rw [← sub_nonpos, (hGσ i p).2, squeeze_eq (hs i), Complex.smul_im, smul_eq_mul,
      mul_nonpos_iff_pos_imp_nonpos]
    have hpos : 0 < s i * (√(1 + ‖p.2‖ ^ 2))⁻¹ :=
      mul_pos (hs i) (inv_pos.2 (sqrt_pos.2 (by positivity)))
    exact ⟨fun h => h.1 hpos, fun h => ⟨fun _ => h, fun _ => hpos.le⟩⟩
  · simp only [hτdef]
    rw [← sub_nonneg, (hGσ i p).2, squeeze_eq (hs i), Complex.smul_im, smul_eq_mul]
    exact mul_nonneg_iff_of_pos_left (mul_pos (hs i) (inv_pos.2 (sqrt_pos.2 (by positivity))))

end Canon

end
