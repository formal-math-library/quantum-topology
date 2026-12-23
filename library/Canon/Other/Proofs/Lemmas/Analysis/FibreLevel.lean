import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Straightening a function across a periodic strip

A smooth function on a strip round the line, of period one along it, vanishing on the line, with
nowhere vanishing derivative in the imaginary direction, becomes the imaginary part of a thin disc
in coordinates that keep the line and the real part.

## Main results

* `Canon.exists_ball_subset_of_periodic`
* `Canon.exists_fibreLevel`
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon

/-- An open set of period one round the line contains a strip round it. -/
theorem exists_ball_subset_of_periodic {A : Set (ℝ × ℂ)} (hA : IsOpen A)
    (hper : ∀ (m : ℤ) (t : ℝ) z, (t, z) ∈ A → (t + m, z) ∈ A) (h0 : ∀ t : ℝ, (t, 0) ∈ A) :
    ∃ ε > (0 : ℝ), ∀ p : ℝ × ℂ, p.2 ∈ Metric.ball 0 ε → p ∈ A := by
  obtain ⟨u, u', -, hu', hu, h0', huu⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℂ))) hA
    fun x hx => by
      rw [← Prod.mk.eta (p := x), show x.2 = 0 from hx.2]
      exact h0 x.1
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 hu' 0 (h0' rfl)
  refine ⟨ε, hε, fun p hp => ?_⟩
  have h := hper ⌊p.1⌋ (Int.fract p.1) p.2
    (huu ⟨hu ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hεu hp⟩)
  rwa [Int.fract_add_floor] at h

variable {H : ℝ × ℂ → ℝ}

/-- The coordinates `(t, x + i y) ↦ (t, x + i H)`. -/
def fibreLevelCoord (H : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, (p.2.re : ℂ) + H p • Complex.I)

@[simp] theorem fibreLevelCoord_re (p : ℝ × ℂ) : (fibreLevelCoord H p).2.re = p.2.re := by
  simp [fibreLevelCoord]

@[simp] theorem fibreLevelCoord_im (p : ℝ × ℂ) : (fibreLevelCoord H p).2.im = H p := by
  simp [fibreLevelCoord]

/-- The derivative of the coordinates is bijective where that of `H` across is not zero. -/
theorem hasFDerivAt_fibreLevelCoord {p : ℝ × ℂ} (hH : DifferentiableAt ℝ H p)
    (hd : fderiv ℝ H p (0, Complex.I) ≠ 0) :
    ∃ e : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ, HasFDerivAt (fibreLevelCoord H) (e : ℝ × ℂ →L[ℝ] ℝ × ℂ) p := by
  let D : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    (Complex.ofRealCLM.comp (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) +
      (fderiv ℝ H p).smulRight Complex.I)
  have hD : HasFDerivAt (fibreLevelCoord H) D p :=
    hasFDerivAt_fst.prodMk ((Complex.ofRealCLM.comp (Complex.reCLM.comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ))).hasFDerivAt.add
      (hH.hasFDerivAt.smul_const Complex.I))
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have h₁ : v.1 = 0 := congrArg Prod.fst hv
    have h₂ : v.2.re = 0 := by simpa [D] using congrArg (fun q : ℝ × ℂ => q.2.re) hv
    have h₃ : fderiv ℝ H p v = 0 := by simpa [D] using congrArg (fun q : ℝ × ℂ => q.2.im) hv
    have hv' : v = v.2.im • ((0 : ℝ), Complex.I) := by
      refine Prod.ext (by simp [h₁]) (Complex.ext ?_ ?_) <;> simp [h₂]
    rw [hv', map_smul, smul_eq_mul] at h₃
    rw [hv', (mul_eq_zero.1 h₃).resolve_right hd, zero_smul]
  refine ⟨(LinearEquiv.ofBijective D.toLinearMap
    ⟨hinj, LinearMap.surjective_of_injective hinj⟩).toContinuousLinearEquiv, ?_⟩
  exact hD.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)

/-- **Straightening.** A smooth function of period one on a strip, zero on the line and with
derivative across never zero, is the imaginary part of a thin disc in suitable coordinates. -/
theorem exists_fibreLevel {δ : ℝ}
    (hH : ContDiffOn ℝ ∞ H (univ ×ˢ Metric.ball (0 : ℂ) δ)) (hδ : 0 < δ)
    (hper : ∀ (t : ℝ) z, H (t + 1, z) = H (t, z)) (h0 : ∀ t : ℝ, H (t, 0) = 0)
    (hd : ∀ p : ℝ × ℂ, p.2 ∈ Metric.ball (0 : ℂ) δ → fderiv ℝ H p (0, Complex.I) ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ (δ' : ℝ) (σ : ℝ × ℂ → ℝ × ℂ), 0 < δ' ∧ δ' ≤ η ∧ ContDiff ℝ ∞ σ ∧ Injective σ ∧
      (∀ p, Bijective (fderiv ℝ σ p)) ∧ (∀ t z, σ (t + 1, z) = σ (t, z) + (1, 0)) ∧
      (∀ t, σ (t, 0) = (t, 0)) ∧ ∀ p, (σ p).1 = p.1 ∧ (σ p).2 ∈ Metric.ball (0 : ℂ) δ ∧
        (σ p).2.re = (squeeze δ' p.2).re ∧ H (σ p) = (squeeze δ' p.2).im := by
  set S : Set (ℝ × ℂ) := univ ×ˢ Metric.ball (0 : ℂ) δ with hS
  set K := fibreLevelCoord H with hK
  have hSo : IsOpen S := isOpen_univ.prod Metric.isOpen_ball
  have hHat : ∀ p ∈ S, ContDiffAt ℝ ∞ H p := fun p hp => hH.contDiffAt (hSo.mem_nhds hp)
  have hKat : ∀ p ∈ S, ContDiffAt ℝ ∞ K p := fun p hp =>
    contDiffAt_fst.prodMk (((Complex.ofRealCLM.comp (Complex.reCLM.comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ))).contDiff.contDiffAt).add
      ((hHat p hp).smul contDiffAt_const))
  choose e he using fun p : S => hasFDerivAt_fibreLevelCoord
    ((hHat p.1 p.2).differentiableAt (by simp)) (hd p.1 p.2.2)
  have hinj : InjOn K S := by
    intro p hp q hq hpq
    have h₁ : p.1 = q.1 := (congrArg Prod.fst hpq :)
    have h₂ : p.2.re = q.2.re := by simpa [hK] using congrArg (fun a : ℝ × ℂ => a.2.re) hpq
    have h₃ : H p = H q := by simpa [hK] using congrArg (fun a : ℝ × ℂ => a.2.im) hpq
    by_contra hne
    have him : p.2.im ≠ q.2.im := fun h => hne (Prod.ext h₁ (Complex.ext h₂ h))
    wlog hlt : p.2.im < q.2.im generalizing p q
    · exact this hq hp hpq.symm h₁.symm h₂.symm h₃.symm (Ne.symm hne) him.symm
        (lt_of_le_of_ne (not_lt.1 hlt) him.symm)
    let ℓ : ℝ → ℝ × ℂ := fun y => (p.1, (p.2.re : ℂ) + y • Complex.I)
    have hℓp : ℓ p.2.im = p := Prod.ext rfl (by simp [ℓ, Complex.real_smul, Complex.re_add_im])
    have hℓq : ℓ q.2.im = q := Prod.ext h₁ (by
      simp [ℓ, h₂, Complex.real_smul, Complex.re_add_im])
    have hℓS : ∀ y ∈ Icc p.2.im q.2.im, ℓ y ∈ S := by
      intro y hy
      refine ⟨trivial, ?_⟩
      have hp' : ‖p.2‖ < δ := mem_ball_zero_iff.1 hp.2
      have hq' : ‖q.2‖ < δ := mem_ball_zero_iff.1 hq.2
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_lt ?_ (max_lt hp' hq')
      have hy2 : y ^ 2 ≤ max (p.2.im ^ 2) (q.2.im ^ 2) := by
        rcases le_total 0 y with h | h
        · exact le_max_of_le_right (by nlinarith [hy.2])
        · exact le_max_of_le_left (by nlinarith [hy.1])
      rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq,
        Complex.norm_eq_sqrt_sq_add_sq, ← (Real.sqrt_monotone).map_max]
      refine Real.sqrt_le_sqrt ?_
      rw [show q.2.re = p.2.re from h₂.symm, max_add_add_left]
      simpa [ℓ] using hy2
    have hderiv : ∀ y ∈ Icc p.2.im q.2.im,
        HasDerivAt (fun y => H (ℓ y)) (fderiv ℝ H (ℓ y) (0, Complex.I)) y := fun y hy =>
      ((hHat _ (hℓS y hy)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y p.1).prodMk (by
          simpa [ℓ] using ((hasDerivAt_id y).smul_const Complex.I).const_add (p.2.re : ℂ)))
    obtain ⟨y, hy, hy0⟩ := exists_hasDerivAt_eq_zero hlt
      (fun y hy => (hderiv y hy).continuousAt.continuousWithinAt)
      (by rw [hℓp, hℓq, h₃]) (fun y hy => hderiv y (Ioo_subset_Icc_self hy))
    exact hd _ (hℓS y (Ioo_subset_Icc_self hy)).2 hy0
  have hline : ∀ t : ℝ, ((t, (0 : ℂ)) : ℝ × ℂ) ∈ S := fun t => ⟨trivial, by simp [hδ]⟩
  have hline' : ∀ t : ℝ, K (t, 0) = (t, 0) := fun t => by simp [hK, fibreLevelCoord, h0]
  have hT : IsOpen (K '' S) := isOpen_iff_mem_nhds.2 fun q hq => by
    obtain ⟨p, hp, rfl⟩ := hq
    rw [← ((hKat p hp).hasStrictFDerivAt' (he ⟨p, hp⟩) (by simp)).map_nhds_eq_of_equiv]
    exact image_mem_map (hSo.mem_nhds hp)
  have hKper : ∀ (m : ℤ) (p : ℝ × ℂ), K (p + ((m : ℝ), 0)) = K p + ((m : ℝ), 0) := by
    intro m p
    have h : Periodic (fun t => H (t, p.2)) 1 := fun t => hper t p.2
    have hm : H (p + ((m : ℝ), 0)) = H p := by
      simpa [Prod.add_def] using h.int_mul m p.1
    simp [hK, fibreLevelCoord, hm]
  have hSper : ∀ (m : ℤ) (p : ℝ × ℂ), p ∈ S → p + ((m : ℝ), 0) ∈ S := fun m p hp =>
    ⟨trivial, by simpa using hp.2⟩
  obtain ⟨ε, hε, hεT⟩ := exists_ball_subset_of_periodic hT (fun m t z hz => by
      obtain ⟨p, hp, hpz⟩ := hz
      exact ⟨_, hSper m p hp, by rw [hKper, hpz]; simp⟩)
    fun t => ⟨_, hline t, hline' t⟩
  obtain ⟨δ', hδ', hδη, hδε⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ η ∧ δ' ≤ ε :=
    ⟨min η ε, lt_min hη hε, min_le_left _ _, min_le_right _ _⟩
  let Q : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, squeeze δ' p.2)
  have hQT : ∀ p, Q p ∈ K '' S := fun p => hεT _
    (mem_ball_zero_iff.2 ((norm_squeeze_lt hδ' p.2).trans_le hδε))
  let σ : ℝ × ℂ → ℝ × ℂ := fun p => invFunOn K S (Q p)
  have hσS : ∀ p, σ p ∈ S := fun p => invFunOn_mem (hQT p)
  have hσK : ∀ p, K (σ p) = Q p := fun p => invFunOn_eq (hQT p)
  have hQs : ContDiff ℝ ∞ Q :=
    contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)
  have hσs : ContDiff ℝ ∞ σ := contDiff_iff_contDiffAt.2 fun p => by
    have hp := hσS p
    have hf := hKat _ hp
    have hloc := hf.to_localInverse (he ⟨_, hp⟩) (by simp)
    rw [hσK] at hloc
    refine (ContDiffAt.comp p (g := invFunOn K S) ?_ hQs.contDiffAt :)
    refine hloc.congr_of_eventuallyEq ?_
    have hst := hf.hasStrictFDerivAt' (he ⟨_, hp⟩) (by simp)
    have hmem := hst.localInverse_tendsto (hSo.mem_nhds hp)
    have hright := hst.eventually_right_inverse
    rw [hσK] at hmem hright
    filter_upwards [hmem, hright] with q hq hq'
    have hex : ∃ a ∈ S, K a = q := ⟨hst.localInverse _ _ _ q, hq, hq'⟩
    exact hinj (invFunOn_mem hex) hq ((invFunOn_eq hex).trans hq'.symm)
  refine ⟨δ', σ, hδ', hδη, hσs, fun p q h => ?_, fun p => ?_, fun t z => ?_, fun t => ?_,
    fun p => ⟨?_, (hσS p).2, ?_, ?_⟩⟩
  · have h' := congrArg K h
    rw [hσK, hσK] at h'
    exact Prod.ext (congrArg Prod.fst h' :) (squeeze_injective (congrArg Prod.snd h'))
  · have h₁ := (he ⟨_, hσS p⟩).comp p (hσs.differentiable (by simp) p).hasFDerivAt
    rw [show K ∘ σ = Q from funext hσK] at h₁
    have hbij : Bijective (fderiv ℝ Q p) := by
      have h := bijective_differential (isLocalDiffeomorphAt_squeeze hδ' p) (by simp)
      rwa [show differential _ _ _ p = fderiv ℝ Q p from mfderiv_eq_fderiv] at h
    rw [h₁.fderiv] at hbij
    have hi : Injective (fderiv ℝ σ p) := fun a b hab => hbij.1 (congrArg (e ⟨_, hσS p⟩) hab)
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ σ p).toLinearMap) hi⟩
  · refine hinj (hσS _) (by simpa using hSper 1 _ (hσS (t, z))) ?_
    rw [hσK, show σ (t, z) + (1, 0) = σ (t, z) + (((1 : ℤ) : ℝ), 0) by simp, hKper, hσK]
    simp [Q]
  · refine hinj (hσS _) (hline t) ?_
    rw [hσK, hline']
    simp [Q, squeeze_zero]
  · exact (congrArg Prod.fst (hσK p) :)
  · simpa [hK, Q] using congrArg (fun a : ℝ × ℂ => a.2.re) (hσK p)
  · simpa [hK, Q] using congrArg (fun a : ℝ × ℂ => a.2.im) (hσK p)

end Canon
