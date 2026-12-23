import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Compact
import Canon.Other.Proofs.Manifold.Surgery.Gluing

/-!
# Deforming tubes near their cores

Two tubes around one link are joined near the cores by the end of an ambient isotopy with compact
support as soon as their derivatives along the cores are joined by a continuous family of
invertible derivatives. A short step of such a family is realised by a small vector field cut off
at a small radius of the tubes; no vector field has to be integrated.

## Main results

* `Canon.Link.IsOpenTubeFamily.exists_step`
* `Canon.Link.IsOpenTubeFamily.hasTubeGerm_of_path`
-/

noncomputable section

open scoped ContDiff Topology NNReal
open Set Filter Function

namespace Canon.Link

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → E}

/-- An isotopy with compactly supported end carries the tubes `τ` onto the maps `Γ` near the
cores. -/
def HasTubeGerm (τ Γ : Fin L.numComponents → ℝ × ℂ → E) : Prop :=
  ∃ ψ : AmbientIsotopy, ψ.toFun 1 =ᶠ[cocompact E] id ∧
    ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t : ℝ, ψ.toFun 1 (τ i (t, z)) = Γ i (t, z)

/-- The derivative of a map of period one in the first variable has period one. -/
lemma fderiv_periodic_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℂ → F}
    (hp : ∀ t z, f (t + 1, z) = f (t, z)) (t : ℝ) (z : ℂ) :
    fderiv ℝ f (t + 1, z) = fderiv ℝ f (t, z) := by
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := f) ((1 : ℝ), (0 : ℂ)) (x := (t, z))
  rw [show (fun p : ℝ × ℂ => f (p + (1, 0))) = f from
    funext fun p => by simp [Prod.add_def, hp], Prod.mk_add_mk, add_zero] at h
  exact h.symm

/-- A strict bound on the cores on a function of period one holds on all small tubes. -/
lemma eventually_forall_lt {g : ℝ × ℂ → ℝ} (hg : Continuous g)
    (hp : ∀ t z, g (t + 1, z) = g (t, z)) {b : ℝ} (h : ∀ t, g (t, 0) < b) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t, g (t, z) < b := by
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t ∈ Icc (0 : ℝ) 1, g (t, z) < b :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (hg.comp (continuous_snd.prodMk continuous_fst)).continuousAt.eventually
        (gt_mem_nhds (h t))
  filter_upwards [hev] with z hz t
  have hper : Periodic (fun t => g (t, z)) 1 := fun t => hp t z
  obtain ⟨s, hs, e⟩ := hper.exists_mem_Ico₀ one_pos t
  exact e ▸ hz s ⟨hs.1, hs.2.le⟩

namespace IsOpenTubeFamily

/-- A periodic map of the solid tori that vanishes off closed sub-tori descends to a smooth map
of space with compact support. -/
theorem exists_push (hτ : L.IsOpenTubeFamily τ) {F : Fin L.numComponents → ℝ × ℂ → E}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hFp : ∀ i t z, F i (t + 1, z) = F i (t, z)) {ρ : ℝ}
    (hF0 : ∀ i (p : ℝ × ℂ), ρ < ‖p.2‖ → F i p = 0) :
    ∃ X : E → E, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧ (∀ i p, X (τ i p) = F i p) ∧
      (∀ i p, (fderiv ℝ X (τ i p)).comp (fderiv ℝ (τ i) p) = fderiv ℝ (F i) p) ∧
      ∀ x, (∀ i p, τ i p ≠ x) → fderiv ℝ X x = 0 := by
  classical
  let X : E → E := fun x => if h : ∃ i p, τ i p = x then F h.choose h.choose_spec.choose else 0
  have hXτ : ∀ i p, X (τ i p) = F i p := by
    intro i p
    have h : ∃ j q, τ j q = τ i p := ⟨i, p, rfl⟩
    rw [show X (τ i p) = F h.choose h.choose_spec.choose from dif_pos h]
    generalize hq : h.choose_spec.choose = q
    have hspec : τ h.choose q = τ i p := hq ▸ h.choose_spec.choose_spec
    generalize h.choose = j at hspec ⊢
    obtain ⟨rfl, hz, k, hk⟩ := hτ.eq_imp j i q p hspec
    have hper : Periodic (fun s => F j (s, q.2)) 1 := fun s => hFp j s q.2
    rw [show p = (q.1 + (k : ℝ) * 1, q.2) from Prod.ext (by simpa using hk) hz.symm]
    exact (hper.int_mul k q.1).symm
  set S := ⋃ i, τ i '' (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) ρ) with hS
  have hSc : IsCompact S := isCompact_iUnion fun i =>
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image (hτ.smooth i).continuous
  have hX0 : ∀ x ∉ S, X x = 0 := fun x hx => by
    by_cases h : ∃ i p, τ i p = x
    · obtain ⟨i, p, rfl⟩ := h
      rw [hXτ]
      refine hF0 i p (not_le.1 fun hle => hx (mem_iUnion.2 ⟨i, ?_⟩))
      have hper : Periodic (fun s => τ i (s, p.2)) 1 := fun s => hτ.periodic i s p.2
      obtain ⟨s, hs, e⟩ := hper.exists_mem_Ico₀ one_pos p.1
      exact ⟨(s, p.2), ⟨⟨hs.1, hs.2.le⟩, mem_closedBall_zero_iff.2 hle⟩, e.symm⟩
    · exact dif_neg h
  have hzero : ∀ x ∉ S, X =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [hSc.isClosed.isOpen_compl.mem_nhds hx] with y hy using hX0 y hy
  have hsm : ∀ i p, ContDiffAt ℝ ∞ X (τ i p) := fun i p => by
    have hd : HasFDerivAt (τ i) (((LinearEquiv.ofBijective (fderiv ℝ (τ i) p).toLinearMap
        (hτ.deriv_bijective i p)).toContinuousLinearEquiv : (ℝ × ℂ) ≃L[ℝ] E) : ℝ × ℂ →L[ℝ] E) p :=
      (((hτ.smooth i).differentiable (by simp) p).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    have hc : ContDiffAt ℝ ∞ (τ i) p := (hτ.smooth i).contDiffAt
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    refine ((hF i).contDiffAt.comp (τ i p) (hc.to_localInverse hd hn)).congr_of_eventuallyEq ?_
    filter_upwards [(hc.hasStrictFDerivAt' hd hn).eventually_right_inverse] with y hy
    exact (congrArg X hy).symm.trans (hXτ i _)
  have hXs : ContDiff ℝ ∞ X := contDiff_iff_contDiffAt.2 fun x => by
    by_cases h : ∃ i p, τ i p = x
    · obtain ⟨i, p, rfl⟩ := h
      exact hsm i p
    · refine contDiffAt_const.congr_of_eventuallyEq (hzero x fun hx => ?_)
      obtain ⟨i, p, -, e⟩ := mem_iUnion.1 hx
      exact h ⟨i, p, e⟩
  refine ⟨X, hXs, HasCompactSupport.intro hSc hX0, hXτ, fun i p => ?_, fun x hx => ?_⟩
  · rw [← show X ∘ τ i = F i from funext (hXτ i)]
    exact ((hXs.differentiable (by simp) _).hasFDerivAt.comp p
      ((hτ.smooth i).differentiable (by simp) p).hasFDerivAt).fderiv.symm
  · refine (hzero x fun hxS => ?_).fderiv_eq.trans (by simp)
    obtain ⟨i, p, -, e⟩ := mem_iUnion.1 hxS
    exact hx i p e

/-- Tubes with derivatives along the cores close to those of given tubes are reached from them by
one small vector field. -/
theorem exists_step : ∃ c : ℝ, 0 < c ∧ ∀ {L : Link} {τ Γ : Fin L.numComponents → ℝ × ℂ → E},
    L.IsOpenTubeFamily τ → (∀ i, ContDiff ℝ ∞ (Γ i)) →
    (∀ i t z, Γ i (t + 1, z) = Γ i (t, z)) → (∀ i t, Γ i (t, 0) = L.curve i t) →
    ∀ K : ℝ, 0 < K → (∀ i t v, ‖v‖ ≤ K * ‖fderiv ℝ (τ i) (t, 0) v‖) →
    (∀ i t, ‖fderiv ℝ (Γ i) (t, 0) - fderiv ℝ (τ i) (t, 0)‖ ≤ c / K) →
    HasTubeGerm τ Γ := by
  let f : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hfs : ContDiff ℝ ∞ f := f.contDiff
  obtain ⟨C, hC⟩ := (f.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hfs.continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  refine ⟨1 / (8 * (1 + 2 * C)), by positivity, ?_⟩
  intro L τ Γ hτ hΓ hΓp hΓc K hK hKb hclose
  set η := 1 / (8 * (1 + 2 * C)) / K with hη
  have hη0 : 0 < η := by positivity
  -- the difference of the two families and uniform bounds on small tubes
  let D : Fin L.numComponents → ℝ × ℂ → E := fun i p => Γ i p - τ i p
  have hD : ∀ i, ContDiff ℝ ∞ (D i) := fun i => (hΓ i).sub (hτ.smooth i)
  have hDp : ∀ i t z, D i (t + 1, z) = D i (t, z) := fun i t z => by
    simp [D, hΓp, hτ.periodic]
  have hDd : ∀ i t, ‖fderiv ℝ (D i) (t, 0)‖ < 2 * η := fun i t => by
    have : fderiv ℝ (D i) (t, 0) = fderiv ℝ (Γ i) (t, 0) - fderiv ℝ (τ i) (t, 0) :=
      fderiv_fun_sub ((hΓ i).differentiable (by simp) _) ((hτ.smooth i).differentiable (by simp) _)
    rw [this]
    linarith [hclose i t]
  have hev : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t, ‖fderiv ℝ (D i) (t, z)‖ < 2 * η ∧
      ‖fderiv ℝ (τ i) (t, z) - fderiv ℝ (τ i) (t, 0)‖ < 1 / (2 * K) := fun i => by
    have h1 := eventually_forall_lt ((hD i).continuous_fderiv (by simp)).norm
      (fun t z => by rw [fderiv_periodic_fst (hDp i)]) (hDd i)
    have h2 := eventually_forall_lt
      (g := fun p => ‖fderiv ℝ (τ i) p - fderiv ℝ (τ i) (p.1, 0)‖) (b := 1 / (2 * K))
      ((((hτ.smooth i).continuous_fderiv (by simp))).sub
        (((hτ.smooth i).continuous_fderiv (by simp)).comp
          (continuous_fst.prodMk continuous_const))).norm
      (fun t z => by simp [fderiv_periodic_fst (hτ.periodic i)])
      (fun t => by simp [hK])
    filter_upwards [h1, h2] with z a b t using ⟨a t, b t⟩
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hev)
  set δ := ε / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  have hlow : ∀ i t z, ‖z‖ ≤ 2 * δ → ∀ v, ‖v‖ ≤ 2 * K * ‖fderiv ℝ (τ i) (t, z) v‖ := by
    intro i t z hz v
    have h1 := hKb i t v
    have h2 : ‖fderiv ℝ (τ i) (t, 0) v‖ ≤ ‖fderiv ℝ (τ i) (t, z) v‖ + 1 / (2 * K) * ‖v‖ := by
      calc ‖fderiv ℝ (τ i) (t, 0) v‖ = ‖fderiv ℝ (τ i) (t, z) v -
            (fderiv ℝ (τ i) (t, z) - fderiv ℝ (τ i) (t, 0)) v‖ := by simp
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_right (((fderiv ℝ (τ i) (t, z) -
            fderiv ℝ (τ i) (t, 0)).le_opNorm v).trans (mul_le_mul_of_nonneg_right
              (hsmall (by rw [dist_zero_right]; linarith) i t).2.le (norm_nonneg _))) _)
    have h3 : K * (1 / (2 * K) * ‖v‖) = ‖v‖ / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h2 hK.le]
  have hval : ∀ i t z, ‖z‖ ≤ 2 * δ → ‖D i (t, z)‖ ≤ 2 * η * ‖z‖ := by
    intro i t z hz
    have hs : Convex ℝ ((univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) (2 * δ)) :=
      convex_univ.prod (convex_closedBall _ _)
    have := hs.norm_image_sub_le_of_norm_fderiv_le (f := D i) (C := 2 * η)
      (fun p _ => (hD i).differentiable (by simp) p)
      (fun p hp => (hsmall (by
        rw [dist_zero_right]
        linarith [mem_closedBall_zero_iff.1 hp.2]) i p.1).1.le)
      (x := (t, 0)) (y := (t, z)) ⟨trivial, by simp [hδ0.le]⟩ ⟨trivial, by simpa using hz⟩
    simpa [D, hΓc, hτ.core, Prod.norm_def] using this
  -- the cut-off difference
  let F : Fin L.numComponents → ℝ × ℂ → E := fun i p => f (δ⁻¹ • p.2) • D i p
  have hF : ∀ i, ContDiff ℝ ∞ (F i) := fun i =>
    (hfs.comp (contDiff_snd.const_smul δ⁻¹)).smul (hD i)
  have hF0 : ∀ i (p : ℝ × ℂ), 2 * δ < ‖p.2‖ → F i p = 0 := fun i p hp => by
    have : f (δ⁻¹ • p.2) = 0 := f.zero_of_le_dist <| by
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hδ0.le,
        show f.rOut = 2 from rfl, le_inv_mul_iff₀ hδ0]
      linarith
    show f (δ⁻¹ • p.2) • D i p = 0
    rw [this, zero_smul]
  obtain ⟨X, hX, hXc, hXτ, hXd, hXz⟩ := hτ.exists_push hF
    (fun i t z => by simp [F, hDp]) hF0
  have hbound : ∀ x, ‖fderiv ℝ X x‖ ≤ 1 / 2 := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    by_cases hx : ∃ i p, τ i p = x
    · obtain ⟨i, ⟨t, z⟩, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := (hτ.deriv_bijective i (t, z)).2 w
      show ‖(fderiv ℝ X (τ i (t, z))).comp (fderiv ℝ (τ i) (t, z)) v‖ ≤ _
      rw [hXd]
      rcases le_or_gt ‖z‖ (2 * δ) with hz | hz
      · have hl : HasFDerivAt (fun p : ℝ × ℂ => f (δ⁻¹ • p.2))
            ((fderiv ℝ f (δ⁻¹ • z)).comp (δ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, z) :=
          (hfs.differentiable (by simp) _).hasFDerivAt.comp (t, z)
            (hasFDerivAt_snd.const_smul δ⁻¹)
        have hFd := (hl.fun_smul ((hD i).differentiable (by simp) (t, z)).hasFDerivAt).fderiv
        rw [show fderiv ℝ (F i) (t, z) = _ from hFd]
        have h1 : ‖f (δ⁻¹ • z) • fderiv ℝ (D i) (t, z) v‖ ≤ 2 * η * ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg f.nonneg]
          calc _ ≤ 1 * (‖fderiv ℝ (D i) (t, z)‖ * ‖v‖) :=
                mul_le_mul f.le_one ((fderiv ℝ (D i) (t, z)).le_opNorm v) (norm_nonneg _)
                  zero_le_one
            _ ≤ _ := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right
                (hsmall (by rw [dist_zero_right]; linarith) i t).1.le (norm_nonneg _)
        have h2 : ‖fderiv ℝ f (δ⁻¹ • z) (δ⁻¹ • v.2) • D i (t, z)‖ ≤ 4 * η * C * ‖v‖ := by
          rw [norm_smul]
          calc _ ≤ (C * (δ⁻¹ * ‖v‖)) * (2 * η * (2 * δ)) := by
                refine mul_le_mul (((fderiv ℝ f _).le_opNorm _).trans
                  (mul_le_mul (hC _) ?_ (norm_nonneg _) hC0))
                  ((hval i t z hz).trans (mul_le_mul_of_nonneg_left hz (by positivity)))
                  (norm_nonneg _) (by positivity)
                rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ0.le]
                exact mul_le_mul_of_nonneg_left (norm_snd_le v) (by positivity)
            _ = _ := by field_simp; ring
        calc _ ≤ 2 * η * ‖v‖ + 4 * η * C * ‖v‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
          _ ≤ (2 * η + 4 * η * C) * (2 * K * ‖fderiv ℝ (τ i) (t, z) v‖) := by
              rw [← add_mul]
              exact mul_le_mul_of_nonneg_left (hlow i t z hz v) (by positivity)
          _ = 1 / 2 * ‖fderiv ℝ (τ i) (t, z) v‖ := by
              rw [hη]
              field_simp
              ring
      · have : F i =ᶠ[𝓝 (t, z)] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hz] with p hp
            using hF0 i p hp
        rw [this.fderiv_eq]
        simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, norm_zero]
        positivity
    · rw [hXz x fun i p e => hx ⟨i, p, e⟩]
      simp only [zero_apply, norm_zero]
      positivity
  obtain ⟨ψ, hψ, hψc⟩ := exists_compactEnd_of_small hX hXc fun x => by
    rw [← NNReal.coe_le_coe]
    simpa using hbound x
  refine ⟨ψ, hψc, fun i => ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ0] with z hz t
  have hf1 : f (δ⁻¹ • z) = 1 := f.one_of_mem_closedBall <| mem_closedBall_zero_iff.2 <| by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ0.le, show f.rIn = 1 from rfl,
      inv_mul_le_iff₀ hδ0, mul_one]
    exact (mem_ball_zero_iff.1 hz).le
  rw [hψ, hXτ]
  show τ i (t, z) + f (δ⁻¹ • z) • (Γ i (t, z) - τ i (t, z)) = Γ i (t, z)
  rw [hf1, one_smul, add_sub_cancel]

/-- The image of tubes under the end of an isotopy that fixes the cores are tubes. -/
theorem map_isotopy (hτ : L.IsOpenTubeFamily τ) (ψ : AmbientIsotopy)
    (hcore : ∀ i t, ψ.toFun 1 (L.curve i t) = L.curve i t) :
    L.IsOpenTubeFamily fun i p => ψ.toFun 1 (τ i p) where
  smooth i := (ψ.smooth_at 1).comp (hτ.smooth i)
  periodic i t z := congrArg _ (hτ.periodic i t z)
  deriv_bijective i p := by
    have h := ((ψ.smooth_at 1).differentiable (by simp) (τ i p)).hasFDerivAt.comp p
      ((hτ.smooth i).differentiable (by simp) p).hasFDerivAt
    rw [show fderiv ℝ (fun q => ψ.toFun 1 (τ i q)) p = _ from h.fderiv]
    have hb : Bijective (fderiv ℝ (ψ.toFun 1) (τ i p)) :=
      ((fderiv ℝ (ψ.toFun 1) (τ i p)).toContinuousLinearEquivOfDetNeZero
        (ψ.det_fderiv_pos 1 _).ne').bijective
    exact hb.comp (hτ.deriv_bijective i p)
  eq_imp i j p q h := hτ.eq_imp i j p q (ψ.injective_at 1 h)
  core i t := by rw [hτ.core, hcore]

/-- Germs of tubes are carried along continuous families of derivatives along the cores. -/
theorem hasTubeGerm_of_path (hτ : L.IsOpenTubeFamily τ)
    {Γ : ℝ → Fin L.numComponents → ℝ × ℂ → E} (hΓ : ∀ s i, ContDiff ℝ ∞ (Γ s i))
    (hΓp : ∀ s i t z, Γ s i (t + 1, z) = Γ s i (t, z))
    (hΓc : ∀ s i t, Γ s i (t, 0) = L.curve i t)
    (hcont : ∀ i, Continuous fun q : ℝ × ℝ => fderiv ℝ (Γ q.1 i) (q.2, 0))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i t, Injective (fderiv ℝ (Γ s i) (t, 0)))
    (h0 : HasTubeGerm τ (Γ 0)) : HasTubeGerm τ (Γ 1) := by
  obtain ⟨c, hc, hstep⟩ := exists_step
  have hK : ∀ i, ∃ K : ℝ, 0 < K ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t v, ‖v‖ ≤ K * ‖fderiv ℝ (Γ s i) (t, 0) v‖ := fun i => by
    set Q := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Metric.sphere (0 : ℝ × ℂ) 1
    have hQ : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere _ _)
    have hg : Continuous fun q : (ℝ × ℝ) × (ℝ × ℂ) =>
        ‖fderiv ℝ (Γ q.1.1 i) (q.1.2, 0) q.2‖ :=
      (((hcont i).comp continuous_fst).clm_apply continuous_snd).norm
    obtain ⟨m, hm, hmb⟩ := hQ.exists_forall_le' hg.continuousOn (a := 0) fun q hq =>
      norm_pos_iff.2 fun h => by
        have hv := mem_sphere_zero_iff_norm.1 hq.2
        rw [(map_eq_zero_iff _ (hinj _ hq.1.1 i _)).1 h] at hv
        simp at hv
    refine ⟨1 / m, by positivity, fun s hs t v => ?_⟩
    have hper : Periodic (fun u => fderiv ℝ (Γ s i) (u, 0)) 1 := fun u =>
      fderiv_periodic_fst (hΓp s i) u 0
    obtain ⟨u, hu, e⟩ := hper.exists_mem_Ico₀ one_pos t
    rw [show fderiv ℝ (Γ s i) (t, 0) = _ from e]
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hw : ‖‖v‖⁻¹ • v‖ = 1 := norm_smul_inv_norm hv
    have := hmb ((s, u), ‖v‖⁻¹ • v) ⟨⟨hs, hu.1, hu.2.le⟩, mem_sphere_zero_iff_norm.2 hw⟩
    simp only [map_smul, norm_smul, norm_inv, norm_norm] at this
    rw [le_inv_mul_iff₀ (norm_pos_iff.2 hv)] at this
    rw [one_div, le_inv_mul_iff₀ hm]
    linarith
  choose K hK0 hK using hK
  set K' := 1 + ∑ i, K i with hK'
  have hK'0 : 0 < K' := by
    have : 0 ≤ ∑ i, K i := Finset.sum_nonneg fun i _ => (hK0 i).le
    linarith
  have hKi : ∀ i, K i ≤ K' := fun i => by
    linarith [Finset.single_le_sum (fun j _ => (hK0 j).le) (Finset.mem_univ i)]
  let P : Icc (0 : ℝ) 1 → Prop := fun s => HasTubeGerm τ (Γ s)
  have key : ∀ a b : Icc (0 : ℝ) 1,
      (∀ i t, ‖fderiv ℝ (Γ b i) (t, 0) - fderiv ℝ (Γ a i) (t, 0)‖ ≤ c / K') → P a → P b := by
    rintro a b hab ⟨φ, hφc, hφ⟩
    have hcore : ∀ i t, φ.toFun 1 (L.curve i t) = L.curve i t := fun i t => by
      conv_lhs => rw [← hτ.core i t]
      rw [(hφ i).self_of_nhds t, hΓc]
    have hd : ∀ i t, fderiv ℝ (fun p => φ.toFun 1 (τ i p)) (t, 0) =
        fderiv ℝ (Γ a i) (t, 0) := fun i t => Filter.EventuallyEq.fderiv_eq <| by
      filter_upwards [(continuous_snd.continuousAt (x := ((t, 0) : ℝ × ℂ))).eventually (hφ i)]
        with p hp using hp p.1
    obtain ⟨θ, hθc, hθ⟩ := hstep (hτ.map_isotopy φ hcore) (hΓ b) (hΓp b) (hΓc b) K' hK'0
      (fun i t v => by
        rw [hd]
        exact (hK i a a.2 t v).trans (mul_le_mul_of_nonneg_right (hKi i) (norm_nonneg _)))
      (fun i t => by rw [hd]; exact hab i t)
    refine ⟨φ.trans θ, AmbientIsotopy.compactEnd_trans hφc hθc, fun i => ?_⟩
    filter_upwards [hθ i] with z hz t
    exact hz t
  have hP : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).mpr fun a => ?_
    have hev : ∀ i, ∀ᶠ b in 𝓝 (a : ℝ), ∀ t,
        ‖fderiv ℝ (Γ b i) (t, 0) - fderiv ℝ (Γ a i) (t, 0)‖ < c / K' := fun i => by
      have hI : ∀ᶠ b in 𝓝 (a : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
          ‖fderiv ℝ (Γ b i) (t, 0) - fderiv ℝ (Γ a i) (t, 0)‖ < c / K' :=
        isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
          (((hcont i).sub ((hcont i).comp (continuous_const.prodMk continuous_snd))).norm
            ).continuousAt.eventually (gt_mem_nhds (by simp; positivity))
      filter_upwards [hI] with b hb t
      have hper : ∀ s, Periodic (fun u => fderiv ℝ (Γ s i) (u, 0)) 1 := fun s u =>
        fderiv_periodic_fst (hΓp s i) u 0
      obtain ⟨u, hu, e⟩ := ((hper b).sub (hper a)).exists_mem_Ico₀ one_pos t
      simp only [Pi.sub_apply] at e
      rw [e]
      exact hb u ⟨hu.1, hu.2.le⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually (eventually_all.2 hev)]
      with b hb
    exact propext ⟨key b a fun i t => by rw [norm_sub_rev]; exact (hb i t).le,
      key a b fun i t => (hb i t).le⟩
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  exact (hP.apply_eq_of_preconnectedSpace ⟨1, right_mem_Icc.2 zero_le_one⟩
    ⟨0, left_mem_Icc.2 zero_le_one⟩).mpr h0

end IsOpenTubeFamily

end Canon.Link

end
