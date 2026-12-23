/-
An immersed annulus in general position for the levels of a band of regular values.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Sweep
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition

/-!
# The annulus of the sweep in general position

A small isotopy makes a height take distinct values at the critical points on a smooth embedded
annulus in a band of its regular values, and other values than two given ones. Then on each level
of the band the annulus is tangent to the level at most once, so one of the two signs of a
function cutting out the annulus is nowhere opposite to the height there.

## Main results

* `Manifold3.SeifertIsotopy.exists_polar_chart`
* `Manifold3.SeifertIsotopy.exists_isotopy_separated_values`
* `Manifold3.SeifertIsotopy.exists_isotopy_crossing`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Metric Topology MeasureTheory
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- Small members of a continuous family through the identity keep compact sets in open sets. -/
theorem eventually_mapsTo_of_eq_id {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    {G : P → X → X} (hG : Continuous fun q : P × X => G q.1 q.2) {v₀ : P}
    (h0 : ∀ x, G v₀ x = x) {C O : Set X} (hC : IsCompact C) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∀ᶠ v in 𝓝 v₀, MapsTo (G v) C O :=
  hC.eventually_forall_of_forall_eventually fun x hx =>
    hG.continuousAt.eventually_mem (hO.mem_nhds (by rw [h0]; exact hCO hx))

/-- **Polar coordinates about the closed annulus.** -/
theorem exists_polar_chart {U : Set ℂ} (hU : IsOpen U) (hAU : sweepAnnulus ⊆ U) :
    ∃ (p : ℝ × ℝ → ℂ) (K : Set (ℝ × ℝ)), ContDiff ℝ ∞ p ∧ (∀ w, p w ∈ U) ∧
      (∀ w, Bijective (fderiv ℝ p w)) ∧ IsCompact K ∧ p '' K = sweepAnnulus := by
  let q : ℝ × ℝ → ℂ := fun w => Complex.exp (w.1 + w.2 * Complex.I)
  have hqn : ∀ w, ‖q w‖ = Real.exp w.1 := fun w => by simp [q, Complex.norm_exp]
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmem : ∀ w, q w ∈ sweepAnnulus ↔ w.1 ∈ Icc 0 (Real.log 2) := fun w => by
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, hqn, not_lt, mem_Icc, and_comm,
      Real.one_le_exp_iff, ← Real.le_log_iff_exp_le two_pos]
  obtain ⟨V, W, hV, -, hsubV, hsubW, hVW⟩ := generalized_tube_lemma isCompact_Icc isCompact_Icc
    (hU.preimage (show Continuous q by fun_prop))
    (fun w hw => hAU ((hmem w).2 hw.1) :
      Icc (0 : ℝ) (Real.log 2) ×ˢ Icc (0 : ℝ) (2 * π) ⊆ q ⁻¹' U)
  obtain ⟨δ, hδ, hδV⟩ := isCompact_Icc.exists_cthickening_subset_open hV hsubV
  have hrep : ∀ θ : ℝ, ∃ θ' ∈ Icc (0 : ℝ) (2 * π), ∀ s, q (s, θ) = q (s, θ') := fun θ => by
    refine ⟨toIcoMod Real.two_pi_pos 0 θ, ?_, fun s => ?_⟩
    · have := toIcoMod_mem_Ico Real.two_pi_pos 0 θ
      rw [zero_add] at this
      exact Ico_subset_Icc_self this
    · refine Complex.exp_eq_exp_iff_exists_int.2 ⟨toIcoDiv Real.two_pi_pos 0 θ, ?_⟩
      have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 θ
      simp only [zsmul_eq_mul] at this
      conv_lhs => rw [← this]
      push_cast
      ring
  -- the logarithm of the radius runs over a slightly larger interval
  let m : ℝ := Real.log 2 / 2
  let c : ℝ := (m + δ) * (2 / π)
  have hm : 0 < m := half_pos hlog
  have hc : 0 < c := by positivity
  let l : ℝ → ℝ := fun r => m + c * Real.arctan r
  have hl : ∀ r, l r ∈ Icc (-δ) (Real.log 2 + δ) := fun r => by
    have h1 := Real.neg_pi_div_two_lt_arctan r
    have h2 := Real.arctan_lt_pi_div_two r
    have e : c * (π / 2) = m + δ := by simp only [c]; field_simp
    simp only [l, m] at e ⊢
    constructor <;> nlinarith
  let R : ℝ := Real.tan (m / c)
  have harc : Real.arctan R = m / c := by
    refine Real.arctan_tan (lt_trans (by linarith [Real.pi_pos]) (div_pos hm hc)) ?_
    rw [div_lt_iff₀ hc]
    simp only [c]
    field_simp
    linarith
  refine ⟨fun w => q (l w.1, w.2), Icc (-R) R ×ˢ Icc (0 : ℝ) (2 * π), ?_, fun w => ?_, fun w => ?_,
    isCompact_Icc.prod isCompact_Icc, ?_⟩
  · exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add
      (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_fst)))).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))
  · obtain ⟨θ', hθ', e⟩ := hrep w.2
    show q (l w.1, w.2) ∈ U
    rw [e]
    refine hVW (mk_mem_prod (hδV ?_) (hsubW hθ'))
    obtain ⟨h1, h2⟩ := hl w.1
    refine mem_cthickening_of_dist_le (l w.1) (max 0 (min (Real.log 2) (l w.1))) δ _
      ⟨le_max_left _ _, max_le hlog.le (min_le_left _ _)⟩ ?_
    rw [Real.dist_eq, abs_le]
    rcases max_cases 0 (min (Real.log 2) (l w.1)) with ⟨e₁, f₁⟩ | ⟨e₁, f₁⟩ <;>
      rcases min_cases (Real.log 2) (l w.1) with ⟨e₂, f₂⟩ | ⟨e₂, f₂⟩ <;>
        constructor <;> linarith [le_max_right 0 (min (Real.log 2) (l w.1)),
          le_max_left 0 (min (Real.log 2) (l w.1))]
  · obtain ⟨k, hk, hd1⟩ : ∃ k : ℝ, k ≠ 0 ∧ HasDerivAt l k w.1 :=
      ⟨_, by positivity, ((Real.hasDerivAt_arctan w.1).const_mul c).const_add m⟩
    have hd := ((Complex.ofRealCLM.hasFDerivAt (x := l w.1)).comp w
      (hd1.hasFDerivAt.comp w (hasFDerivAt_fst (𝕜 := ℝ) (p := w)))).add
      (((Complex.ofRealCLM.hasFDerivAt (x := w.2)).comp w
        (hasFDerivAt_snd (𝕜 := ℝ) (p := w))).mul_const Complex.I)
    have hd' : HasFDerivAt (fun w : ℝ × ℝ => q (l w.1, w.2)) _ w :=
      HasFDerivAt.cexp hd
    rw [hd'.fderiv]
    refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun z => ?_⟩
    · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero,
        Complex.exp_ne_zero, false_or] at hu
      have h1 := congrArg Complex.re hu
      have h2 := congrArg Complex.im hu
      simp at h1 h2
      exact Prod.ext (h1.resolve_right hk) h2
    · refine ⟨((z / Complex.exp ((l w.1 : ℂ) + (w.2 : ℂ) * Complex.I)).re / k,
        (z / Complex.exp ((l w.1 : ℂ) + (w.2 : ℂ) * Complex.I)).im), ?_⟩
      conv_rhs => rw [← mul_div_cancel₀ z (Complex.exp_ne_zero ((l w.1 : ℂ) + (w.2 : ℂ) * Complex.I))]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      refine congrArg (fun y : ℂ => Complex.exp (((l w.1 : ℝ) : ℂ) + (w.2 : ℂ) * Complex.I) * y)
        (Complex.ext ?_ ?_) <;> simp
      field_simp
  · have hR : 0 ≤ R := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) (by
      rw [← harc]; exact (Real.arctan_lt_pi_div_two R).le)
    have hends : l (-R) = 0 ∧ l R = Real.log 2 := by
      simp only [l, Real.arctan_neg, harc, mul_neg, mul_div_cancel₀ _ hc.ne', m]
      constructor <;> ring
    have hmono : StrictMono l := fun x y hxy => by
      have := mul_lt_mul_of_pos_left (Real.arctan_strictMono hxy) hc
      simpa only [l, add_lt_add_iff_left] using this
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hmem]
      exact ⟨hends.1 ▸ hmono.monotone hw.1.1, hends.2 ▸ hmono.monotone hw.1.2⟩
    · intro hz
      have hz0 : z ≠ 0 := fun e => hz.2 (by rw [e]; exact mem_ball_self one_pos)
      obtain ⟨θ', hθ', e⟩ := hrep (Complex.log z).im
      have hs : (Complex.log z).re ∈ Icc (l (-R)) (l R) := by
        rw [hends.1, hends.2, ← hmem ((Complex.log z).re, (Complex.log z).im)]
        show Complex.exp _ ∈ sweepAnnulus
        rwa [Complex.re_add_im, Complex.exp_log hz0]
      obtain ⟨r, hr, hre⟩ := intermediate_value_Icc (by linarith)
        (show Continuous l by fun_prop).continuousOn hs
      refine ⟨(r, θ'), ⟨hr, hθ'⟩, ?_⟩
      show q (l r, θ') = z
      rw [hre, ← e]
      show Complex.exp _ = z
      rw [Complex.re_add_im, Complex.exp_log hz0]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Separated critical values.** A small isotopy, supported in a given open set, gives the height distinct values, other than
`t₀` and `t₁`, at its critical points on the annulus in the band `[t₀, t₁]`, and keeps finitely
many compact sets in given open sets. -/
theorem exists_isotopy_separated_values {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {a : ℂ → M} {U : Set ℂ} (hU : IsOpen U) (hAU : sweepAnnulus ⊆ U)
    (ha : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ a U) (hinj : InjOn a sweepAnnulus)
    (himm : ∀ z ∈ sweepAnnulus, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) a z)) {t₀ t₁ : ℝ}
    (h01 : t₀ ≤ t₁) (hreg : ∀ x, h x ∈ Icc t₀ t₁ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {ι : Type*} [Finite ι]
    {C O : ι → Set M} (hC : ∀ i, IsCompact (C i)) (hO : ∀ i, IsOpen (O i))
    (hCO : ∀ i, C i ⊆ O i) {W : Set M} (hW : IsOpen W) (hAW : MapsTo a sweepAnnulus W) :
    ∃ T : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => T q.1 q.2) ∧
      T 0 = Diffeomorph.refl (𝓡 3) M ∞ ∧ (∀ s, ∀ x ∉ W, T s x = x) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ i, MapsTo (T s) (C i) (O i)) ∧
      t₀ ∈ annulusRegular (h ∘ T 1 ∘ a) ∧ t₁ ∈ annulusRegular (h ∘ T 1 ∘ a) ∧
      ∀ z ∈ sweepAnnulus, ∀ z' ∈ sweepAnnulus, fderiv ℝ (h ∘ T 1 ∘ a) z = 0 →
        fderiv ℝ (h ∘ T 1 ∘ a) z' = 0 → h (T 1 (a z)) ∈ Icc t₀ t₁ →
          h (T 1 (a z)) = h (T 1 (a z')) → z = z' := by
  classical
  obtain ⟨p, K₀, hp, hpU, hpbij, hK₀, hpK⟩ := exists_polar_chart hU hAU
  let ψ : ℝ × ℝ → M := a ∘ p
  have hψ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ := ha.comp_contMDiff hp.contMDiff hpU
  have hψimm : ∀ w ∈ K₀, Injective (Thin.modelDeriv ψ w) := fun w hw => by
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) a (p w) :=
      (ha.contMDiffAt (hU.mem_nhds (hpU w))).mdifferentiableAt (by simp)
    rw [show Thin.modelDeriv ψ w = (Thin.modelDeriv a (p w)).comp (fderiv ℝ p w) from
      Thin.modelDeriv_comp hmd ((hp.differentiable (by simp)) w).hasFDerivAt]
    exact (himm _ (hpK ▸ mem_image_of_mem p hw)).comp (hpbij w).injective
  -- a band of regular values round the given one
  obtain ⟨η, hη, hregη⟩ : ∃ η > 0, ∀ x, h x ∈ Icc (t₀ - η) (t₁ + η) →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 := by
    have hcl : IsClosed (h '' {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0}) :=
      by simpa [compl_ofPred] using
        ((Manifold.isOpen_setOf_mfderiv_ne_zero hh).isClosed_compl.isCompact.image
          hh.continuous).isClosed
    obtain ⟨η, hη, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open hcl.isOpen_compl
      (show Icc t₀ t₁ ⊆ (h '' {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0})ᶜ by
        rintro _ ht ⟨x, hx, rfl⟩
        exact hreg x ht hx)
    refine ⟨η, hη, fun x hx hd => ?_⟩
    refine hsub (mem_cthickening_of_dist_le (h x) (max t₀ (min t₁ (h x))) η _
      ⟨le_max_left _ _, max_le h01 (min_le_left _ _)⟩ ?_) ⟨x, hd, rfl⟩
    rw [Real.dist_eq, abs_le]
    rcases max_cases t₀ (min t₁ (h x)) with ⟨e₁, f₁⟩ | ⟨e₁, f₁⟩ <;>
      rcases min_cases t₁ (h x) with ⟨e₂, f₂⟩ | ⟨e₂, f₂⟩ <;>
        constructor <;> linarith [hx.1, hx.2, le_max_left t₀ (min t₁ (h x)),
          le_max_right t₀ (min t₁ (h x))]
  let K : Set (ℝ × ℝ) := K₀ ∩ (h ∘ ψ) ⁻¹' Icc (t₀ - η) (t₁ + η)
  have hK : IsCompact K :=
    hK₀.inter_right (isClosed_Icc.preimage (hh.continuous.comp hψ.continuous))
  -- Morse on the band
  have hAc : IsCompact (a '' sweepAnnulus) :=
    ((isCompact_closedBall 0 2).diff isOpen_ball).image_of_continuousOn (ha.continuousOn.mono hAU)
  obtain ⟨N, Φ, hΦsm, hΦz, hΦW, hjets⟩ :=
    Thin.exists_supported_family hh hAc.isClosed hW hAW.image_subset
  set μ : Measure (Fin N → ℝ) := volume
  have := Thin.neBot_ae_inf_nhds μ (0 : Fin N → ℝ)
  have hΦc : Continuous fun q : (Fin N → ℝ) × M => Φ q.1 q.2 := hΦsm.continuous
  have hΦ0 : ∀ x, Φ 0 x = x := fun x => by rw [hΦz]; rfl
  have hmorse := Thin.eventually_regular_critical_of_jets μ hh hΦsm hΦz hψ (j := id) contDiff_id hK
    (fun w hw hx => hjets _ (mem_image_of_mem a (hpK ▸ mem_image_of_mem p hw.1)) hx)
    fun w hw _ => Or.inl ⟨hψimm w hw.1, hregη _ hw.2⟩
  have hclose : ∀ᶠ v in 𝓝 (0 : Fin N → ℝ), ∀ x, |h (Φ v x) - h x| < η / 2 :=
    (isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
      (((hh.continuous.comp hΦc).sub (hh.continuous.comp continuous_snd)).abs.continuousAt
        (x := ((0 : Fin N → ℝ), x))).eventually_lt continuousAt_const
          (by simp [hΦ0, half_pos hη])).mono fun v hv x => hv x (mem_univ x)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun i =>
    eventually_mapsTo_of_eq_id (G := fun v x => Φ v x) hΦc hΦ0 (hC i) (hO i) (hCO i))
  obtain ⟨v, hv, hvη, hvr⟩ := (hmorse.and ((hclose.and (Metric.ball_mem_nhds _ hr)).filter_mono
    inf_le_right)).exists
  let ψ₁ : ℝ × ℝ → M := Φ v ∘ ψ
  have hψ₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ ψ₁ := (Φ v).contMDiff.comp hψ
  have hg₁ : ContDiff ℝ ∞ (h ∘ ψ₁) := (hh.comp hψ₁).contDiff
  let K₁ : Set (ℝ × ℝ) := K₀ ∩ (h ∘ ψ₁) ⁻¹' Icc (t₀ - η / 2) (t₁ + η / 2)
  have hK₁ : IsCompact K₁ := hK₀.inter_right (isClosed_Icc.preimage hg₁.continuous)
  have hK₁K : K₁ ⊆ K := fun w hw => by
    obtain ⟨h1, h2⟩ : t₀ - η / 2 ≤ h (Φ v (ψ w)) ∧ h (Φ v (ψ w)) ≤ t₁ + η / 2 := hw.2
    obtain ⟨h3, h4⟩ := abs_lt.1 (hvη (ψ w))
    exact ⟨hw.1, show t₀ - η ≤ h (ψ w) by linarith, show h (ψ w) ≤ t₁ + η by linarith⟩
  have hreg₁ : ∀ w ∈ K₁, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (ψ₁ w) ≠ 0 := fun w hw => by
    obtain ⟨h1, h2⟩ : t₀ - η / 2 ≤ h (ψ₁ w) ∧ h (ψ₁ w) ≤ t₁ + η / 2 := hw.2
    exact hregη _ ⟨by linarith, by linarith⟩
  have hcl : IsClosed {w | fderiv ℝ (h ∘ ψ₁) w = 0} :=
    isClosed_eq (hg₁.continuous_fderiv (by simp)) continuous_const
  have hiso : ∀ w ∈ K₁, fderiv ℝ (h ∘ ψ₁) w = 0 →
      ∀ᶠ x in 𝓝 w, fderiv ℝ (h ∘ ψ₁) x = 0 → x = w := fun w hw h0 => by
    refine Thin.eventually_eq_of_zero (((hg₁.fderiv_right (m := ∞) le_rfl).differentiable
      (by simp)) w).hasFDerivAt ((injective_iff_map_eq_zero _).2 fun u hu => ?_) h0
    by_contra hu0
    obtain ⟨u', hu'⟩ := (Thin.surjective_iff_nondegenerate _).1 (hv w (hK₁K hw) h0) u hu0
    exact hu' (DFunLike.congr_fun hu u')
  have hfin : (K₁ ∩ {w | fderiv ℝ (h ∘ ψ₁) w = 0}).Finite :=
    (Thin.finite_setOf_of_isolated hK₁ (hcl.inter hK₁.isClosed)
      fun w hw => (hiso w hw.2 hw.1).mono fun _ hy hy' => hy hy'.1).subset
        fun w hw => ⟨hw.1, hw.2, hw.1⟩
  -- the shift
  set Q : Finset M := hfin.toFinset.image ψ₁
  have hQreg : ∀ x ∈ Q, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0 := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    exact hreg₁ w (hfin.mem_toFinset.1 hw).1
  set n : M → ℝ := fun x => if hx : x ∈ Q then ((Q.equivFin ⟨x, hx⟩ : ℕ) : ℝ) + 1 else 0
  have hn0 : ∀ x ∈ Q, n x ≠ 0 := fun x hx => by
    simp only [n, dif_pos hx]
    positivity
  have hninj : ∀ x ∈ Q, ∀ y ∈ Q, n x = n y → x = y := fun x hx y hy e => by
    simp only [n, dif_pos hx, dif_pos hy, add_left_inj, Nat.cast_inj] at e
    exact congrArg Subtype.val (Q.equivFin.injective (Fin.ext e))
  have hQW : ∀ x ∈ Q, x ∈ W := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    by_contra hout
    refine hout ?_
    rw [show ψ₁ w = ψ w from (Φ v).injective (hΦW _ hout v)]
    exact hAW (hpK ▸ mem_image_of_mem p (hfin.mem_toFinset.1 hw).1.1)
  obtain ⟨Θ, hΘ, hΘ0, hshift, hΘW, -⟩ := Thin.exists_shift_flow hh Q hQreg n hW hQW
  have hz0 : ∀ x, Θ 0 x = x := fun x => by rw [hΘ0]; rfl
  have hG : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => h (Θ q.1 (ψ₁ q.2)) := ((hh.comp hΘ).comp
    (contDiff_fst.contMDiff.prodMk (hψ₁.comp contDiff_snd.contMDiff))).contDiff
  have h0ψ : (fun w => h (Θ 0 (ψ₁ w))) = h ∘ ψ₁ := funext fun w => congrArg h (hz0 _)
  have eG := Thin.eventually_shift hG hK₁ (c := fun w => n (ψ₁ w)) fun w hw h0 => by
    simp only [h0ψ] at h0 ⊢
    exact ⟨Thin.eventually_eq_add_of_tendsto (h := h) (Θ := fun ε => ⇑(Θ ε)) hψ₁.continuous hz0
      (hshift _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 ⟨hw, h0⟩))), hiso w hw h0⟩
  have hΘc : Continuous fun q : ℝ × M => Θ q.1 q.2 := hΘ.continuous
  have hclose₂ : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x, |h (Θ ε x) - h x| < η / 2 :=
    (isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
      (((hh.continuous.comp hΘc).sub (hh.continuous.comp continuous_snd)).abs.continuousAt
        (x := ((0 : ℝ), x))).eventually_lt continuousAt_const
          (by simp [hz0, half_pos hη])).mono fun ε hε x => hε x (mem_univ x)
  -- the track of the first motion
  let Γ : ℝ × M → M := fun q => Φ (q.1 • v) q.2
  have hΓ : Continuous Γ :=
    hΦc.comp ((continuous_fst.smul continuous_const).prodMk continuous_snd)
  have hΓO : ∀ i, Γ '' (Icc (0 : ℝ) 1 ×ˢ C i) ⊆ O i := fun i => by
    rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
    refine hball (lt_of_le_of_lt ?_ hvr) i hx
    rw [dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg v) hs.2
  obtain ⟨ρ, hρ, hΘball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun i =>
    eventually_mapsTo_of_eq_id (G := fun ε x => Θ ε x) hΘc hz0 ((isCompact_Icc.prod (hC i)).image hΓ) (hO i) (hΓO i))
  have hsep : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ x ∈ Q, h x + n x * ε ≠ t₀ ∧ h x + n x * ε ≠ t₁ ∧
      ∀ y ∈ Q, x ≠ y → h x + n x * ε ≠ h y + n y * ε := by
    have key : ∀ A N B : ℝ, N ≠ 0 → ∀ᶠ ε in 𝓝[≠] (0 : ℝ), A + N * ε ≠ B := fun A N B hN => by
      rcases eq_or_ne A B with rfl | hA0
      · filter_upwards [eventually_mem_nhdsWithin] with ε hε
        simpa [hN] using hε
      · exact (((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 A
          (by simp)).eventually_ne hA0).filter_mono nhdsWithin_le_nhds
    refine (eventually_all_finset Q).2 fun x hx => (key _ _ t₀ (hn0 x hx)).and
      ((key _ _ t₁ (hn0 x hx)).and ((eventually_all_finset Q).2 fun y hy =>
        eventually_imp_distrib_left.2 fun hxy => ?_))
    filter_upwards [key (h x - h y) (n x - n y) 0
      (sub_ne_zero.2 fun e => hxy (hninj x hx y hy e))] with ε hε e
    exact hε (by linarith [sub_mul (n x) (n y) ε])
  obtain ⟨ε, ⟨hεG, hεη, hερ⟩, hεQ⟩ :=
    (((eG.and (hclose₂.and (Metric.ball_mem_nhds _ hρ))).filter_mono nhdsWithin_le_nhds).and
      hsep).exists
  let T : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M := fun s => (Φ (s • v)).trans (Θ (s * ε))
  have hT1 : ∀ x, T 1 x = Θ ε (Φ v x) := fun x => by
    show Θ (1 * ε) (Φ ((1 : ℝ) • v) x) = _
    rw [one_mul, one_smul]
  have hcrit : ∀ z ∈ sweepAnnulus, fderiv ℝ (h ∘ T 1 ∘ a) z = 0 →
      h (T 1 (a z)) ∈ Icc t₀ t₁ →
        Φ v (a z) ∈ Q ∧ h (T 1 (a z)) = h (Φ v (a z)) + n (Φ v (a z)) * ε := by
    intro z hz h0 hb
    obtain ⟨w, hw, rfl⟩ : z ∈ p '' K₀ := hpK.symm ▸ hz
    have e := abs_lt.1 (hεη (ψ₁ w))
    rw [hT1] at hb ⊢
    have hwK : w ∈ K₁ := by
      simp only [ψ₁, ψ, comp_apply] at e
      exact ⟨hw, show t₀ - η / 2 ≤ h (Φ v (a (p w))) by linarith [hb.1],
        show h (Φ v (a (p w))) ≤ t₁ + η / 2 by linarith [hb.2]⟩
    have hd : DifferentiableAt ℝ (h ∘ T 1 ∘ a) (p w) :=
      ((hh.comp (T 1).contMDiff).comp_contMDiffOn ha).contDiffOn.differentiableOn (by simp)
        |>.differentiableAt (hU.mem_nhds (hpU w))
    have hzero : fderiv ℝ (fun x => h (Θ ε (ψ₁ x))) w = 0 := by
      rw [show (fun x => h (Θ ε (ψ₁ x))) = (h ∘ T 1 ∘ a) ∘ p from
          funext fun x => congrArg h (hT1 _).symm,
        fderiv_comp w hd ((hp.differentiable (by simp)) w), h0, ContinuousLinearMap.zero_comp]
    obtain ⟨hc, -, hval⟩ := hεG w hwK hzero
    rw [h0ψ] at hc
    refine ⟨Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 ⟨hwK, hc⟩), ?_⟩
    simpa [ψ₁, ψ, hz0] using hval
  refine ⟨T, ?_, ?_, fun s x hx => ?_, fun s hs i x hx => ?_, fun z hz hv' h0 => ?_, fun z hz hv' h0 => ?_,
    fun z hz z' hz' h0 h0' hb he => ?_⟩
  · exact hΘ.comp (((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk
      (hΦsm.comp (((contDiff_id.smul contDiff_const).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)))
  · refine Diffeomorph.ext fun x => ?_
    show Θ (0 * ε) (Φ ((0 : ℝ) • v) x) = x
    rw [zero_mul, zero_smul, hΦ0, hz0]
  · show Θ (s * ε) (Φ (s • v) x) = x
    rw [hΦW x hx, hΘW x hx]
  · refine hΘball (lt_of_le_of_lt ?_ hερ) i ⟨(s, x), ⟨hs, hx⟩, rfl⟩
    rw [dist_zero_right, dist_zero_right, norm_mul, Real.norm_eq_abs s, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg ε) hs.2
  · obtain ⟨hQ, he⟩ := hcrit z hz h0
      ⟨(show h (T 1 (a z)) = t₀ from hv').ge, (show h (T 1 (a z)) = t₀ from hv').le.trans h01⟩
    exact (hεQ _ hQ).1 (he.symm.trans hv')
  · obtain ⟨hQ, he⟩ := hcrit z hz h0
      ⟨h01.trans (show h (T 1 (a z)) = t₁ from hv').ge, (show h (T 1 (a z)) = t₁ from hv').le⟩
    exact (hεQ _ hQ).2.1 (he.symm.trans hv')
  · obtain ⟨hQ, e⟩ := hcrit z hz h0 hb
    obtain ⟨hQ', e'⟩ := hcrit z' hz' h0' (he ▸ hb)
    by_contra hne
    exact (hεQ _ hQ).2.2 _ hQ' (fun eq => hne (hinj hz hz' ((Φ v).injective eq)))
      (e.symm.trans (he.trans e'))

/-- **The crossing isotopy.** A small isotopy, supported in a given open set, of a smooth embedded annulus, cut out by a function
with nonzero differential on it, gives on every level of a band of regular values a function
cutting out the annulus whose differential is nowhere there a nonpositive multiple of that of the
height, makes the two ends of the band regular on the annulus, and keeps finitely many compact
sets in given open sets. -/
theorem exists_isotopy_crossing {h : M → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {a : ℂ → M} {U : Set ℂ} (hU : IsOpen U) (hAU : sweepAnnulus ⊆ U)
    (ha : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ a U) (hinj : InjOn a sweepAnnulus)
    (himm : ∀ z ∈ sweepAnnulus, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) a z)) {F : M → ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (hF0 : ∀ z ∈ U, F (a z) = 0)
    (hFd : ∀ z ∈ sweepAnnulus, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F (a z) ≠ 0) {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁)
    (hreg : ∀ x, h x ∈ Icc t₀ t₁ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {ι : Type*} [Finite ι]
    {C O : ι → Set M} (hC : ∀ i, IsCompact (C i)) (hO : ∀ i, IsOpen (O i))
    (hCO : ∀ i, C i ⊆ O i) {W : Set M} (hW : IsOpen W) (hAW : MapsTo a sweepAnnulus W) :
    ∃ T : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × M => T q.1 q.2) ∧
      T 0 = Diffeomorph.refl (𝓡 3) M ∞ ∧ (∀ s, ∀ x ∉ W, T s x = x) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ i, MapsTo (T s) (C i) (O i)) ∧
      t₀ ∈ annulusRegular (h ∘ T 1 ∘ a) ∧ t₁ ∈ annulusRegular (h ∘ T 1 ∘ a) ∧
      ∀ s ∈ Icc t₀ t₁, ∃ G : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G ∧
        (∀ x ∈ (T 1 ∘ a) '' sweepAnnulus, G x = 0) ∧ ∀ x ∈ (T 1 ∘ a) '' sweepAnnulus, h x = s →
          ∀ c : ℝ, c ≤ 0 →
            mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ c • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x := by
  obtain ⟨T, hT, hT0, hTW, hTC, hr₀, hr₁, hsepv⟩ :=
    exists_isotopy_separated_values hh hU hAU ha hinj himm h01 hreg hC hO hCO hW hAW
  refine ⟨T, hT, hT0, hTW, hTC, hr₀, hr₁, fun s hs => ?_⟩
  let G : M → ℝ := F ∘ (T 1).symm
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := hF.comp (T 1).symm.contMDiff
  have hG0 : ∀ z ∈ U, G (T 1 (a z)) = 0 := fun z hz => by simpa [G] using hF0 z hz
  have hGd : ∀ z ∈ sweepAnnulus, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (T 1 (a z)) ≠ 0 := fun z hz e => by
    refine hFd z hz ?_
    rw [show F = G ∘ T 1 from funext fun x => by simp [G],
      mfderiv_comp _ (hG.mdifferentiableAt (by simp)) ((T 1).contMDiff.mdifferentiableAt (by simp)),
      e]
    exact ContinuousLinearMap.zero_comp _
  -- a nonzero multiple makes a critical point of the height
  have hcrit : ∀ z ∈ sweepAnnulus, ∀ c : ℝ,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (T 1 (a z)) = c • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (T 1 (a z)) →
        fderiv ℝ (h ∘ T 1 ∘ a) z = 0 := by
    intro z hz c hc
    have hc0 : c ≠ 0 := fun e => hGd z hz (hc.trans (by rw [e]; exact zero_smul ℝ _))
    have hb : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (T 1 ∘ a) z :=
      (((T 1).contMDiff.comp_contMDiffOn ha).contMDiffAt
        (hU.mem_nhds (hAU hz))).mdifferentiableAt (by simp)
    have h2 : fderiv ℝ (G ∘ T 1 ∘ a) z = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq (f₁ := G ∘ T 1 ∘ a) (f := fun _ => (0 : ℝ))
        (eventually_of_mem (hU.mem_nhds (hAU hz)) hG0), fderiv_fun_const]
      rfl
    rw [← mfderiv_eq_fderiv, mfderiv_comp z (hG.mdifferentiableAt (by simp)) hb] at h2
    rw [← mfderiv_eq_fderiv, mfderiv_comp z (hh.mdifferentiableAt (by simp)) hb]
    ext u
    have h3 := DFunLike.congr_fun h2 u
    simp only [comp_apply, hc] at h3
    exact (smul_eq_zero.1 h3).resolve_left hc0
  by_cases hneg : ∃ z ∈ sweepAnnulus, h (T 1 (a z)) = s ∧ ∃ c : ℝ, c ≤ 0 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (T 1 (a z)) = c • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (T 1 (a z))
  · obtain ⟨z, hz, hzs, c, hc, e⟩ := hneg
    refine ⟨-G, hG.neg, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      simp [hG0 w (hAU hw)]
    rintro _ ⟨w, hw, rfl⟩ hws d hd ed
    rw [mfderiv_neg] at ed
    have ed' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (T 1 (a w)) =
        (-d) • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (T 1 (a w)) :=
      (neg_eq_iff_eq_neg.1 ed).trans (neg_smul d _).symm
    obtain rfl : w = z := hsepv w hw z hz (hcrit w hw _ ed') (hcrit z hz _ e)
      (hws.symm ▸ hs) (hws.trans hzs.symm)
    have hh0 := hreg (T 1 (a w)) (hws.symm ▸ hs)
    have hdc : -d = c := smul_left_injective ℝ hh0 (ed'.symm.trans e)
    exact hGd w hw (e.trans (by rw [show c = 0 by linarith]; exact zero_smul ℝ _))
  · push Not at hneg
    refine ⟨G, hG, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hG0 w (hAU hw)
    · rintro _ ⟨w, hw, rfl⟩ hws d hd
      exact hneg w hw hws d hd

end Manifold3.SeifertIsotopy
