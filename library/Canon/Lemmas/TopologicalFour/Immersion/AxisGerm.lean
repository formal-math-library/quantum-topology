/-
Realising germs of diffeomorphisms which fix an axis by supported families keeping the axis.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Surface.PlaneIsotopy
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Germs fixing an axis

A germ at a point `(0, t₀)` of a diffeomorphism of `P × ℝ` with positive Jacobian which fixes the
axis `0 × ℝ` pointwise is the germ of the end of a family supported in any given neighbourhood of
the point, and every stage of the family keeps the axis.  The differential is first joined to the
identity through linear maps fixing the axis; what remains is joined to it by straight lines.
The end of such a family maps a segment of the axis onto itself as soon as it fixes both its ends.

## Main results

* `TopologicalFour.exists_supportedFamily_axisGerm`: the family.
* `TopologicalFour.image_axis_segment`: the segment is kept.
-/

open Set Function Filter Manifold Metric
open scoped ContDiff Topology

noncomputable section

namespace TopologicalFour

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] in
/-- A shear of `P × ℝ` along the second factor has determinant one. -/
theorem det_axisShear (lam : P →ₗ[ℝ] ℝ) :
    LinearMap.det ((LinearMap.fst ℝ P ℝ).prod (lam ∘ₗ LinearMap.fst ℝ P ℝ + LinearMap.snd ℝ P ℝ)) =
      1 := by
  set N : (P →ₗ[ℝ] ℝ) → (P × ℝ →ₗ[ℝ] P × ℝ) := fun μ =>
    (LinearMap.fst ℝ P ℝ).prod (μ ∘ₗ LinearMap.fst ℝ P ℝ + LinearMap.snd ℝ P ℝ)
  have hN : ∀ μ ν, N μ ∘ₗ N ν = N (μ + ν) := fun μ ν =>
    LinearMap.ext fun w => Prod.ext rfl (by simp [N]; ring)
  let e : (P × ℝ) ≃ₗ[ℝ] P × ℝ :=
    LinearEquiv.prodCongr (LinearEquiv.refl ℝ P) (LinearEquiv.smulOfUnit (Units.mk0 2 two_ne_zero))
  have hconj : N (lam + lam) = e.toLinearMap ∘ₗ N lam ∘ₗ e.symm.toLinearMap := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := e.surjective w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
    refine Prod.ext rfl ?_
    show (lam + lam) v.1 + (2 : ℝ) * v.2 = (2 : ℝ) * (lam v.1 + v.2)
    rw [LinearMap.add_apply]
    ring
  have hne : LinearMap.det (N lam) ≠ 0 := by
    intro h0
    have h := congrArg LinearMap.det (hN (-lam) lam)
    rw [LinearMap.det_comp, h0, mul_zero, neg_add_cancel,
      show N 0 = LinearMap.id from LinearMap.ext fun w => Prod.ext rfl (by simp [N]),
      LinearMap.det_id] at h
    exact zero_ne_one h
  have h := congrArg LinearMap.det (hN lam lam)
  rw [LinearMap.det_comp, hconj, LinearMap.det_conj] at h
  exact mul_right_cancel₀ hne (h.trans (one_mul _).symm)

/-- **Germs fixing the axis.**  A germ at `(0, t₀)` with positive Jacobian which fixes the axis
is realised in any neighbourhood by a supported family which keeps the axis. -/
theorem exists_supportedFamily_axisGerm {O : Set (P × ℝ)} (hO : IsOpen O) {t₀ : ℝ}
    (ht₀ : ((0 : P), t₀) ∈ O) {G : P × ℝ → P × ℝ}
    (hG : ∀ᶠ z in 𝓝 ((0 : P), t₀), ContDiffAt ℝ ∞ G z)
    (hfix : ∀ᶠ r in 𝓝 t₀, G (0, r) = (0, r)) (hdet : 0 < (fderiv ℝ G (0, t₀)).det) :
    ∃ Θ : ℝ → P × ℝ → P × ℝ, IsSupportedFamily O Θ ∧
      (∀ t z, (Θ t z).1 = 0 ↔ z.1 = 0) ∧ ∀ᶠ z in 𝓝 ((0 : P), t₀), Θ 1 z = G z := by
  set c : P × ℝ := ((0 : P), t₀) with hc
  have hGc : G c = c := hfix.self_of_nhds
  have hGd : DifferentiableAt ℝ G c := hG.self_of_nhds.differentiableAt (by simp)
  set L := fderiv ℝ G c with hL
  have hLaxis : L (0, 1) = (0, 1) := by
    have hline : HasDerivAt (fun r : ℝ => ((0 : P), r)) ((0 : P), (1 : ℝ)) t₀ :=
      (hasDerivAt_const t₀ (0 : P)).prodMk (hasDerivAt_id t₀)
    exact (hGd.hasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => ((0 : P), r)) t₀ hline).unique
      (hline.congr_of_eventuallyEq hfix)
  let M : P →L[ℝ] P :=
    (ContinuousLinearMap.fst ℝ P ℝ).comp (L.comp (ContinuousLinearMap.inl ℝ P ℝ))
  let lam : P →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ P ℝ).comp (L.comp (ContinuousLinearMap.inl ℝ P ℝ))
  have hLform : ∀ w : P × ℝ, L w = (M w.1, lam w.1 + w.2) := fun w => by
    have hw : w = (w.1, 0) + w.2 • ((0 : P), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, hLaxis]
    ext <;> simp [M, lam]
  have hM : 0 < LinearMap.det (M : P →ₗ[ℝ] P) := by
    have h : (L : P × ℝ →ₗ[ℝ] P × ℝ) = ((LinearMap.fst ℝ P ℝ).prod (0 ∘ₗ LinearMap.fst ℝ P ℝ +
        LinearMap.snd ℝ P ℝ)) ∘ₗ (M : P →ₗ[ℝ] P).prodMap LinearMap.id ∘ₗ
          ((LinearMap.fst ℝ P ℝ).prod ((lam : P →ₗ[ℝ] ℝ) ∘ₗ LinearMap.fst ℝ P ℝ +
            LinearMap.snd ℝ P ℝ)) :=
      LinearMap.ext fun w => (hLform w).trans (Prod.ext (by simp) (by simp))
    have h' : LinearMap.det (L : P × ℝ →ₗ[ℝ] P × ℝ) = LinearMap.det (M : P →ₗ[ℝ] P) := by
      rw [h, LinearMap.det_comp, LinearMap.det_comp, det_axisShear, det_axisShear,
        LinearMap.det_prodMap, LinearMap.det_id]
      ring
    exact h' ▸ hdet
  obtain ⟨A, hA, hAs, hA0, hA1⟩ := Surface.Plane.exists_linear_family M hM
  have hAinj : ∀ t v, A t v = 0 → v = 0 := fun t v hv =>
    (LinearMap.equivOfDetNeZero (A t : P →ₗ[ℝ] P) (hA t).ne').injective
      (hv.trans (map_zero _).symm)
  let axis : Submodule ℝ (P × ℝ) := LinearMap.ker (LinearMap.fst ℝ P ℝ)
  -- the differential
  let fA : ℝ → P × ℝ → P × ℝ := fun s z => (A (1 - s) z.1, z.2 + s * lam z.1)
  have hfA : ContDiff ℝ ∞ (uncurry fA) :=
    (hAs.comp ((contDiff_const.sub contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd))).prodMk
      ((contDiff_snd.comp contDiff_snd).add
        (contDiff_fst.mul (lam.contDiff.comp (contDiff_fst.comp contDiff_snd))))
  have hfAc : ∀ s, fA s c = c := fun s => by simp [fA, hc]
  have hfAd : ∀ s z, HasFDerivAt (fA s)
      (((A (1 - s)).comp (ContinuousLinearMap.fst ℝ P ℝ)).prod (ContinuousLinearMap.snd ℝ P ℝ +
        s • lam.comp (ContinuousLinearMap.fst ℝ P ℝ))) z := fun s z =>
    ((A (1 - s)).hasFDerivAt.comp z hasFDerivAt_fst).prodMk
      (hasFDerivAt_snd.add (((lam.hasFDerivAt).comp z hasFDerivAt_fst).const_mul s))
  obtain ⟨ΘA, τA, hΘA, -, hkeepA, -, -, hτA, -, hextA⟩ :=
    exists_supportedFamily_extending_keeping (K := {c}) (V := ∅) (f := fA) isCompact_singleton
      isOpen_univ (subset_univ _) hfA.contDiffOn (fun z _ => by simp [fA, hA1]) hO isOpen_empty
      (fun s y hy => hy.1.elim) (fun s _ => injOn_singleton _ _)
      (fun s _ z _ => by
        have hi : Injective ((fderiv ℝ (fA s) z : P × ℝ →ₗ[ℝ] P × ℝ)) := by
          rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
          intro w hw
          change fderiv ℝ (fA s) z w = 0 at hw
          rw [(hfAd s z).fderiv] at hw
          have h1 : w.1 = 0 := hAinj _ _ (congrArg Prod.fst hw)
          refine Prod.ext h1 ?_
          simpa [h1] using congrArg Prod.snd hw
        exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩)
      fun s _ z hz => by
        obtain rfl : z = c := hz
        exact Or.inl ((hfAc s).symm ▸ ht₀)
  -- what remains has the identity as differential
  let Li : P × ℝ →L[ℝ] P × ℝ :=
    ((L : P × ℝ →L[ℝ] P × ℝ).toContinuousLinearEquivOfDetNeZero hdet.ne').symm
  have hLi : ∀ w, L (Li w) = w := fun w =>
    (L.toContinuousLinearEquivOfDetNeZero hdet.ne').apply_symm_apply w
  have hLi' : ∀ w, Li (L w) = w := fun w =>
    (L.toContinuousLinearEquivOfDetNeZero hdet.ne').symm_apply_apply w
  let h : P × ℝ → P × ℝ := fun z => Li (G z - c) + c - z
  have hhd : HasFDerivAt h (0 : P × ℝ →L[ℝ] P × ℝ) c := by
    have h1 := (((Li.hasFDerivAt).comp c (hGd.hasFDerivAt.sub_const c)).add_const c).sub
      (hasFDerivAt_id c)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp [← hL, hLi']
  have hhat : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ h z := by
    filter_upwards [hG] with z hz
    exact ((Li.contDiff.contDiffAt.comp z (hz.sub contDiffAt_const)).add contDiffAt_const).sub
      contDiffAt_id
  have hhaxis : ∀ᶠ r in 𝓝 t₀, h (0, r) = 0 := by
    filter_upwards [hfix] with r hr
    have hfixaxis : Li (0, r - t₀) = (0, r - t₀) := by
      conv_lhs => rw [show ((0 : P), r - t₀) = L (0, r - t₀) by rw [hLform]; simp]
      rw [hLi']
    simp only [h, hr, hc, Prod.mk_sub_mk, sub_self, hfixaxis]
    simp
  have hsmall : ∀ᶠ z in 𝓝 c, ‖fderiv ℝ h z‖ ≤ 1 / 2 := by
    have hcont : ContinuousAt (fderiv ℝ h) c := hhat.self_of_nhds.continuousAt_fderiv (by simp)
    have h0 : ‖fderiv ℝ h c‖ < 1 / 2 := by rw [hhd.fderiv, norm_zero]; norm_num
    filter_upwards [hcont.norm.preimage_mem_nhds (Iio_mem_nhds h0)] with z hz using le_of_lt hz
  obtain ⟨ρ, hρ, hρW⟩ := Metric.eventually_nhds_iff.1 (hhat.and hsmall)
  obtain ⟨ρ', hρ', hρ'W⟩ := Metric.eventually_nhds_iff.1 hhaxis
  set W : Set (P × ℝ) := ball c (min ρ ρ') with hW
  have hWat : ∀ z ∈ W, ContDiffAt ℝ ∞ h z ∧ ‖fderiv ℝ h z‖ ≤ 1 / 2 := fun z hz =>
    hρW (lt_of_lt_of_le hz (min_le_left _ _))
  have hproj : ∀ z ∈ W, ((0 : P), z.2) ∈ W ∧ h (0, z.2) = 0 := fun z hz => by
    have hd : dist ((0 : P), z.2) c ≤ dist z c := by
      simp only [hc, Prod.dist_eq, dist_self]
      exact max_le (dist_nonneg.trans (le_max_left _ _)) (le_max_right _ _)
    refine ⟨hd.trans_lt hz, hρ'W ?_⟩
    calc dist z.2 t₀ ≤ dist z c := by simp only [hc, Prod.dist_eq]; exact le_max_right _ _
      _ < ρ' := hz.trans_le (min_le_right _ _)
  let fB : ℝ → P × ℝ → P × ℝ := fun s z => z + s • h z
  have hfB : ContDiffOn ℝ ∞ (uncurry fB) (univ ×ˢ W) := fun p hp =>
    (contDiffAt_snd.add (contDiffAt_fst.smul
      (ContDiffAt.comp p (hWat p.2 hp.2).1 contDiffAt_snd))).contDiffWithinAt
  have hcW : c ∈ W := mem_ball_self (lt_min hρ hρ')
  have hfBc : ∀ s, fB s c = c := fun s => by simp [fB, h, hGc]
  obtain ⟨ΘB, τB, hΘB, -, hkeepB, -, -, hτB, -, hextB⟩ :=
    exists_supportedFamily_extending_keeping (K := {c}) (V := ∅) (f := fB) isCompact_singleton
      isOpen_ball (singleton_subset_iff.2 hcW) hfB (fun z _ => by simp [fB]) hO isOpen_empty
      (fun s y hy => hy.1.elim) (fun s _ => injOn_singleton _ _)
      (fun s _ z hz => by
        obtain rfl : z = c := hz
        have hd : HasFDerivAt (fB s) (ContinuousLinearMap.id ℝ (P × ℝ)) c :=
          ((hasFDerivAt_id c).add (hhd.const_smul s)).congr_fderiv (by simp)
        rw [hd.fderiv]
        exact bijective_id)
      fun s _ z hz => by
        obtain rfl : z = c := hz
        exact Or.inl ((hfBc s).symm ▸ ht₀)
  have hkA : ∀ t z, (ΘA t z).1 = 0 ↔ z.1 = 0 := hkeepA axis fun r _ y _ =>
    ⟨fun hy => hAinj _ _ hy, fun hy => by
      show A (1 - r) y.1 = 0
      rw [show y.1 = 0 from hy, map_zero]⟩
  have hkB : ∀ t z, (ΘB t z).1 = 0 ↔ z.1 = 0 := hkeepB axis fun r hr y hy => by
    show (y + r • h y).1 = 0 ↔ y.1 = 0
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have hb := (convex_ball c (min ρ ρ')).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => (hWat z hz).1.differentiableAt (by simp)) (fun z hz => (hWat z hz).2)
        (hproj y hy).1 hy
      rw [(hproj y hy).2, sub_zero] at hb
      have hy1 : y - (0, y.2) = (y.1, 0) := by ext <;> simp
      rw [hy1, show ‖((y.1, 0) : P × ℝ)‖ = ‖y.1‖ by simp [Prod.norm_def]] at hb
      have h1 : ‖y.1‖ ≤ ‖h y‖ := by
        rw [show y.1 = -(r • (h y).1) from eq_neg_of_add_eq_zero_left h0, norm_neg, norm_smul,
          Real.norm_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (norm_fst_le _)
      exact norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _))
    · have hy' : y = ((0 : P), y.2) := Prod.ext h0 rfl
      rw [hy', (hproj y hy).2]
      simp
  refine ⟨fun t z => ΘA t (ΘB t z), hΘA.comp hΘB,
    fun t z => (hkA t _).trans (hkB t z), ?_⟩
  have hgermA : ∀ᶠ z in 𝓝 c, ΘA 1 z = fA 1 z := by
    filter_upwards [hextA.filter_mono (nhds_le_nhdsSet (mem_singleton c))] with z hz
    rw [hz 1, hτA]
  have hgermB : ∀ᶠ z in 𝓝 c, ΘB 1 z = fB 1 z := by
    filter_upwards [hextB.filter_mono (nhds_le_nhdsSet (mem_singleton c))] with z hz
    rw [hz 1, hτB]
  have htend : Tendsto (fB 1) (𝓝 c) (𝓝 c) := by
    have h1 : ContinuousAt (fB 1) c := by
      have h0 := hhd.continuousAt
      simp only [fB]
      fun_prop
    have h2 := h1.tendsto
    rwa [hfBc 1] at h2
  filter_upwards [hgermB, htend.eventually hgermA] with z hz1 hz2
  rw [hz1, hz2]
  have hA' : ∀ w, fA 1 w = L w := fun w => by
    simp only [fA, sub_self, hA0, hLform, one_mul]
    rw [add_comm]
  rw [hA', show fB 1 z = Li (G z - c) + c by simp [fB, h], map_add, hLi,
    show L c = c by rw [hLform]; simp [hc]]
  abel

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- A continuous injective map which keeps the axis and fixes the ends of a segment of it maps the
segment onto itself. -/
theorem image_axis_segment {Φ : P × ℝ → P × ℝ} (hc : Continuous Φ) (hinj : Injective Φ)
    (hkeep : ∀ z, z.1 = 0 → (Φ z).1 = 0) (h0 : Φ (0, 0) = (0, 0)) (h1 : Φ (0, 1) = (0, 1)) :
    Φ '' (({0} : Set P) ×ˢ Icc (0 : ℝ) 1) = ({0} : Set P) ×ˢ Icc (0 : ℝ) 1 := by
  let θ : ℝ → ℝ := fun r => (Φ (0, r)).2
  have hθ : ∀ r, Φ (0, r) = (0, θ r) := fun r => Prod.ext (hkeep _ rfl) rfl
  have hθc : Continuous θ := continuous_snd.comp (hc.comp (continuous_const.prodMk continuous_id))
  have hθi : Injective θ := fun r s h =>
    congrArg Prod.snd (hinj (show Φ (0, r) = Φ (0, s) by rw [hθ, hθ, h]))
  have e0 : θ 0 = 0 := congrArg Prod.snd h0
  have e1 : θ 1 = 1 := congrArg Prod.snd h1
  have hmono : StrictMono θ := by
    rcases hθc.strictMono_of_inj hθi with h | h
    · exact h
    · exact absurd (h zero_lt_one) (by rw [e0, e1]; norm_num)
  have himg : θ '' Icc 0 1 = Icc 0 1 :=
    Subset.antisymm (by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨e0 ▸ hmono.monotone hr.1, e1 ▸ hmono.monotone hr.2⟩) (by
      have := intermediate_value_Icc zero_le_one hθc.continuousOn
      rwa [e0, e1] at this)
  ext z
  constructor
  · rintro ⟨⟨_, r⟩, ⟨rfl, hr⟩, rfl⟩
    rw [hθ]
    exact ⟨rfl, himg ▸ mem_image_of_mem θ hr⟩
  · rintro ⟨hz0, hz1⟩
    obtain ⟨r, hr, hrz⟩ : z.2 ∈ θ '' Icc 0 1 := himg.symm ▸ hz1
    exact ⟨(0, r), ⟨rfl, hr⟩, by rw [hθ, hrz]; exact Prod.ext hz0.symm rfl⟩

end TopologicalFour
