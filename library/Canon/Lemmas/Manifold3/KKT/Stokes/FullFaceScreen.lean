/-
The integral over the full face as an integral over places of the value on screens.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceReflection
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceSum
import Canon.Lemmas.Manifold3.KKT.Stokes.FullFaceFrame
import Canon.Lemmas.Manifold3.KKT.Stokes.GaugeIndependence

/-!
# The full face read on screens

The integral of a face of one block of all vertices splits into the place of the first vertex and
the screen of the others.  Along each screen the radial derivative of the cutoff integrates to
one, so the integral over screens is that over the window, and in the framing it is the value of
the data on the diagonal, with the sign of the framing.

## Main results

* `Manifold3.KKT.BlockMap.integral_faceDensity_of_screenFlux`: one place, any homogeneous flux.
* `Manifold3.KKT.BlockMap.graphFace_full`: the integral over the full face.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Manifold Jacobi Jacobi.PointClusters Jacobi.Diagram Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {k : ℕ}

/-- The place of the first vertex and the screen of the others. -/
def anchorSplit (k : ℕ) : (Fin (k + 1) → R3) ≃ᵐ R3 × Screens k :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (k + 1) => R3) fun v => v = 0).trans
    ((MeasurableEquiv.funUnique {v : Fin (k + 1) // v = 0} R3).prodCongr
      (MeasurableEquiv.refl (Screens k)))

theorem measurePreserving_anchorSplit (k : ℕ) :
    MeasurePreserving (anchorSplit k) volume (volume.prod volume) := by
  have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (k + 1) => R3) fun v => v = 0
  rw [Measure.volume_eq_prod] at h1
  have h0 : MeasurePreserving (MeasurableEquiv.funUnique {v : Fin (k + 1) // v = 0} R3)
      volume volume := by
    convert volume_preserving_funUnique {v : Fin (k + 1) // v = 0} R3
  refine (h0.prod (MeasurePreserving.id (volume : Measure (Screens k)))).comp ?_
  convert h1 <;> rfl

/-- The offsets with the first vertex at `c` and the screen `y`. -/
def anchoredOffsets (c : R3) (y : Screens k) (v : Fin (k + 1)) : R3 :=
  if h : v = 0 then c else y ⟨v, h⟩

theorem anchorSplit_anchoredOffsets (c : R3) (y : Screens k) :
    anchorSplit k (anchoredOffsets c y) = (c, y) := by
  refine Prod.ext ?_ (funext fun v => ?_)
  · show anchoredOffsets c y (default : {v : Fin (k + 1) // v = 0}).1 = c
    rw [anchoredOffsets, dif_pos (default : {v : Fin (k + 1) // v = 0}).2]
  · show anchoredOffsets c y v.1 = y v
    rw [anchoredOffsets, dif_neg v.2]

theorem anchorSplit_symm_apply (c : R3) (y : Screens k) :
    (anchorSplit k).symm (c, y) = anchoredOffsets c y := by
  rw [← anchorSplit_anchoredOffsets c y]
  exact (anchorSplit k).symm_apply_apply _

theorem anchoredOffsets_zero (c : R3) (y : Screens k) : anchoredOffsets c y 0 = c :=
  dif_pos rfl

theorem anchoredOffsets_screen (c : R3) (y : Screens k) :
    (fun u : {v : Fin (k + 1) // v ≠ 0} => anchoredOffsets c y u.1) = y :=
  funext fun u => dif_neg u.2

theorem continuous_anchoredOffsets (c : R3) :
    Continuous (anchoredOffsets c : Screens k → Fin (k + 1) → R3) :=
  continuous_pi fun v => by
    by_cases h : v = 0 <;> simp only [anchoredOffsets, h, dite_true, dite_false] <;> fun_prop

/-- The screens with distinct points. -/
def distinctScreens (k : ℕ) : Set (Screens k) :=
  {y | Function.Injective (screenOf 0 y)}

theorem isOpen_distinctScreens : IsOpen (distinctScreens k) := by
  have hscr : Continuous fun y : Screens k => screenOf (0 : Fin (k + 1)) y :=
    (screenMap (0 : Fin (k + 1))).continuous.congr fun y => screenMap_apply 0 y
  have : distinctScreens k = ⋂ v, ⋂ v', {y | v = v' ∨ screenOf 0 y v ≠ screenOf 0 y v'} := by
    ext y
    simp only [distinctScreens, mem_ofPred_eq, mem_iInter, Function.Injective]
    exact ⟨fun h v v' => (em _).imp_right fun hv e' => hv (h e'),
      fun h v v' e' => (h v v').resolve_right fun hne => hne e'⟩
  rw [this]
  refine isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun v' => ?_
  by_cases h : v = v'
  · simp [h]
  · simp only [h, false_or]
    exact isOpen_ne_fun ((continuous_apply v).comp hscr) ((continuous_apply v').comp hscr)

theorem continuous_radialNumerator :
    Continuous fun u : Fin (k + 1) → R3 =>
      ∑ v, (innerSL ℝ (u v)).comp (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (k + 1) => R3) v) :=
  continuous_finsetSum _ fun v _ =>
    ((innerSL ℝ).continuous.comp (continuous_apply v)).clm_comp continuous_const

/-- The radial dual is continuous away from the origin. -/
theorem continuousAt_radialDual {u : Fin (k + 1) → R3} (hu : u ≠ 0) :
    ContinuousAt radialDual u := by
  have hne : (∑ v, inner ℝ (u v) (u v)) ≠ 0 := fun h0 => by
    have h1 := radialDual_self hu
    simp only [radialDual] at h1
    rw [h0, inv_zero, zero_smul, zero_apply] at h1
    exact zero_ne_one h1
  exact (((continuous_finsetSum _ fun v _ => Continuous.inner (𝕜 := ℝ) (continuous_apply v)
    (continuous_apply v)).continuousAt).inv₀ hne).smul continuous_radialNumerator.continuousAt

/-- For an odd exponent the power is the sign times its absolute value. -/
theorem pow_eq_sign_mul_abs {d : ℝ} (hd : d ≠ 0) (hk : Odd k) :
    d ^ k = Real.sign d * |d ^ k| := by
  rcases lt_or_gt_of_ne hd with h | h
  · rw [Real.sign_of_neg h, abs_of_neg (hk.pow_neg h)]
    ring
  · rw [Real.sign_of_pos h, abs_of_pos (pow_pos h k), one_mul]

/-- The integral over offsets is the iterated integral over the place of the first vertex and the
screens. -/
theorem integral_eq_integral_anchoredOffsets {F : (Fin (k + 1) → R3) → ℝ} (hF : Integrable F) :
    (∀ᵐ c, Integrable fun y : Screens k => F (anchoredOffsets c y)) ∧
      ∫ q, F q = ∫ c, ∫ y : Screens k, F (anchoredOffsets c y) := by
  have hsplit := (measurePreserving_anchorSplit k).symm
  have hFi : Integrable (Function.uncurry fun c y => F
      (anchoredOffsets c y)) (volume.prod volume) := by
    refine ((hsplit.integrable_comp_emb (anchorSplit k).symm.measurableEmbedding).2 hF).congr
      (Eventually.of_forall fun x => ?_)
    exact congrArg F (anchorSplit_symm_apply x.1 x.2)
  have hFint : ∫ q, F q =
      ∫ c, ∫ y, F (anchoredOffsets c y) := by
    rw [integral_integral hFi, ← hsplit.integral_comp
      (anchorSplit k).symm.measurableEmbedding F]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      congrArg F (anchorSplit_symm_apply x.1 x.2))
  exact ⟨hFi.prod_right_ae, hFint⟩

namespace BlockMap

variable {ι : Type*} {cl : Option (Fin (k + 1)) → ι} (f : BlockMap cl)

variable (hfull : ∀ u, f.first (some u) = some 0)
include hfull

theorem dilation_anchoredOffsets (s : ℝ) (c : R3) (y : Screens k) :
    f.dilation s (anchoredOffsets c y) = anchoredOffsets c (s • y) := by
  funext v
  rcases eq_or_ne v 0 with rfl | hv
  · simp [dilation, hfull, anchoredOffsets]
  · simp [dilation, hfull, Ne.symm hv, anchoredOffsets, hv]

theorem scaleMap_zero_anchoredOffsets (c : R3) (y : Screens k) :
    f.scaleMap 0 (anchoredOffsets c y) = fun _ => c :=
  funext fun v => by simp [scaleMap, hfull, position_apply, anchoredOffsets_zero]

variable [DecidableEq ι]

/-- Distinct screens at a place other than the origin are generic offsets. -/
theorem anchoredOffsets_mem_genericSet {U : Set (Fin (k + 1) → R3)} {c : R3}
    (hcU : (fun _ => c) ∈ U) (hc0 : c ≠ 0) {y : Screens k} (hy : y ∈ distinctScreens k) :
    anchoredOffsets c y ∈ f.genericSet U := by
  refine ⟨by rwa [f.scaleMap_zero_anchoredOffsets hfull], fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨hd', he⟩ := Finset.mem_filter.1 hd
    obtain ⟨hne, -⟩ := (mem_clusterPairs cl).1 hd'
    rcases hd1 : d.1 with _ | a <;> rcases hd2 : d.2 with _ | b <;> rw [hd1, hd2] at hne he
    · exact absurd rfl hne
    · simp [hfull, f.first_none] at he
    · simp [hfull, f.first_none] at he
    · intro h0
      rw [show d = (some a, some b) from Prod.ext hd1 hd2] at h0
      simp only [offsetVector, sub_apply, f.offset_full hfull, anchoredOffsets_screen,
        sub_eq_zero] at h0
      exact hne (congrArg some (hy h0))
  · obtain ⟨-, he⟩ := Finset.mem_filter.1 hd
    rcases hd1 : d.1 with _ | a <;> rcases hd2 : d.2 with _ | b <;> rw [hd1, hd2] at he
    · exact absurd rfl he
    · rw [show d = (none, some b) from Prod.ext hd1 hd2, pairVector_apply,
        f.scaleMap_zero_anchoredOffsets hfull]
      simpa using hc0
    · rw [show d = (some a, none) from Prod.ext hd1 hd2, pairVector_apply,
        f.scaleMap_zero_anchoredOffsets hfull]
      simpa using hc0
    · simp [hfull] at he

/-- The cutoff integrates to one along every ray of distinct screens. -/
theorem ae_integral_ray_blockCutoff [_root_.Nontrivial (Fin (k + 1))]
    {U : Set (Fin (k + 1) → R3)} {c : R3} (hcU : (fun _ => c) ∈ U) (hc0 : c ≠ 0) :
    ∀ᵐ y : Screens k, ∫ s in Ioi (0 : ℝ), s⁻¹ * fderiv ℝ f.blockCutoff
      (anchoredOffsets c (s⁻¹ • y)) (f.movedPart (anchoredOffsets c (s⁻¹ • y))) = 1 := by
  have hne : f.blockPairs.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin (k + 1))
    have heq : f.first (some v) = f.first (some 0) := (hfull v).trans (hfull 0).symm
    exact ⟨(some v, some 0), Finset.mem_filter.2
      ⟨(mem_clusterPairs cl).2 ⟨by simpa using hv, f.cluster_eq heq⟩, heq⟩⟩
  obtain ⟨C, hC⟩ := f.integral_ray (s := f.blockPairs) (ℓ := f.offsetVector)
    (fun d _ s q => f.offsetVector_dilation d s q) hne
  filter_upwards [ae_injective_screenOf (0 : Fin (k + 1))] with y hy
  rw [← ((hC (anchoredOffsets c y)).2.2.2.2
    (f.anchoredOffsets_mem_genericSet hfull hcU hc0 hy).2.1).2]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  simp only [← f.dilation_anchoredOffsets hfull, movedPart_dilation, map_smul, smul_eq_mul]
  exact (mul_assoc _ _ _).symm

/-- The flux of the dual of the radial vector is measurable in the screen. -/
theorem aestronglyMeasurable_flux_screen (hf : f.Nontrivial)
    {p : Fin (k + 1) × Fin 3 → Fin (k + 1) × Fin 3} {T : Finset (Fin (k + 1) × Fin 3)}
    (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    {γ : Fin (k + 1) × Fin 3 → ℝ × (Fin (k + 1) → R3) →
      (ℝ × (Fin (k + 1) → R3)) →L[ℝ] (ℝ × (Fin (k + 1) → R3)) →L[ℝ] ℝ} {t : ℝ}
    {U : Set (Fin (k + 1) → R3)}
    (hcont : ∀ h ∈ T, ContinuousOn (fun q => γ h (t, q)) (f.genericSet U)) {c : R3}
    (hcU : (fun _ => c) ∈ U) (hc0 : c ≠ 0) :
    AEStronglyMeasurable ((distinctScreens k).indicator fun y =>
      fluxDensity hp hT γ (t, anchoredOffsets c y) (radialDual (f.movedPart (anchoredOffsets c y))))
        volume := by
  have hgen := fun y (hy : y ∈ distinctScreens k) =>
    f.anchoredOffsets_mem_genericSet hfull hcU hc0 hy
  refine (aestronglyMeasurable_indicator_iff isOpen_distinctScreens.measurableSet).2
    (ContinuousOn.aestronglyMeasurable (fun y hy => ?_) isOpen_distinctScreens.measurableSet)
  refine (continuousAt_fluxDensity _ _ (γ := fun y => (t, anchoredOffsets c y))
    (fun h hh => ?_) ?_).continuousWithinAt
  · exact ((hcont h hh).comp (continuous_anchoredOffsets c).continuousOn
      hgen).continuousAt (isOpen_distinctScreens.mem_nhds hy)
  · exact ContinuousAt.comp (g := radialDual)
      (continuousAt_radialDual (f.movedPart_ne_zero hf (hgen y hy)))
      (f.movedPart.continuous.comp (continuous_anchoredOffsets c)).continuousAt

/-- **The integral over screens at one place of a homogeneous flux.** -/
theorem integral_faceDensity_of_screenFlux {p : Fin (k + 1) × Fin 3 → Fin (k + 1) × Fin 3}
    {T : Finset (Fin (k + 1) × Fin 3)} (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    {γ : Fin (k + 1) × Fin 3 → ℝ × (Fin (k + 1) → R3) →
      (ℝ × (Fin (k + 1) → R3)) →L[ℝ] (ℝ × (Fin (k + 1) → R3)) →L[ℝ] ℝ} {t : ℝ}
    {U : Set (Fin (k + 1) → R3)} {W : (Fin (k + 1) → R3) → ℝ}
    (hcont : ∀ h ∈ T, ContinuousOn (fun q => γ h (t, q)) (f.genericSet U))
    (hk : Odd k) {c : R3} (hcU : (fun _ => c) ∈ U) (hc0 : c ≠ 0) {L : R3 →ₗ[ℝ] R3}
    (hLinj : Function.Injective L) {S : (Fin (k + 1) → R3) → ℝ}
    (hhomS : ∀ u, Function.Injective u → ∀ s : ℝ, 0 < s → s ^ (3 * k) * S (s • u) = S u)
    (hfluxS : ∀ y ∈ distinctScreens k, ∀ ℓ, fluxDensity hp hT γ (t, anchoredOffsets c y) ℓ =
      ℓ (f.movedPart (anchoredOffsets c y)) * (LinearMap.det L ^ k * S (framedScreen L y)))
    (hc : Integrable fun y => f.faceDensity hp hT W γ t (anchoredOffsets c y)) :
    ∫ y, f.faceDensity hp hT W γ t (anchoredOffsets c y) =
      W (fun _ => c) * Real.sign (LinearMap.det L) * ∫ y in screenWindow 0, S (screenOf 0 y) := by
  classical
  set w := W fun _ => c with hw
  by_cases hw0 : w = 0
  · have hzero : ∀ y, f.faceDensity hp hT W γ t (anchoredOffsets c y) = 0 := fun y => by
      simp [faceDensity, f.scaleMap_zero_anchoredOffsets hfull, ← hw, hw0]
    simp [hzero, hw0]
  have : _root_.Nontrivial (Fin (k + 1)) := by
    have := hk.pos
    exact Fin.nontrivial_iff_two_le.2 (by omega)
  have hf : f.Nontrivial := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin (k + 1))
    exact ⟨some v, by simp [hfull, Ne.symm hv]⟩
  have hgen := fun y (hy : y ∈ distinctScreens k) =>
    f.anchoredOffsets_mem_genericSet hfull hcU hc0 hy
  have hOae : ∀ᵐ y : Screens k, y ∈ distinctScreens k := ae_injective_screenOf (0 : Fin (k + 1))
  set g : Screens k → ℝ :=
    (distinctScreens k).indicator fun y => LinearMap.det L ^ k * S (framedScreen L y) with hg
  have hflux : ∀ y ∈ distinctScreens k, ∀ ℓ, fluxDensity hp hT γ (t, anchoredOffsets c y) ℓ =
      ℓ (f.movedPart (anchoredOffsets c y)) * g y := fun y hy ℓ => by
    rw [hfluxS y hy ℓ, hg, indicator_of_mem hy]
  set b : Screens k → ℝ := fun y =>
    fderiv ℝ f.blockCutoff (anchoredOffsets c y) (f.movedPart (anchoredOffsets c y)) with hb
  have hFy : ∀ᵐ y, f.faceDensity hp hT W γ t
      (anchoredOffsets c y) = w * (g y * b y) := hOae.mono fun y hy => by
    simp only [faceDensity, f.scaleMap_zero_anchoredOffsets hfull, hflux y hy, hb, ← hw]
    ring
  have hgb : Integrable fun y => g y * b y :=
    ((hc.congr hFy).const_mul w⁻¹).congr (Eventually.of_forall fun y => by
      show w⁻¹ * (w * (g y * b y)) = g y * b y
      rw [← mul_assoc, inv_mul_cancel₀ hw0, one_mul])
  have hgm : AEStronglyMeasurable g volume :=
    (f.aestronglyMeasurable_flux_screen hfull hf hp hT hcont hcU hc0).congr
      (Eventually.of_forall fun y => by
        by_cases hy : y ∈ distinctScreens k
        · rw [indicator_of_mem hy, hflux y hy,
            radialDual_self (f.movedPart_ne_zero hf (hgen y hy)), one_mul]
        · rw [indicator_of_notMem hy, hg, indicator_of_notMem hy])
  have hinjL : ∀ y ∈ distinctScreens k, Function.Injective (framedScreen L y) :=
    fun y hy v v' h => hy (hLinj (by rwa [framedScreen_eq, framedScreen_eq] at h))
  have hhom : ∀ s : ℝ, 0 < s → ∀ y, s ^ finrank ℝ (Screens k) * g (s • y) = g y := by
    intro s hs y
    have hiff : s • y ∈ distinctScreens k ↔ y ∈ distinctScreens k := by
      simp only [distinctScreens, mem_ofPred_eq, screenOf_smul]
      exact ⟨fun h v v' e' => h (congrArg (s • ·) e'),
        fun h v v' e' => h (smul_right_injective R3 hs.ne' e')⟩
    by_cases hy : y ∈ distinctScreens k
    · have hLy : framedScreen L (s • y) = s • framedScreen L y := by
        show screenOf 0 (screenFraming L (s • y)) = _
        rw [map_smul, screenOf_smul]
        rfl
      rw [hg, indicator_of_mem (hiff.2 hy), indicator_of_mem hy, hLy, mul_left_comm]
      congr 1
      rw [finrank_pi_fintype, show (∑ _v : {v : Fin (k + 1) // v ≠ 0}, finrank ℝ R3) = 3 * k by
        simp [Fintype.card_subtype_compl, mul_comm]]
      exact hhomS _ (hinjL y hy) s hs
    · rw [hg, indicator_of_notMem (fun h => hy (hiff.1 h)), indicator_of_notMem hy, mul_zero]
  have hbm : Measurable b :=
    (((f.contDiff_blockCutoff.continuous_fderiv (by simp)).comp
      (continuous_anchoredOffsets c)).clm_apply
      (f.movedPart.continuous.comp (continuous_anchoredOffsets c))).measurable
  set A' : Screens k →L[ℝ] Screens k := screenFraming L
  have hP : MeasurableSet (A' ⁻¹' screenWindow 0) :=
    A'.continuous.measurable (measurableSet_screenWindow 0)
  have hP1 : ∀ᵐ y : Screens k,
      ∫ s in Ioi (0 : ℝ), s⁻¹ * (A' ⁻¹' screenWindow 0).indicator 1 (s • y) = 1 :=
    hOae.mono fun y hy => by
      refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_)
        (integral_ray_screenWindow (0 : Fin (k + 1)) (x := A' y) (hinjL y hy))
      simp only [indicator, mem_preimage, map_smul, Pi.one_apply]
  obtain ⟨-, hmain⟩ := integral_mul_eq_setIntegral_of_homogeneous hhom hgm hbm hP
    (f.ae_integral_ray_blockCutoff hfull hcU hc0) hP1 hgb
  rw [integral_congr_ae hFy, integral_const_mul, hmain]
  -- the window in the framing
  have hdet : LinearMap.det L ≠ 0 :=
    (LinearMap.isUnit_det L ((Module.End.isUnit_iff L).2
      ⟨hLinj, (LinearMap.injective_iff_surjective).1 hLinj⟩)).ne_zero
  have hAinj : Function.Injective A' := fun y y' h =>
    funext fun v => hLinj (congrFun h v)
  have hAsurj : Function.Surjective A' :=
    (LinearMap.injective_iff_surjective (f := A'.toLinearMap)).1 hAinj
  have hwin := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Screens k)) hP
    (f' := fun _ => A') (fun y _ => A'.hasFDerivWithinAt) hAinj.injOn
    (fun y => S (screenOf 0 y))
  rw [image_preimage_eq _ hAsurj, det_screenFraming] at hwin
  have hgP : ∀ y ∈ A' ⁻¹' screenWindow 0, g y = Real.sign (LinearMap.det L) *
      (|LinearMap.det L ^ k| * S (screenOf 0 (A' y))) := fun y hy => by
    have hyO : y ∈ distinctScreens k := fun v v' h => hy.1 (by
      show framedScreen L y v = framedScreen L y v'
      rw [framedScreen_eq, framedScreen_eq, h])
    rw [hg, indicator_of_mem hyO, pow_eq_sign_mul_abs hdet hk, mul_assoc, abs_mul, abs_abs]
    rcases lt_or_gt_of_ne hdet with h | h
    · rw [Real.sign_of_neg h]
      simp [framedScreen, A']
    · rw [Real.sign_of_pos h]
      simp [framedScreen, A']
  rw [setIntegral_congr_fun hP hgP, integral_const_mul]
  simp only [smul_eq_mul] at hwin
  rw [← hwin]
  ring

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r ε : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {z : Fin (k + 1) → M} {U : Set (Fin (k + 1) → E3)} {W : (Fin (k + 1) → R3) → ℝ}
  (hΩ : IsFamily o e r τ B Ω) (hε : IsRadius e r z ε)
  (hcl : ∀ a b, cl a = cl b ↔ place e z a = place e z b)
  (hU : ∀ x ∈ U, ∀ v, x v ∈ Metric.closedBall (placeCentre e (z v)) ε)
  {D : Diagram (Fin (k + 1)) Empty} (hD : D.IsLoopFree) (t : ℝ)
include hΩ hε hcl hU hD

/-- The integral over the screens at one place. -/
theorem integral_faceDensity_screen (hWU : tsupport W ⊆ U) (hk : Odd k) {c : R3} (hc0 : c ≠ 0)
    (hc : Integrable fun y => f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
      (pairForms D.slotPair (f.faceForms e z τ B Ω)) t (anchoredOffsets c y)) :
    ∫ y, f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
        (pairForms D.slotPair (f.faceForms e z τ B Ω)) t (anchoredOffsets c y) =
      W (fun _ => c) * Real.sign (LinearMap.det (placeFraming e τ (z 0) c)) *
        ∫ y in screenWindow 0, screenDensity (slotPair_involutive D) (mem_tailSlots_iff D) B t
          (placeMap e (z 0) c) (fun i => placeVelocity e (z 0) c (EuclideanSpace.single i 1))
          (screenOf 0 y) := by
  classical
  set hp := slotPair_involutive D
  set hT := mem_tailSlots_iff D
  have hloop : ∀ h, (D.slotPair h).1 ≠ h.1 := fun h => (slot_ends_ne hD h).symm
  have : _root_.Nontrivial (Fin (k + 1)) := by
    have := hk.pos
    exact Fin.nontrivial_iff_two_le.2 (by omega)
  have hf : f.Nontrivial := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin (k + 1))
    exact ⟨some v, by simp [hfull, Ne.symm hv]⟩
  set w := W fun _ => c with hw
  by_cases hw0 : w = 0
  · have hzero : ∀ y, f.faceDensity hp hT W (pairForms D.slotPair (f.faceForms e z τ B Ω)) t
        (anchoredOffsets c y) = 0 := fun y => by
      simp [faceDensity, f.scaleMap_zero_anchoredOffsets hfull, ← hw, hw0]
    simp [hzero, hw0]
  have hcU : (fun _ => c) ∈ U := hWU (subset_tsupport W (by simpa [hw] using hw0))
  have hgen := fun y (hy : y ∈ distinctScreens k) =>
    f.anchoredOffsets_mem_genericSet hfull hcU hc0 hy
  obtain ⟨y₁, hy₁⟩ : ∃ y, y ∈ distinctScreens k := (ae_injective_screenOf (0 : Fin (k + 1))).exists
  obtain ⟨-, hyne, -, hLinj, -⟩ := f.place_full hfull hΩ hε hcl hU (hgen y₁ hy₁)
  rw [anchoredOffsets_zero] at hyne hLinj
  have hlim := hasScaledLimit_faceForms hΩ hε hcl hU f hD (isCompact_singleton (x := t))
  refine f.integral_faceDensity_of_screenFlux hfull hp hT (hlim.continuousOn t rfl) hk hcU hc0
    hLinj (fun u hu s hs => screenDensity_smul hΩ.data hyne hp hT hloop hu hs _) (fun y hy ℓ => ?_) hc
  rw [f.fluxDensity_full hfull hΩ hε hcl hU hp hT hloop t (hgen y hy), anchoredOffsets_screen,
    anchoredOffsets_zero]

/-- **The integral over the full face.** -/
theorem graphFace_full (hWU : tsupport W ⊆ U)
    (hi : Integrable (f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
      (pairForms D.slotPair (f.faceForms e z τ B Ω)) t)) :
    f.graphFace W (f.faceForms e z τ B Ω) t D =
      ∫ c, W (fun _ => c) * Real.sign (LinearMap.det ((τ (placeMap e (z 0) c)).symm.toLinearMap.comp
          (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z 0)) c).toLinearMap : E3 →ₗ[ℝ] E3)) *
        diagonalValue B D t (placeMap e (z 0) c) (fun i =>
          mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z 0)) c (EuclideanSpace.single i 1)) := by
  show _ = ∫ c, W (fun _ => c) * Real.sign (LinearMap.det (placeFraming e τ (z 0) c)) *
    diagonalValue B D t (placeMap e (z 0) c)
      (fun i => placeVelocity e (z 0) c (EuclideanSpace.single i 1))
  set hp := slotPair_involutive D
  set hT := mem_tailSlots_iff D
  set γ := pairForms D.slotPair (f.faceForms e z τ B Ω)
  have hcard := two_mul_card_chosen hp hT
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have hk : Odd k := by rw [Nat.odd_iff]; omega
  obtain ⟨hae, hFint⟩ := integral_eq_integral_anchoredOffsets hi
  rw [graphFace, hFint, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hae, Measure.ae_ne volume (0 : R3)] with c hc hc0
  rw [f.integral_faceDensity_screen hfull hΩ hε hcl hU hD t hWU hk hc0 hc,
    show diagonalValue B D t (placeMap e (z 0) c)
        (fun i => placeVelocity e (z 0) c (EuclideanSpace.single i 1)) =
      ((2 : ℝ) ^ D.tailSlots.card)⁻¹ * ∫ y in screenWindow 0, screenDensity hp hT B t
        (placeMap e (z 0) c) (fun i => placeVelocity e (z 0) c (EuclideanSpace.single i 1))
        (screenOf 0 y) from rfl]
  ring

end BlockMap

end Manifold3.KKT

end
