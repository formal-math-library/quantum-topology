/-
The image edge and the charge at a pair of points collapsed on the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FamilyReading
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FlatPartsSum
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FlatRound
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamData
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamFamily

/-!
# Edges at a collapsed pair

In coordinates at a seam the image forms of all widths, and the charge set to zero on the
diagonal, read at two points which have collapsed on the seam are the families of image and direct
edges of the straightened immersion.  So they have flat parts with the data of the stratum: the
kernels of their flat edges are odd and round.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.imageWidthForm`, `chargeWidthForm`: the two forms with a
  width.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.exists_imagePart`, `hasFlatParts_image`
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasFlatParts_charge`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Metric BVBFV AngularForm
open scoped Manifold ContDiff Topology RealInnerProductSpace
open QuantisationTheory.BVBFV.SeamRegularisation
open FieldTheoryResults.BVBFV (angularPullback)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n N : ℕ}

/-- **Near a point the projection of a difference of images does not vanish.** -/
theorem IsSeamChart.exists_ball_rangeProj_ne_zero {G : Coord (n + 2) → Coord N} {ν : Coord N}
    {l : Coord (n + 2) →L[ℝ] ℝ} {U : Set (Coord (n + 2))} (hF : IsSeamChart G ν l U)
    {w : Coord (n + 2)} (hw : w ∈ U) :
    ∃ ρ, 0 < ρ ∧ closedBall w ρ ⊆ U ∧ ∀ a ∈ closedBall w ρ, ∀ b ∈ closedBall w ρ, a ≠ b →
      rangeProj (seamDeriv G ν l b) (seamMap G ν l a - seamMap G ν l b) ≠ 0 := by
  have hn : U ∈ 𝓝 w := hF.isOpen.mem_nhds hw
  set A := seamDeriv G ν l
  have hA := hF.immersive w hw
  obtain ⟨c, hc, hlow⟩ := hF.exists_direct_lower (isCompact_singleton (x := w))
    (singleton_subset_iff.2 hw)
  have hG : ContDiffAt ℝ ∞ (seamMap G ν l) w :=
    (hF.contDiffOn.contDiffAt hn).add (l.contDiff.contDiffAt.smul contDiffAt_const)
  have hd : HasFDerivAt (seamMap G ν l) (A w) w :=
    ((hF.contDiffOn.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt.add
      (l.hasFDerivAt.smul_const ν)
  have hstrict := (hG.hasStrictFDerivAt' hd (by simp)).isLittleO
  set B := ‖A w‖ + ‖rangeProj (A w)‖ + 1
  have hB : 0 < B := by positivity
  set δ := min 1 (c / (4 * B))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hP : ∀ᶠ b in 𝓝 w, ‖rangeProj (A b) - rangeProj (A w)‖ ≤ δ := by
    have hc := ((contDiffOn_rangeProj.comp hF.contDiffOn_seamDeriv hF.immersive).continuousOn
      |>.continuousAt hn).tendsto
    filter_upwards [(Metric.tendsto_nhds.1 hc) δ hδ] with b hb
    exact (dist_eq_norm _ _).symm.le.trans hb.le
  have h1 := hstrict.def hδ
  rw [nhds_prod_eq] at h1
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := Filter.eventually_prod_iff.1 h1
  obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem hn hP) (inter_mem hpa hpb))
  refine ⟨ρ, hρ, fun x hx => (hball hx).1.1, fun a ha b hb hne h0 => ?_⟩
  have hrem := hab (hball ha).2.1 (hball hb).2.2
  set d := a - b
  have hPb : ‖rangeProj (A b) - rangeProj (A w)‖ ≤ δ := (hball hb).1.2
  have hPn : ‖rangeProj (A b)‖ ≤ B := by
    have := norm_le_norm_add_norm_sub' (rangeProj (A b)) (rangeProj (A w))
    have : δ ≤ 1 := min_le_left _ _
    simp only [B]; linarith [norm_nonneg (A w)]
  have hid : rangeProj (A w) (A w d) = -((rangeProj (A b) - rangeProj (A w)) (A w d)) -
      rangeProj (A b) (seamMap G ν l a - seamMap G ν l b - A w d) := by
    rw [map_sub (rangeProj (A b)) (seamMap G ν l a - seamMap G ν l b), h0, sub_apply]
    abel
  have h2 : c * ‖d‖ ≤ δ * (2 * B) * ‖d‖ := by
    refine (hlow w rfl d).trans ?_
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    refine (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hPb
      ((A w).le_opNorm d) (norm_nonneg _) hδ.le)) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hPn hrem (norm_nonneg _) hB.le))).trans ?_
    have h3 : δ * (‖A w‖ * ‖d‖) ≤ δ * (B * ‖d‖) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hδ.le
      simp only [B]; linarith [norm_nonneg (rangeProj (A w))]
    linarith
  have h4 : δ * (2 * B) ≤ c / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq ?_
    field_simp
    norm_num
  have h5 : c * ‖d‖ ≤ c / 2 * ‖d‖ := h2.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
  have h6 : 0 < ‖d‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  linarith [mul_pos hc h6]

section Sign

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {J K : Type*} {κ : ℝ}
  {H : J → Z →L[ℝ] ℝ} {D : K → Z →L[ℝ] Coord (n + 1)} {R : Z →L[ℝ] Z} {S : Set Z} {q : ℕ}
  {η f : ℝ → Z → (Z × ℝ) [⋀^Fin q]→L[ℝ] ℝ}

/-- Scales do not see signs of heights. -/
theorem IsSeamTame.smul_heights {C : ℝ} {w : Z} {h : ℝ} {v : Z × ℝ}
    (hv : IsSeamTame H D C w h v) (hκ : |κ| = 1) :
    IsSeamTame (fun j => κ • H j) D C w h v := by
  obtain ⟨h1, h2, σ, lam, h3, h4, h5, h6, h7, h8, h9⟩ := hv
  refine ⟨h1, h2, σ, lam, h3, h4, h5, h6, h7, fun j => ?_, h9⟩
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, hκ, one_mul]
  exact ⟨fun hj => by rw [(h8 j).1 hj]; ring, (h8 j).2⟩

/-- A family flat for heights of the other sign is flat. -/
theorem IsFlatFamily.of_smul_heights [MeasurableSpace Z]
    (h : IsFlatFamily R (fun j => κ • H j) D S f) (hκ : |κ| = 1) : IsFlatFamily R H D S f where
  bound C := by
    obtain ⟨M, hM, hb⟩ := h.bound C
    exact ⟨M, hM, fun w hw hw1 σ hσ u hu =>
      hb w hw hw1 σ hσ u fun i => (hu i).smul_heights hκ⟩
  homogeneous := h.homogeneous
  measurable := h.measurable

/-- A limit for heights of the other sign is a limit. -/
theorem IsFlatLimit.of_smul_heights (h : IsFlatLimit R (fun j => κ • H j) D S η f)
    (hκ : |κ| = 1) : IsFlatLimit R H D S η f := fun C => by
  obtain ⟨r₀, hr₀, μ, hμ, hb⟩ := h C
  exact ⟨r₀, hr₀, μ, hμ, fun w hw hw1 σ hσ u hu =>
    hb w hw hw1 σ hσ u fun i => (hu i).smul_heights hκ⟩

variable {G : Coord (n + 2) → Coord N} {ν : Coord N} {l : Coord (n + 2) →L[ℝ] ℝ}
  {U : Set (Coord (n + 2))}

/-- The differential does not see a common sign of height and normal. -/
theorem seamDeriv_smul (hκ : κ * κ = 1) :
    seamDeriv G (κ • ν) (κ • l) = seamDeriv G ν l := by
  ext x d : 2
  simp only [seamDeriv, add_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, smul_smul]
  rw [mul_right_comm, hκ, one_mul]

/-- Straightened coordinates stay such with a common sign of height and normal. -/
theorem IsSeamChart.smul (hF : IsSeamChart G ν l U) (hκ : κ * κ = 1) :
    IsSeamChart G (κ • ν) (κ • l) U := by
  refine ⟨hF.isOpen, hF.contDiffOn, ?_,
    fun x hx => by rw [real_inner_smul_left, hF.inner_eq_zero x hx, mul_zero],
    fun x hx => by rw [seamDeriv_smul hκ]; exact hF.immersive x hx, fun x hx => ?_⟩
  · rw [norm_smul, hF.norm_normal, mul_one, Real.norm_eq_abs,
      ← Real.sqrt_mul_self_eq_abs, hκ, Real.sqrt_one]
  · obtain ⟨u, hu⟩ := hF.mem_range x hx
    exact ⟨κ • u, by rw [seamDeriv_smul hκ, map_smul, hu]⟩

end Sign

variable {P : PolarisedManifold (n + 1)}

/-- A seam frame stays one with a common sign of height and normal. -/
theorem _root_.QuantisationTheory.BVBFV.SeamRegularisation.IsSeamFrame.smul
    {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → Coord N} {t : P.M → ℝ} {ν : Coord N}
    {W : Set P.M} (h : IsSeamFrame A es t ν W) {κ : ℝ} (hκ : |κ| = 1) :
    IsSeamFrame A es (fun x => κ * t x) (κ • ν) W where
  isOpen := h.isOpen
  isInteriorPoint := h.isInteriorPoint
  contMDiff_horizontal := h.contMDiff_horizontal
  contMDiff_height := (contDiff_const.mul contDiff_id).contMDiff.comp h.contMDiff_height
  norm_normal := by rw [norm_smul, Real.norm_eq_abs, hκ, h.norm_normal, one_mul]
  inner_horizontal x hx := by rw [real_inner_smul_left, h.inner_horizontal x hx, mul_zero]
  mem_range y hy := by
    obtain ⟨u, hu⟩ := h.mem_range y hy
    exact ⟨κ • u, (map_smul _ κ u).trans (congrArg (κ • ·) hu)⟩

/-- The family of image forms with the width as last variable. -/
def imageWidthForm (A : AngularForm.Data (𝓡∂ (n + 2)) P.M N) (es : P.M → Coord N) (t : P.M → ℝ)
    (ν : Coord N) : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
    (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
    (fun x : (P.M × P.M) × ℝ => (x.1, Real.log x.2)) (familyPullback es t ν A.angular)

open Classical in
/-- The charge, zero on the diagonal, not seeing the width. -/
def chargeWidthForm (A : AngularForm.Data (𝓡∂ (n + 2)) P.M N) : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  fun x => if x.1.1 = x.1.2 then 0 else
    Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Prod.fst (angularPullback A A.e A.e) x

section Reading

variable (z₀ : P.M) {x y : Coord (n + 2)}
  (hx : x ∈ interior (extChartAt (𝓡∂ (n + 2)) z₀).target)
  (hy : y ∈ interior (extChartAt (𝓡∂ (n + 2)) z₀).target)

include hx hy in
/-- The chart of pairs and widths at an interior pair. -/
theorem pairWidth_chart (τ : ℝ) :
    ((x, y), τ) ∈ (extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        ((z₀, z₀), (0 : ℝ))).target ∧
      (extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) ((z₀, z₀), (0 : ℝ))).symm
          ((x, y), τ) =
        (((extChartAt (𝓡∂ (n + 2)) z₀).symm x, (extChartAt (𝓡∂ (n + 2)) z₀).symm y), τ) ∧
      (interior (extChartAt (𝓡∂ (n + 2)) z₀).target ×ˢ
          interior (extChartAt (𝓡∂ (n + 2)) z₀).target) ×ˢ (univ : Set ℝ) ∈ 𝓝 ((x, y), τ) ∧
      range (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) ∈ 𝓝 ((x, y), τ) := by
  have hnb := ((isOpen_interior.prod isOpen_interior).prod isOpen_univ).mem_nhds
    (⟨⟨hx, hy⟩, mem_univ τ⟩ : ((x, y), τ) ∈ (interior (extChartAt (𝓡∂ (n + 2)) z₀).target ×ˢ
      interior (extChartAt (𝓡∂ (n + 2)) z₀).target) ×ˢ (univ : Set ℝ))
  refine ⟨?_, ?_, hnb, mem_of_superset hnb ?_⟩
  · simp only [extChartAt_prod, PartialEquiv.prod_target, extChartAt_model_space_eq_id,
      PartialEquiv.refl_target, mem_prod, mem_univ, and_true]
    exact ⟨interior_subset hx, interior_subset hy⟩
  · simp only [extChartAt_prod, PartialEquiv.prod_coe_symm, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe]
    rfl
  · simp only [ModelWithCorners.range_prod, modelWithCornersSelf_coe, range_id]
    exact prod_mono (prod_mono (interior_subset.trans (extChartAt_target_subset_range z₀))
      (interior_subset.trans (extChartAt_target_subset_range z₀))) subset_rfl

include hx hy in
/-- The image forms with a width read in a chart: those at the logarithm of the width, the
velocity of the width divided by it. -/
theorem formInChartB_imageWidthForm {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}
    (es : P.M → Coord N) (t : P.M → ℝ) (ν : Coord N) {τ : ℝ} (hτ : 0 < τ)
    (v : Fin (n + 1) → (Coord (n + 2) × Coord (n + 2)) × ℝ) :
    Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) ((z₀, z₀), (0 : ℝ))
        (imageWidthForm A es t ν) ((x, y), τ) v =
      Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) ((z₀, z₀), (0 : ℝ))
        (familyPullback es t ν A.angular) ((x, y), Real.log τ)
        (fun i => ((v i).1, (v i).2 / τ)) := by
  set I := 𝓡∂ (n + 2)
  set φ := extChartAt I z₀
  set II := (I.prod I).prod 𝓘(ℝ)
  set f : (P.M × P.M) × ℝ → (P.M × P.M) × ℝ := fun q => (q.1, Real.log q.2)
  obtain ⟨htar, hsym, hnb, hrange⟩ := pairWidth_chart z₀ hx hy τ
  have hf : MDifferentiableAt II II f ((extChartAt II ((z₀, z₀), (0 : ℝ))).symm ((x, y), τ)) := by
    rw [hsym]
    refine mdifferentiableAt_fst.prodMk ?_
    exact (mdifferentiableAt_iff_differentiableAt.2 (Real.differentiableAt_log hτ.ne')).comp
      (f := Prod.snd) ((φ.symm x, φ.symm y), τ) mdifferentiableAt_snd
  have hfz : f ((extChartAt II ((z₀, z₀), (0 : ℝ))).symm ((x, y), τ)) ∈
      (extChartAt II ((z₀, z₀), (0 : ℝ))).source := by
    rw [hsym]
    simp only [II, f, extChartAt_prod, PartialEquiv.prod_source, extChartAt_model_space_eq_id,
      PartialEquiv.refl_source, mem_prod, mem_univ, and_true]
    exact ⟨φ.map_target (interior_subset hx), φ.map_target (interior_subset hy)⟩
  have hev : extChartAt II ((z₀, z₀), (0 : ℝ)) ∘ f ∘ (extChartAt II ((z₀, z₀), (0 : ℝ))).symm
      =ᶠ[𝓝 ((x, y), τ)] fun q => (q.1, Real.log q.2) := by
    filter_upwards [hnb] with q hq
    simp only [II, f, Function.comp_apply, extChartAt_prod, PartialEquiv.prod_coe,
      PartialEquiv.prod_coe_symm, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, id_eq]
    exact Prod.ext (Prod.ext (φ.right_inv (interior_subset hq.1.1))
      (φ.right_inv (interior_subset hq.1.2))) rfl
  have hd : HasFDerivAt (fun q : (Coord (n + 2) × Coord (n + 2)) × ℝ => (q.1, Real.log q.2))
      ((ContinuousLinearMap.fst ℝ (Coord (n + 2) × Coord (n + 2)) ℝ).prod
        (τ⁻¹ • ContinuousLinearMap.snd ℝ (Coord (n + 2) × Coord (n + 2)) ℝ)) ((x, y), τ) := by
    have h2 : HasFDerivAt (Prod.snd : (Coord (n + 2) × Coord (n + 2)) × ℝ → ℝ)
        (ContinuousLinearMap.snd ℝ (Coord (n + 2) × Coord (n + 2)) ℝ) ((x, y), τ) :=
      hasFDerivAt_snd
    exact hasFDerivAt_fst.prodMk (h2.log hτ.ne')
  rw [imageWidthForm, formInChartB_pullback_apply_eq htar hfz hf, fderivWithin_of_mem_nhds hrange,
    hev.fderiv_eq, hd.fderiv, hev.eq_of_nhds]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine congrArg _ (funext fun i => Prod.ext rfl ?_)
  simp [inv_mul_eq_div]

include hx hy in
/-- The charge read in a chart. -/
theorem formInChartB_chargeWidthForm (A : AngularForm.Data (𝓡∂ (n + 2)) P.M N) (τ : ℝ)
    (v : Fin (n + 1) → (Coord (n + 2) × Coord (n + 2)) × ℝ) :
    Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) ((z₀, z₀), (0 : ℝ))
        (chargeWidthForm A) ((x, y), τ) v =
      if x = y then 0 else
        Manifold.formInChartB ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (z₀, z₀)
          (angularPullback A A.e A.e) (x, y) fun i => (v i).1 := by
  set I := 𝓡∂ (n + 2)
  set φ := extChartAt I z₀
  set II := (I.prod I).prod 𝓘(ℝ)
  obtain ⟨htar, hsym, hnb, hrange⟩ := pairWidth_chart z₀ hx hy τ
  rw [Manifold.formInChartB]
  rcases eq_or_ne x y with hxy | hxy
  · rw [if_pos hxy, chargeWidthForm, if_pos (by rw [hsym, hxy])]
    rfl
  have hne : φ.symm x ≠ φ.symm y := fun h => hxy (by
    rw [← φ.right_inv (interior_subset hx), h, φ.right_inv (interior_subset hy)])
  rw [if_neg hxy, chargeWidthForm, if_neg (by rw [hsym]; exact hne)]
  have hfz : ((extChartAt II ((z₀, z₀), (0 : ℝ))).symm ((x, y), τ)).1 ∈
      (extChartAt (I.prod I) (z₀, z₀)).source := by
    rw [hsym, extChartAt_prod, PartialEquiv.prod_source]
    exact ⟨φ.map_target (interior_subset hx), φ.map_target (interior_subset hy)⟩
  have hev : extChartAt (I.prod I) (z₀, z₀) ∘ Prod.fst ∘
      (extChartAt II ((z₀, z₀), (0 : ℝ))).symm =ᶠ[𝓝 ((x, y), τ)] Prod.fst := by
    filter_upwards [hnb] with q hq
    simp only [II, Function.comp_apply, extChartAt_prod, PartialEquiv.prod_coe,
      PartialEquiv.prod_coe_symm]
    exact Prod.ext (φ.right_inv (interior_subset hq.1.1)) (φ.right_inv (interior_subset hq.1.2))
  show Manifold.formInChartB II ((z₀, z₀), (0 : ℝ))
    (Manifold.pullback II (I.prod I) Prod.fst (angularPullback A A.e A.e)) ((x, y), τ) v = _
  rw [formInChartB_pullback_apply_eq htar hfz mdifferentiableAt_fst,
    fderivWithin_of_mem_nhds hrange, hev.fderiv_eq, hasFDerivAt_fst.fderiv, hev.eq_of_nhds]
  rfl

end Reading

variable {k m : ℕ} {seam W : Set P.M} {t : P.M → ℝ} {c : Fin k → P.M} {e : Fin m → P.N}
  {s : Set (ConfigurationVector (n + 1) k m)} {K : SeamCentring P seam W t c e s}
  {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → Coord N} {ν : Coord N}
  {z : ConfigurationVector (n + 1) k m} {a b : Fin k}
  (hW : IsSeamHeight P seam W t) (hfr : IsSeamFrame A es t ν W)
  (heW : ∀ x ∈ W, A.e x = es x + t x • ν) (hs : ∀ x, A.s x = 0)
  (hgr : ∀ u v : Coord N, ‖u‖ = ‖v‖ → A.g u = A.g v) (hz : z ∈ K.coords '' s)
  (hab : (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z)

include hab in
/-- Near the seam point of a collapsed pair both points stay, at small radii, in a ball around
it. -/
theorem SeamCentring.exists_collapsedMargin {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ S ∈ 𝓝 z, (∀ x ∈ S, closedBall (patchPosition (Sum.inl b) x) (ρ / 2) ⊆
        closedBall (z.1 b) ρ) ∧
      ∃ r₁, 0 < r₁ ∧ ∀ w, w - stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
          (fun v => K.base (Sum.inl v)) z w ∈ S →
        ‖stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
          (fun v => K.base (Sum.inl v)) z w‖ ≤ 1 → ∀ r ∈ Ioc (0 : ℝ) r₁,
        patchPosition (Sum.inl a) (radiusScale (stratumRel (coordsHeight n)
          (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z) r w) ∈
            closedBall (z.1 b) ρ ∧
        patchPosition (Sum.inl b) (radiusScale (stratumRel (coordsHeight n)
          (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z) r w) ∈
            closedBall (z.1 b) ρ := by
  set pu : ConfigurationVector (n + 1) k m →L[ℝ] Coord (n + 2) := patchPosition (Sum.inl a)
  set pv : ConfigurationVector (n + 1) k m →L[ℝ] Coord (n + 2) := patchPosition (Sum.inl b)
  refine ⟨pv ⁻¹' closedBall (z.1 b) (ρ / 2), pv.continuous.continuousAt.preimage_mem_nhds
    (closedBall_mem_nhds _ (half_pos hρ)), fun x hx y hy => ?_, (ρ / 2) / (‖pu‖ + ‖pv‖ + 1),
    by positivity, fun w hw hw1 r hr => ?_⟩
  · rw [mem_closedBall] at hy ⊢
    have := dist_triangle y (pv x) (z.1 b)
    have := mem_closedBall.1 (mem_preimage.1 hx)
    linarith
  have hball : closedBall (pv (w - stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z w)) (ρ / 2) ⊆ closedBall (z.1 b) ρ :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.1 (mem_preimage.1 hw)])
  obtain ⟨hya, hyb⟩ := norm_apply_le_add (pu := pu) (pv := pv) hw1
  rw [apply_radiusScale, apply_radiusScale, SeamCentring.patchPosition_collapsed hab]
  exact ⟨add_smul_mem hball hya hr.1.le hr.2, add_smul_mem hball hyb hr.1.le hr.2⟩

/-- The patch at a place on the seam straightens the height. -/
theorem SeamCentring.mapsTo_patch_symm {p : Fin k ⊕ Fin m} (hp : K.base p ∈ seam) :
    MapsTo (K.patch p).symm (K.patch p).target
        (interior (extChartAt (𝓡∂ (n + 2)) (K.centre p)).target) ∧
      MapsTo ((extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm ∘ (K.patch p).symm) (K.patch p).target W ∧
      ∀ y ∈ (K.patch p).target,
        t ((extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm ((K.patch p).symm y)) =
          coordsHeight n y := by
  have hseam := fun y (hy : y ∈ (K.patch p).target) =>
    K.seam_patch _ hp _ ((K.patch p).map_target hy)
  refine ⟨fun y hy => (hseam y hy).1, fun y hy => (hseam y hy).2.1, fun y hy => ?_⟩
  rw [← (hseam y hy).2.2, (K.patch p).right_inv hy]
  rfl

/-- The coordinates of a pair are difference and height of the second point. -/
theorem seamPairMap_eq :
    seamPairMap (E := Fin m → EuclideanSpace ℝ (Fin (n + 1))) (coordsHeight n) a b =
      (patchPosition (Sum.inl a) - patchPosition (Sum.inl b)).prod
        ((coordsHeight n).comp (patchPosition (Sum.inl b))) :=
  rfl

include hW hfr heW hs hgr hz hab in
/-- **The image forms at a collapsed pair have an odd round flat limit**, also with height and
normal of either sign: the limit is the pair part of a kernel of that height. -/
theorem SeamCentring.exists_imagePart {κ : ℝ} (hκ : |κ| = 1) : ∃ S ∈ 𝓝 z, ∃ flat,
    IsFlatFamily (stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
        (fun v => K.base (Sum.inl v)) z) seamHeights pointSeparations (S ∩ K.coords '' s) flat ∧
      IsFlatLimit (stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
        (fun v => K.base (Sum.inl v)) z) seamHeights pointSeparations (S ∩ K.coords '' s)
        (K.pairReading (imageWidthForm A es (fun x => κ * t x) (κ • ν)) (Sum.inl a) (Sum.inl b))
        flat ∧
      ∀ x ∈ S ∩ K.coords '' s, stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
          (fun v => K.base (Sum.inl v)) z x = 0 → ∃ F : PairKernel n N,
        IsReflectionOdd (K.seamField es ν x (blockRoot (fun v => K.base (Sum.inl v)) z a))
          (κ • coordsHeight n) F ∧
        IsRoundKernel (K.seamField es ν x (blockRoot (fun v => K.base (Sum.inl v)) z a))
          (κ • coordsHeight n) F ∧
        IsPairPart (stratumRel (coordsHeight n) (EuclideanSpace.single 0 1)
            (fun v => K.base (Sum.inl v)) z) x (seamPairMap (κ • coordsHeight n) a b)
          (K.seamMotion es ν z x (blockRoot (fun v => K.base (Sum.inl v)) z a))
          (K.seamShearing es ν z x (blockRoot (fun v => K.base (Sum.inl v)) z a)) F (flat 1) := by
  have hκκ : κ * κ = 1 := by rw [← abs_mul_abs_self κ, hκ, one_mul]
  obtain ⟨hne, -, hb, hc, -⟩ := mem_collapsedPairs.1 hab
  simp only at hne hb hc
  obtain ⟨hbase, hzb⟩ := K.base_mem_of_mem_seamSet hW hz hb
  obtain ⟨hcentre, hpatch⟩ := K.patch_congr _ _ hc
  obtain ⟨hψt, hψW, hℓ⟩ := K.mapsTo_patch_symm hbase
  set Φ := K.patch (Sum.inl b)
  have hinj := fun y (hy : y ∈ Φ.target) =>
    IsPatch.injective_fderiv_symm (K.isPatch (Sum.inl b)) hy
  have hψ := (K.isPatch (Sum.inl b)).contDiffOn_symm
  have hF := (K.isSeamChart_seamGraph hfr heW hbase).smul hκκ
  set G := K.seamGraph es (Sum.inl b)
  set l := κ • coordsHeight n
  set e₀ : Coord (n + 2) := κ • EuclideanSpace.single 0 1
  have hA : seamDeriv G (κ • ν) l = seamDeriv G ν (coordsHeight n) := seamDeriv_smul hκκ
  have he : l e₀ = 1 := by
    simp only [l, e₀, FunLike.coe_smul, Pi.smul_apply, map_smul, coordsHeight_single, smul_eq_mul,
      mul_one, hκκ]
  obtain ⟨ρ, hρ, hρU⟩ := nhds_basis_closedBall.mem_iff.1 (Φ.open_target.mem_nhds hzb)
  obtain ⟨S, hS, hmargin, r₁, hr₁, hrad⟩ := SeamCentring.exists_collapsedMargin hab hρ
  set R := stratumRel (coordsHeight n) (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z
  have hmodel := hF.isEdgeModel A.contDiff_g A.support_g (c := straightSign A (K.centre (Sum.inl b))
      Φ.symm) (continuousOn_straightSign (K.centre (Sum.inl b)) Φ.open_target hψ hinj hψt)
    (convex_closedBall (z.1 b) ρ) (isCompact_closedBall _ _) hρU
  have hcol := SeamCentring.patchPosition_collapsed hab
  have hl : ∀ w, l (patchPosition (Sum.inl b) (w - R w)) = 0 := fun w => by
    simp only [l, R, FunLike.coe_smul, Pi.smul_apply, SeamCentring.coordsHeight_collapsed hab,
      smul_zero]
  have hR := stratumRel_stratumRel (coordsHeight_single n) (cls := fun v => K.base (Sum.inl v))
    (z := z)
  refine ⟨S, hS, flatImageFamily (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G)) l (κ • ν)
    (fieldPolar A.g Φ.target (straightSign A (K.centre (Sum.inl b)) Φ.symm)
      (seamDeriv G (κ • ν) l)) (closedBall (z.1 b) ρ) R
    (patchPosition (Sum.inl a)) (patchPosition (Sum.inl b)), ?_, ?_, fun x hx hx0 => ?_⟩
  · exact (hmodel.isFlatFamily_image (H := fun j => κ • seamHeights j) (D := pointSeparations)
      (j₁ := Sum.inl a) (j₂ := Sum.inl b)
      (a := ⟨(Sum.inl a, Sum.inl b), fun h => hne (Sum.inl_injective h)⟩) hcol hl rfl rfl rfl
      hR).of_smul_heights hκ
  · refine IsFlatLimit.congr ((hmodel.isFlatLimit_image (H := fun j => κ • seamHeights j)
      (D := pointSeparations) (j₁ := Sum.inl a) (j₂ := Sum.inl b)
      (a := ⟨(Sum.inl a, Sum.inl b), fun h => hne (Sum.inl_injective h)⟩) hcol hl rfl rfl rfl
      (half_pos hρ) (fun x hx => hmargin x hx.1)).of_smul_heights hκ) hr₁
      fun w hw hw1 σ hσ r hr => ?_
    obtain ⟨hu, hv⟩ := hrad w hw.1 hw1 r hr
    ext u
    rw [SeamCentring.pairReading, hcentre, hpatch,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      formInChartB_imageWidthForm _ (hψt (hρU hu)) (hψt (hρU hv)) es _ _ (mul_pos hr.1 hσ.1)]
    exact (imageFamily_eq_familyPullback (hfr.smul hκ)
      (fun x hx => (heW x hx).trans (by rw [smul_smul, mul_right_comm, hκκ, one_mul]))
      (K.centre (Sum.inl b)) Φ.open_target hψ hinj hψt hψW
      (fun y hy => congrArg (κ * ·) (hℓ y hy)) hs (mul_pos hr.1 hσ.1) (hρU hu) (hρU hv) u).symm
  have hxs : x.1 b ∈ closedBall (z.1 b) ρ :=
    hmargin x hx.1 (mem_closedBall_self (half_pos hρ).le)
  have hxb := hρU hxs
  refine ⟨flatFactor A.g (seamDeriv G (κ • ν) l (x.1 b)) l (fderiv ℝ G (x.1 b)) (κ • ν)
    (straightSign A (K.centre (Sum.inl b)) Φ.symm (x.1 b)) (pairFst e₀) (pairSnd e₀), ?_, ?_, ?_⟩
  · rw [SeamCentring.seamField_eq hab hx0, ← hA]
    exact isReflectionOdd_flatFactor hgr (hF.immersive _ hxb) (fun u => rfl)
      (hF.inner_seamDeriv hxb) (fun u hu => hu) _ _
  · rw [SeamCentring.seamField_eq hab hx0, ← hA]
    exact isRoundKernel_flatFactor A.contDiff_g A.support_g hgr (hF.immersive _ hxb)
      (by simpa using hF.rangeProj_velocity hxb 0 1) (fun u => rfl) (hF.inner_seamDeriv hxb)
      (fun u hu => hu) he _
  · rw [SeamCentring.seamMotion_eq hab hx0 hbase hxb,
      SeamCentring.seamShearing_eq hab hx0 hbase hxb, ← hA]
    exact hF.isPairPart_flatImageFamily A.contDiff_g A.support_g _ he hρU hx0 hxs

include hW hfr heW hs hgr hz hab in
/-- **The image forms have flat parts at a collapsed pair.** -/
theorem SeamCentring.hasFlatParts_image : ∃ S ∈ 𝓝 z,
    HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z
      seamHeights pointSeparations (S ∩ K.coords '' s) (K.seamField es ν) (K.seamMotion es ν z)
      (K.seamShearing es ν z) (a, b)
      (K.pairReading (imageWidthForm A es t ν) (Sum.inl a) (Sum.inl b)) := by
  obtain ⟨S, hS, flat, hfam, hlim, hpart⟩ :=
    SeamCentring.exists_imagePart hW hfr heW hs hgr hz hab (κ := 1) abs_one
  simp only [one_mul, one_smul] at hlim hpart
  exact ⟨S, hS, 1, one_pos, fun _ => flat, fun _ => hfam, by simpa using hlim,
    fun x hx hx0 _ => Or.inr ⟨hab, hpart x hx hx0⟩⟩

include hW hfr heW hs hgr hz hab in
/-- **The charge has flat parts at a collapsed pair.** -/
theorem SeamCentring.hasFlatParts_charge : ∃ S ∈ 𝓝 z,
    HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z
      seamHeights pointSeparations (S ∩ K.coords '' s) (K.seamField es ν) (K.seamMotion es ν z)
      (K.seamShearing es ν z) (a, b)
      (K.pairReading (chargeWidthForm A) (Sum.inl a) (Sum.inl b)) := by
  obtain ⟨hne, -, hb, hc, -⟩ := mem_collapsedPairs.1 hab
  simp only at hne hb hc
  obtain ⟨hbase, hzb⟩ := K.base_mem_of_mem_seamSet hW hz hb
  obtain ⟨hcentre, hpatch⟩ := K.patch_congr _ _ hc
  obtain ⟨hψt, hψW, hℓ⟩ := K.mapsTo_patch_symm hbase
  set Φ := K.patch (Sum.inl b)
  have hinj := fun y (hy : y ∈ Φ.target) =>
    IsPatch.injective_fderiv_symm (K.isPatch (Sum.inl b)) hy
  have hψ := (K.isPatch (Sum.inl b)).contDiffOn_symm
  have hF := K.isSeamChart_seamGraph hfr heW hbase
  obtain ⟨ρ, hρ, hρU, hsep⟩ := hF.exists_ball_rangeProj_ne_zero hzb
  obtain ⟨S, hS, hmargin, r₁, hr₁, hrad⟩ := SeamCentring.exists_collapsedMargin hab hρ
  set R := stratumRel (coordsHeight n) (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z
  have hmodel := hF.isPairModel_direct A.contDiff_g A.support_g
    (c := straightSign A (K.centre (Sum.inl b)) Φ.symm)
    (continuousOn_straightSign (K.centre (Sum.inl b)) Φ.open_target hψ hinj hψt)
    (convex_closedBall (z.1 b) ρ) (isCompact_closedBall _ _) hρU
  obtain ⟨c', hc', hlow⟩ := hF.exists_direct_lower (isCompact_closedBall (z.1 b) ρ) hρU
  refine ⟨S, hS, ?_⟩
  refine HasFlatParts.congr (η := directFamily (seamMap (K.seamGraph es (Sum.inl b)) ν
      (coordsHeight n)) (seamDeriv (K.seamGraph es (Sum.inl b)) ν (coordsHeight n))
      (fieldAngular A.g Φ.target (straightSign A (K.centre (Sum.inl b)) Φ.symm)
        (seamDeriv (K.seamGraph es (Sum.inl b)) ν (coordsHeight n)))
      (patchPosition (Sum.inl a)) (patchPosition (Sum.inl b))) ?_ hr₁
    fun w hw hw1 σ hσ r hr => ?_
  · have hcol := SeamCentring.patchPosition_collapsed hab
    have hR := stratumRel_stratumRel (coordsHeight_single n) (cls := fun v => K.base (Sum.inl v))
      (z := z)
    refine ⟨1, one_pos, fun _ => flatDirectFamily
      (seamDeriv (K.seamGraph es (Sum.inl b)) ν (coordsHeight n))
      (fderiv ℝ (fderiv ℝ (K.seamGraph es (Sum.inl b))))
      (fieldPolar A.g Φ.target (straightSign A (K.centre (Sum.inl b)) Φ.symm)
        (seamDeriv (K.seamGraph es (Sum.inl b)) ν (coordsHeight n))) (closedBall (z.1 b) ρ) R
      (patchPosition (Sum.inl a)) (patchPosition (Sum.inl b)), fun _ => ?_, ?_,
      fun x hx hx0 _ => Or.inr ⟨hab, ?_⟩⟩
    · exact hmodel.isFlatFamily_direct
        (a := ⟨(Sum.inl a, Sum.inl b), fun h => hne (Sum.inl_injective h)⟩) hcol rfl hc' hlow hR
    · simpa using hmodel.isFlatLimit_direct
        (a := ⟨(Sum.inl a, Sum.inl b), fun h => hne (Sum.inl_injective h)⟩) hcol rfl hc' hlow
        (half_pos hρ) (fun x hx => hmargin x hx.1)
    have hxb : x.1 b ∈ Φ.target :=
      hρU (hmargin x hx.1 (mem_closedBall_self (half_pos hρ).le))
    refine ⟨flatFactor A.g (seamDeriv (K.seamGraph es (Sum.inl b)) ν (coordsHeight n) (x.1 b))
      0 (seamDeriv (K.seamGraph es (Sum.inl b)) ν (coordsHeight n) (x.1 b)) 0
      (straightSign A (K.centre (Sum.inl b)) Φ.symm (x.1 b)) (pairFst (EuclideanSpace.single 0 1))
      (pairSnd (EuclideanSpace.single 0 1)), ?_, ?_, ?_⟩
    · rw [SeamCentring.seamField_eq hab hx0]
      exact isReflectionOdd_flatFactor hgr (hF.immersive _ hxb) (fun u => by simp)
        (fun u => by simp) (fun u _ => by simp) _ _
    · rw [SeamCentring.seamField_eq hab hx0]
      exact isRoundKernel_flatFactor A.contDiff_g A.support_g hgr (hF.immersive _ hxb)
        (map_zero _) (fun u => by simp) (fun u => by simp) (fun u _ => by simp)
        (coordsHeight_single n) _
    · rw [SeamCentring.seamMotion_eq hab hx0 hbase hxb,
        SeamCentring.seamShearing_eq hab hx0 hbase hxb, seamPairMap_eq]
      exact hF.isPairPart_flatDirectFamily A.contDiff_g A.support_g _
        (EuclideanSpace.single 0 1) hρU hx0
        (hmargin x hx.1 (mem_closedBall_self (half_pos hρ).le))
  · obtain ⟨hu, hv⟩ := hrad w hw.1 hw1 r hr
    set w' := radiusScale R r w
    ext u
    rw [SeamCentring.pairReading, hcentre, hpatch,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      formInChartB_chargeWidthForm _ (hψt (hρU hu)) (hψt (hρU hv)) A]
    by_cases heq : patchPosition (Sum.inl a) w' = patchPosition (Sum.inl b) w'
    · rw [if_pos (congrArg _ heq), directFamily, if_pos heq]
      rfl
    rw [if_neg fun h => heq (Φ.symm.injOn (hρU hu) (hρU hv) h)]
    refine (directFamily_eq_angularPullback hfr heW (K.centre (Sum.inl b)) Φ.open_target hψ hinj
      hψt hψW hℓ hs (r * σ) (hρU hu) (hρU hv) ?_ u).symm
    have h1 := hsep _ hu _ hv heq
    rw [SeamCentring.seamGraph, rangeProj_straightened hfr heW (K.centre (Sum.inl b))
      Φ.open_target hψ hinj hψt hψW hℓ (hρU hv),
      A.rangeProj_derivIn (interior_subset (hψt (hρU hv)))] at h1
    have hval : ∀ y ∈ Φ.target,
        A.e ((extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl b))).symm (Φ.symm y)) =
          seamMap (es ∘ (extChartAt (𝓡∂ (n + 2)) (K.centre (Sum.inl b))).symm ∘ Φ.symm) ν
            (coordsHeight n) y := fun y hy =>
      (heW _ (hψW hy)).trans (by simp only [Function.comp_apply, seamMap, hℓ y hy])
    rw [hval _ (hρU hu), hval _ (hρU hv)]
    exact h1

end QuantisationTheory.BVBFV.ClusterLimit

end
