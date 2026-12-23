/-
Seam families of the regularised image.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.CutOffFamilies
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.MeanImage
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.ProfileReadings

/-!
# The regularised image at a seam

The regularised image is the cut-off mean of the image forms of one width.  At a collapsed pair
it has the flat parts of the mean; at every other pair in the support of the cut-off it is the
pull-back of the image at two heights by the profiles of the heights, which is smooth where the
difference of images is not normal, and outside the support it vanishes.  So it has seam families.
With a cut-off that vanishes near the seam diagonal, as the difference of two others does, it has
seam families that see no pair.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamFrame.exists_isSmoothFormOn_imageHeightForm`
* `QuantisationTheory.BVBFV.ClusterLimit.smul_meanImageWidthForm_eq_pullback`
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasSeamFamily_imagePart`
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasSeamFamily_imagePart_of_eq_zero`
-/

open Filter Set Metric Function BVBFV
open scoped Manifold ContDiff Topology RealInnerProductSpace
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}
  {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)}
  {W : Set P.M} {χ : P.M × P.M → ℝ}

/-- **The image at two heights is smooth** on an open set containing the pairs at which both
differences of images are not normal. -/
theorem IsSeamFrame.exists_isSmoothFormOn_imageHeightForm (h : IsSeamFrame A es t ν W)
    (hχ : ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ χ) :
    ∃ Ω : Set ((P.M × P.M) × (ℝ × ℝ)), IsOpen Ω ∧
      Manifold.IsSmoothFormOn (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) Ω
        (imageHeightForm A es ν χ) ∧
      ∀ z, heightDifference es ν z ∈ A.domain →
        heightDifference es (-ν) (z.1.swap, z.2.swap) ∈ A.domain → z ∈ Ω := by
  obtain ⟨hΩ, hs, -⟩ := h.isSmoothFormOn_imageHeightForm hχ
  exact ⟨_, hΩ, hs, fun z h1 h2 => Or.inr ⟨h1, h2⟩⟩

end QuantisationTheory.BVBFV.SeamRegularisation

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m N : ℕ} {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}
  {K : SeamCentring P seam W t c e s} {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}
  {es : P.M → Coord N} {ν : Coord N} {χ : P.M × P.M → ℝ}

/-- **The cut-off mean image is the image at two heights pulled back by their profiles.** -/
theorem smul_meanImageWidthForm_eq_pullback (hfr : IsSeamFrame A es t ν W)
    {x : (P.M × P.M) × ℝ} (hx : 0 < x.2) :
    χ x.1 • meanImageWidthForm A es t ν x =
      Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) (profilePair t)
        (imageHeightForm A es ν χ) x := by
  set II := ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)
  set J := ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)
  set IF := (𝓡∂ (n + 2)).prod 𝓘(ℝ, Coord N)
  set sw := fun x : (P.M × P.M) × ℝ => (x.1.swap, x.2)
  set sw₂ := fun z : (P.M × P.M) × (ℝ × ℝ) => (z.1.swap, z.2.swap)
  have hlam : ∀ μ : Coord N, (fun y : (P.M × P.M) × (ℝ × ℝ) =>
      (y.1.2, es y.1.1 - es y.1.2 + (y.2.1 + y.2.2) • μ)) = heightDifference es μ := fun μ =>
    funext fun y => Prod.ext rfl (by simp only [heightDifference]; module)
  have hlog : ∀ μ : Coord N, ∀ x : (P.M × P.M) × ℝ, 0 < x.2 →
      imageWidthForm A es t μ x = Manifold.pullback II J (profilePair t)
        (Manifold.pullback J IF (heightDifference es μ) A.angular) x := fun μ x hx => by
    rw [← hlam]
    exact familyPullback_log_eq hfr.contMDiff_horizontal hfr.contMDiff_height A.angular hx
  have hd : ContMDiff J IF ∞ (heightDifference es (-ν)) := hfr.contMDiff_heightDifference (-ν)
  have hsw₂ : ContMDiff J J ∞ sw₂ := contMDiff_swapHeights
  have hsw : ContMDiff II II ∞ sw :=
    ((contMDiff_snd.prodMk contMDiff_fst).comp contMDiff_fst).prodMk contMDiff_snd
  have hpp : ∀ x : (P.M × P.M) × ℝ, 0 < x.2 → MDifferentiableAt II J (profilePair t) x :=
    fun x hx => by
    have hp : ∀ π : (P.M × P.M) × ℝ → P.M, MDifferentiableAt II (𝓡∂ (n + 2)) π x →
        MDifferentiableAt II 𝓘(ℝ) (fun v => profile v.2 (t (π v))) x := fun π hπ =>
      (hasFDerivAt_profile hx (t (π x))).differentiableAt.comp_mdifferentiableAt
        (f := fun v : (P.M × P.M) × ℝ => (v.2, t (π v)))
        (mdifferentiableAt_snd.prodMk_space
          ((hfr.contMDiff_height.mdifferentiableAt (by simp)).comp x hπ))
    exact mdifferentiableAt_fst.prodMk
      ((hp _ (mdifferentiableAt_fst.comp x mdifferentiableAt_fst)).prodMk_space
        (hp _ (mdifferentiableAt_snd.comp x mdifferentiableAt_fst)))
  have h2 : Manifold.pullback II II sw (imageWidthForm A es t (-ν)) x =
      Manifold.pullback II J (profilePair t)
        (Manifold.pullback J IF (heightDifference es (-ν) ∘ sw₂) A.angular) x := by
    have e1 : Manifold.pullback II II sw (imageWidthForm A es t (-ν)) x =
        Manifold.pullback II II sw (Manifold.pullback II IF
          (heightDifference es (-ν) ∘ profilePair t) A.angular) x := by
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [Manifold.pullback_apply, Manifold.pullback_apply, hlog (-ν) (sw x) hx,
        Manifold.BoundaryKernel.pullback_comp_apply ((hd _).mdifferentiableAt (by simp))
          (hpp (sw x) hx)]
    rw [e1, ← Manifold.BoundaryKernel.pullback_comp_apply (f := sw)
        (((hd _).mdifferentiableAt (by simp)).comp _ (hpp (sw x) hx))
        ((hsw _).mdifferentiableAt (by simp)),
      ← Manifold.BoundaryKernel.pullback_comp_apply (f := profilePair t)
        (((hd _).comp _ (hsw₂ _)).mdifferentiableAt (by simp)) (hpp x hx)]
    rfl
  refine ContinuousAlternatingMap.ext fun v => ?_
  show χ x.1 * ((2⁻¹ : ℝ) * (imageWidthForm A es t ν x v +
    (-1) ^ (n + 2) * Manifold.pullback II II sw (imageWidthForm A es t (-ν)) x v)) = _
  rw [h2, hlog ν x hx]
  rfl

/-- The points of a collapsed pair are the same. -/
theorem SeamCentring.pointAt_eq_of_mem_collapsedPairs {z : ConfigurationVector (n + 1) k m}
    {a b : Fin k} (hab : (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z) :
    K.pointAt (Sum.inl a) z = K.pointAt (Sum.inl b) z := by
  obtain ⟨-, -, -, hc, hp⟩ := mem_collapsedPairs.1 hab
  obtain ⟨hcentre, hpatch⟩ := K.patch_congr _ _ hc
  rw [SeamCentring.pointAt, SeamCentring.pointAt, hcentre, hpatch]
  exact congrArg (fun y => (extChartAt (𝓡∂ (n + 2)) _).symm ((K.patch _).symm y)) hp

/-- **A form that vanishes near a pair of points has flat parts there**, for all ends. -/
theorem SeamCentring.hasFlatParts_pairReading_of_eq_zero {q : ℕ} (hW : IsSeamHeight P seam W t)
    (hs : IsCompact s) {z : ConfigurationVector (n + 1) k m} (hz : z ∈ K.coords '' s)
    (p p' : Fin k ⊕ Fin m) {σ : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    (h0 : ∀ᶠ y in 𝓝 (K.pointAt p z, K.pointAt p' z), ∀ τ, σ (y, τ) = 0) {ends : Fin k × Fin k} :
    ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
      (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
      (K.seamField es ν) (K.seamMotion es ν z) (K.seamShearing es ν z) ends
      (K.pairReading σ p p') := by
  have hT : ((K.patch p).symm (patchPosition p z), (K.patch p').symm (patchPosition p' z)) ∈
      (extChartAt (𝓡∂ (n + 2)) (K.centre p)).target ×ˢ
        (extChartAt (𝓡∂ (n + 2)) (K.centre p')).target :=
    ⟨K.symm_patchPosition_mem hz p, K.symm_patchPosition_mem hz p'⟩
  obtain ⟨O, hO, hOT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (((((continuousOn_extChartAt_symm _).comp continuousOn_fst fun x hx => hx.1).prodMk
      ((continuousOn_extChartAt_symm _).comp continuousOn_snd fun x hx => hx.2)) _ hT).eventually h0)
  refine K.hasFlatParts_pairReading_of_continuousOn hW hs hz p p' hO one_pos
    ((continuousOn_const (c := 0)).congr fun x hx => ?_)
  obtain ⟨⟨a, b⟩, τ⟩ := x
  have h1 : σ ((extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((K.centre p, K.centre p'), (0 : ℝ))).symm ((a, b), τ)) = 0 := by
    rw [extChartAt_prod, extChartAt_prod, PartialEquiv.prod_coe_symm, PartialEquiv.prod_coe_symm]
    exact hOT hx.1 _
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.formInChart_apply, h1]
  rfl

variable (hW : IsSeamHeight P seam W t) (hfr : IsSeamFrame A es t ν W)
  (heW : ∀ x ∈ W, A.e x = es x + t x • ν) (hs₀ : ∀ x, A.s x = 0)
  (hgr : ∀ u v : Coord N, ‖u‖ = ‖v‖ → A.g u = A.g v)

include hW hfr in
/-- **A seam family of the regularised image** from flat parts at the collapsed pairs, cut off by a
function whose support is near the seam and contains no two seam points with normal difference. -/
theorem SeamCentring.hasSeamFamily_imagePart_of_collapsed (hs : IsCompact s)
    (hχ : ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ χ) (hsupp : tsupport χ ⊆ W ×ˢ W)
    (hsep : ∀ y ∈ tsupport χ, y.1 ∈ seam → y.2 ∈ seam → y.1 ≠ y.2 →
      A.proj y.2 (es y.1 - es y.2) ≠ 0 ∧ A.proj y.1 (es y.2 - es y.1) ≠ 0)
    {p p' : Fin k ⊕ Fin m} (hne : p ≠ p') {f : ℝ → P.PairForm (n + 1)}
    (hf : ∀ᶠ h in 𝓝[>] 0, f h = imagePart A es t ν χ h) (ends : Fin k × Fin k)
    (hcol : ∀ z ∈ K.coords '' s, ∀ a b, p = Sum.inl a → p' = Sum.inl b →
      (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z →
      ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1)
        (fun v => K.base (Sum.inl v)) z seamHeights pointSeparations (S ∩ K.coords '' s)
        (K.seamField es ν) (K.seamMotion es ν z) (K.seamShearing es ν z) ends
        (K.pairReading (fun x => χ x.1 • meanImageWidthForm A es t ν x) p p')) :
    K.HasSeamFamily es ν (SeamFactor.pair p p' (n + 1) f) ends := by
  classical
  refine K.hasSeamFamily_pairSlice (fun x => χ x.1 • meanImageWidthForm A es t ν x) p p' ?_
    fun z hz _ => ?_
  · filter_upwards [hf, self_mem_nhdsWithin] with h hh (hh0 : 0 < h)
    funext y
    rw [hh]
    refine ContinuousAlternatingMap.ext fun v => ?_
    show χ y * meanPullback A (profileMap es t ν h) (profileMap es t (-ν) h) y v = _
    rw [← pullback_slice_meanImage hfr hh0 y, Manifold.pullback_apply, Manifold.pullback_apply]
    rfl
  by_cases h : ∃ a b, p = Sum.inl a ∧ p' = Sum.inl b ∧
      (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z
  · obtain ⟨a, b, ha, hb, hab⟩ := h
    exact hcol z hz a b ha hb hab
  set za := (K.patch p).symm (patchPosition p z)
  set zb := (K.patch p').symm (patchPosition p' z)
  set θ := extChartAt (𝓡∂ (n + 2)) (K.centre p)
  set θ' := extChartAt (𝓡∂ (n + 2)) (K.centre p')
  set y₀ : P.M × P.M := (K.pointAt p z, K.pointAt p' z)
  by_cases hy : y₀ ∈ tsupport χ
  swap
  · refine K.hasFlatParts_pairReading_of_eq_zero hW hs hz p p' ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with y hy τ
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  obtain ⟨hy₁, hy₂⟩ := hsupp hy
  have hbase : ∀ r, K.pointAt r z ∈ W → t (K.pointAt r z) = 0 →
      K.base r ∈ seam ∧ K.pointAt r z ∈ seam := by
    intro r hr h0
    have hseam := (hW.eq_zero_iff _ hr).1 h0
    refine ⟨by_contra fun hb => ?_, hseam⟩
    obtain ⟨u, hu, rfl⟩ := hz
    refine ((K.shift_patch r hb).2 u hu).1 ?_
    rwa [SeamCentring.pointAt, SeamCentring.patchPosition_coords hu,
      (K.patch r).left_inv (K.mem_patch u hu r),
      (extChartAt (𝓡∂ (n + 2)) _).left_inv (K.source_mem u hu r)] at hseam
  -- two seam points are distinct unless the pair has collapsed
  have hdist : t y₀.1 = 0 → t y₀.2 = 0 → y₀.1 ≠ y₀.2 := by
    intro h0 h0'
    rcases K.pair_cases hz hne with h | ⟨-, hp, -⟩ | hd
    · exact absurd h ‹_›
    · exfalso
      obtain ⟨hb, hm⟩ := hbase p hy₁ h0
      rcases p with a | a
      · refine hp a rfl (mem_seamSet.2 ?_)
        obtain ⟨u, hu, rfl⟩ := hz
        refine (K.coords_zero_iff hW hu a).2 ?_
        rwa [SeamCentring.pointAt, SeamCentring.patchPosition_coords hu,
          (K.patch _).left_inv (K.mem_patch u hu _),
          (extChartAt (𝓡∂ (n + 2)) _).left_inv (K.source_mem u hu _)] at hm
      · exact K.boundary_notMem a hb
    · exact hd
  have hdom : ∀ μ : Coord N, IsSeamFrame A es t μ W →
      ∀ z' : (P.M × P.M) × (ℝ × ℝ), (z' = (y₀, |t y₀.1|, |t y₀.2|) ∨
        z' = (y₀.swap, |t y₀.2|, |t y₀.1|)) → heightDifference es μ z' ∈ A.domain := by
    intro μ hμ z' hz'
    have habs : |t y₀.1| + |t y₀.2| = 0 → A.proj y₀.2 (es y₀.1 - es y₀.2) ≠ 0 ∧
        A.proj y₀.1 (es y₀.2 - es y₀.1) ≠ 0 := fun h => by
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).1 h
      rw [abs_eq_zero] at h1 h2
      exact hsep _ hy (hbase p hy₁ h1).2 (hbase p' hy₂ h2).2 (hdist h1 h2)
    rcases hz' with rfl | rfl
    · exact hμ.heightDifference_mem_domain ⟨hy₁, hy₂⟩ fun h => (habs h).1
    · exact hμ.heightDifference_mem_domain ⟨hy₂, hy₁⟩ fun h => (habs (by linarith)).2
  obtain ⟨Ω, hΩ, hα, hmem⟩ := hfr.exists_isSmoothFormOn_imageHeightForm hχ
  have hmem₀ : (y₀, |t y₀.1|, |t y₀.2|) ∈ Ω :=
    hmem _ (hdom ν hfr _ (Or.inl rfl)) (hdom (-ν) hfr.neg_normal _ (Or.inr rfl))
  set φ := extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
    ((K.centre p, K.centre p'), ((0, 0) : ℝ × ℝ)) with hφ
  set v₁ : (Coord (n + 2) × Coord (n + 2)) × (ℝ × ℝ) := ((za, zb), |t y₀.1|, |t y₀.2|)
  have htar : φ.target = (θ.target ×ˢ θ'.target) ×ˢ univ := by
    simp only [hφ, θ, θ', extChartAt_prod, PartialEquiv.prod_target, extChartAt_model_space_eq_id,
      PartialEquiv.refl_target]
  have hv₁ : v₁ ∈ φ.target :=
    htar ▸ ⟨⟨K.symm_patchPosition_mem hz p, K.symm_patchPosition_mem hz p'⟩, mem_univ _⟩
  have hv₁Ω : φ.symm v₁ ∈ Ω := by
    simp only [hφ, extChartAt_prod, PartialEquiv.prod_coe_symm, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    exact hmem₀
  obtain ⟨O, hO, hOΩ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((continuousOn_extChartAt_symm _ v₁ hv₁).preimage_mem_nhdsWithin (hΩ.mem_nhds hv₁Ω))
  obtain ⟨S, hS, hparts⟩ := K.hasFlatParts_profileReading hW hz hs p p'
    (fun h => (hbase p hy₁ h).1) (fun h => (hbase p' hy₂ h).1) (α := imageHeightForm A es ν χ)
    (A := K.seamField es ν) (M := K.seamMotion es ν z) (Sh := K.seamShearing es ν z)
    (ends := ends) hO (fun v hv =>
      ((Manifold.contDiffWithinAt_formInChart _ (htar ▸ hv.2)
        (hα _ (hOΩ ⟨hv.1, htar ▸ hv.2⟩))).continuousWithinAt).mono
          (inter_subset_right.trans (htar ▸ extChartAt_target_subset_range _)))
  refine ⟨S, hS, hparts.congr one_pos fun w _ _ σ hσ r hr => ?_⟩
  refine congrArg (fun f : _ [⋀^Fin (n + 1)]→L[ℝ] ℝ => f.compContinuousLinearMap _) ?_
  refine congrArg (fun f => ContinuousAlternatingMap.compContinuousLinearMap f _) ?_
  refine smul_meanImageWidthForm_eq_pullback hfr ?_
  show 0 < r * σ
  exact mul_pos hr.1 hσ.1

include hW hfr heW hs₀ hgr in
/-- **A seam family of the regularised image**, cut off by a function equal to one near the seam
diagonal whose support is near the seam and contains no two seam points with normal difference. -/
theorem SeamCentring.hasSeamFamily_imagePart (hs : IsCompact s)
    (hχ : ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ χ) (hsupp : tsupport χ ⊆ W ×ˢ W)
    (hone : ∀ x ∈ seam, ∀ᶠ y in 𝓝 (x, x), χ y = 1)
    (hsep : ∀ y ∈ tsupport χ, y.1 ∈ seam → y.2 ∈ seam → y.1 ≠ y.2 →
      A.proj y.2 (es y.1 - es y.2) ≠ 0 ∧ A.proj y.1 (es y.2 - es y.1) ≠ 0)
    {p p' : Fin k ⊕ Fin m} (hne : p ≠ p') {f : ℝ → P.PairForm (n + 1)}
    (hf : ∀ᶠ h in 𝓝[>] 0, f h = imagePart A es t ν χ h) (v₀ : Fin k) :
    K.HasSeamFamily es ν (SeamFactor.pair p p' (n + 1) f)
      (seamEnds v₀ (SeamFactor.pair p p' (n + 1) f : SeamFactor P k m)) := by
  refine K.hasSeamFamily_imagePart_of_collapsed hW hfr hs hχ hsupp hsep hne hf _
    fun z hz a b ha hb hab => ?_
  subst ha hb
  refine K.hasFlatParts_congr_collapsed hW hz hab ?_
    (SeamCentring.hasFlatParts_meanImage hW hfr heW hs₀ hgr hz hab)
  filter_upwards [(continuousAt_fst
    (p := ((K.pointAt (Sum.inl b) z, K.pointAt (Sum.inl b) z), (0 : ℝ)))).eventually
      (hone _ (SeamCentring.pointAt_mem_seam hW hz hab))] with x hx
  rw [hx, one_smul]

include hW hfr in
/-- **A seam family of the regularised image that sees no pair**, cut off by a function that vanishes
near the seam diagonal. -/
theorem SeamCentring.hasSeamFamily_imagePart_of_eq_zero (hs : IsCompact s)
    (hχ : ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ χ) (hsupp : tsupport χ ⊆ W ×ˢ W)
    (hzero : ∀ x ∈ seam, ∀ᶠ y in 𝓝 (x, x), χ y = 0)
    (hsep : ∀ y ∈ tsupport χ, y.1 ∈ seam → y.2 ∈ seam → y.1 ≠ y.2 →
      A.proj y.2 (es y.1 - es y.2) ≠ 0 ∧ A.proj y.1 (es y.2 - es y.1) ≠ 0)
    {p p' : Fin k ⊕ Fin m} (hne : p ≠ p') {f : ℝ → P.PairForm (n + 1)}
    (hf : ∀ᶠ h in 𝓝[>] 0, f h = imagePart A es t ν χ h) (ends : Fin k × Fin k) :
    K.HasSeamFamily es ν (SeamFactor.pair p p' (n + 1) f) ends := by
  refine K.hasSeamFamily_imagePart_of_collapsed hW hfr hs hχ hsupp hsep hne hf _
    fun z hz a b ha hb hab => ?_
  subst ha hb
  refine K.hasFlatParts_pairReading_of_eq_zero hW hs hz _ _ ?_
  rw [SeamCentring.pointAt_eq_of_mem_collapsedPairs hab]
  filter_upwards [hzero _ (SeamCentring.pointAt_mem_seam hW hz hab)] with y hy τ
  rw [hy, zero_smul]

end QuantisationTheory.BVBFV.ClusterLimit

end
