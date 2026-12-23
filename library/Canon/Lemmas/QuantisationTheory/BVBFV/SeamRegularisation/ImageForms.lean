/-
The differential of the image at any two heights.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.RegularPropagator

/-!
# The differential of the image at any two heights

On pairs with two heights the cut-off mean image is smooth wherever the cut-off is absent or
neither difference of images is normal.  Where the cut-off is one its differential is the mean of
the pulled-back Thom forms, smooth also where a difference is normal.  So one closed form on the
domain of the heights gives the differentials of the regularised image of every width and of the
image off the seam, and the squashing stays in this domain.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.imageDomain`: the domain.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamFrame.imageDifferential_properties`: the
  closed form.
* `QuantisationTheory.BVBFV.SeamRegularisation.imagePairPath_mem_imageDomain`: the squashing stays.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology RealInnerProductSpace
open BVBFV
open FieldTheoryResults.BVBFV (angularPullback transposeForm mapDifference contMDiff_mapDifference
  contMDiff_swap)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} (A : AngularForm.Data (𝓡∂ (n + 2)) P.M N)
  (es : P.M → EuclideanSpace ℝ (Fin N)) (ν : EuclideanSpace ℝ (Fin N)) (χ : P.M × P.M → ℝ)

/-- The pairs and heights at which neither difference of images is normal. -/
def nonNormalHeights : Set ((P.M × P.M) × (ℝ × ℝ)) :=
  {z | A.proj z.1.2 (heightDifference es ν z).2 ≠ 0 ∧
    A.proj z.1.1 (heightDifference es (-ν) (z.1.swap, z.2.swap)).2 ≠ 0}

/-- **The domain of the image at any heights**: the cut-off is absent or one near the pair, or
neither difference of images is normal. -/
def imageDomain : Set ((P.M × P.M) × (ℝ × ℝ)) :=
  {z | z.1 ∉ tsupport χ ∨ (∀ᶠ y in 𝓝 z.1, χ y = 1) ∨ z ∈ nonNormalHeights A es ν}

/-- The mean of the pull-backs of a form by the two differences of images. -/
def heightMean {k : ℕ} (c : ℝ)
    (α : (q : P.M × EuclideanSpace ℝ (Fin N)) →
      TangentSpace ((𝓡∂ (n + 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) q [⋀^Fin k]→L[ℝ] ℝ) :
    (z : (P.M × P.M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) z [⋀^Fin k]→L[ℝ] ℝ :=
  c • (Manifold.pullback _ ((𝓡∂ (n + 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
      (heightDifference es ν) α +
    (-1 : ℝ) ^ (n + 1 + 1) • Manifold.pullback _ ((𝓡∂ (n + 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
      (fun z : (P.M × P.M) × (ℝ × ℝ) => heightDifference es (-ν) (z.1.swap, z.2.swap)) α)

open scoped Classical in
/-- The closed form: the mean of the Thom forms where the cut-off is one, else the differential of
the image. -/
def imageDifferential : (z : (P.M × P.M) × (ℝ × ℝ)) →
    TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) z
      [⋀^Fin (n + 2)]→L[ℝ] ℝ :=
  fun z => if ∀ᶠ y in 𝓝 z.1, χ y = 1 then heightMean es ν (-2⁻¹) A.thom z
    else Manifold.extDeriv (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
      (imageHeightForm A es ν χ) z

variable {A es ν χ} {t : P.M → ℝ} {W : Set P.M} (hfr : IsSeamFrame A es t ν W)

include hfr in
/-- A seam frame for a normal is one for the opposite normal. -/
theorem IsSeamFrame.neg_normal : IsSeamFrame A es t (-ν) W where
  isOpen := hfr.isOpen
  isInteriorPoint := hfr.isInteriorPoint
  contMDiff_horizontal := hfr.contMDiff_horizontal
  contMDiff_height := hfr.contMDiff_height
  norm_normal := (norm_neg ν).trans hfr.norm_normal
  inner_horizontal x hx := by rw [inner_neg_left, hfr.inner_horizontal x hx, neg_zero]
  mem_range y hy := by
    obtain ⟨v, hv⟩ := hfr.mem_range y hy
    exact ⟨-v, by rw [map_neg, hv]⟩

/-- **A difference of images is not normal** if the heights do not cancel, or else if the
difference of the horizontal parts is not. -/
theorem IsSeamFrame.heightDifference_mem_domain (h : IsSeamFrame A es t ν W)
    {z : (P.M × P.M) × (ℝ × ℝ)} (hz : z.1 ∈ W ×ˢ W)
    (h0 : z.2.1 + z.2.2 = 0 → A.proj z.1.2 (es z.1.1 - es z.1.2) ≠ 0) :
    heightDifference es ν z ∈ A.domain := by
  have hsplit : es z.1.1 + z.2.1 • ν - (es z.1.2 - z.2.2 • ν) =
      es z.1.1 - es z.1.2 + (z.2.1 + z.2.2) • ν := by module
  show A.proj z.1.2 (es z.1.1 + z.2.1 • ν - (es z.1.2 - z.2.2 • ν)) ≠ 0
  rw [hsplit]
  rcases eq_or_ne (z.2.1 + z.2.2) 0 with hs | hs
  · rw [hs, zero_smul, add_zero]
    exact h0 hs
  intro hp
  have hin : ⟪ν, es z.1.1 - es z.1.2 + (z.2.1 + z.2.2) • ν⟫ = z.2.1 + z.2.2 := by
    rw [inner_add_right, inner_sub_right, h.inner_horizontal _ hz.1, h.inner_horizontal _ hz.2,
      real_inner_smul_right, real_inner_self_eq_norm_sq, h.norm_normal]
    ring
  obtain ⟨v, hv⟩ := h.mem_range z.1.2 hz.2
  refine hs (hin.symm.trans ?_)
  rw [← hv, ← A.inner_proj z.1.2 v, hv, hp, inner_zero_right]

/-- The difference of images is smooth in the pair and the two heights. -/
theorem IsSeamFrame.contMDiff_heightDifference (h : IsSeamFrame A es t ν W)
    (μ : EuclideanSpace ℝ (Fin N)) :
    ContMDiff (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
      ((𝓡∂ (n + 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) ∞ (heightDifference es μ) :=
  (contMDiff_snd.comp contMDiff_fst).prodMk
    (((h.contMDiff_horizontal.comp (contMDiff_fst.comp contMDiff_fst)).add
        ((contDiff_fst.contMDiff.comp contMDiff_snd).smul contMDiff_const)).sub
      ((h.contMDiff_horizontal.comp (contMDiff_snd.comp contMDiff_fst)).sub
        ((contDiff_snd.contMDiff.comp contMDiff_snd).smul contMDiff_const)))

/-- The exchange of the two points with their heights is smooth. -/
theorem contMDiff_swapHeights :
    ContMDiff (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
      (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) ∞
      (fun z : (P.M × P.M) × (ℝ × ℝ) => (z.1.swap, z.2.swap)) :=
  ((contMDiff_snd.prodMk contMDiff_fst).comp contMDiff_fst).prodMk
    ((contDiff_snd.prodMk contDiff_fst).contMDiff.comp contMDiff_snd)

include hfr in
/-- The other difference of images is smooth in the pair and the two heights. -/
theorem IsSeamFrame.contMDiff_heightDifference_swap (μ : EuclideanSpace ℝ (Fin N)) :
    ContMDiff (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
      ((𝓡∂ (n + 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) ∞
      (fun z : (P.M × P.M) × (ℝ × ℝ) => heightDifference es μ (z.1.swap, z.2.swap)) :=
  (hfr.contMDiff_heightDifference μ).comp contMDiff_swapHeights

include hfr in
/-- Near the seam neither difference is normal unless the heights cancel. -/
theorem IsSeamFrame.mem_nonNormalHeights {z : (P.M × P.M) × (ℝ × ℝ)} (hz : z.1 ∈ W ×ˢ W)
    (hsum : z.2.1 + z.2.2 ≠ 0) : z ∈ nonNormalHeights A es ν :=
  ⟨hfr.heightDifference_mem_domain hz fun h => absurd h hsum,
    hfr.neg_normal.heightDifference_mem_domain (z := (z.1.swap, z.2.swap)) ⟨hz.2, hz.1⟩
      fun h => absurd ((add_comm _ _).trans h) hsum⟩

include hfr in
/-- It is open. -/
theorem IsSeamFrame.isOpen_nonNormalHeights : IsOpen (nonNormalHeights A es ν) :=
  (A.isOpen_domain.preimage (hfr.contMDiff_heightDifference ν).continuous).inter
    (A.isOpen_domain.preimage (hfr.contMDiff_heightDifference_swap (-ν)).continuous)

include hfr in
/-- The mean of pull-backs of a form smooth off the normals is smooth there. -/
theorem IsSeamFrame.isSmoothFormOn_heightMean_angular (c : ℝ) :
    Manifold.IsSmoothFormOn (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
      (nonNormalHeights A es ν) (heightMean es ν c A.angular) :=
  ((Manifold.IsSmoothFormOn.pullback (W := A.domain) (fun _ hq => A.contDiffWithinAt_angular hq)
      hfr.isOpen_nonNormalHeights (fun _ _ => hfr.contMDiff_heightDifference ν _)
      fun _ hz => hz.1).add
    ((Manifold.IsSmoothFormOn.pullback (W := A.domain) (fun _ hq => A.contDiffWithinAt_angular hq)
      hfr.isOpen_nonNormalHeights (fun _ _ => hfr.contMDiff_heightDifference_swap (-ν) _)
      fun _ hz => hz.2).smul _)).smul c

include hfr in
/-- The mean of the pulled-back Thom forms is smooth. -/
theorem IsSeamFrame.isSmoothForm_heightMean_thom (c : ℝ) :
    Manifold.IsSmoothForm (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
      (heightMean es ν c A.thom) :=
  ((A.isSmoothForm_thom.pullback (hfr.contMDiff_heightDifference ν)).add
    ((A.isSmoothForm_thom.pullback (hfr.contMDiff_heightDifference_swap (-ν))).const_smul
      _)).const_smul c

include hfr in
/-- The mean of the pulled-back Thom forms is closed. -/
theorem IsSeamFrame.extDeriv_heightMean_thom (c : ℝ) (z : (P.M × P.M) × (ℝ × ℝ)) :
    Manifold.extDeriv (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
      (heightMean es ν c A.thom) z = 0 := by
  rw [heightMean, Manifold.extDeriv_smul, Pi.smul_apply,
    ((A.isSmoothForm_thom.pullback (hfr.contMDiff_heightDifference ν)).isSmoothFormOn
      univ).extDeriv_add (((A.isSmoothForm_thom.pullback
        (hfr.contMDiff_heightDifference_swap (-ν))).const_smul _).isSmoothFormOn univ) (mem_univ z),
    Manifold.extDeriv_smul, Pi.smul_apply,
    Manifold.extDeriv_pullback A.isSmoothForm_thom (hfr.contMDiff_heightDifference ν),
    Manifold.extDeriv_pullback A.isSmoothForm_thom (hfr.contMDiff_heightDifference_swap (-ν)),
    A.extDeriv_thom, Manifold.pullback_zero, Manifold.pullback_zero]
  simp

include hfr in
/-- Off the normals the mean of the angular forms has minus that of the Thom forms as
differential. -/
theorem IsSeamFrame.extDeriv_heightMean_angular (c : ℝ) {z : (P.M × P.M) × (ℝ × ℝ)}
    (hz : z ∈ nonNormalHeights A es ν) :
    Manifold.extDeriv (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
      (heightMean es ν c A.angular) z = heightMean es ν (-c) A.thom z := by
  have hs : Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
      A.domain A.angular := fun _ hq => A.contDiffWithinAt_angular hq
  have ho := hfr.isOpen_nonNormalHeights
  have h₁ := fun x (_ : x ∈ nonNormalHeights A es ν) => hfr.contMDiff_heightDifference ν x
  have h₂ := fun x (_ : x ∈ nonNormalHeights A es ν) =>
    hfr.contMDiff_heightDifference_swap (-ν) x
  rw [heightMean, Manifold.extDeriv_smul, Pi.smul_apply,
    (hs.pullback ho h₁ fun _ hx => hx.1).extDeriv_add
      ((hs.pullback ho h₂ fun _ hx => hx.2).smul _) hz,
    Manifold.extDeriv_smul, Pi.smul_apply, hs.extDeriv_pullback ho h₁ (fun _ hx => hx.1) hz,
    hs.extDeriv_pullback ho h₂ (fun _ hx => hx.2) hz]
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [heightMean, Pi.smul_apply, Pi.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, Manifold.pullback_apply,
    A.extDeriv_angular (q := heightDifference es ν z) hz.1,
    A.extDeriv_angular (q := heightDifference es (-ν) (z.1.swap, z.2.swap)) hz.2,
    ContinuousAlternatingMap.neg_apply, smul_eq_mul]
  ring

include hfr in
/-- Where the cut-off is absent or neither difference is normal the image is smooth, and the
closed form is its differential. -/
theorem IsSeamFrame.isSmoothFormOn_imageHeightForm
    (hχ : ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ χ) :
    let O : Set ((P.M × P.M) × (ℝ × ℝ)) :=
      Prod.fst ⁻¹' (tsupport χ)ᶜ ∪ nonNormalHeights A es ν
    IsOpen O ∧
      Manifold.IsSmoothFormOn (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) O
        (imageHeightForm A es ν χ) ∧
      ∀ z ∈ O, imageDifferential A es ν χ z =
        Manifold.extDeriv (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
          (imageHeightForm A es ν χ) z := by
  refine ⟨((isClosed_tsupport χ).isOpen_compl.preimage continuous_fst).union
    hfr.isOpen_nonNormalHeights, ?_, fun z hz => ?_⟩
  · exact Manifold.IsSmoothFormOn.fun_smul (U := Prod.fst ⁻¹' tsupport χ)
      ((hfr.isSmoothFormOn_heightMean_angular 2⁻¹).mono fun z hz =>
        hz.1.resolve_left fun h => h hz.2)
      (hχ.comp contMDiff_fst) (tsupport_comp_subset_preimage χ continuous_fst)
  · by_cases h1 : ∀ᶠ y in 𝓝 z.1, χ y = 1
    · have hz3 : z ∈ nonNormalHeights A es ν := hz.resolve_left fun h => by
        have h0 := image_eq_zero_of_notMem_tsupport h
        rw [h1.self_of_nhds] at h0
        exact one_ne_zero h0
      rw [imageDifferential, if_pos h1, Manifold.extDeriv_congr_of_eventuallyEq
        (η' := heightMean es ν 2⁻¹ A.angular) ?_, hfr.extDeriv_heightMean_angular _ hz3]
      filter_upwards [continuous_fst.continuousAt.eventually h1] with y hy
      show χ y.1 • _ = _
      rw [hy, one_smul]
      rfl
    · rw [imageDifferential, if_neg h1]

/-- Off the support of the cut-off the form is zero. -/
theorem imageDifferential_of_notMem {z : (P.M × P.M) × (ℝ × ℝ)} (hz : z.1 ∉ tsupport χ) :
    imageDifferential A es ν χ z = 0 := by
  have h1 : ¬∀ᶠ y in 𝓝 z.1, χ y = 1 := fun h => by
    have h0 := image_eq_zero_of_notMem_tsupport hz
    rw [h.self_of_nhds] at h0
    exact one_ne_zero h0
  rw [imageDifferential, if_neg h1, Manifold.extDeriv_congr_of_eventuallyEq
    (η' := (0 : (z : (P.M × P.M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) z
        [⋀^Fin (n + 1)]→L[ℝ] ℝ)) ?_, Manifold.LocalCohomology.extDeriv_zero_apply]
  filter_upwards [continuous_fst.continuousAt.eventually
    ((isClosed_tsupport χ).isOpen_compl.mem_nhds hz)] with y hy
  show χ y.1 • _ = 0
  rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

include hfr in
/-- **The regularised image is the slice of the image at the profiles of the heights.** -/
theorem IsSeamFrame.imagePart_eq_pullback (ε : ℝ) :
    imagePart A es t ν χ ε = Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
      (fun y : P.M × P.M => (y, (profile ε (t y.1), profile ε (t y.2))))
      (imageHeightForm A es ν χ) := by
  funext y
  have hp : ContMDiff (𝓡∂ (n + 2)) 𝓘(ℝ) ∞ fun x => profile ε (t x) :=
    (contDiff_profile ε).contMDiff.comp hfr.contMDiff_height
  have hφ : MDifferentiableAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
      (fun y : P.M × P.M => (y, (profile ε (t y.1), profile ε (t y.2)))) y :=
    ((contMDiff_id.prodMk ((hp.comp contMDiff_fst).prodMk_space (hp.comp contMDiff_snd)))
      y).mdifferentiableAt (by simp)
  have e₁ := Manifold.pullback_pullback_at
    (g := fun y : P.M × P.M => (y, (profile ε (t y.1), profile ε (t y.2))))
    (h := heightDifference es ν)
    ((hfr.contMDiff_heightDifference ν _).mdifferentiableAt (by simp)) hφ A.angular
  have e₂ := Manifold.pullback_pullback_at
    (g := fun y : P.M × P.M => (y, (profile ε (t y.1), profile ε (t y.2))))
    (h := fun z : (P.M × P.M) × (ℝ × ℝ) => heightDifference es (-ν) (z.1.swap, z.2.swap))
    ((hfr.contMDiff_heightDifference_swap (-ν) _).mdifferentiableAt (by simp)) hφ A.angular
  have e₃ := Manifold.pullback_pullback_at (g := (Prod.swap : P.M × P.M → P.M × P.M))
    (h := mapDifference (profileMap es t (-ν) ε) (profileMap es t ν ε))
    ((contMDiff_mapDifference (hfr.contMDiff_profileMap (-ν) ε) (hfr.contMDiff_profileMap ν ε)
      _).mdifferentiableAt (by simp))
    ((contMDiff_swap y).mdifferentiableAt (by simp)) A.angular
  have m₁ : mapDifference (profileMap es t ν ε) (profileMap es t (-ν) ε) =
      fun y : P.M × P.M => heightDifference es ν (y, (profile ε (t y.1), profile ε (t y.2))) :=
    funext fun y => Prod.ext rfl (by
      simp [mapDifference, heightDifference, profileMap, sub_eq_add_neg])
  have m₂ : (fun y : P.M × P.M =>
      mapDifference (profileMap es t (-ν) ε) (profileMap es t ν ε) y.swap) =
      fun y : P.M × P.M =>
        heightDifference es (-ν) (y.swap, (profile ε (t y.2), profile ε (t y.1))) :=
    funext fun y => Prod.ext rfl (by
      simp [mapDifference, heightDifference, profileMap, sub_eq_add_neg])
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.pullback_apply]
  show χ y * (2⁻¹ * (angularPullback A (profileMap es t ν ε) (profileMap es t (-ν) ε) y v +
      (-1) ^ (n + 1 + 1) * transposeForm
        (angularPullback A (profileMap es t (-ν) ε) (profileMap es t ν ε)) y v)) =
    χ y * (2⁻¹ * (_ + (-1) ^ (n + 1 + 1) * _))
  rw [angularPullback, transposeForm, angularPullback, m₁, e₃, m₂]
  exact congrArg (χ y * ·) (congrArg ((2⁻¹ : ℝ) * ·) (congrArg₂ (· + (-1 : ℝ) ^ (n + 1 + 1) * ·)
    ((DFunLike.congr_fun e₁ v).symm.trans (Manifold.pullback_apply _ _ _ _))
    ((DFunLike.congr_fun e₂ v).symm.trans (Manifold.pullback_apply _ _ _ _))))

variable (hχ : ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ χ)
  (hχW : tsupport χ ⊆ W ×ˢ W)

include hfr hχ hχW in
/-- The regularised image is smooth, with a slice of the closed form as differential. -/
theorem IsSeamFrame.isSmoothForm_imagePart {ε : ℝ} (hε : 0 < ε) :
    Manifold.IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (imagePart A es t ν χ ε) ∧
      Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (imagePart A es t ν χ ε) =
        Manifold.pullback _ _ (fun y : P.M × P.M => (y, (profile ε (t y.1), profile ε (t y.2))))
          (imageDifferential A es ν χ) := by
  obtain ⟨-, hs, hd⟩ := hfr.isSmoothFormOn_imageHeightForm hχ
  set φ := fun y : P.M × P.M => (y, (profile ε (t y.1), profile ε (t y.2)))
  have hp : ContMDiff (𝓡∂ (n + 2)) 𝓘(ℝ) ∞ fun x => profile ε (t x) :=
    (contDiff_profile ε).contMDiff.comp hfr.contMDiff_height
  have hφ : ∀ y ∈ (univ : Set (P.M × P.M)), ContMDiffAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) ∞ φ y := fun y _ =>
    (contMDiff_id.prodMk ((hp.comp contMDiff_fst).prodMk_space (hp.comp contMDiff_snd))) y
  have hmaps : MapsTo φ univ (Prod.fst ⁻¹' (tsupport χ)ᶜ ∪ nonNormalHeights A es ν) :=
    fun y _ => (em (y ∈ tsupport χ)).symm.imp id fun hy => hfr.mem_nonNormalHeights (hχW hy)
      (add_pos (profile_pos hε (t y.1)) (profile_pos hε (t y.2))).ne'
  rw [hfr.imagePart_eq_pullback]
  refine ⟨(hs.pullback isOpen_univ hφ hmaps).isSmoothForm, funext fun y => ?_⟩
  rw [hs.extDeriv_pullback isOpen_univ hφ hmaps (mem_univ y)]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.pullback_apply, Manifold.pullback_apply, hd _ (hmaps (mem_univ y))]

include hfr hχ hχW in
/-- **The differential of the image at any heights**: a form, smooth and closed on the domain, zero
off the support of the cut-off, whose slices are the differentials of the regularised image of
every width and of the image off the seam. -/
theorem IsSeamFrame.imageDifferential_properties :
    IsOpen (imageDomain A es ν χ) ∧
      Manifold.IsSmoothFormOn (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
        (imageDomain A es ν χ) (imageDifferential A es ν χ) ∧
      (∀ z ∈ imageDomain A es ν χ,
        Manifold.extDeriv (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
          (imageDifferential A es ν χ) z = 0) ∧
      (∀ z, z.1 ∉ tsupport χ → imageDifferential A es ν χ z = 0) ∧
      (∀ ε, 0 < ε →
        Manifold.IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (imagePart A es t ν χ ε) ∧
        Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (imagePart A es t ν χ ε) =
          Manifold.pullback _ _
            (fun y : P.M × P.M => (y, (profile ε (t y.1), profile ε (t y.2))))
            (imageDifferential A es ν χ)) ∧
      ∀ x : P.M × P.M, t x.1 ≠ 0 → t x.2 ≠ 0 →
        Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (imageLimit A es t ν χ) x =
          Manifold.pullback _ _ (fun y : P.M × P.M => (y, (|t y.1|, |t y.2|)))
            (imageDifferential A es ν χ) x := by
  obtain ⟨hO, hs, hd⟩ := hfr.isSmoothFormOn_imageHeightForm hχ
  set O := Prod.fst ⁻¹' (tsupport χ)ᶜ ∪ nonNormalHeights A es ν
  set O₁ : Set ((P.M × P.M) × (ℝ × ℝ)) := {z | ∀ᶠ y in 𝓝 z.1, χ y = 1}
  have hO₁ : IsOpen O₁ := isOpen_setOfPred_eventually_nhds.preimage continuous_fst
  have h₁ : ∀ z ∈ O₁, imageDifferential A es ν χ z = heightMean es ν (-2⁻¹) A.thom z :=
    fun z hz => if_pos hz
  have hcases : ∀ z ∈ imageDomain A es ν χ, z ∈ O₁ ∨ z ∈ O := fun z hz => by
    rcases hz with h | h | h
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
  refine ⟨?_, fun z hz => ?_, fun z hz => ?_,
    fun z => imageDifferential_of_notMem, fun ε hε => hfr.isSmoothForm_imagePart hχ hχW hε,
    fun x hx₁ hx₂ => ?_⟩
  · exact ((isClosed_tsupport χ).isOpen_compl.preimage continuous_fst).union
      (hO₁.union hfr.isOpen_nonNormalHeights)
  · exact (hcases z hz).elim
      (((hfr.isSmoothForm_heightMean_thom _).isSmoothFormOn O₁).congr hO₁ h₁ z)
      ((hs.extDeriv hO).congr hO hd z)
  · rcases hcases z hz with h | h
    · rw [Manifold.extDeriv_congr_of_eventuallyEq (eventually_of_mem (hO₁.mem_nhds h) h₁)]
      exact hfr.extDeriv_heightMean_thom _ z
    · rw [Manifold.extDeriv_congr_of_eventuallyEq (eventually_of_mem (hO.mem_nhds h) hd)]
      exact Manifold.extDeriv_extDeriv_apply hO hs h
  · have htc : Continuous t := hfr.contMDiff_height.continuous
    obtain ⟨ε, ⟨hev, hε₁, hε₂⟩, hε⟩ := (((eventually_imagePart_eq_imageLimit (A := A) (es := es)
      (ν := ν) (χ := χ) htc hx₁ hx₂).and
      ((Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds (abs_pos.2 hx₁))).and
        (Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds (abs_pos.2 hx₂))))).and
      self_mem_nhdsWithin).exists
    rw [← Manifold.extDeriv_congr_of_eventuallyEq hev, (hfr.isSmoothForm_imagePart hχ hχW hε).2]
    refine Manifold.pullback_eq_of_eventuallyEq _ ?_
    filter_upwards [(htc.comp continuous_fst).abs.continuousAt.eventually (lt_mem_nhds hε₁),
      (htc.comp continuous_snd).abs.continuousAt.eventually (lt_mem_nhds hε₂)] with y h1 h2
    exact congrArg (Prod.mk y) (Prod.ext (profile_of_le_abs hε h1.le) (profile_of_le_abs hε h2.le))

include hfr hχW in
/-- **The squashing with the heights of the images stays in the domain.**  The points near the
seam of small height lie in the collar, the cut-off is one near the diagonal of the seam, and
distinct seam points in its support have images with non-normal difference. -/
theorem imagePairPath_mem_imageDomain {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S] {seam : S → P.M}
    {V : Set P.M} {B : S × ℝ → P.M} {p : P.M → S} {δ ε : ℝ}
    (hC : IsSeamCollar (k := n + 1) seam V B p t δ)
    (hWV : ∀ x ∈ W, |t x| < δ / 8 → x ∈ V)
    (hχ1 : ∀ s, ∀ᶠ y in 𝓝 (seam s, seam s), χ y = 1)
    (hsep : ∀ s s', s ≠ s' → (seam s, seam s') ∈ tsupport χ →
      A.proj (seam s') (es (seam s) - es (seam s')) ≠ 0 ∧
        A.proj (seam s) (es (seam s') - es (seam s)) ≠ 0)
    (hε : ε ∈ Ioo 0 (δ / 8)) (z : (P.M × P.M) × ℝ) :
    imagePairPath V B p t ε z ∈ imageDomain A es ν χ := by
  obtain ⟨⟨x₁, x₂⟩, s⟩ := z
  set w := imagePairPath V B p t ε ((x₁, x₂), s)
  by_cases hw : w.1 ∈ tsupport χ
  swap
  · exact Or.inl hw
  have hnn : ∀ x, 0 ≤ imageHeightPath t ε (x, s) := fun x => by
    have h := squashHeight_nonneg hε.1.le (t x) 0
    have h' := squashHeight_nonneg hε.1.le (-t x) 0
    rw [imageHeightPath]
    nlinarith [Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s,
      profile_pos hε.1 (t x)]
  rcases ne_or_eq (w.2.1 + w.2.2) 0 with hsum | hsum
  · exact Or.inr (Or.inr (hfr.mem_nonNormalHeights (hχW hw) hsum))
  have hseam : ∀ x, imageHeightPath t ε (x, s) = 0 → squashPath V B p t ε (x, s) ∈ W →
      ∃ a, squashPath V B p t ε (x, s) = seam a := fun x h0 hxW => by
    have ha := squashHeight_nonneg hε.1.le (t x) 0
    have hb := squashHeight_nonneg hε.1.le (-t x) 0
    have hτ : Real.smoothTransition s = 1 := by
      by_contra hne
      rw [imageHeightPath] at h0
      nlinarith [Real.smoothTransition.nonneg s,
        mul_pos (sub_pos.2 (lt_of_le_of_ne (Real.smoothTransition.le_one s) hne))
          (profile_pos hε.1 (t x)),
        mul_nonneg (Real.smoothTransition.nonneg s) (add_nonneg ha hb)]
    rw [imageHeightPath] at h0
    simp only [hτ, mul_one] at h0
    have hs₁ : squashHeight ε (t x) 0 = 0 := by linarith
    have hs₂ : squashHeight ε (-t x) 0 = 0 := by linarith
    have hlt : |t x| < ε := by
      refine not_le.1 fun hle => ?_
      rcases le_total 0 (t x) with h | h
      · rw [abs_of_nonneg h] at hle
        rw [squashHeight_of_width_le hε.1 hle] at hs₁
        linarith [hε.1]
      · rw [abs_of_nonpos h] at hle
        rw [squashHeight_of_width_le hε.1 hle] at hs₂
        linarith [hε.1]
    have hxV : x ∈ V := by
      by_contra hxV
      have e : squashPath V B p t ε (x, s) = x := if_neg hxV
      exact hxV (hWV x (e ▸ hxW) (hlt.trans hε.2))
    refine ⟨p x, ?_⟩
    rw [squashPath, if_pos hxV, signedSquash, hs₁, hs₂, hτ, sub_zero, mul_one, zero_sub,
      add_neg_cancel, hC.param_zero]
  have h₁ : imageHeightPath t ε (x₁, s) = 0 :=
    le_antisymm (by linarith [hnn x₂, show w.2.1 + w.2.2 = imageHeightPath t ε (x₁, s) +
      imageHeightPath t ε (x₂, s) from rfl]) (hnn x₁)
  have h₂ : imageHeightPath t ε (x₂, s) = 0 :=
    le_antisymm (by linarith [hnn x₁, show w.2.1 + w.2.2 = imageHeightPath t ε (x₁, s) +
      imageHeightPath t ε (x₂, s) from rfl]) (hnn x₂)
  obtain ⟨a₁, e₁⟩ := hseam x₁ h₁ (hχW hw).1
  obtain ⟨a₂, e₂⟩ := hseam x₂ h₂ (hχW hw).2
  have e : w = ((seam a₁, seam a₂), (0, 0)) := Prod.ext (Prod.ext e₁ e₂) (Prod.ext h₁ h₂)
  rw [e] at hw ⊢
  rcases eq_or_ne a₁ a₂ with rfl | hne
  · exact Or.inr (Or.inl (hχ1 a₁))
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · simpa [heightDifference] using (hsep a₁ a₂ hne hw).1
    · simpa [heightDifference] using (hsep a₁ a₂ hne hw).2

end QuantisationTheory.BVBFV.SeamRegularisation
