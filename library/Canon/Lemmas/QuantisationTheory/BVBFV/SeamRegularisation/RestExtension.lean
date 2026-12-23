/-
The rest of a regularised propagator off the seam, extended over the diagonal.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.ChargeForms
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.ImageForms
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashedKernel

/-!
# The rest off the seam

Off the seam the rest is the propagator less the charge plus the image at the absolute heights.
Where both heights are nonzero the absolute heights are smooth, so there this is a pull-back, and
at a diagonal pair off the seam the singularity of the propagator cancels against that of the
charge.  Hence the rest extends smoothly over the diagonal off the seam, with
`SeamRegularisation.restDifferential` as differential.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.absolutePullback_eq_pullback`
* `QuantisationTheory.BVBFV.SeamRegularisation.exists_restExtension`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

section Absolute

variable {k q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  {t : M → ℝ}

/-- The map to a pair with its absolute heights has, where both are nonzero, the differential with
`SeamRegularisation.absoluteHeight` in the heights. -/
theorem hasMFDerivAt_absoluteHeights (ht : MDifferentiable (𝓡∂ (k + 1)) 𝓘(ℝ) t) {x : M × M}
    (h₁ : t x.1 ≠ 0) (h₂ : t x.2 ≠ 0) :
    HasMFDerivAt ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
      (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ))
      (fun y : M × M => (y, (|t y.1|, |t y.2|))) x
      ((ContinuousLinearMap.id ℝ _).prod
        (((absoluteHeight t x.1).comp (ContinuousLinearMap.fst ℝ _ _)).prod
          ((absoluteHeight t x.2).comp (ContinuousLinearMap.snd ℝ _ _)))) := by
  have habs : ∀ {f : M × M → M}
      {f' : TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))},
      HasMFDerivAt ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (𝓡∂ (k + 1)) f x f' → t (f x) ≠ 0 →
      HasMFDerivAt ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) 𝓘(ℝ) (fun y => |t (f y)|) x
        ((absoluteHeight t (f x)).comp f') := fun {f f'} hf h0 => by
    have h := (hasDerivAt_abs h0).hasFDerivAt.hasMFDerivAt.comp x
      ((ht (f x)).hasMFDerivAt.comp x hf)
    refine h.congr_mfderiv (ContinuousLinearMap.ext fun v => ?_)
    show (show ℝ from mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ) t (f x) (f' v)) *
        (SignType.sign (t (f x)) : ℝ) =
      (SignType.sign (t (f x)) : ℝ) * (show ℝ from mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ) t (f x) (f' v))
    exact mul_comm _ _
  have e₁ := habs (hasMFDerivAt_fst x) h₁
  have e₂ := habs (hasMFDerivAt_snd x) h₂
  exact (hasMFDerivAt_id x).prodMk ⟨e₁.1.prodMk e₂.1, e₁.2.prodMk e₂.2⟩

/-- **Where both heights are nonzero a form at the absolute heights is a pull-back.** -/
theorem absolutePullback_eq_pullback (ht : MDifferentiable (𝓡∂ (k + 1)) 𝓘(ℝ) t)
    (G : (x : (M × M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) x [⋀^Fin q]→L[ℝ] ℝ)
    {x : M × M} (h₁ : t x.1 ≠ 0) (h₂ : t x.2 ≠ 0) :
    absolutePullback t G x = Manifold.pullback ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
      (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ))
      (fun y : M × M => (y, (|t y.1|, |t y.2|))) G x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.pullback_apply, (hasMFDerivAt_absoluteHeights ht h₁ h₂).mfderiv]
  rfl

/-- A form at the absolute heights vanishes where the form does. -/
theorem absolutePullback_eq_zero
    {G : (x : (M × M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    {x : M × M} (h : G (x, (|t x.1|, |t x.2|)) = 0) : absolutePullback t G x = 0 := by
  rw [absolutePullback, h]
  exact ContinuousAlternatingMap.ext fun v => rfl

end Absolute

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}
  {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)} {W : Set P.M}
  {χ ψ : P.M × P.M → ℝ} {Z : Set P.M} {η : P.PairForm (n + 1)} {C T : P.PairForm (n + 2)}
  {Gd : (z : (P.M × P.M) × (ℝ × ℝ)) →
    TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) z [⋀^Fin (n + 2)]→L[ℝ] ℝ}
  (hfr : IsSeamFrame A es t ν W) (hZ : IsClosed Z) (hZW : ∀ x ∈ W, t x = 0 → x ∈ Z)
  (hχW : tsupport χ ⊆ W ×ˢ W)

include hfr in
/-- Where both heights are nonzero the image at the absolute heights is the image off the seam. -/
theorem absolutePullback_imageHeightForm {x : P.M × P.M} (h₁ : t x.1 ≠ 0) (h₂ : t x.2 ≠ 0) :
    absolutePullback t (imageHeightForm A es ν χ) x = imageLimit A es t ν χ x := by
  have htc : Continuous t := hfr.contMDiff_height.continuous
  rw [absolutePullback_eq_pullback (hfr.contMDiff_height.mdifferentiable (by simp)) _ h₁ h₂]
  obtain ⟨ε, ⟨hev, hε₁, hε₂⟩, hε⟩ := (((eventually_imagePart_eq_imageLimit (A := A) (es := es)
    (ν := ν) (χ := χ) htc h₁ h₂).and
    ((Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds (abs_pos.2 h₁))).and
      (Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds (abs_pos.2 h₂))))).and
    self_mem_nhdsWithin).exists
  rw [← hev.self_of_nhds, hfr.imagePart_eq_pullback]
  refine Manifold.pullback_eq_of_eventuallyEq _ ?_
  filter_upwards [(htc.comp continuous_fst).abs.continuousAt.eventually (lt_mem_nhds hε₁),
    (htc.comp continuous_snd).abs.continuousAt.eventually (lt_mem_nhds hε₂)] with y e₁ e₂
  exact congrArg (Prod.mk y)
    (Prod.ext (profile_of_le_abs hε e₁.le) (profile_of_le_abs hε e₂.le)).symm

include hfr hZW hχW in
/-- Off the seam a form at the absolute heights is smooth if it vanishes off the support of the
cut-off and is smooth at the heights that do not cancel over it; near a pair in the support it is
a pull-back. -/
theorem isSmoothFormOn_absolutePullback {q : ℕ}
    {H : (z : (P.M × P.M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) z [⋀^Fin q]→L[ℝ] ℝ}
    (hH : Manifold.IsSmoothFormOn (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
      (nonNormalHeights A es ν) H)
    (hH0 : ∀ z, z.1 ∉ tsupport χ → H z = 0) :
    Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (Zᶜ ×ˢ Zᶜ)
      (absolutePullback t H) := by
  have htc : Continuous t := hfr.contMDiff_height.continuous
  have hT₀ : IsOpen {y : P.M × P.M | y ∈ W ×ˢ W ∧ t y.1 ≠ 0 ∧ t y.2 ≠ 0} :=
    (hfr.isOpen.prod hfr.isOpen).inter
      ((isOpen_ne_fun (htc.comp continuous_fst) continuous_const).inter
        (isOpen_ne_fun (htc.comp continuous_snd) continuous_const))
  intro x hx
  by_cases hs : x ∈ tsupport χ
  · have hφ : ∀ y ∈ {y : P.M × P.M | y ∈ W ×ˢ W ∧ t y.1 ≠ 0 ∧ t y.2 ≠ 0},
        ContMDiffAt ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
          (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ)) ∞
          (fun y : P.M × P.M => (y, (|t y.1|, |t y.2|))) y := fun y hy =>
      contMDiffAt_id.prodMk
        (((contDiffAt_abs hy.2.1).contMDiffAt.comp y
            (hfr.contMDiff_height.comp contMDiff_fst y)).prodMk_space
          ((contDiffAt_abs hy.2.2).contMDiffAt.comp y
            (hfr.contMDiff_height.comp contMDiff_snd y)))
    exact ((hH.pullback hT₀ hφ fun y hy => hfr.mem_nonNormalHeights hy.1
        (add_pos (abs_pos.2 hy.2.1) (abs_pos.2 hy.2.2)).ne').congr hT₀ fun y hy =>
      absolutePullback_eq_pullback (hfr.contMDiff_height.mdifferentiable (by simp)) H hy.2.1 hy.2.2)
      x ⟨hχW hs, fun h => hx.1 (hZW _ (hχW hs).1 h), fun h => hx.2 (hZW _ (hχW hs).2 h)⟩
  · exact ((Manifold.isSmoothFormOn_zero (U := (tsupport χ)ᶜ)).congr
      (isClosed_tsupport χ).isOpen_compl
      fun y hy => absolutePullback_eq_zero (hH0 (y, (|t y.1|, |t y.2|)) hy)) x hs

variable (hχ : ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ χ)
  (hsep : ∀ q ∈ tsupport χ, q.1 ≠ q.2 →
    A.proj q.2 (A.e q.1 - A.e q.2) ≠ 0 ∧ A.proj q.1 (A.e q.2 - A.e q.1) ≠ 0)
  (hψ : ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ ψ)
  (hψZ : ∀ x : P.M × P.M, x.1 ∈ Z ∨ x.2 ∈ Z → ∀ᶠ y in 𝓝 x, ψ y = 0)
  (hsum : ∀ x : P.M, ∀ᶠ y in 𝓝 (x, x), χ y + ψ y = 1)
  (hgerm : ∀ x, x ∉ Z → (x, x) ∈ tsupport χ → ∃ (O : Set (P.M × P.M)) (D : P.PairForm (n + 1)),
    IsOpen O ∧ (x, x) ∈ O ∧ Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) O D ∧
      ∀ q ∈ O, q.1 ≠ q.2 → η q = meanPullback A A.e A.e q + D q)

include hsum hgerm in
/-- At a diagonal pair off `Z` the singularity of `η` cancels against that of the charge. -/
theorem exists_sub_chargePart_diagonal {x : P.M} (hx : x ∉ Z)
    (hχ : ContMDiff ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) 𝓘(ℝ) ∞ χ) :
    ∃ (O : Set (P.M × P.M)) (D : P.PairForm (n + 1)), IsOpen O ∧ (x, x) ∈ O ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) O D ∧
      ∀ q ∈ O, q.1 ≠ q.2 → η q - chargePart A χ ψ η q = D q := by
  obtain ⟨O₁, hO₁s, hO₁, hxO₁⟩ := eventually_nhds_iff.1 (hsum x)
  by_cases hxs : (x, x) ∈ tsupport χ
  · obtain ⟨O, D, hO, hxO, hD, hDη⟩ := hgerm x hx hxs
    refine ⟨O ∩ O₁, fun q => χ q • D q, hO.inter hO₁, ⟨hxO, hxO₁⟩,
      Manifold.IsSmoothFormOn.fun_smul ((hD.mono inter_subset_left).mono inter_subset_left) hχ
        (subset_univ _), fun q hq hne => ?_⟩
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp only [chargePart, if_neg hne, hDη q hq.1 hne, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    linear_combination -(meanPullback A A.e A.e q v + D q v) * hO₁s q hq.2
  · refine ⟨O₁ ∩ (tsupport χ)ᶜ, 0, hO₁.inter (isClosed_tsupport _).isOpen_compl,
      ⟨hxO₁, hxs⟩, Manifold.isSmoothFormOn_zero, fun q hq hne => ?_⟩
    have h0 := image_eq_zero_of_notMem_tsupport hq.2
    have h1 := hO₁s q hq.1
    rw [h0, zero_add] at h1
    rw [chargePart, if_neg hne, h0, h1, zero_smul, zero_add, one_smul, sub_self]
    rfl

include hfr hZ hZW hχ hχW hsep hψ hψZ hsum hgerm in
/-- **The rest off the seam, extended over the diagonal**: a form, smooth at the pairs of points
off `Z`, equal to `E - chargePart + absolutePullback` of the image at the pairs of distinct points
and at those with first point in `Z`, whose differential is the differential of the rest. -/
theorem exists_restExtension {E : P.PairForm (n + 1)}
    (hη : IsSmoothOnTwoPointsIn P (Zᶜ ×ˢ Zᶜ) η) (hE : ∀ x ∈ Zᶜ ×ˢ Zᶜ, E x = η x)
    (hC : Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (Zᶜ ×ˢ Zᶜ) C)
    (hdη : ∀ x ∈ Zᶜ ×ˢ Zᶜ, x.1 ≠ x.2 →
      Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) η x = C x)
    (hT : Manifold.IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) T)
    (hTd : ∀ x, x.1 ≠ x.2 →
      Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (chargePart A χ ψ η) x = T x)
    (hGs : Manifold.IsSmoothFormOn (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ, ℝ × ℝ))
      (imageDomain A es ν χ) Gd)
    (hGd : ∀ x : P.M × P.M, t x.1 ≠ 0 → t x.2 ≠ 0 →
      Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (imageLimit A es t ν χ) x =
        Manifold.pullback _ _ (fun y : P.M × P.M => (y, (|t y.1|, |t y.2|))) Gd x)
    (hG0 : ∀ z, z.1 ∉ tsupport χ → Gd z = 0) :
    ∃ R : P.PairForm (n + 1),
      (∀ x, x.1 ≠ x.2 ∨ x.1 ∈ Z →
        R x = E x - chargePart A χ ψ η x + absolutePullback t (imageHeightForm A es ν χ) x) ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (Zᶜ ×ˢ Zᶜ) R ∧
      ∀ x ∈ Zᶜ ×ˢ Zᶜ, Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) R x =
        restDifferential t C T Gd x := by
  classical
  set Ω : Set (P.M × P.M) := Zᶜ ×ˢ Zᶜ
  have hΩ : IsOpen Ω := hZ.isOpen_compl.prod hZ.isOpen_compl
  have hne : IsOpen {z : P.M × P.M | z.1 ≠ z.2} := isOpen_ne_fun continuous_fst continuous_snd
  set K : P.PairForm (n + 1) := absolutePullback t (imageHeightForm A es ν χ)
  have hH0 : ∀ z, z.1 ∉ tsupport χ → imageHeightForm A es ν χ z = 0 := fun z hz => by
    rw [imageHeightForm, image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have hK : Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Ω K :=
    isSmoothFormOn_absolutePullback hfr hZW hχW
      ((hfr.isSmoothFormOn_imageHeightForm hχ).2.1.mono subset_union_right) hH0
  have hKG : Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Ω (absolutePullback t Gd) :=
    isSmoothFormOn_absolutePullback hfr hZW hχW (hGs.mono fun z hz => Or.inr (Or.inr hz)) hG0
  -- the differential of the image at the absolute heights
  have hdK : ∀ x ∈ Ω, Manifold.extDeriv ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) K x =
      absolutePullback t Gd x := fun x hx => by
    by_cases hs : x ∈ tsupport χ
    · have hsx := hχW hs
      have h₁ : t x.1 ≠ 0 := fun h => hx.1 (hZW _ hsx.1 h)
      have h₂ : t x.2 ≠ 0 := fun h => hx.2 (hZW _ hsx.2 h)
      have htc : Continuous t := hfr.contMDiff_height.continuous
      rw [Manifold.extDeriv_congr_of_eventuallyEq (η' := imageLimit A es t ν χ) ?_, hGd x h₁ h₂,
        absolutePullback_eq_pullback (hfr.contMDiff_height.mdifferentiable (by simp)) Gd h₁ h₂]
      filter_upwards [((isOpen_ne_fun (htc.comp continuous_fst) continuous_const).inter
        (isOpen_ne_fun (htc.comp continuous_snd) continuous_const)).mem_nhds
          (x := x) ⟨h₁, h₂⟩] with y hy
      exact absolutePullback_imageHeightForm hfr hy.1 hy.2
    · rw [Manifold.extDeriv_congr_of_eventuallyEq (η' := 0) ?_,
        absolutePullback_eq_zero (hG0 (x, (|t x.1|, |t x.2|)) hs)]
      · simpa using congrFun (Manifold.extDeriv_smul (I := ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))))
          (0 : ℝ) (0 : P.PairForm (n + 1))) x
      · filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hs] with y hy
        exact absolutePullback_eq_zero (hH0 _ hy)
  -- the rest off the diagonal and its germs at the diagonal
  have hηo : Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      (Ω ∩ {z | z.1 ≠ z.2}) η := hη.1
  have hch : Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      (Ω ∩ {z | z.1 ≠ z.2}) (chargePart A χ ψ η) :=
    fun z hz =>
      (isSmoothOnTwoPoints_chargePart hZ hχ hsep hψ hψZ hη).contDiffWithinAt z hz.2
  set F : P.PairForm (n + 1) := η - chargePart A χ ψ η + K with hF
  have hFs : Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (Ω ∩ {z | z.1 ≠ z.2}) F :=
    (hηo.sub hch).add (hK.mono inter_subset_left)
  have hloc : ∀ a : {a : P.M // a ∉ Z}, ∃ (O : Set (P.M × P.M)) (G : P.PairForm (n + 1)),
      IsOpen O ∧ (a.1, a.1) ∈ O ∧ Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) O G ∧
      ∀ q ∈ O, q.1 ≠ q.2 → F q = G q := fun a => by
    obtain ⟨O, D, hO, haO, hD, hOD⟩ := exists_sub_chargePart_diagonal hsum hgerm a.2 hχ
    refine ⟨O ∩ Ω, D + K, hO.inter hΩ, ⟨haO, a.2, a.2⟩,
      (hD.mono inter_subset_left).add (hK.mono inter_subset_right), fun q hq hqd => ?_⟩
    show η q - chargePart A χ ψ η q + K q = D q + K q
    rw [hOD q hq.1 hqd]
  choose O G hO haO hG hOG using hloc
  let R : P.PairForm (n + 1) := fun x =>
    if h : x.1 = x.2 ∧ x.1 ∉ Z then G ⟨x.1, h.2⟩ x else E x - chargePart A χ ψ η x + K x
  have hRoff : ∀ x ∈ Ω, x.1 ≠ x.2 → R x = F x := fun x hx hxd => by
    simp only [R]
    rw [dif_neg fun h => hxd h.1, hE x hx]
    rfl
  have hRG : ∀ a, ∀ x ∈ O a ∩ Ω, R x = G a x := fun a x hx => by
    by_cases hxd : x.1 = x.2
    · simp only [R]
      rw [dif_pos ⟨hxd, hx.2.1⟩]
      refine FieldTheoryResults.BV.eq_of_eq_offDiagonal ((hO ⟨x.1, hx.2.1⟩).inter (hO a))
        ((hG _).mono inter_subset_left) ((hG _).mono inter_subset_right)
        (fun w hw hwd => (hOG _ w hw.1 hwd).symm.trans (hOG _ w hw.2 hwd)) ⟨?_, hx.1⟩
      have := haO ⟨x.1, hx.2.1⟩
      rwa [show (x.1, x.1) = x from Prod.ext rfl hxd] at this
    · rw [hRoff x hx.2 hxd]
      exact hOG a x hx.1 hxd
  have hRs : Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Ω R := fun x hx => by
    by_cases hxd : x.1 = x.2
    · have hxO : x ∈ O ⟨x.1, hx.1⟩ := by
        have := haO ⟨x.1, hx.1⟩
        rwa [show (x.1, x.1) = x from Prod.ext rfl hxd] at this
      exact (((hG _).mono inter_subset_left).congr ((hO _).inter hΩ) (hRG _)) x ⟨hxO, hx⟩
    · exact (hFs.congr (hΩ.inter hne) fun w hw => hRoff w hw.1 hw.2) x ⟨hx, hxd⟩
  refine ⟨R, fun x hx => dif_neg fun h => hx.elim (fun hne' => hne' h.1) h.2, hRs, fun x hx => ?_⟩
  refine FieldTheoryResults.BV.eq_of_eq_offDiagonal hΩ (hRs.extDeriv hΩ)
    ((hC.sub (hT.isSmoothFormOn Ω)).add hKG) (fun w hw hwd => ?_) hx
  rw [Manifold.extDeriv_congr_of_eqOn (hΩ.inter hne) (fun w' hw' => hRoff w' hw'.1 hw'.2)
    ⟨hw, hwd⟩, hF, (hηo.sub hch).extDeriv_add (hK.mono inter_subset_left) ⟨hw, hwd⟩,
    hηo.extDeriv_sub hch ⟨hw, hwd⟩, hdη w hw hwd, hTd w hwd, hdK w hw]
  rfl

end QuantisationTheory.BVBFV.SeamRegularisation

end
