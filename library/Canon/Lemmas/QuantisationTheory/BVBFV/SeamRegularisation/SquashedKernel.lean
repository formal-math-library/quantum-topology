/-
The squashed differential of the rest of a regularised propagator.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.FormValues
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.LeafKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.ShiftForms
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The squashed differential of the rest

The rest of a regularised propagator has as differential the kernel less the differential of the
charge plus that of the image at the absolute heights.  At a point on the seam the absolute height
has no differential; the squashing has none in the normal direction there, so the pull-back by the
squashing is the squashed kernel, less the squashed differential of the charge, plus that of the
image at the squashed absolute heights.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.absoluteHeight`: the differential of the absolute
  height, zero on the seam.
* `QuantisationTheory.BVBFV.SeamRegularisation.absolutePullback`: a form at the absolute heights.
* `QuantisationTheory.BVBFV.SeamRegularisation.restDifferential`: the differential of the rest.

## Main results

* `QuantisationTheory.BVBFV.pullback_leafKernel`: a kernel pulled back in both points.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.pullback_restDifferential`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

/-- **A kernel pulled back in both points** is the kernel of the pulled-back forms. -/
theorem pullback_leafKernel {n : ℕ} {P : PolarisedManifold n} {ι : Type*} [Fintype ι] {deg : ι → ℕ}
    (hdeg : ∀ r, deg r ≤ n + 1)
    (χ : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (deg r)]→L[ℝ] ℝ)
    (χ' : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - deg r)]→L[ℝ] ℝ)
    {f : P.M → P.M} (hf : MDifferentiable (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f) :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f f) (leafKernel deg hdeg χ χ') =
      leafKernel deg hdeg (fun r => Manifold.pullback (𝓡∂ (n + 1)) _ f (χ r))
        (fun r => Manifold.pullback (𝓡∂ (n + 1)) _ f (χ' r)) := by
  funext x
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [Manifold.pullback_apply, leafKernel_apply, leafKernel_apply]
  refine Finset.sum_congr rfl fun r _ => congrArg _ ?_
  rw [mfderiv_prodMap (hf _) (hf _)]
  exact Union.crossValue_map _ _ (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x.1)
    (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f x.2) w

namespace SeamRegularisation

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S} {t : M → ℝ} {δ ε : ℝ}

/-- The differential of the absolute height, zero on the seam. -/
def absoluteHeight (t : M → ℝ) (x : M) : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ :=
  (SignType.sign (t x) : ℝ) •
    (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ) t x : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ)

/-- **A form of pairs and two heights at the absolute heights**, whose differentials are zero on
the seam. -/
def absolutePullback (t : M → ℝ)
    (G : (x : (M × M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) x [⋀^Fin q]→L[ℝ] ℝ)
    (x : M × M) : TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ :=
    (show TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ from
      (show ((EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) × (ℝ × ℝ))
          [⋀^Fin q]→L[ℝ] ℝ from G (x, (|t x.1|, |t x.2|))).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ _).prod
          (((absoluteHeight t x.1).comp (ContinuousLinearMap.fst ℝ _ _)).prod
            ((absoluteHeight t x.2).comp (ContinuousLinearMap.snd ℝ _ _)))))

/-- **The differential of the rest**: `C` less `T` plus `G` at the absolute heights. -/
def restDifferential (t : M → ℝ)
    (C T : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ)
    (G : (x : (M × M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) x [⋀^Fin q]→L[ℝ] ℝ)
    (x : M × M) : TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ :=
  C x - T x + absolutePullback t G x

/-- At the end of the path the height of the image is the absolute squashed height. -/
theorem squashHeight_add_eq_abs (hε : 0 < ε) (a : ℝ) :
    squashHeight ε a 0 + squashHeight ε (-a) 0 = |signedSquash ε a| := by
  rcases le_total 0 a with ha | ha
  · rw [signedSquash_of_nonneg hε ha, squashHeight_of_nonpos hε (neg_nonpos.2 ha), add_zero,
      abs_of_nonneg (squashHeight_nonneg hε.le _ _)]
  · rw [signedSquash_of_nonpos hε ha, squashHeight_of_nonpos hε ha, zero_add, abs_neg,
      abs_of_nonneg (squashHeight_nonneg hε.le _ _)]

variable (h : IsSeamCollar (k := k) seam V B p t δ) (hε : ε ∈ Ioo 0 (δ / 8))

include h hε in
/-- In the collar the differential of the absolute squashed height is that of the absolute height
at the squashed point after the squashing. -/
theorem IsSeamCollar.mfderiv_imageHeight [CompactSpace S] [T2Space M] {x : M} (hx : x ∈ V)
    (v : EuclideanSpace ℝ (Fin (k + 1))) :
    imageHeightPath t ε (x, 1) = |t (seamSquash V B p t ε x)| ∧
    (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ) (fun y => imageHeightPath t ε (y, 1)) x v : ℝ) =
      absoluteHeight t (seamSquash V B p t ε x)
        (mfderiv (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (seamSquash V B p t ε) x v) := by
  have hval : ∀ y ∈ V, imageHeightPath t ε (y, 1) = |t (seamSquash V B p t ε y)| := fun y hy => by
    rw [(h.seamSquash_coordinates hε hy).2.2, ← squashHeight_add_eq_abs hε.1, imageHeightPath,
      Real.smoothTransition.one]
    ring
  have hq : MDifferentiableAt (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (seamSquash V B p t ε) x := by
    have h1 := (h.contMDiff_squashPath hε).comp
      (contMDiff_id.prodMk (contMDiff_const (c := (1 : ℝ))))
    refine ((h1 x).mdifferentiableAt (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    exact (congrArg Prod.fst (congrFun (h.squashPairPath_ends (ε := ε)).2 (y, y))).symm
  have hτ : MDifferentiableAt (𝓡∂ (k + 1)) 𝓘(ℝ) t (seamSquash V B p t ε x) :=
    (h.contMDiff_height _).mdifferentiableAt (by simp)
  refine ⟨hval x hx, ?_⟩
  have hnear : (fun y => imageHeightPath t ε (y, 1)) =ᶠ[𝓝 x]
      (fun a : ℝ => |a|) ∘ (t ∘ seamSquash V B p t ε) :=
    eventually_of_mem (h.isOpen.mem_nhds hx) hval
  rw [hnear.mfderiv_eq, absoluteHeight]
  have hcomp := mfderiv_comp x hτ hq
  by_cases h0 : t (seamSquash V B p t ε x) = 0
  · rw [h0, sign_zero, SignType.coe_zero]
    have hmin : IsLocalMin (fun a : ℝ => squashHeight ε a 0 + squashHeight ε (-a) 0) (t x) :=
      Eventually.of_forall fun a => by
        dsimp only
        rw [squashHeight_add_eq_abs hε.1, squashHeight_add_eq_abs hε.1,
          ← (h.seamSquash_coordinates hε hx).2.2, h0, abs_zero]
        exact abs_nonneg _
    have hzero : mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ)
        ((fun a : ℝ => squashHeight ε a 0 + squashHeight ε (-a) 0) ∘ t) x = 0 := by
      have hd : DifferentiableAt ℝ (fun a : ℝ => squashHeight ε a 0 + squashHeight ε (-a) 0)
          (t x) := by
        have hsq : ContDiff ℝ ∞ fun a : ℝ => squashHeight ε a 0 :=
          isFlat_squashHeight.1.comp_contDiff
            (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)) fun _ => hε.1
        exact ((hsq.add (hsq.comp contDiff_neg)).differentiable (by simp)) _
      rw [mfderiv_comp x hd.mdifferentiableAt ((h.contMDiff_height x).mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv, hmin.fderiv_eq_zero]
      exact ContinuousLinearMap.zero_comp _
    have hev : (fun a : ℝ => |a|) ∘ (t ∘ seamSquash V B p t ε) =ᶠ[𝓝 x]
        (fun a : ℝ => squashHeight ε a 0 + squashHeight ε (-a) 0) ∘ t :=
      eventually_of_mem (h.isOpen.mem_nhds hx) fun y hy => by
        simp only [Function.comp_apply]
        rw [squashHeight_add_eq_abs hε.1, (h.seamSquash_coordinates hε hy).2.2]
    rw [hev.mfderiv_eq, hzero]
    show (0 : ℝ) = ((0 : ℝ) • _ : ℝ)
    exact (zero_smul ℝ _).symm
  · have hd : HasFDerivAt (fun a : ℝ => |a|)
        ((SignType.sign (t (seamSquash V B p t ε x)) : ℝ) • ContinuousLinearMap.id ℝ ℝ)
        (t (seamSquash V B p t ε x)) := by
      simpa [hasFDerivAt_iff_hasDerivAt] using hasDerivAt_abs h0
    rw [mfderiv_comp x (hd.differentiableAt.mdifferentiableAt) (hτ.comp x hq), mfderiv_eq_fderiv,
      Function.comp_apply, hd.fderiv, hcomp]
    rfl

include h hε in
/-- **The squashed differential of the rest.** -/
theorem IsSeamCollar.pullback_restDifferential [CompactSpace S] [T2Space M]
    [IsManifold (𝓡∂ (k + 1)) ∞ M]
    (C T : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ)
    {G : (x : (M × M) × (ℝ × ℝ)) →
      TangentSpace (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hG : ∀ z, z.1.1 ∉ V ∨ z.1.2 ∉ V → G z = 0) :
    Manifold.pullback ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) _ (squashPair V B p t ε)
        (restDifferential t C T G) =
      Manifold.pullback ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) _ (squashPair V B p t ε) C -
        Manifold.pullback ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) _ (squashPair V B p t ε) T +
        Manifold.pullback ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) _
          (fun y => imagePairPath V B p t ε (y, 1)) G := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [Pi.add_apply, Pi.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sub_apply, Manifold.pullback_apply, restDifferential, absolutePullback]
  refine congrArg₂ (· + ·) rfl ?_
  have hV : ∀ {y : M}, y ∉ V → seamSquash V B p t ε y = y := fun hy => if_neg hy
  have hend : ∀ y, squashPairPath V B p t ε (y, 1) = squashPair V B p t ε y :=
    congrFun (h.squashPairPath_ends (ε := ε)).2
  by_cases hxV : x.1 ∈ V ∧ x.2 ∈ V
  · obtain ⟨e₁, d₁⟩ := h.mfderiv_imageHeight hε hxV.1 (v := (0 : EuclideanSpace ℝ (Fin (k + 1))))
    obtain ⟨e₂, -⟩ := h.mfderiv_imageHeight hε hxV.2 (v := (0 : EuclideanSpace ℝ (Fin (k + 1))))
    have hs : ContMDiff ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) ∞
        (squashPair V B p t ε) := by
      refine ((h.contMDiff_squashPairPath hε).comp
        (contMDiff_id.prodMk (contMDiff_const (c := (1 : ℝ))))).congr fun y => (hend y).symm
    have hI : ContMDiff ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
        (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) ∞
        fun y => imagePairPath V B p t ε (y, 1) :=
      (h.contMDiff_imagePairPath hε).comp (contMDiff_id.prodMk contMDiff_const)
    have hH : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ) ∞ fun y => imageHeightPath t ε (y, 1) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.comp (contMDiff_snd.comp hI)).comp
        (contMDiff_id.prodMk contMDiff_id)
    have hfun : (fun y => imagePairPath V B p t ε (y, 1)) = fun y : M × M =>
        (squashPair V B p t ε y,
          (imageHeightPath t ε (y.1, 1), imageHeightPath t ε (y.2, 1))) :=
      funext fun y => Prod.ext (hend y) rfl
    have hp₁ := ((hH x.1).mdifferentiableAt (by simp)).comp x
      (mdifferentiableAt_fst (I' := 𝓡∂ (k + 1)))
    have hp₂ := ((hH x.2).mdifferentiableAt (by simp)).comp x
      (mdifferentiableAt_snd (I := 𝓡∂ (k + 1)))
    show G _ _ = G (imagePairPath V B p t ε (x, 1)) _
    rw [show imagePairPath V B p t ε (x, 1) = (squashPair V B p t ε x,
      (|t (squashPair V B p t ε x).1|, |t (squashPair V B p t ε x).2|)) from
        Prod.ext (hend x) (Prod.ext e₁ e₂)]
    refine congrArg _ (funext fun i => ?_)
    have hpair : mfderiv ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
        (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ))
        (fun y : M × M => (squashPair V B p t ε y,
          (imageHeightPath t ε (y.1, 1), imageHeightPath t ε (y.2, 1)))) x = _ :=
      mfderiv_prodMk ((hs x).mdifferentiableAt (by simp)) (hp₁.prodMk_space hp₂)
    rw [hfun, hpair]
    refine Prod.ext rfl ?_
    show _ = (mfderiv ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) 𝓘(ℝ, ℝ × ℝ) (fun y : M × M =>
      (imageHeightPath t ε (y.1, 1), imageHeightPath t ε (y.2, 1))) x (v i) : ℝ × ℝ)
    have hP := hp₁.prodMk_space hp₂
    have hfst := mfderiv_comp x ((ContinuousLinearMap.fst ℝ ℝ ℝ).mdifferentiableAt) hP
    have hsnd := mfderiv_comp x ((ContinuousLinearMap.snd ℝ ℝ ℝ).mdifferentiableAt) hP
    rw [ContinuousLinearMap.mfderiv_eq] at hfst hsnd
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ (DFunLike.congr_fun hfst (v i))
      show absoluteHeight t (squashPair V B p t ε x).1
        ((mfderiv ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
          (squashPair V B p t ε) x (v i) : _ × _).1) =
          mfderiv ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) 𝓘(ℝ)
            ((fun y => imageHeightPath t ε (y, 1)) ∘ Prod.fst) x (v i)
      rw [mfderiv_comp x ((hH x.1).mdifferentiableAt (by simp)) mdifferentiableAt_fst, mfderiv_fst]
      refine Eq.trans ?_ (h.mfderiv_imageHeight hε hxV.1 _).2.symm
      refine congrArg (absoluteHeight t _) ?_
      rw [squashPair, mfderiv_prodMap]
      · rfl
      all_goals
        exact (((contMDiff_fst.comp hs).comp (contMDiff_id.prodMk contMDiff_id))
          _).mdifferentiableAt
          (by simp)
    · refine Eq.trans ?_ (DFunLike.congr_fun hsnd (v i))
      show absoluteHeight t (squashPair V B p t ε x).2
        ((mfderiv ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1)))
          (squashPair V B p t ε) x (v i) : _ × _).2) =
          mfderiv ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) 𝓘(ℝ)
            ((fun y => imageHeightPath t ε (y, 1)) ∘ Prod.snd) x (v i)
      rw [mfderiv_comp x ((hH x.2).mdifferentiableAt (by simp)) mdifferentiableAt_snd, mfderiv_snd]
      refine Eq.trans ?_ (h.mfderiv_imageHeight hε hxV.2 _).2.symm
      refine congrArg (absoluteHeight t _) ?_
      rw [squashPair, mfderiv_prodMap]
      · rfl
      all_goals
        exact (((contMDiff_fst.comp hs).comp (contMDiff_id.prodMk contMDiff_id))
          _).mdifferentiableAt
          (by simp)
  · have hq : (squashPair V B p t ε x).1 ∉ V ∨ (squashPair V B p t ε x).2 ∉ V := by
      rcases not_and_or.1 hxV with hc | hc
      · exact Or.inl (by show seamSquash V B p t ε x.1 ∉ V; rwa [hV hc])
      · exact Or.inr (by show seamSquash V B p t ε x.2 ∉ V; rwa [hV hc])
    show G _ _ = G _ _
    rw [hG _ hq, hG]
    · rfl
    · show (squashPairPath V B p t ε (x, 1)).1 ∉ V ∨ (squashPairPath V B p t ε (x, 1)).2 ∉ V
      rwa [hend]

end SeamRegularisation

end QuantisationTheory.BVBFV
