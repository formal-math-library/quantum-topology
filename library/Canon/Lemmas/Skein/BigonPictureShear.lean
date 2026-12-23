/-
The engine of the moves of a picture in the box: a shear along one coordinate of a picture chart.
-/
import Canon.Lemmas.Skein.BigonPictureMove

/-!
# Shears in a picture chart

A picture chart of the box is an injective immersion of space onto an open set.  A shear
`q ↦ q + V q • e` of the coordinates of the chart, with `V` smooth, zero outside a box of the
chart and with `∂V/∂e > -1`, is the end of the family `q ↦ q + τ V q • e` of injective immersions,
each the identity outside that box.  Carried to the box by the chart and extended by the
identity, this family moves every framed tangle of the box.

## Main results

* `Skein.Bigon.isOpen_range_and_contDiffAt_invFun`: an injective smooth map of a
  finite-dimensional space with injective differentials has an open range, on which its inverse
  is smooth.
* `Skein.Bigon.exists_conj_family`: a smooth family of maps which are the identity outside a
  compact set, carried by such a map and extended by the identity, is a smooth family.
* `Skein.Bigon.injective_add_smul`, `Skein.Bigon.fderiv_add_smul_eq_zero`: the shears
  `q ↦ q + τ V q • e`, `τ ∈ [0, 1]`, are injective immersions when `∂V/∂e > -1`.
* `Skein.Bigon.exists_isMoveOf_chartShear`: a shear in a picture chart is a map of the box whose
  rule moves every framed tangle of the box.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Skein.Bigon

section Conjugation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An injective smooth map of a finite-dimensional space to itself with injective differentials
has an open range, and its inverse is smooth at the points of the range. -/
theorem isOpen_range_and_contDiffAt_invFun {C : E → E} (hC : ContDiff ℝ ∞ C)
    (hinj : Function.Injective C) (hd : ∀ q v, fderiv ℝ C q v = 0 → v = 0) :
    IsOpen (range C) ∧ ∀ p ∈ range C, ContDiffAt ℝ ∞ (Function.invFun C) p := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have key : ∀ q, ∃ e : E ≃L[ℝ] E, HasFDerivAt C (e : E →L[ℝ] E) q := fun q => by
    have hL : Function.Injective (fderiv ℝ C q : E →ₗ[ℝ] E) :=
      (injective_iff_map_eq_zero (fderiv ℝ C q : E →ₗ[ℝ] E)).2 (hd q)
    refine ⟨(LinearEquiv.ofInjectiveEndo _ hL).toContinuousLinearEquiv, ?_⟩
    have he : ((LinearEquiv.ofInjectiveEndo _ hL).toContinuousLinearEquiv : E →L[ℝ] E) =
        fderiv ℝ C q := ContinuousLinearMap.ext fun v => rfl
    rw [he]
    exact (hC.differentiable (by simp) q).hasFDerivAt
  refine ⟨isOpen_iff_mem_nhds.2 ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨e, he⟩ := key q
    rw [← (hC.contDiffAt.hasStrictFDerivAt' he hn).map_nhds_eq_of_equiv]
    exact mem_map.2 (univ_mem' fun x => mem_range_self x)
  · rintro _ ⟨q, rfl⟩
    obtain ⟨e, he⟩ := key q
    have hat : ContDiffAt ℝ ∞ C q := hC.contDiffAt
    have huniq := (hat.hasStrictFDerivAt' he hn).localInverse_unique (g := Function.invFun C)
      (Eventually.of_forall (Function.leftInverse_invFun hinj))
    exact (hat.to_localInverse he hn).congr_of_eventuallyEq huniq

/-- **A compactly supported family carried by a chart.**  Let `C` be an injective smooth map of
a finite-dimensional space with injective differentials, and `S τ` a jointly smooth family of
maps which are the identity outside a compact set `K`.  Then the family which is
`C ∘ S τ ∘ C⁻¹` on the range of `C` and the identity outside `C '' K` is jointly smooth. -/
theorem exists_conj_family {C : E → E} (hC : ContDiff ℝ ∞ C) (hinj : Function.Injective C)
    (hd : ∀ q v, fderiv ℝ C q v = 0 → v = 0) {S : ℝ → E → E}
    (hS : ContDiff ℝ ∞ fun p : ℝ × E => S p.1 p.2) {K : Set E} (hK : IsCompact K)
    (hSK : ∀ τ q, q ∉ K → S τ q = q) :
    ∃ H : ℝ → E → E, (ContDiff ℝ ∞ fun p : ℝ × E => H p.1 p.2) ∧
      (∀ τ q, H τ (C q) = C (S τ q)) ∧ ∀ τ p, p ∉ C '' K → H τ p = p := by
  classical
  obtain ⟨hopen, hD⟩ := isOpen_range_and_contDiffAt_invFun hC hinj hd
  have hDC : ∀ q, Function.invFun C (C q) = q := Function.leftInverse_invFun hinj
  have hoff : ∀ τ p, p ∉ C '' K →
      (if p ∈ range C then C (S τ (Function.invFun C p)) else p) = p := fun τ p hp => by
    split_ifs with h
    · obtain ⟨q, rfl⟩ := h
      rw [hDC, hSK τ q fun hq => hp ⟨q, hq, rfl⟩]
    · rfl
  refine ⟨fun τ p => if p ∈ range C then C (S τ (Function.invFun C p)) else p, ?_,
    fun τ q => ?_, hoff⟩
  · rw [contDiff_iff_contDiffAt]
    rintro ⟨τ₀, p₀⟩
    by_cases hp : p₀ ∈ range C
    · have h1 : ContDiffAt ℝ ∞ (fun x : ℝ × E => Function.invFun C x.2) (τ₀, p₀) :=
        ContDiffAt.comp (τ₀, p₀) (hD p₀ hp) contDiffAt_snd
      have h2 : ContDiffAt ℝ ∞ (fun x : ℝ × E => S x.1 (Function.invFun C x.2)) (τ₀, p₀) :=
        ContDiffAt.comp (g := fun p : ℝ × E => S p.1 p.2)
          (f := fun x : ℝ × E => (x.1, Function.invFun C x.2)) (τ₀, p₀) hS.contDiffAt
          (contDiffAt_fst.prodMk h1)
      have hsm : ContDiffAt ℝ ∞ (fun x : ℝ × E => C (S x.1 (Function.invFun C x.2)))
          (τ₀, p₀) := ContDiffAt.comp (τ₀, p₀) hC.contDiffAt h2
      refine hsm.congr_of_eventuallyEq ?_
      filter_upwards [(hopen.preimage continuous_snd).mem_nhds hp] with x hx
      exact if_pos hx
    · have hp' : p₀ ∉ C '' K := fun h => hp (image_subset_range _ _ h)
      refine (contDiffAt_snd (𝕜 := ℝ) (n := ∞) (E := ℝ) (F := E)).congr_of_eventuallyEq ?_
      filter_upwards [((hK.image hC.continuous).isClosed.isOpen_compl.preimage
        continuous_snd).mem_nhds hp'] with x hx
      exact hoff x.1 x.2 hx
  · change (if C q ∈ range C then C (S τ (Function.invFun C (C q))) else C q) = C (S τ q)
    rw [if_pos (mem_range_self q), hDC]

end Conjugation

section Shear

/-- An injective map which is the identity outside a set keeps that set. -/
theorem mem_of_injective_of_eq_off {α : Type*} {S : α → α} (hS : Function.Injective S)
    {K : Set α} (hK : ∀ q, q ∉ K → S q = q) {q : α} (hq : q ∈ K) : S q ∈ K := by
  by_contra h
  exact h ((hS (hK _ h)).symm ▸ hq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `∂V/∂e > -1` then `1 + τ ∂V/∂e > 0` for `τ ∈ [0, 1]`. -/
theorem one_add_mul_pos {τ d : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hd : -1 < d) : 0 < 1 + τ * d := by
  rcases eq_or_lt_of_le hτ.2 with h | h
  · rw [h]
    linarith
  · nlinarith [mul_nonneg hτ.1 (by linarith : (0 : ℝ) ≤ d + 1)]

/-- The shears `q ↦ q + τ V q • e`, `τ ∈ [0, 1]`, are injective when `∂V/∂e > -1`. -/
theorem injective_add_smul {V : E → ℝ} (hV : Differentiable ℝ V) {e : E}
    (hmono : ∀ q, -1 < fderiv ℝ V q e) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Function.Injective fun q => q + (τ * V q) • e := by
  intro q q' hqq
  have hqq' : q + (τ * V q) • e = q' + (τ * V q') • e := hqq
  set c : ℝ := τ * (V q - V q') with hc
  have hq' : q' = q + c • e := by
    have h1 : q' = q + (τ * V q) • e - (τ * V q') • e := by
      rw [hqq', add_sub_cancel_right]
    rw [h1, hc, mul_sub, sub_smul]
    abel
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t + τ * V (q + t • e))
      (1 + τ * fderiv ℝ V (q + t • e) e) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => q + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add q
    exact (hasDerivAt_id t).add (((hV (q + t • e)).hasFDerivAt.comp_hasDerivAt t h1).const_mul τ)
  have hmonoφ : StrictMono fun t : ℝ => t + τ * V (q + t • e) :=
    strictMono_of_deriv_pos fun t => by
      rw [(hder t).deriv]
      exact one_add_mul_pos hτ (hmono _)
  have hval : (fun t : ℝ => t + τ * V (q + t • e)) c = (fun t : ℝ => t + τ * V (q + t • e)) 0 := by
    change c + τ * V (q + c • e) = 0 + τ * V (q + (0 : ℝ) • e)
    rw [← hq', zero_smul, add_zero, hc]
    ring
  have hc0 : c = 0 := hmonoφ.injective hval
  rw [hq', hc0, zero_smul, add_zero]

/-- The differential of the shear `q ↦ q + τ V q • e`. -/
theorem fderiv_add_smul {V : E → ℝ} (hV : Differentiable ℝ V) (e : E) (τ : ℝ) (q v : E) :
    fderiv ℝ (fun q => q + (τ * V q) • e) q v = v + (τ * fderiv ℝ V q v) • e := by
  have h : HasFDerivAt (fun q => q + (τ * V q) • e)
      (ContinuousLinearMap.id ℝ E + (τ • fderiv ℝ V q).smulRight e) q :=
    (hasFDerivAt_id q).add (((hV q).hasFDerivAt.const_mul τ).smul_const e)
  rw [h.fderiv]
  simp

/-- The shears `q ↦ q + τ V q • e`, `τ ∈ [0, 1]`, have injective differentials when
`∂V/∂e > -1`. -/
theorem fderiv_add_smul_eq_zero {V : E → ℝ} (hV : Differentiable ℝ V) {e : E}
    (hmono : ∀ q, -1 < fderiv ℝ V q e) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {q v : E}
    (h : fderiv ℝ (fun q => q + (τ * V q) • e) q v = 0) : v = 0 := by
  rw [fderiv_add_smul hV] at h
  have hv : v = (-(τ * fderiv ℝ V q v)) • e := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h
  have h1 : fderiv ℝ V q v = -(τ * fderiv ℝ V q v) * fderiv ℝ V q e := by
    conv_lhs => rw [hv]
    rw [map_smul, smul_eq_mul]
  have h2 : τ * fderiv ℝ V q v * (1 + τ * fderiv ℝ V q e) = 0 := by
    linear_combination τ * h1
  have h3 : τ * fderiv ℝ V q v = 0 :=
    (mul_eq_zero.1 h2).resolve_right (one_add_mul_pos hτ (hmono q)).ne'
  rw [hv, h3, neg_zero, zero_smul]

end Shear

section Chart

variable {w h : ℝ} {f g : ℝ → ℝ} {Z₀ κ : ℝ}

/-- A picture chart is smooth. -/
theorem IsPictureChart.contDiff (hc : IsPictureChart w h f g Z₀ κ) :
    ContDiff ℝ ∞ (pictureChart f g Z₀ κ) :=
  (hc.1.comp contDiff_fst).prodMk ((hc.2.1.comp (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_const.add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))))

/-- A picture chart is injective. -/
theorem IsPictureChart.injective (hc : IsPictureChart w h f g Z₀ κ) :
    Function.Injective (pictureChart f g Z₀ κ) := by
  intro q q' hqq
  have h1 : f q.1 = f q'.1 := congrArg Prod.fst hqq
  have h2 : g q.2.1 = g q'.2.1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hqq
  have h3 : Z₀ + κ * q.2.2 = Z₀ + κ * q'.2.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hqq
  refine Prod.ext ((strictMono_of_deriv_pos hc.2.2.1).injective h1)
    (Prod.ext ((strictAnti_of_deriv_neg hc.2.2.2.1).injective h2) ?_)
  exact mul_left_cancel₀ hc.2.2.2.2.1.ne' (add_left_cancel h3)

/-- The differential of a picture chart. -/
theorem IsPictureChart.fderiv_apply (hc : IsPictureChart w h f g Z₀ κ) (q v : ℝ × ℝ × ℝ) :
    fderiv ℝ (pictureChart f g Z₀ κ) q v =
      (deriv f q.1 * v.1, deriv g q.2.1 * v.2.1, κ * v.2.2) := by
  have hf : DifferentiableAt ℝ f q.1 := hc.1.differentiable (by simp) q.1
  have hg : DifferentiableAt ℝ g q.2.1 := hc.2.1.differentiable (by simp) q.2.1
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => f q.1)
      (deriv f q.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q :=
    hf.hasDerivAt.comp_hasFDerivAt q hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => g q.2.1)
      (deriv g q.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
    hg.hasDerivAt.comp_hasFDerivAt q (hasFDerivAt_fst.comp q hasFDerivAt_snd)
  have h3 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => Z₀ + κ * q.2.2)
      (κ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
    ((hasFDerivAt_snd.comp q hasFDerivAt_snd).const_mul κ).const_add Z₀
  have h4 : HasFDerivAt (pictureChart f g Z₀ κ) _ q := h1.prodMk (h2.prodMk h3)
  rw [h4.fderiv]
  rfl

/-- The differentials of a picture chart are injective. -/
theorem IsPictureChart.eq_zero_of_fderiv_eq_zero (hc : IsPictureChart w h f g Z₀ κ)
    {q v : ℝ × ℝ × ℝ} (hv : fderiv ℝ (pictureChart f g Z₀ κ) q v = 0) : v = 0 := by
  rw [hc.fderiv_apply] at hv
  have h1 : deriv f q.1 * v.1 = 0 := congrArg Prod.fst hv
  have h2 : deriv g q.2.1 * v.2.1 = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hv
  have h3 : κ * v.2.2 = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hv
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_left (hc.2.2.1 _).ne')
    (Prod.ext ((mul_eq_zero.1 h2).resolve_left (hc.2.2.2.1 _).ne)
      ((mul_eq_zero.1 h3).resolve_left hc.2.2.2.2.1.ne'))

/-- The boxes `|ξ|, |ζ| ≤ 5/2`, `|θ| ≤ Θ` of the coordinates of a picture are compact. -/
theorem isCompact_setOf_abs_le (Θ : ℝ) :
    IsCompact {q : ℝ × ℝ × ℝ | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2} := by
  have h : {q : ℝ × ℝ × ℝ | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2} =
      Icc (-(5 / 2) : ℝ) (5 / 2) ×ˢ (Icc (-Θ) Θ ×ˢ Icc (-(5 / 2) : ℝ) (5 / 2)) := by
    ext q
    simp only [mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
  rw [h]
  exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- **The shear in a picture chart.**  A shear `q ↦ q + V q • e` of the coordinates of a picture
chart, with `V` smooth, zero outside a box `|ξ|, |ζ| ≤ 5/2`, `|θ| ≤ Θ` of the chart, and
`∂V/∂e > -1`, gives a smooth map `Ψ` of space which is this shear in the chart and the identity
outside the image of that box, and whose rule moves every framed tangle of the box. -/
theorem exists_isMoveOf_chartShear (hc : IsPictureChart w h f g Z₀ κ) {V : ℝ × ℝ × ℝ → ℝ}
    (hV : ContDiff ℝ ∞ V) {Θ : ℝ}
    (hsupp : ∀ q, V q ≠ 0 → |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2)
    {e : ℝ × ℝ × ℝ} (hmono : ∀ q, -1 < fderiv ℝ V q e) :
    ∃ Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Ψ ∧
      (∀ q, Ψ (pictureChart f g Z₀ κ q) = pictureChart f g Z₀ κ (q + V q • e)) ∧
      (∀ p, p ∉ pictureChart f g Z₀ κ ''
        {q | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2} → Ψ p = p) ∧
      ∀ (a c : ℕ) (B : FramedTangleB a c), B.width = w → B.height = h →
        ∃ B' : FramedTangleB a c, IsMoveOf (tangentRule Ψ) B B' := by
  have hVd : Differentiable ℝ V := hV.differentiable (by simp)
  have hK := isCompact_setOf_abs_le Θ
  have hS : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => p.2 + (p.1 * V p.2) • e :=
    contDiff_snd.add ((contDiff_fst.mul (hV.comp contDiff_snd)).smul contDiff_const)
  have hSK : ∀ (τ : ℝ) (q : ℝ × ℝ × ℝ),
      q ∉ {q : ℝ × ℝ × ℝ | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2} →
        q + (τ * V q) • e = q := fun τ q hq => by
    rw [not_not.1 fun h => hq (hsupp q h), mul_zero, zero_smul, add_zero]
  obtain ⟨H, hH, hHC, hHid⟩ := exists_conj_family hc.contDiff hc.injective
    (fun q v => hc.eq_zero_of_fderiv_eq_zero) hS hK hSK
  have hcl := (hK.image hc.contDiff.continuous).isClosed
  have hbox : pictureChart f g Z₀ κ ''
      {q | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2} ⊆ TangleB.openBox w h := by
    rintro _ ⟨q, hq, rfl⟩
    exact hc.2.2.2.2.2 q (hq.1.trans (by norm_num)) (hq.2.2.trans (by norm_num))
  have hnear : ∀ (u : ℝ) (p : ℝ × ℝ × ℝ), p ∉ pictureChart f g Z₀ κ ''
      {q | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2} → H u =ᶠ[𝓝 p] id := fun u p hp => by
    filter_upwards [hcl.isOpen_compl.mem_nhds hp] with p' hp'
    exact hHid u p' hp'
  have hHu : ∀ u, ContDiff ℝ ∞ (H u) := fun u => hH.comp (contDiff_const.prodMk contDiff_id)
  have hmove : ∀ (a c : ℕ) (B : FramedTangleB a c), B.width = w → B.height = h →
      ∃ B' : FramedTangleB a c, IsMoveOf (tangentRule (H 1)) B B' := fun a c B hw hh => by
    refine exists_isMoveOf_tangentRule hH (fun p => ?_) (fun u hu p p' hpp => ?_)
      (fun u hu p v hv => ?_) (fun u hu p hp => ?_) (fun u hu p hp => ?_) B hw hh
    · by_cases hp : p ∈ pictureChart f g Z₀ κ ''
          {q | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2}
      · obtain ⟨q, -, rfl⟩ := hp
        rw [hHC, zero_mul, zero_smul, add_zero]
      · exact hHid 0 p hp
    · have hout : ∀ p : ℝ × ℝ × ℝ, p ∉ range (pictureChart f g Z₀ κ) → H u p = p :=
        fun p hp => hHid u p fun h => hp (image_subset_range _ _ h)
      by_cases hp : p ∈ range (pictureChart f g Z₀ κ) <;>
        by_cases hp' : p' ∈ range (pictureChart f g Z₀ κ)
      · obtain ⟨q, rfl⟩ := hp
        obtain ⟨q', rfl⟩ := hp'
        rw [hHC, hHC] at hpp
        rw [injective_add_smul hVd hmono hu (hc.injective hpp)]
      · obtain ⟨q, rfl⟩ := hp
        rw [hHC, hout p' hp'] at hpp
        exact absurd ⟨_, hpp⟩ hp'
      · obtain ⟨q', rfl⟩ := hp'
        rw [hHC, hout p hp] at hpp
        exact absurd ⟨_, hpp.symm⟩ hp
      · rwa [hout p hp, hout p' hp'] at hpp
    · by_cases hp : p ∈ pictureChart f g Z₀ κ ''
          {q | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2}
      · obtain ⟨q, -, rfl⟩ := hp
        have hCd : DifferentiableAt ℝ (pictureChart f g Z₀ κ) q :=
          hc.contDiff.differentiable (by simp) q
        have hLi : Function.Injective
            (fderiv ℝ (pictureChart f g Z₀ κ) q : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) :=
          (injective_iff_map_eq_zero
            (fderiv ℝ (pictureChart f g Z₀ κ) q : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ)).2
              fun v => hc.eq_zero_of_fderiv_eq_zero
        obtain ⟨v', rfl⟩ := LinearMap.surjective_of_injective hLi v
        have hcomp : H u ∘ pictureChart f g Z₀ κ =
            pictureChart f g Z₀ κ ∘ fun q => q + (u * V q) • e := funext fun q' => hHC u q'
        have hSd : DifferentiableAt ℝ (fun q => q + (u * V q) • e) q :=
          differentiableAt_id.add (((hVd q).const_mul u).smul_const e)
        have e1 := fderiv_comp q ((hHu u).differentiable (by simp) _) hCd
        have e2 := fderiv_comp q (hc.contDiff.differentiable (by simp) _) hSd
        rw [hcomp] at e1
        have e3 := congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ => L v') (e1.symm.trans e2)
        simp only [ContinuousLinearMap.comp_apply] at e3
        have e4 : fderiv ℝ (H u) (pictureChart f g Z₀ κ q)
            (fderiv ℝ (pictureChart f g Z₀ κ) q v') = 0 := hv
        rw [e3] at e4
        rw [fderiv_add_smul_eq_zero hVd hmono hu (hc.eq_zero_of_fderiv_eq_zero e4), map_zero]
      · rw [(hnear u p hp).fderiv_eq, fderiv_id] at hv
        exact hv
    · by_cases hp' : p ∈ pictureChart f g Z₀ κ ''
          {q | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2}
      · obtain ⟨q, hq, rfl⟩ := hp'
        rw [hHC]
        exact hbox ⟨_, mem_of_injective_of_eq_off (injective_add_smul hVd hmono hu)
          (hSK u) hq, rfl⟩
      · rwa [hHid u p hp']
    · have hp' : p ∉ pictureChart f g Z₀ κ ''
          {q | |q.1| ≤ 5 / 2 ∧ |q.2.1| ≤ Θ ∧ |q.2.2| ≤ 5 / 2} := fun h' => by
        have hb := hbox h'
        rcases hp with h0 | h1
        · exact absurd h0 hb.2.2.2.2.1.ne'
        · exact absurd h1 hb.2.2.2.2.2.ne
      refine ⟨hHid u p hp', ?_⟩
      rw [(hnear u p hp').fderiv_eq, fderiv_id]
      rfl
  refine ⟨H 1, hHu 1, fun q => ?_, fun p hp => hHid 1 p hp, hmove⟩
  rw [hHC, one_mul]

end Chart

end Skein.Bigon
