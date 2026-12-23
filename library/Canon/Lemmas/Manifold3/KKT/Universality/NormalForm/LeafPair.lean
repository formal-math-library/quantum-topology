/-
The products of leaf forms on the product of two planar models.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.Planar

/-!
# Products of leaf forms

Closed one-forms on the planar model with period one around their own hole and zero around the
other two multiply in pairs to closed two-forms of the product of two
models.  Their integrals over the tori of two leaf circles are the Kronecker symbols, so every
closed two-form of the product is, up to a differential, the combination of these products by its
integrals over the tori.

## Main definitions and results

* `Manifold3.KKT.NormalForm.IsLeafForms θ`: such a triple of one-forms.
* `Manifold3.KKT.NormalForm.pairForm θ θ' k l`: the product.
* `Manifold3.KKT.NormalForm.hasPrimitiveOn_sub_pairForm`: the normal form.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT.NormalForm

open Manifold Clasper

/-- The one-forms `θ k` are smooth on the planar model, closed there as they have potentials
near every point, and the integral of `θ k` over the core of the leaf `a` is `1` or `0` as `k = a`
or not. -/
structure IsLeafForms (θ : Fin 3 → (ℝ × ℂ) → (ℝ × ℂ) →L[ℝ] ℝ) : Prop where
  /-- Smooth on the model. -/
  smooth : ∀ k, ∀ p ∈ planeModel, ContDiffAt ℝ ∞ (θ k) p
  /-- With potentials near every point. -/
  potential : ∀ k, ∀ p ∈ planeModel, ∃ f : (ℝ × ℂ) → ℝ, ∀ᶠ q in 𝓝 p, HasFDerivAt f (θ k q) q
  /-- With the periods of the winding forms. -/
  period : ∀ k a, (∫ u in (0 : ℝ)..1, θ k (leafLoop a u) (deriv (leafLoop a) u)) =
    if k = a then 1 else 0

/-- The product of a one-form of the first factor and one of the second. -/
def pairForm (θ θ' : Fin 3 → (ℝ × ℂ) → (ℝ × ℂ) →L[ℝ] ℝ) (k l : Fin 3) (p : (ℝ × ℂ) × (ℝ × ℂ)) :
    TangentSpace 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  covectorWedge (P := (ℝ × ℂ) × (ℝ × ℂ)) ((θ k p.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℂ) (ℝ ×
      ℂ)))
    ((θ' l p.2).comp (ContinuousLinearMap.snd ℝ (ℝ × ℂ) (ℝ × ℂ)))

theorem pairForm_apply (θ θ' : Fin 3 → (ℝ × ℂ) → (ℝ × ℂ) →L[ℝ] ℝ) (k l : Fin 3) (p a b : (ℝ × ℂ) ×
    (ℝ × ℂ)) :
    pairForm θ θ' k l p ![a, b] = θ k p.1 a.1 * θ' l p.2 b.2 - θ k p.1 b.1 * θ' l p.2 a.2 :=
  covectorWedge_apply (P := (ℝ × ℂ) × (ℝ × ℂ)) _ _ a b

/-- A potential is smooth where its differential is. -/
theorem contDiffAt_of_hasFDerivAt {f : (ℝ × ℂ) → ℝ} {g : (ℝ × ℂ) → (ℝ × ℂ) →L[ℝ] ℝ} {V : Set (ℝ ×
    ℂ)} (hV : IsOpen V)
    (hf : ∀ q ∈ V, HasFDerivAt f (g q) q) (hg : ∀ q ∈ V, ContDiffAt ℝ ∞ g q) {q : (ℝ × ℂ)}
    (hq : q ∈ V) : ContDiffAt ℝ ∞ f q := by
  refine ((contDiffOn_infty_iff_fderiv_of_isOpen hV).2
    ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt, fun x hx => ?_⟩).contDiffAt
    (hV.mem_nhds hq)
  exact ((hg x hx).congr_of_eventuallyEq (eventually_of_mem (hV.mem_nhds hx)
    fun y hy => (hf y hy).fderiv)).contDiffWithinAt

variable {θ θ' : Fin 3 → (ℝ × ℂ) → (ℝ × ℂ) →L[ℝ] ℝ}

/-- Near every point the product is the pull-back of the area form by two potentials. -/
theorem pairForm_eventually (hθ : IsLeafForms θ) (hθ' : IsLeafForms θ') (k l : Fin 3)
    {p₀ : (ℝ × ℂ) × (ℝ × ℂ)} (hp₀ : p₀ ∈ planeModel ×ˢ planeModel) :
    ∃ (V : Set ((ℝ × ℂ) × (ℝ × ℂ))) (L : (ℝ × ℂ) × (ℝ × ℂ) → ℝ × ℝ), IsOpen V ∧ p₀ ∈ V ∧
      (∀ p ∈ V, ContMDiffAt 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) 𝓘(ℝ, ℝ × ℝ) ∞ L p) ∧
      ∀ p ∈ V, pullback 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) 𝓘(ℝ, ℝ × ℝ) L (fun _ : ℝ × ℝ => planeArea) p =
        pairForm θ θ' k l p := by
  obtain ⟨f, hf⟩ := hθ.potential k _ hp₀.1
  obtain ⟨g, hg⟩ := hθ'.potential l _ hp₀.2
  obtain ⟨A, hA, hAo, hA₀⟩ :=
    eventually_nhds_iff.1 (hf.and (isOpen_planeModel.mem_nhds hp₀.1))
  obtain ⟨B, hB, hBo, hB₀⟩ :=
    eventually_nhds_iff.1 (hg.and (isOpen_planeModel.mem_nhds hp₀.2))
  have hfs := fun q (hq : q ∈ A) => contDiffAt_of_hasFDerivAt hAo (fun x hx => (hA x hx).1)
    (fun x hx => hθ.smooth k x (hA x hx).2) hq
  have hgs := fun q (hq : q ∈ B) => contDiffAt_of_hasFDerivAt hBo (fun x hx => (hB x hx).1)
    (fun x hx => hθ'.smooth l x (hB x hx).2) hq
  refine ⟨A ×ˢ B, fun p => (f p.1, g p.2), hAo.prod hBo, ⟨hA₀, hB₀⟩, fun p hp => ?_,
    fun p hp => ?_⟩
  · exact (((hfs _ hp.1).comp p contDiffAt_fst).prodMk
      ((hgs _ hp.2).comp p contDiffAt_snd)).contMDiffAt
  · have hD : HasFDerivAt (fun p : (ℝ × ℂ) × (ℝ × ℂ) => (f p.1, g p.2))
        (((θ k p.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℂ) (ℝ × ℂ))).prod
          ((θ' l p.2).comp (ContinuousLinearMap.snd ℝ (ℝ × ℂ) (ℝ × ℂ)))) p :=
      ((hA _ hp.1).1.comp p hasFDerivAt_fst).prodMk ((hB _ hp.2).1.comp p hasFDerivAt_snd)
    refine (congrArg (fun D : (ℝ × ℂ) × (ℝ × ℂ) →L[ℝ] ℝ × ℝ => planeArea.compContinuousLinearMap D)
      (show mfderiv 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) 𝓘(ℝ, ℝ × ℝ) (fun p : (ℝ × ℂ) × (ℝ × ℂ) => (f p.1, g
          p.2)) p = _ from
        mfderiv_eq_fderiv.trans hD.fderiv)).trans (covectorWedge_comp _ _ _)

/-- The product is smooth on the product of two models. -/
theorem isSmoothFormOn_pairForm (hθ : IsLeafForms θ) (hθ' : IsLeafForms θ') (k l : Fin 3) :
    IsSmoothFormOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (planeModel ×ˢ planeModel) (pairForm θ θ' k l) := fun p
        hp => by
  obtain ⟨V, L, hV, hpV, hL, he⟩ := pairForm_eventually hθ hθ' k l hp
  have hc : IsSmoothFormOn 𝓘(ℝ, ℝ × ℝ) (univ : Set (ℝ × ℝ)) fun _ : ℝ × ℝ => planeArea :=
    isSmoothFormOn_self_iff.2 fun _ _ => contDiffAt_const
  exact (hc.pullback hV hL (mapsTo_univ _ _)).congr hV (fun x hx => (he x hx).symm) p hpV

/-- The product is closed. -/
theorem extDeriv_pairForm (hθ : IsLeafForms θ) (hθ' : IsLeafForms θ') (k l : Fin 3)
    {p : (ℝ × ℂ) × (ℝ × ℂ)} (hp : p ∈ planeModel ×ˢ planeModel) :
    extDeriv 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (pairForm θ θ' k l) p = 0 := by
  obtain ⟨V, L, hV, hpV, hL, he⟩ := pairForm_eventually hθ hθ' k l hp
  have hc : IsSmoothFormOn 𝓘(ℝ, ℝ × ℝ) (univ : Set (ℝ × ℝ)) fun _ : ℝ × ℝ => planeArea :=
    isSmoothFormOn_self_iff.2 fun _ _ => contDiffAt_const
  rw [extDeriv_congr_of_eqOn hV (fun x hx => (he x hx).symm) hpV,
    hc.extDeriv_pullback hV hL (mapsTo_univ _ _) hpV]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply]
  have h0 : extDeriv 𝓘(ℝ, ℝ × ℝ) (fun _ : ℝ × ℝ => planeArea) (L p) = 0 := by
    rw [show extDeriv 𝓘(ℝ, ℝ × ℝ) (fun _ : ℝ × ℝ => planeArea) (L p) =
      _root_.extDeriv (fun _ : ℝ × ℝ => planeArea) (L p) from
      congrFun (extDeriv_self (E := ℝ × ℝ) (V := ℝ) (k := 2) _) (L p)]
    exact (congrArg ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv_const_apply planeArea)).trans (map_zero
        (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (ℝ × ℝ) ℝ))
  rw [h0]
  rfl

/-- The torus of the circles of the leaves `a` and `b`. -/
def leafTorus (a b : Fin 3) (q : ℝ × ℝ) : (ℝ × ℂ) × (ℝ × ℂ) := (leafLoop a q.1, leafLoop b q.2)

theorem contMDiff_leafTorus (a b : Fin 3) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ∞ (leafTorus a b) :=
  (((contDiff_loop _ _).comp contDiff_fst).prodMk
    ((contDiff_loop _ _).comp contDiff_snd)).contMDiff

/-- The integrals of the products over the tori of the leaf circles. -/
theorem torusIntegral_pairForm (hθ : IsLeafForms θ) (hθ' : IsLeafForms θ') (k l a b : Fin 3) :
    torusIntegral 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (leafTorus a b) (pairForm θ θ' k l) =
      if k = a ∧ l = b then 1 else 0 := by
  let g : (Fin 3 → (ℝ × ℂ) → (ℝ × ℂ) →L[ℝ] ℝ) → Fin 3 → Fin 3 → ℝ → ℝ := fun θ k a u =>
    θ k (leafLoop a u) (deriv (leafLoop a) u)
  have key : ∀ u v : ℝ,
      (show (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ from
        pullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (leafTorus a b) (pairForm θ θ' k l) (u, v))
        ![(1, 0), (0, 1)] = g θ k a u * g θ' l b v := by
    intro u v
    have hd : HasFDerivAt (leafTorus a b)
        (((ContinuousLinearMap.toSpanSingleton ℝ (deriv (leafLoop a) u)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (leafLoop b) v)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ))) (u, v) := by
      have h1 : HasFDerivAt (leafLoop a)
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv (leafLoop a) u)) ((u, v) : ℝ × ℝ).1 :=
        (((contDiff_loop _ _).differentiable (by simp) u).hasDerivAt).hasFDerivAt
      have h2 : HasFDerivAt (leafLoop b)
          (ContinuousLinearMap.toSpanSingleton ℝ (deriv (leafLoop b) v)) ((u, v) : ℝ × ℝ).2 :=
        (((contDiff_loop _ _).differentiable (by simp) v).hasDerivAt).hasFDerivAt
      exact (h1.comp (u, v) hasFDerivAt_fst).prodMk (h2.comp (u, v) hasFDerivAt_snd)
    show pairForm θ θ' k l (leafTorus a b (u, v)) (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℂ) × (ℝ ×
        ℂ))
      (leafTorus a b) (u, v) (![((1 : ℝ), (0 : ℝ)), (0, 1)] i)) = _
    rw [mfderiv_eq_fderiv, hd.fderiv]
    refine (congrArg (fun x : Fin 2 → (ℝ × ℂ) × (ℝ × ℂ) => pairForm θ θ' k l (leafTorus a b (u, v))
        x)
      (show _ = ![(deriv (leafLoop a) u, (0 : (ℝ × ℂ))), ((0 : (ℝ × ℂ)), deriv (leafLoop b) v)] from
        funext fun i => by fin_cases i <;> refine Prod.ext ?_ ?_ <;>
          first
          | exact one_smul ℝ _
          | exact zero_smul ℝ _)).trans ?_
    refine (covectorWedge_apply (P := (ℝ × ℂ) × (ℝ × ℂ)) _ _ (deriv (leafLoop a) u, (0 : (ℝ × ℂ)))
      ((0 : (ℝ × ℂ)), deriv (leafLoop b) v)).trans ?_
    simp [g, leafTorus]
  rw [Manifold.torusIntegral]
  simp only [key, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  simp only [g, hθ.period, hθ'.period]
  split_ifs with h1 h2 h3 <;> simp_all

/-- **Normal form on the model**: a closed two-form on the product of two planar models is, up to
a differential, the combination of the products of leaf forms by its integrals over the tori
of the leaf circles. -/
theorem hasPrimitiveOn_sub_pairForm (hθ : IsLeafForms θ) (hθ' : IsLeafForms θ')
    {ν : (p : (ℝ × ℂ) × (ℝ × ℂ)) → TangentSpace 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hν : IsSmoothFormOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (planeModel ×ˢ planeModel) ν)
    (hd : ∀ p ∈ planeModel ×ˢ planeModel, extDeriv 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ν p = 0) :
    HasPrimitiveOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (planeModel ×ˢ planeModel)
      (ν - ∑ k, ∑ l, torusIntegral 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (leafTorus k l) ν • pairForm θ θ' k l)
          := by
  set c := fun k l => torusIntegral 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (leafTorus k l) ν
  have hsum1 : ∀ k, IsSmoothFormOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (planeModel ×ˢ planeModel)
      (∑ l, c k l • pairForm θ θ' k l) := fun k =>
    isSmoothFormOn_sum _ fun l _ => (isSmoothFormOn_pairForm hθ hθ' k l).smul _
  have hsum : IsSmoothFormOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (planeModel ×ˢ planeModel)
      (∑ k, ∑ l, c k l • pairForm θ θ' k l) := isSmoothFormOn_sum _ fun k _ => hsum1 k
  refine hasPrimitiveOn_planeModel_prod (hν.sub hsum) (fun p hp => ?_) fun a b => ?_
  · rw [hν.extDeriv_sub hsum hp, hd p hp, extDeriv_sum_apply _ (fun k _ => hsum1 k) hp,
      Finset.sum_eq_zero fun k _ => ?_, sub_zero]
    rw [extDeriv_sum_apply _ (fun l _ => (isSmoothFormOn_pairForm hθ hθ' k l).smul _) hp,
      Finset.sum_eq_zero fun l _ => ?_]
    rw [Manifold.extDeriv_smul, Pi.smul_apply, extDeriv_pairForm hθ hθ' k l hp, smul_zero]
  · have hsub : annulus (leafCentre a) ×ˢ annulus (leafCentre b) ⊆ planeModel ×ˢ planeModel :=
      prod_mono (annulus_subset_planeModel a) (annulus_subset_planeModel b)
    have hT : ∀ q, leafTorus a b q ∈ planeModel ×ˢ planeModel :=
      fun q => ⟨leafLoop_mem a _, leafLoop_mem b _⟩
    refine hasPrimitiveOn_annulus_prod (norm_neg_slotDir a) (norm_neg_slotDir b)
      ((hν.sub hsum).mono hsub) (fun p hp => ?_) ?_
    · rw [hν.extDeriv_sub hsum (hsub hp), hd p (hsub hp),
        extDeriv_sum_apply _ (fun k _ => hsum1 k) (hsub hp),
        Finset.sum_eq_zero fun k _ => ?_, sub_zero]
      rw [extDeriv_sum_apply _ (fun l _ => (isSmoothFormOn_pairForm hθ hθ' k l).smul _) (hsub hp),
        Finset.sum_eq_zero fun l _ => ?_]
      rw [Manifold.extDeriv_smul, Pi.smul_apply, extDeriv_pairForm hθ hθ' k l (hsub hp), smul_zero]
    · show torusIntegral 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (leafTorus a b) _ = 0
      rw [torusIntegral_sub (contMDiff_leafTorus a b) hT hν hsum,
        torusIntegral_sum (contMDiff_leafTorus a b) hT _ fun k _ => hsum1 k]
      have h2 : ∀ k, torusIntegral 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (leafTorus a b)
          (∑ l, c k l • pairForm θ θ' k l) = if k = a then c a b else 0 := fun k => by
        rw [torusIntegral_sum (contMDiff_leafTorus a b) hT _
          fun l _ => (isSmoothFormOn_pairForm hθ hθ' k l).smul _]
        simp only [Manifold.torusIntegral_smul, torusIntegral_pairForm hθ hθ', mul_ite, mul_one,
            mul_zero,
          ite_and]
        split_ifs with h <;> simp [h]
      simp [h2, c]

end Manifold3.KKT.NormalForm

end
