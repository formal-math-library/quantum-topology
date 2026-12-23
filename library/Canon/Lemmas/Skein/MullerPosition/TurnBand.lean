/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.NormalField

/-!
# Bands turning about the cores

Given normal fields along the immersed shadows of a germ of a tangle, a system of angles gives
bands with the same cores whose transversal makes the prescribed angle with the vertical in the
plane of the normal field and the vertical.  Two systems of angles with the same numbers of full
turns give framings in one class.

## Main definitions and results

* `Skein.KRel.turnBand γ η M Φ φ`: the band over the curve `γ` with the heights `η`.
* `Skein.KRel.IsTurn δ φ N`: the angles `φ` make `N k` full turns along the core `k` and none
  outside the middle.
* `Skein.KRel.turnBands c a δ Φ φ`: these bands over the cores of a germ.
* `Skein.KRel.isTangleGerm_turnBands`, `Skein.KRel.framingHomotopic_turnBands`.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Manifold

noncomputable section

namespace Skein.KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n m : ℕ}

open scoped Classical in
/-- The band over the curve `γ` with the heights `η` whose transversal at a parameter in `M`
makes the angle `φ` with the vertical, towards the field `Φ`. -/
def turnBand (γ : ℝ → S) (η : ℝ → ℝ) (M : Set ℝ) (Φ : ℝ × ℝ → S) (φ : ℝ → ℝ) (q : ℝ × ℝ) :
    S × ℝ :=
  (if q.1 ∈ M then Φ (q.1, q.2 * sin (φ q.1)) else γ q.1, η q.1 + q.2 * cos (φ q.1))

/-- The angles `φ` make `N k` full turns along the core `k`, all of them in the middle. -/
structure IsTurn (δ : ℝ) (φ : Fin n ⊕ Fin m → ℝ → ℝ) (N : Fin n ⊕ Fin m → ℤ) : Prop where
  /-- The angles are smooth. -/
  contDiff : ∀ k, ContDiff ℝ ∞ (φ k)
  /-- Over a period of a closed core the angle grows by the full turns. -/
  periodic : ∀ i s, φ (Sum.inl i) (s + 1) = φ (Sum.inl i) s + N (Sum.inl i) * (2 * π)
  /-- The angle vanishes near the start of an arc. -/
  left : ∀ j, ∀ s ≤ 2 * δ, φ (Sum.inr j) s = 0
  /-- Near the end of an arc the angle is the number of full turns. -/
  right : ∀ j s, 1 - 2 * δ ≤ s → φ (Sum.inr j) s = N (Sum.inr j) * (2 * π)

/-- Convex combinations of angles with the same full turns are such angles. -/
theorem IsTurn.combo {δ : ℝ} {φ φ' : Fin n ⊕ Fin m → ℝ → ℝ} {N : Fin n ⊕ Fin m → ℤ}
    (h : IsTurn δ φ N) (h' : IsTurn δ φ' N) (u : ℝ) :
    IsTurn δ (fun k s => (1 - u) * φ k s + u * φ' k s) N where
  contDiff k := (contDiff_const.mul (h.contDiff k)).add (contDiff_const.mul (h'.contDiff k))
  periodic i s := by
    rw [h.periodic, h'.periodic]
    ring
  left j s hs := by
    rw [h.left j s hs, h'.left j s hs]
    ring
  right j s hs := by
    rw [h.right j s hs, h'.right j s hs]
    ring

/-- Outside the middle the transversal is vertical. -/
theorem IsTurn.sin_cos {δ : ℝ} {φ : Fin n ⊕ Fin m → ℝ → ℝ} {N : Fin n ⊕ Fin m → ℤ}
    (h : IsTurn δ φ N) {j : Fin m} {s : ℝ} (hs : s ∉ Ioo (2 * δ) (1 - 2 * δ)) :
    sin (φ (Sum.inr j) s) = 0 ∧ cos (φ (Sum.inr j) s) = 1 := by
  by_cases h1 : s ≤ 2 * δ
  · simp [h.left j s h1]
  · have h2 : 1 - 2 * δ ≤ s := by
      by_contra h2
      exact hs ⟨not_le.1 h1, not_le.1 h2⟩
    rw [h.right j s h2]
    exact ⟨by simpa using sin_add_int_mul_two_pi 0 (N (Sum.inr j)), cos_int_mul_two_pi _⟩

/-- The bands over the cores of a germ with the angles `φ` towards the fields `Φ`. -/
def turnBands (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (δ : ℝ)
    (Φ : Fin n ⊕ Fin m → ℝ × ℝ → S) (φ : Fin n ⊕ Fin m → ℝ → ℝ) (k : Fin n ⊕ Fin m) :
    ℝ × ℝ → S × ℝ :=
  turnBand (coreShadow c a k) (fun s => (core c a k s).2) (midDom δ k) (Φ k) (φ k)

variable {γ : ℝ → S} {η : ℝ → ℝ} {M : Set ℝ} {Φ : ℝ × ℝ → S} {φ : ℝ → ℝ} {s : ℝ}

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- Over `M` the band is given by the field. -/
theorem turnBand_eventuallyEq (hM : IsOpen M) (hs : s ∈ M) (t : ℝ) :
    turnBand γ η M Φ φ =ᶠ[𝓝 (s, t)]
      fun q => (Φ (q.1, q.2 * sin (φ q.1)), η q.1 + q.2 * cos (φ q.1)) := by
  filter_upwards [(hM.preimage continuous_fst).mem_nhds (show (s, t).1 ∈ M from hs)] with q hq
  simp [turnBand, if_pos (show q.1 ∈ M from hq)]

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The band has the given core. -/
theorem turnBand_core (hΦ : ∀ s ∈ M, Φ (s, 0) = γ s) (s : ℝ) :
    turnBand γ η M Φ φ (s, 0) = (γ s, η s) := by
  by_cases hs : s ∈ M
  · simp [turnBand, hs, hΦ s hs]
  · simp [turnBand, hs]

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- Where the transversal is vertical the band is the vertical ribbon. -/
theorem turnBand_eq_vertical (hΦ : ∀ s ∈ M, Φ (s, 0) = γ s) (hsin : sin (φ s) = 0)
    (hcos : cos (φ s) = 1) (t : ℝ) : turnBand γ η M Φ φ (s, t) = (γ s, η s + t) := by
  by_cases hs : s ∈ M
  · simp [turnBand, hs, hsin, hcos, hΦ s hs]
  · simp [turnBand, hs, hcos]

/-- The differential of the band along the core, over `M`. -/
theorem hasMFDerivAt_turnBand (hM : IsOpen M) (hs : s ∈ M)
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (s, 0)) (hη : DifferentiableAt ℝ η s)
    (hφ : DifferentiableAt ℝ φ s) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (turnBand γ η M Φ φ) (s, 0)
      (((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (s, 0) : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (sin (φ s) • ContinuousLinearMap.snd ℝ ℝ ℝ))).prod
        (deriv η s • ContinuousLinearMap.fst ℝ ℝ ℝ +
          cos (φ s) • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) :=
    hasFDerivAt_snd
  have hsin : HasFDerivAt (fun q : ℝ × ℝ => sin (φ q.1)) _ (s, 0) :=
    (hφ.hasDerivAt.sin.hasFDerivAt).comp (f := fun q : ℝ × ℝ => q.1) ((s, 0) : ℝ × ℝ) hfst
  have hcos : HasFDerivAt (fun q : ℝ × ℝ => cos (φ q.1)) _ (s, 0) :=
    (hφ.hasDerivAt.cos.hasFDerivAt).comp (f := fun q : ℝ × ℝ => q.1) ((s, 0) : ℝ × ℝ) hfst
  have hR : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2 * sin (φ q.1)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (sin (φ s) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (s, 0) := by
    refine hfst.prodMk ((hsnd.fun_mul hsin).congr_fderiv ?_)
    ext <;> simp
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => η q.1 + q.2 * cos (φ q.1))
      (deriv η s • ContinuousLinearMap.fst ℝ ℝ ℝ + cos (φ s) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (s, 0) := by
    refine (((hη.hasDerivAt.hasFDerivAt).comp (f := fun q : ℝ × ℝ => q.1) ((s, 0) : ℝ × ℝ)
      hfst).fun_add (hsnd.fun_mul hcos)).congr_fderiv ?_
    ext <;> simp
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ (s, 0) with hL
  have key : ∀ p : ℝ × ℝ, p = (s, 0) → HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Φ p L := by
    rintro _ rfl
    exact hΦ.hasMFDerivAt
  have h1 := ((key _ (by simp)).comp (f := fun q : ℝ × ℝ => (q.1, q.2 * sin (φ q.1)))
    ((s, 0) : ℝ × ℝ) hR.hasMFDerivAt).prodMk h2.hasMFDerivAt
  exact h1.congr_of_eventuallyEq (turnBand_eventuallyEq hM hs 0)

variable {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ}
  {a : Fin m → ℝ × ℝ → S × ℝ} {δ : ℝ} {Φs : Fin n ⊕ Fin m → ℝ × ℝ → S}
  {N : Fin n ⊕ Fin m → ℤ}

/-- The turning bands depend smoothly on a parameter of the angles. -/
theorem contMDiffOn_turnBands (hg : IsTangleGerm (𝓡∂ 2) X c a) (hδ : 0 < δ)
    (hΦ : ∀ k, IsNormalField (coreShadow c a k) (midDom δ k) (Φs k))
    {φu : ℝ → Fin n ⊕ Fin m → ℝ → ℝ} (hφ : ∀ u, IsTurn δ (φu u) N)
    (hsm : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => φu q.1 k q.2) (k : Fin n ⊕ Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => turnBands c a δ Φs (φu q.1) k q.2)
      (univ ×ˢ (coreDom (n := n) (m := m) k ×ˢ univ)) := by
  set D : Set (ℝ × ℝ × ℝ) := univ ×ˢ (coreDom (n := n) (m := m) k ×ˢ univ) with hD
  have hproj : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × ℝ × ℝ => q.2.1) D :=
    (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn
  have hmaps : MapsTo (fun q : ℝ × ℝ × ℝ => q.2.1) D (coreDom (n := n) (m := m) k) :=
    fun q hq => hq.2.1
  have hang : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => φu q.1 k q.2.1 :=
    (hsm k).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have ht : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have hh : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × ℝ × ℝ => (core c a k q.2.1).2 + q.2.2 * cos (φu q.1 k q.2.1)) D :=
    ((contMDiffOn_iff_contDiffOn.2 (hg.contDiffOn_coreHeight k)).comp hproj hmaps).add
      (ht.mul hang.cos).contMDiff.contMDiffOn
  refine ContMDiffOn.prodMk ?_ hh
  have hO : IsOpen {q : ℝ × ℝ × ℝ | q.2.1 ∈ midDom (n := n) (m := m) δ k} :=
    (isOpen_midDom δ k).preimage (continuous_fst.comp continuous_snd)
  have hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞
      (fun q : ℝ × ℝ × ℝ => Φs k (q.2.1, q.2.2 * sin (φu q.1 k q.2.1))) D :=
    ((hΦ k).contMDiff.comp ((contDiff_fst.comp contDiff_snd).prodMk
      (ht.mul hang.sin)).contMDiff).contMDiffOn
  intro q hq
  by_cases hmid : q.2.1 ∈ midDom (n := n) (m := m) δ k
  · refine (hF q hq).congr_of_eventuallyEq_of_mem ?_ hq
    filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hmid)] with p hp
    exact if_pos hp
  · cases k with
    | inl i => exact absurd (mem_univ _) hmid
    | inr j =>
      have hmid' : q.2.1 ∉ Ioo δ (1 - δ) := hmid
      have hnear : {p : ℝ × ℝ × ℝ | p.2.1 ∉ Icc (2 * δ) (1 - 2 * δ)} ∈ 𝓝 q := by
        refine ((isClosed_Icc.preimage (continuous_fst.comp continuous_snd)).isOpen_compl).mem_nhds
          fun h => hmid' ⟨?_, ?_⟩
        · have h' : q.2.1 ∈ Icc (2 * δ) (1 - 2 * δ) := h
          linarith [h'.1]
        · have h' : q.2.1 ∈ Icc (2 * δ) (1 - 2 * δ) := h
          linarith [h'.2]
      refine ((((hg.contMDiffOn_coreShadow (Sum.inr j)).comp hproj hmaps) q hq
        ).congr_of_eventuallyEq_of_mem ?_ hq)
      filter_upwards [nhdsWithin_le_nhds hnear] with p hp
      split_ifs with hpm
      · rw [((hφ p.1).sin_cos fun h => hp (Ioo_subset_Icc_self h)).1, mul_zero]
        exact (hΦ (Sum.inr j)).core _ hpm
      · rfl

/-- **Turning bands form a germ of a tangle.** -/
theorem isTangleGerm_turnBands (hg : IsTangleGerm (𝓡∂ 2) X c a) (hδ : 0 < δ)
    (himm : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, shadowDeriv c a k s ≠ 0)
    (hΦ : ∀ k, IsNormalField (coreShadow c a k) (midDom δ k) (Φs k))
    (hper : ∀ i s u, Φs (Sum.inl i) (s + 1, u) = Φs (Sum.inl i) (s, u))
    {φs : Fin n ⊕ Fin m → ℝ → ℝ} (hφ : IsTurn δ φs N) :
    IsTangleGerm (𝓡∂ 2) X (fun i => turnBands c a δ Φs φs (Sum.inl i))
      fun j => turnBands c a δ Φs φs (Sum.inr j) := by
  have hjoint := contMDiffOn_turnBands hg hδ hΦ (φu := fun _ => φs) (fun _ => hφ)
    (fun k => (hφ.contDiff k).comp contDiff_snd)
  have hsm : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (turnBands c a δ Φs φs k)
      (coreDom (n := n) (m := m) k ×ˢ univ) := fun k =>
    (hjoint k).comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contMDiff.contMDiffOn
      fun q hq => ⟨mem_univ _, hq⟩
  have hend : ∀ j s, s ∉ Ioo (2 * δ) (1 - 2 * δ) → ∀ t,
      turnBands c a δ Φs φs (Sum.inr j) (s, t) =
        (coreShadow c a (Sum.inr j) s, (core c a (Sum.inr j) s).2 + t) := fun j s hs t =>
    turnBand_eq_vertical (hΦ _).core (hφ.sin_cos hs).1 (hφ.sin_cos hs).2 t
  have h01 : ∀ t ∈ ({0, 1} : Set ℝ), t ∉ Ioo (2 * δ) (1 - 2 * δ) := by
    rintro t (rfl | rfl) h
    · linarith [h.1]
    · linarith [h.2]
  refine hg.of_sameCores (γ := turnBands c a δ Φs φs) hsm (fun i s t => ?_)
    (fun k s _ => turnBand_core (hΦ k).core s) (fun k s hs => ?_) (fun j t ht u => ?_)
    (fun j t ht u => ?_) fun j t ht => ?_
  · have h1 : core c a (Sum.inl i) (s + 1) = core c a (Sum.inl i) s := hg.closed.2.1 i s 0
    show turnBand _ _ univ (Φs (Sum.inl i)) _ (s + 1, t) =
      turnBand _ _ univ (Φs (Sum.inl i)) _ (s, t)
    simp only [turnBand, mem_univ, if_true, hφ.periodic i s, sin_add_int_mul_two_pi,
      cos_add_int_mul_two_pi, hper, h1]
  · -- the differential is injective along the cores
    by_cases hmid : s ∈ midDom (n := n) (m := m) δ k
    · have hin := midDom_subset_innerDom hδ.le k hmid
      have hn : coreDom (n := n) (m := m) k ∈ 𝓝 s :=
        Filter.mem_of_superset ((isOpen_innerDom k).mem_nhds hin) (innerDom_subset k)
      have hd := hasMFDerivAt_turnBand (γ := coreShadow c a k)
        (η := fun s => (core c a k s).2) (φ := φs k) (isOpen_midDom δ k) hmid
        ((hΦ k).contMDiff.mdifferentiable (by simp) _)
        (((hg.contDiffOn_coreHeight k).differentiableOn (by simp)).differentiableAt hn)
        ((hφ.contDiff k).differentiable (by simp) s)
      rw [modelDerivWithin, mfderivWithin_of_mem_nhds (prod_mem_nhds hn Filter.univ_mem)]
      erw [hd.mfderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 : ((v.1, sin (φs k s) * v.2) : ℝ × ℝ) = 0 :=
        (injective_iff_map_eq_zero _).1 ((hΦ k).injective s hmid) _ (congrArg Prod.fst hv)
      obtain ⟨hx, hsy⟩ := Prod.mk_eq_zero.1 h1
      have h2 : deriv (fun s => (core c a k s).2) s * v.1 + cos (φs k s) * v.2 = 0 :=
        congrArg Prod.snd hv
      rw [hx, mul_zero, zero_add] at h2
      have hy : v.2 = 0 := by
        linear_combination sin (φs k s) * hsy + cos (φs k s) * h2 -
          v.2 * sin_sq_add_cos_sq (φs k s)
      exact Prod.ext hx hy
    · cases k with
      | inl i => exact absurd (mem_univ _) hmid
      | inr j =>
        have hmid' : s ∉ Ioo δ (1 - δ) := hmid
        have hnear : {p : ℝ × ℝ | p.1 ∉ Icc (2 * δ) (1 - 2 * δ)} ∈ 𝓝 ((s, 0) : ℝ × ℝ) := by
          refine (isClosed_Icc.preimage continuous_fst).isOpen_compl.mem_nhds
            fun h => hmid' ⟨?_, ?_⟩
          · linarith [h.1]
          · linarith [h.2]
        have hev : turnBands c a δ Φs φs (Sum.inr j) =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (s, (0 : ℝ))]
            fun q => (coreShadow c a (Sum.inr j) q.1, (core c a (Sum.inr j) q.1).2 + q.2) := by
          filter_upwards [nhdsWithin_le_nhds hnear] with p hp
          exact hend j p.1 (fun h => hp (Ioo_subset_Icc_self h)) p.2
        rw [modelDerivWithin]
        show Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (turnBands c a δ Φs φs (Sum.inr j)) (Icc (0 : ℝ) 1 ×ˢ univ) (s, 0))
        rw [hev.mfderivWithin_eq (hend j s (fun h => hmid' ⟨by linarith [h.1],
          by linarith [h.2]⟩) 0)]
        exact injective_mfderivWithin_verticalRibbon hs (uniqueDiffOn_Icc zero_lt_one)
          ((hg.contMDiffOn_coreShadow _ s hs).mdifferentiableWithinAt (by simp))
          ((hg.contDiffOn_coreHeight _).differentiableOn (by simp) s hs) (himm _ s hs)
  · rw [TangleStack.mem_boundary_prod_real_iff]
    constructor
    · intro hb
      by_contra h
      push Not at h
      have hin : t ∈ innerDom (n := n) (m := m) (Sum.inr j) :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm h.1), lt_of_le_of_ne ht.2 h.2⟩
      by_cases hm : t ∈ midDom (n := n) (m := m) δ (Sum.inr j)
      · exact (hΦ (Sum.inr j)).interior t hm _ (by simpa [turnBands, turnBand, hm] using hb)
      · exact hg.notMem_boundary_of_mem_innerDom hin
          (by simpa [turnBands, turnBand, hm] using hb)
    · intro h
      rw [hend j t (h01 t h) u]
      show (a j (t, 0)).1 ∈ _
      exact TangleStack.mem_boundary_prod_real_iff.1 ((hg.mem_boundary_iff j t ht 0).2 h)
  · rw [hend j t (h01 t ht) u, hend j t (h01 t ht) 0]
  · rw [show (fun u => (turnBands c a δ Φs φs (Sum.inr j) (t, u)).2) =
      fun u => (core c a (Sum.inr j) t).2 + u from funext fun u => by rw [hend j t (h01 t ht) u]]
    simp

/-- **Angles with the same full turns give one class of framings.** -/
theorem framingHomotopic_turnBands (hg : IsTangleGerm (𝓡∂ 2) X c a) (hδ : 0 < δ)
    (himm : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, shadowDeriv c a k s ≠ 0)
    (hΦ : ∀ k, IsNormalField (coreShadow c a k) (midDom δ k) (Φs k))
    (hper : ∀ i s u, Φs (Sum.inl i) (s + 1, u) = Φs (Sum.inl i) (s, u))
    {φ₀ φ₁ : Fin n ⊕ Fin m → ℝ → ℝ} (h₀ : IsTurn δ φ₀ N) (h₁ : IsTurn δ φ₁ N) :
    FramingHomotopic (𝓡∂ 2) X (fun i => turnBands c a δ Φs φ₀ (Sum.inl i))
      (fun i => turnBands c a δ Φs φ₁ (Sum.inl i))
      (fun j => turnBands c a δ Φs φ₀ (Sum.inr j))
      fun j => turnBands c a δ Φs φ₁ (Sum.inr j) := by
  set φu : ℝ → Fin n ⊕ Fin m → ℝ → ℝ := fun u k s => (1 - u) * φ₀ k s + u * φ₁ k s with hφu
  have hsm : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => φu q.1 k q.2 := fun k =>
    ((contDiff_const.sub contDiff_fst).mul ((h₀.contDiff k).comp contDiff_snd)).add
      (contDiff_fst.mul ((h₁.contDiff k).comp contDiff_snd))
  have hjoint := contMDiffOn_turnBands hg hδ hΦ (φu := φu) (h₀.combo h₁) hsm
  have e0 : φu 0 = φ₀ := by
    funext k s
    simp [hφu]
  have e1 : φu 1 = φ₁ := by
    funext k s
    simp [hφu]
  refine ⟨fun u i => turnBands c a δ Φs (φu u) (Sum.inl i),
    fun u j => turnBands c a δ Φs (φu u) (Sum.inr j),
    ⟨fun i => ?_, fun j => hjoint (Sum.inr j),
      fun u _ => isTangleGerm_turnBands hg hδ himm hΦ hper (h₀.combo h₁ u)⟩,
    by simp only [e0], by simp only [e0], by simp only [e1], by simp only [e1],
    fun u _ k s hs => ?_⟩
  · have h := hjoint (Sum.inl i)
    rw [coreDom_inl, univ_prod_univ, univ_prod_univ, contMDiffOn_univ] at h
    exact h
  · cases k with
    | inl i =>
      show turnBands c a δ Φs (φu u) (Sum.inl i) (s, 0) =
        turnBands c a δ Φs φ₀ (Sum.inl i) (s, 0)
      simp only [turnBands, turnBand_core (hΦ (Sum.inl i)).core]
    | inr j =>
      show turnBands c a δ Φs (φu u) (Sum.inr j) (s, 0) =
        turnBands c a δ Φs φ₀ (Sum.inr j) (s, 0)
      simp only [turnBands, turnBand_core (hΦ (Sum.inr j)).core]

end Skein.KRel
