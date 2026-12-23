/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.OffWallArc

/-!
# Framings which differ along a window of one core

Two germs of tangles which coincide off a window of one core, and which near the core along
the window are given in a fibre chart with true heights by two maps of the plane with the same
core, are framings of the same cores.  If the transversal derivative of the second map is
nowhere opposite to that of the first one, modulo the velocity of the core, the two germs are
joined by a family of germs of tangles with constant cores.

## Main results

* `Skein.KRel.IsWallChart.mfderiv_of_eventually_eq`: the differential of a band which is given
  in a chart by a map of the plane, read with an affine parameter.
* `Skein.KRel.sameCores_of_eqOffArc`: germs which coincide off an arc of a core and have the
  same core along it have the same cores.
* `Skein.KRel.framingHomotopic_of_window`: the criterion for two germs which differ along a
  window.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- A combination of values of a linear map is the value at the combination. -/
theorem apply_eq_apply_smul_add_smul {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [TopologicalSpace V₁] [TopologicalSpace V₂]
    (L : V₁ →L[ℝ] V₂) {w w₁ w₂ : V₁} {α β : ℝ} (h : L w = α • L w₁ + β • L w₂) :
    L w = L (α • w₁ + β • w₂) := by
  rw [map_add, map_smul, map_smul]
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : Set S} {n m : ℕ}
  {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ} {k₀ : Fin n ⊕ Fin m}
  {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- **The differential of a band given in a chart.**  A map `f` of the plane of parameters
which, near the parameter `(s, 0)`, is `ψ (M ((s' - r) / ℓ, t))` for a map `M` of the plane
into `ℝ³`: its differential at `(s, 0)` is the differential of the chart applied to the
differential of `M`, with the first variable rescaled. -/
theorem IsWallChart.mfderiv_of_eventually_eq (hψ : IsWallChart o W e ψ) {f : ℝ × ℝ → S × ℝ}
    {M : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {s r ℓ x : ℝ} (hx : (s - r) / ℓ = x)
    (hM : DifferentiableAt ℝ M (x, 0))
    (hev : ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ), f p = ψ (M ((p.1 - r) / ℓ, p.2))) (v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f (s, 0) v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ψ (M (x, 0))
        (fderiv ℝ M (x, 0) (v.1 / ℓ, v.2)) := by
  set A : ℝ × ℝ → ℝ × ℝ := fun p => ((p.1 - r) / ℓ, p.2) with hA
  have hAs : A (s, 0) = (x, 0) := by simp [hA, hx]
  have hAd : HasFDerivAt A ((ℓ⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) := by
    refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => ℓ⁻¹ * (p.1 - r))
        (ℓ⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) :=
      (hasFDerivAt_fst.sub_const r).const_mul ℓ⁻¹
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
    simp [div_eq_inv_mul]
  have hMA : HasFDerivAt (fun p => M (A p)) ((fderiv ℝ M (x, 0)).comp
      ((ℓ⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) (s, 0) := by
    have hM' : HasFDerivAt M (fderiv ℝ M (x, 0)) (A (s, 0)) := by
      rw [hAs]
      exact hM.hasFDerivAt
    exact hM'.comp (s, 0) hAd
  have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ψ
      (M (A (s, 0))) := hψ.isFibreChart.contMDiff.mdifferentiable (by simp) _
  have hev' : f =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] ψ ∘ fun p => M (A p) := hev
  have hcomp := mfderiv_comp (s, (0 : ℝ)) hψd hMA.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hMA.fderiv] at hcomp
  have ev : (v.1 / ℓ, v.2) = (ℓ⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ) v := by
    simp [div_eq_inv_mul]
  rw [hev'.mfderiv_eq, hcomp, hAs, ev]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Germs of tangles which coincide off an arc of a core, and whose cores coincide along the
arc, have the same cores. -/
theorem sameCores_of_eqOffArc (hg : IsTangleGerm I X c a) (hg' : IsTangleGerm I X c' a')
    {s₁ s₂ : ℝ} (hoff : EqOffArc c' c a' a k₀ s₁ s₂)
    (h : ∀ s ∈ Icc s₁ s₂, core c a k₀ s = core c' a' k₀ s) : SameCores c c' a a' := by
  intro k s hs
  by_cases hin : ∃ s' ∈ Icc s₁ s₂, SameParam k k₀ s s'
  · obtain ⟨s', hs', hp⟩ := hin
    rw [hp.core_eq hg, hp.core_eq hg', h s' hs']
  · rw [core_eq_sumElim, core_eq_sumElim, hoff k s hs hin 0]

/-- **Framings which are not opposite along a window.**  Let two germs of tangles coincide off
a window of the component `k₀`, and let them be, near every point of the core along the window,
`ψ ∘ M` and `ψ ∘ M'` in a fibre chart with true heights, at the parameter `s₀ + ℓ x`, for two
maps `M`, `M'` of the plane into `ℝ³` with the same core along the window.  If along the window
the transversal derivative of `M'` is not a combination of the velocity of the core and of the
transversal derivative of `M` with a nonpositive coefficient of the latter, the two germs are
joined by a family of germs of tangles with constant cores. -/
theorem framingHomotopic_of_window (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    (hg' : IsTangleGerm I X c' a') {s₀ ℓ y₁ y₂ : ℝ} (hℓ : 0 < ℓ)
    (hwin : Icc (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hoff : EqOffArc c' c a' a k₀ (s₀ + ℓ * y₁) (s₀ + ℓ * y₂))
    {M M' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hM : ∀ x ∈ Icc y₁ y₂, DifferentiableAt ℝ M (x, 0))
    (hM' : ∀ x ∈ Icc y₁ y₂, DifferentiableAt ℝ M' (x, 0))
    (h : ∀ x ∈ Icc y₁ y₂, ∀ᶠ p in 𝓝 ((x, 0) : ℝ × ℝ),
      Sum.elim c a k₀ (s₀ + ℓ * p.1, p.2) = ψ (M p))
    (h' : ∀ x ∈ Icc y₁ y₂, ∀ᶠ p in 𝓝 ((x, 0) : ℝ × ℝ),
      Sum.elim c' a' k₀ (s₀ + ℓ * p.1, p.2) = ψ (M' p))
    (hcore : ∀ x ∈ Icc y₁ y₂, M' (x, 0) = M (x, 0))
    (hopp : ∀ x ∈ Icc y₁ y₂, ∀ α β : ℝ, fderiv ℝ M' (x, 0) (0, 1) =
      α • fderiv ℝ M (x, 0) (1, 0) + β • fderiv ℝ M (x, 0) (0, 1) → 0 < β) :
    FramingHomotopic I X c c' a a' := by
  -- the parameters of the window
  have hpar : ∀ s ∈ Icc (s₀ + ℓ * y₁) (s₀ + ℓ * y₂), (s - s₀) / ℓ ∈ Icc y₁ y₂ ∧
      s = s₀ + ℓ * ((s - s₀) / ℓ) := fun s hs => by
    refine ⟨⟨?_, ?_⟩, by field_simp; ring⟩
    · rw [le_div_iff₀ hℓ]
      linarith [hs.1]
    · rw [div_le_iff₀ hℓ]
      linarith [hs.2]
  have hsame : SameCores c c' a a' := by
    refine sameCores_of_eqOffArc hg hg' hoff fun s hs => ?_
    obtain ⟨hx, hsx⟩ := hpar s hs
    have e1 := (h _ hx).self_of_nhds
    have e2 := (h' _ hx).self_of_nhds
    rw [← hsx] at e1 e2
    rw [core_eq_sumElim, core_eq_sumElim, e1, e2, hcore _ hx]
  -- the two germs near a parameter of the window, in the chart
  have hchart : ∀ {c₁ : Fin n → ℝ × ℝ → S × ℝ} {a₁ : Fin m → ℝ × ℝ → S × ℝ}
      {M₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}, IsTangleGerm I X c₁ a₁ →
      (∀ x ∈ Icc y₁ y₂, ∀ᶠ p in 𝓝 ((x, 0) : ℝ × ℝ),
        Sum.elim c₁ a₁ k₀ (s₀ + ℓ * p.1, p.2) = ψ (M₁ p)) →
      ∀ s s' : ℝ, s' ∈ Icc (s₀ + ℓ * y₁) (s₀ + ℓ * y₂) → SameParam k₀ k₀ s s' →
      ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ),
        Sum.elim c₁ a₁ k₀ p = ψ (M₁ ((p.1 - (s₀ + s - s')) / ℓ, p.2)) := by
    intro c₁ a₁ M₁ hg₁ h₁ s s' hs' hp
    obtain ⟨hx, hsx⟩ := hpar s' hs'
    have hcont : Continuous fun p : ℝ × ℝ => ((p.1 - (s₀ + s - s')) / ℓ, p.2) := by fun_prop
    have hA0 : (fun p : ℝ × ℝ => ((p.1 - (s₀ + s - s')) / ℓ, p.2)) (s, 0) =
        ((s' - s₀) / ℓ, 0) := by
      simp only [Prod.mk.injEq, and_true]
      ring
    filter_upwards [(hcont.tendsto' _ _ hA0).eventually (h₁ _ hx)] with p hpU
    have hp' : SameParam k₀ k₀ p.1 (p.1 + (s' - s)) := by
      rcases hp.2 with rfl | ⟨hl, z, rfl⟩
      · simpa using SameParam.rfl
      · exact ⟨Eq.refl k₀, Or.inr ⟨hl, z, by ring⟩⟩
    have e2 : p.1 + (s' - s) = s₀ + ℓ * ((p.1 - (s₀ + s - s')) / ℓ) := by field_simp; ring
    have e3 : p = (p.1, p.2) := rfl
    rw [e3, hp'.sumElim_eq hg₁ p.2, e2]
    exact hpU
  -- the criterion along all the cores
  have key : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ α β : ℝ,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Sum.elim c' a' k) (coreDom k ×ˢ univ)
          (s, 0) (0, 1) =
        α • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Sum.elim c a k) (coreDom k ×ˢ univ)
          (s, 0) (1, 0) +
        β • mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Sum.elim c a k) (coreDom k ×ˢ univ)
          (s, 0) (0, 1) → 0 < β := by
    intro k s hs α β hαβ
    by_cases hin : ∃ s' ∈ Icc (s₀ + ℓ * y₁) (s₀ + ℓ * y₂), SameParam k k₀ s s'
    · obtain ⟨s', hs', hp⟩ := hin
      obtain rfl : k = k₀ := hp.1
      obtain ⟨hx, hsx⟩ := hpar s' hs'
      have hsint : s ∈ interior (coreDom (n := n) (m := m) k) := by
        rcases hp.2 with rfl | ⟨hl, -⟩
        · exact hwin hs'
        · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hl
          simp
      have hnhds : coreDom (n := n) (m := m) k ×ˢ (univ : Set ℝ) ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
        prod_mem_nhds (mem_interior_iff_mem_nhds.1 hsint) Filter.univ_mem
      have hxs : (s - (s₀ + s - s')) / ℓ = (s' - s₀) / ℓ := by ring
      rw [mfderivWithin_of_mem_nhds hnhds, mfderivWithin_of_mem_nhds hnhds,
        hψ.mfderiv_of_eventually_eq hxs (hM' _ hx) (hchart hg' h' s s' hs' hp),
        hψ.mfderiv_of_eventually_eq hxs (hM _ hx) (hchart hg h s s' hs' hp),
        hψ.mfderiv_of_eventually_eq hxs (hM _ hx) (hchart hg h s s' hs' hp), hcore _ hx] at hαβ
      have hlin := apply_eq_apply_smul_add_smul (V₁ := EuclideanSpace ℝ (Fin 3)) (V₂ := E × ℝ)
        (L := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ψ
          (M ((s' - s₀) / ℓ, 0))) hαβ
      have hinj : fderiv ℝ M' ((s' - s₀) / ℓ, 0) (0 / ℓ, 1) =
          α • fderiv ℝ M ((s' - s₀) / ℓ, 0) (1 / ℓ, 0) +
            β • fderiv ℝ M ((s' - s₀) / ℓ, 0) (0 / ℓ, 1) :=
        Skein.injective_mfderiv_of_preservesAt
          (hψ.isFibreChart.preserves (M ((s' - s₀) / ℓ, 0))) hlin
      refine hopp _ hx (α / ℓ) β ?_
      rw [zero_div] at hinj
      rw [hinj]
      have e1 : ((1 : ℝ) / ℓ, (0 : ℝ)) = (1 / ℓ) • ((1 : ℝ), (0 : ℝ)) := by simp
      rw [e1, ContinuousLinearMap.map_smul, smul_smul, div_eq_mul_one_div α ℓ]
    · have hev : Sum.elim c' a' k =ᶠ[𝓝[coreDom (n := n) (m := m) k ×ˢ (univ : Set ℝ)]
          ((s, 0) : ℝ × ℝ)] Sum.elim c a k := by
        have h1 : ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ),
            ¬∃ s' ∈ Icc (s₀ + ℓ * y₁) (s₀ + ℓ * y₂), SameParam k k₀ p.1 s' :=
          continuous_fst.continuousAt.eventually (eventually_not_exists_sameParam hin)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with p hpD hp
        exact hoff k p.1 hpD.1 hp p.2
      rw [hev.mfderivWithin_eq (hoff k s hs hin 0)] at hαβ
      have hlin := apply_eq_apply_smul_add_smul (V₁ := ℝ × ℝ) (V₂ := E × ℝ)
        (L := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Sum.elim c a k)
          (coreDom k ×ˢ univ) (s, 0)) hαβ
      have hinj : ((0 : ℝ), (1 : ℝ)) = α • ((1 : ℝ), (0 : ℝ)) + β • ((0 : ℝ), (1 : ℝ)) :=
        hg.injective_modelDerivWithin k hs hlin
      have h2 := congrArg Prod.snd hinj
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add] at h2
      rw [← h2]
      exact one_pos
  refine framingHomotopic_of_not_opposite hg hg' hsame (fun i s α β hαβ => ?_)
    fun j t ht α β hαβ => key (Sum.inr j) t ht α β hαβ
  have := key (Sum.inl i) s (mem_univ _) α β
  simp only [Sum.elim_inl, coreDom_inl, univ_prod_univ, mfderivWithin_univ] at this
  exact this hαβ

end Skein.KRel
