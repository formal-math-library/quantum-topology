/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Bend
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Crossing a hypersurface along the lines of a box

A bicollar of a hypersurface and a box that this hypersurface divides at half its height are given.
The vertical lines of the box cross the hypersurface, in the coordinates of the bicollar.

## Main results

* `Supplements.GraphHQFT.exists_crossing`: the map that describes the lines.
-/

open Set Topology Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {J' : ModelWithCorners ℝ E H}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace H Z]

theorem eventually_isLocalDiffeomorphAt {M M' : Type} [TopologicalSpace M] [ChartedSpace G M]
    [TopologicalSpace M'] [ChartedSpace H M'] {f : M → M'} {x : M}
    (h : IsLocalDiffeomorphAt J J' ∞ f x) : ∀ᶠ y in 𝓝 x, IsLocalDiffeomorphAt J J' ∞ f y := by
  obtain ⟨Φ, hx, hΦ⟩ := h
  exact (Φ.open_source.eventually_mem hx).mono fun y hy => ⟨Φ, hy, hΦ⟩

/-- **The lines of a box cross a hypersurface.**  The map `b` is a bicollar of the hypersurface, and
the box `D` lies on the sides `A` and `B` of it where `b` does. -/
theorem exists_crossing {b : ℝ × N → Z} {D : ℝ × ℝ × ℝ → Z} {n : N}
    (hb : IsLocalDiffeomorphAt (𝓘(ℝ).prod J) J' ∞ b (0, n))
    (hD : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) J' ∞ D (1 / 2, 1 / 2, 0))
    (h0 : D (1 / 2, 1 / 2, 0) = b (0, n)) {A B : Set Z}
    (hbA : ∀ p, (b p ∈ A ↔ p.1 ≤ 0) ∧ (b p ∈ B ↔ 0 ≤ p.1))
    (hDA : ∀ᶠ p in 𝓝 ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ),
      (D p ∈ A ↔ p.2.1 ≤ 1 / 2) ∧ (D p ∈ B ↔ 1 / 2 ≤ p.2.1)) :
    ∃ (e : ℝ × N → ℝ × N) (q : N → ℝ × ℝ), (∀ᶠ p in 𝓝 (0, n), CrossesAt J e p) ∧
      ContMDiffAt J 𝓘(ℝ, ℝ × ℝ) ∞ q n ∧ q n = (1 / 2, 0) ∧
        ∀ᶠ p in 𝓝 (0, n), b (e p) = D ((q p.2).1, 1 / 2 + p.1, (q p.2).2) := by
  -- the points of the hypersurface in the coordinates of the box
  let κ : Z → ℝ × ℝ × ℝ := hD.localInverse
  have hκ : IsLocalDiffeomorphAt J' 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ κ (b (0, n)) :=
    h0 ▸ hD.localInverse_isLocalDiffeomorphAt
  have hκn : κ (b (0, n)) = (1 / 2, 1 / 2, 0) :=
    h0 ▸ hD.localInverse_eventuallyEq_left.self_of_nhds
  have hDκ : ∀ᶠ w in 𝓝 (b (0, n)), D (κ w) = w := h0 ▸ hD.localInverse_eventuallyEq_right
  let i : N → ℝ × N := fun y => (0, y)
  have hi : ∀ y, ContMDiffAt J (𝓘(ℝ).prod J) ∞ i y := fun y =>
    contMDiffAt_const.prodMk contMDiffAt_id
  let k : N → ℝ × ℝ × ℝ := fun y => κ (b (i y))
  have hbi : Tendsto (fun y => b (i y)) (𝓝 n) (𝓝 (b (0, n))) :=
    (hb.contMDiffAt.comp n (hi n)).continuousAt
  have hk : ∀ᶠ y in 𝓝 n, ContMDiffAt J 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ k y := by
    filter_upwards [hbi.eventually (eventually_isLocalDiffeomorphAt hκ),
      (hi n).continuousAt.tendsto.eventually (eventually_isLocalDiffeomorphAt hb)] with y h₁ h₂
    exact ContMDiffAt.comp (g := κ) y h₁.contMDiffAt (h₂.contMDiffAt.comp y (hi y))
  let q : N → ℝ × ℝ := fun y => ((k y).1, (k y).2.2)
  have hq : ∀ᶠ y in 𝓝 n, ContMDiffAt J 𝓘(ℝ, ℝ × ℝ) ∞ q y := hk.mono fun y hy => by
    have h₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, p.2.2) := by fun_prop
    exact h₁.contMDiff.contMDiffAt.comp y hy
  have hqn : q n = (1 / 2, 0) := by
    show ((κ (b (0, n))).1, (κ (b (0, n))).2.2) = _
    rw [hκn]
  have hlev : ∀ᶠ y in 𝓝 n, b (0, y) = D ((q y).1, 1 / 2, (q y).2) := by
    have h₁ : Tendsto k (𝓝 n) (𝓝 (1 / 2, 1 / 2, 0)) := hκn ▸ hk.self_of_nhds.continuousAt
    filter_upwards [hbi.eventually hDκ, h₁.eventually hDA] with y h₂ h₃
    have h₄ : (k y).2.1 = 1 / 2 := by
      have h₅ := hbA (0, y)
      have h₆ : D (k y) = b (0, y) := h₂
      rw [h₆] at h₃
      exact le_antisymm (h₃.1.1 (h₅.1.2 le_rfl)) (h₃.2.1 (h₅.2.2 le_rfl))
    refine h₂.symm.trans (congrArg D ?_)
    exact Prod.ext rfl (Prod.ext h₄ rfl)
  -- the lines
  let g : ℝ × N → ℝ × ℝ × ℝ := fun p => ((q p.2).1, 1 / 2 + p.1, (q p.2).2)
  have hg : ∀ p : ℝ × N, ContMDiffAt J 𝓘(ℝ, ℝ × ℝ) ∞ q p.2 →
      ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ g p := fun p hp => by
    have h₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, 1 / 2 + p.1, p.2.2) := by fun_prop
    exact h₁.contMDiff.contMDiffAt.comp p
      (contMDiffAt_fst.prodMk_space (hp.comp p contMDiffAt_snd))
  have hgn : g (0, n) = (1 / 2, 1 / 2, 0) := by
    show ((q n).1, 1 / 2 + (0 : ℝ), (q n).2) = _
    rw [hqn, add_zero]
  let β : Z → ℝ × N := hb.localInverse
  let e : ℝ × N → ℝ × N := fun p => β (D (g p))
  let S : ℝ × N → Prop := fun p => ContMDiffAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) ∞ e p ∧
    ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ g p ∧ b (e p) = D (g p) ∧
    IsLocalDiffeomorphAt (𝓘(ℝ).prod J) J' ∞ b (e p) ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) J' ∞ D (g p) ∧ (p.1 = 0 → e p = p) ∧
    (D (g p) ∈ A ↔ p.1 ≤ 0) ∧ (D (g p) ∈ B ↔ 0 ≤ p.1)
  have hS : ∀ᶠ p in 𝓝 (0, n), S p := by
    have h₁ : Tendsto g (𝓝 (0, n)) (𝓝 (1 / 2, 1 / 2, 0)) :=
      hgn ▸ (hg _ hq.self_of_nhds).continuousAt
    have h₂ : Tendsto (fun p => D (g p)) (𝓝 (0, n)) (𝓝 (b (0, n))) :=
      h0 ▸ hD.contMDiffAt.continuousAt.tendsto.comp h₁
    have hβ : IsLocalDiffeomorphAt J' (𝓘(ℝ).prod J) ∞ β (b (0, n)) :=
      hb.localInverse_isLocalDiffeomorphAt
    have hβn : β (b (0, n)) = (0, n) := hb.localInverse_eventuallyEq_left.self_of_nhds
    have h₃ : Tendsto e (𝓝 (0, n)) (𝓝 (0, n)) := by
      have h₄ := hβ.contMDiffAt.continuousAt.tendsto.comp h₂
      rwa [hβn] at h₄
    have h₄ : Tendsto (fun p : ℝ × N => ((0 : ℝ), p.2)) (𝓝 (0, n)) (𝓝 (0, n)) := by
      have h₅ : Continuous fun p : ℝ × N => ((0 : ℝ), p.2) := by fun_prop
      exact h₅.tendsto (0, n)
    filter_upwards [h₂.eventually (eventually_isLocalDiffeomorphAt hβ),
      h₂.eventually hb.localInverse_eventuallyEq_right,
      h₁.eventually (eventually_isLocalDiffeomorphAt hD),
      h₃.eventually (eventually_isLocalDiffeomorphAt hb), h₁.eventually hDA,
      h₄.eventually hb.localInverse_eventuallyEq_left,
      (continuous_snd.tendsto ((0 : ℝ), n)).eventually hlev,
      (continuous_snd.tendsto ((0 : ℝ), n)).eventually hq]
      with p h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    refine ⟨?_, hg p h₈, h₂, h₄, h₃, fun h => ?_, ?_, ?_⟩
    · exact h₁.contMDiffAt.comp p (h₃.contMDiffAt.comp p (hg p h₈))
    · obtain ⟨t, y⟩ := p
      obtain rfl : t = 0 := h
      refine (congrArg β ?_).trans h₆
      refine (congrArg D ?_).trans h₇.symm
      show ((q y).1, 1 / 2 + (0 : ℝ), (q y).2) = _
      rw [add_zero]
    · exact h₅.1.trans (by show 1 / 2 + p.1 ≤ 1 / 2 ↔ _; simp)
    · exact h₅.2.trans (by show 1 / 2 ≤ 1 / 2 + p.1 ↔ _; simp)
  refine ⟨e, q, ?_, hq.self_of_nhds, hqn, hS.mono fun p hp => hp.2.2.1⟩
  have hside : ∀ p, S p → 0 ≤ p.1 * (e p).1 := fun p hp => by
    have h₁ := hbA (e p)
    rw [hp.2.2.1] at h₁
    rcases le_total p.1 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (h₁.1.1 (hp.2.2.2.2.2.2.1.2 h))
    · exact mul_nonneg h (h₁.2.1 (hp.2.2.2.2.2.2.2.2 h))
  filter_upwards [hS, hS.eventually_nhds] with p hp hp'
  refine ⟨hp.1, hside p hp, hp.2.2.2.2.2.1, fun h => ?_⟩
  obtain ⟨he, hgp, -, hbl, hDl, hez, -⟩ := hp
  obtain ⟨t, y⟩ := p
  obtain rfl : t = 0 := h
  let L : ℝ × F →L[ℝ] ℝ × F := mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) e (0, y)
  have hL : HasMFDerivAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) e (0, y) L :=
    (he.mdifferentiableAt (by simp)).hasMFDerivAt
  -- along the hypersurface nothing is moved
  have h₁ : ∀ v, L (0, v) = (0, v) := fun v => by
    have h₂ : HasMFDerivAt J (𝓘(ℝ).prod J) i y
        ((0 : F →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ F)) :=
      (hasMFDerivAt_const (0 : ℝ) y).prodMk (hasMFDerivAt_id y)
    have h₃ : e ∘ i =ᶠ[𝓝 y] i := ((hi y).continuousAt.tendsto.eventually hp').mono
      fun y' h => h.2.2.2.2.2.1 rfl
    exact DFunLike.congr_fun (hasMFDerivAt_unique
      ((hL.comp y h₂).congr_of_eventuallyEq h₃.symm) h₂) v
  -- the lines run across it
  have h₂ : ∀ w, L w = 0 → w.1 = 0 := fun w hw => by
    let B : ℝ × F →L[ℝ] ℝ × ℝ × ℝ := mfderiv (𝓘(ℝ).prod J) 𝓘(ℝ, ℝ × ℝ × ℝ) g (0, y)
    have hB : HasMFDerivAt (𝓘(ℝ).prod J) 𝓘(ℝ, ℝ × ℝ × ℝ) g (0, y) B :=
      (hgp.mdifferentiableAt (by simp)).hasMFDerivAt
    let Lb : ℝ × F →L[ℝ] E := mfderiv (𝓘(ℝ).prod J) J' b (e (0, y))
    let LD : ℝ × ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) J' D (g (0, y))
    have hLD : Injective LD := (hDl.mfderivToContinuousLinearEquiv (by simp)).injective
    have h₃ : b ∘ e =ᶠ[𝓝 (0, y)] D ∘ g := hp'.mono fun p h => h.2.2.1
    have h₄ : Lb (L w) = LD (B w) := DFunLike.congr_fun (hasMFDerivAt_unique
      (((hbl.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0, y) hL).congr_of_eventuallyEq
        h₃.symm) ((hDl.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0, y) hB)) w
    have h₅ : B w = 0 := hLD (by rw [← h₄, hw, map_zero, map_zero])
    have h₆ : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) (fun p : ℝ × ℝ × ℝ => p.2.1) (g (0, y))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) :=
      (hasFDerivAt_fst.comp (g (0, y)) hasFDerivAt_snd).hasMFDerivAt
    have h₇ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => 1 / 2 + t) 0 (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_add (1 / 2)).hasMFDerivAt
    have h₈ : (B w).2.1 = w.1 := DFunLike.congr_fun (hasMFDerivAt_unique (h₆.comp (0, y) hB)
      (h₇.comp (f := Prod.fst) ((0, y) : ℝ × N) (hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := J) (0, y)))) w
    rw [← h₈, h₅]
    rfl
  let d : ℝ → ℝ := fun t => (e (t, y)).1
  have h₃ : HasDerivAt d (L (1, 0)).1 0 := by
    have h₄ : HasMFDerivAt (𝓘(ℝ).prod J) 𝓘(ℝ) (fun p => (e p).1) (0, y)
        ((ContinuousLinearMap.fst ℝ ℝ F).comp L) :=
      (hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := J) (e (0, y))).comp (0, y) hL
    have h₅ : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod J) (fun t : ℝ => (t, y)) 0
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] F)) :=
      (hasMFDerivAt_id (0 : ℝ)).prodMk (hasMFDerivAt_const y (0 : ℝ))
    have h₆ : HasFDerivAt d (((ContinuousLinearMap.fst ℝ ℝ F).comp L).comp
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] F))) 0 :=
      (HasMFDerivAt.comp (0 : ℝ) (g := fun p => (e p).1) h₄ h₅).hasFDerivAt
    exact h₆.hasDerivAt
  have h₄ : 0 ≤ (L (1, 0)).1 := by
    refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.1 h₃) ?_
    have h₅ : Tendsto (fun t : ℝ => (t, y)) (𝓝 0) (𝓝 (0, y)) := by
      have h₆ : Continuous fun t : ℝ => (t, y) := by fun_prop
      exact h₆.tendsto 0
    filter_upwards [(h₅.eventually hp').filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t h₆ h₇
    have h₈ : d 0 = 0 := congrArg Prod.fst (hez rfl)
    have h₉ : 0 ≤ t * d t := hside (t, y) h₆
    rw [zero_add, h₈, sub_zero, smul_eq_mul, show t⁻¹ * d t = t⁻¹ * t⁻¹ * (t * d t) by
      rw [mul_assoc, inv_mul_cancel_left₀ h₇]]
    exact mul_nonneg (mul_self_nonneg _) h₉
  show 0 < deriv d 0
  rw [h₃.deriv]
  refine h₄.lt_of_ne' fun h₅ => one_ne_zero (α := ℝ) (h₂ (1, -(L (1, 0)).2) ?_)
  have h₆ : ((1, -(L (1, 0)).2) : ℝ × F) = (1, 0) - (0, (L (1, 0)).2) := by simp
  rw [h₆, map_sub, h₁]
  exact Prod.ext (by simp [h₅]) (by simp)

end Supplements.GraphHQFT
