/-
The Levi form near a non-degenerate critical point of a function with pseudoconvex levels.
-/
import Canon.Lemmas.Manifold3.SteinFillable.LeviPositive
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Pseudoconvex levels near a critical point

Let the levels of a function on `ℂ²` be strictly pseudoconvex near a non-degenerate critical point.
The Levi form at the point itself need not be positive, but it is not negative, and it becomes
positive if a small multiple of a strictly plurisubharmonic function is added.

## Main results

* `Manifold3.SteinFillable.levi_nonneg`
* `Manifold3.SteinFillable.eventually_isLeviPositive_add_smul`
-/

open scoped Topology ContDiff
open Set Filter Asymptotics

namespace Manifold3.SteinFillable

/-- A vector in the complex kernel of a small perturbation of `φ` is near the complex kernel of
`φ`. -/
theorem exists_norm_le_apply_sub_eq_zero {φ ψ : ℂ × ℂ →L[ℝ] ℝ} {C ε : ℝ} (hC0 : 0 ≤ C)
    (hC : ‖ψ‖ ≤ C * ‖φ‖) (hε : 0 ≤ ε) {v : ℂ × ℂ} (h1 : φ v + ε * ψ v = 0)
    (h2 : φ (Complex.I • v) + ε * ψ (Complex.I • v) = 0) :
    ∃ w, ‖w‖ ≤ 4 * C * ‖v‖ * ε ∧ φ (v - w) = 0 ∧ φ (Complex.I • (v - w)) = 0 := by
  rcases eq_or_ne φ 0 with rfl | hφ
  · exact ⟨0, by simpa using by positivity, by simp, by simp⟩
  · have hφ' : 0 < ‖φ‖ := norm_pos_iff.2 hφ
    obtain ⟨L, hL, hre, him⟩ := exists_re_eq φ
    obtain ⟨u, hu, hLu⟩ := L.exists_lt_apply_of_lt_opNorm (r := ‖φ‖ / 2)
      ((half_lt_self hφ').trans_eq hL.symm)
    have hLu0 : L u ≠ 0 := norm_pos_iff.1 ((half_pos hφ').trans hLu)
    have hw : L (v - (L v / L u) • u) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hLu0, sub_self]
    refine ⟨(L v / L u) • u, ?_, by rw [← hre, hw, Complex.zero_re], by
      rw [← neg_eq_zero, ← him, hw, Complex.zero_im]⟩
    have hLv : ‖L v‖ ≤ 2 * C * ‖φ‖ * ‖v‖ * ε := by
      have h3 : ‖L v‖ ≤ |φ v| + |φ (Complex.I • v)| := by
        have := Complex.norm_le_abs_re_add_abs_im (L v)
        rwa [hre, him, abs_neg] at this
      have h4 : ∀ w : ℂ × ℂ, φ w + ε * ψ w = 0 → |φ w| ≤ ε * (C * ‖φ‖ * ‖w‖) := fun w hw => by
        rw [eq_neg_of_add_eq_zero_left hw, abs_neg, abs_mul, abs_of_nonneg hε]
        exact mul_le_mul_of_nonneg_left ((ψ.le_opNorm w).trans
          (mul_le_mul_of_nonneg_right hC (norm_nonneg w))) hε
      have h5 := h4 v h1
      have h6 := h4 _ h2
      rw [norm_smul, Complex.norm_I, one_mul] at h6
      linarith
    calc ‖(L v / L u) • u‖ ≤ ‖L v‖ / ‖L u‖ * 1 := by
          rw [norm_smul, norm_div]
          gcongr
      _ ≤ 2 * C * ‖φ‖ * ‖v‖ * ε / (‖φ‖ / 2) := by
          rw [mul_one]
          gcongr
      _ = 4 * C * ‖v‖ * ε := by
          field_simp
          ring

variable {g q : ℂ × ℂ → ℝ} {z : ℂ × ℂ}

/-- The second derivative at a non-degenerate critical point, as a map to the dual space, is
injective and surjective. -/
theorem ker_range_fderiv_fderiv (hnd : ∀ u, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ g) z u v ≠ 0) :
    (fderiv ℝ (fderiv ℝ g) z).ker = ⊥ ∧ (fderiv ℝ (fderiv ℝ g) z).range = ⊤ := by
  have h1 : (fderiv ℝ (fderiv ℝ g) z).ker = ⊥ := (LinearMap.ker_eq_bot').2 fun u hu => by
    by_contra hne
    obtain ⟨v, hv⟩ := hnd u hne
    exact hv (DFunLike.congr_fun hu v)
  refine ⟨h1, LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ?_).1 (LinearMap.ker_eq_bot.1 h1))⟩
  rw [← LinearMap.toContinuousLinearMap.finrank_eq]
  exact (Module.finrank_linearMap_self ℝ ℝ (ℂ × ℂ)).symm

/-- At a non-degenerate critical point of a function with pseudoconvex levels the Levi form is
not negative. -/
theorem levi_nonneg (hg : ContDiffAt ℝ 2 g z) (h0 : fderiv ℝ g z = 0)
    (hnd : ∀ u, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ g) z u v ≠ 0)
    (hlevel : ∀ᶠ y in 𝓝[≠] z, IsLeviPositive (fderiv ℝ g y) (fderiv ℝ (fderiv ℝ g) y))
    (v : ℂ × ℂ) : 0 ≤ fderiv ℝ (fderiv ℝ g) z v v +
      fderiv ℝ (fderiv ℝ g) z (Complex.I • v) (Complex.I • v) := by
  by_contra! hneg
  have hv : v ≠ 0 := by
    rintro rfl
    simp at hneg
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) z := hg.fderiv_right le_rfl
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ g)) z :=
    (h1.fderiv_right (m := 0) le_rfl).continuousAt
  have h3 : ∀ᶠ y in 𝓝 z, fderiv ℝ (fderiv ℝ g) y v v +
      fderiv ℝ (fderiv ℝ g) y (Complex.I • v) (Complex.I • v) < 0 := by
    have hc : Continuous fun B : ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ =>
      B v v + B (Complex.I • v) (Complex.I • v) := by fun_prop
    exact (hc.continuousAt.comp h2).eventually (gt_mem_nhds hneg)
  -- a functional that vanishes on the complex line of `v`
  obtain ⟨η, hη, hηv, hηv'⟩ : ∃ η : ℂ × ℂ →L[ℝ] ℝ, η ≠ 0 ∧ η v = 0 ∧ η (Complex.I • v) = 0 := by
    let L : ℂ × ℂ →L[ℂ] ℂ :=
      v.2 • ContinuousLinearMap.fst ℂ ℂ ℂ - v.1 • ContinuousLinearMap.snd ℂ ℂ ℂ
    have hLv : L v = 0 := by simp [L, mul_comm]
    have hL : L ≠ 0 := fun h => hv (Prod.ext (by simpa [L] using DFunLike.congr_fun h (0, 1))
      (by simpa [L] using DFunLike.congr_fun h (1, 0)))
    refine ⟨Complex.reCLM.comp (L.restrictScalars ℝ), fun h => hL ?_, by simp [hLv], by
      simp [hLv]⟩
    have hre : ∀ w, (L w).re = 0 := DFunLike.congr_fun h
    refine ContinuousLinearMap.ext fun w => Complex.ext (hre w) ?_
    simpa using hre (Complex.I • w)
  have h4 : map (fderiv ℝ g) (𝓝 z) = 𝓝 0 := by
    rw [← h0]
    exact (h1.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj (ker_range_fderiv_fderiv hnd).2
  have h5 : ∀ᶠ η' in 𝓝 (0 : ℂ × ℂ →L[ℝ] ℝ), η' ≠ 0 → ¬(η' v = 0 ∧ η' (Complex.I • v) = 0) := by
    rw [← h4, eventually_map]
    filter_upwards [h3, eventually_nhdsWithin_iff.1 hlevel] with y hy hy' hne h
    exact hy.not_gt (hy' (fun h => hne (h ▸ h0)) v hv h.1 h.2)
  have h6 : Tendsto (fun t : ℝ => t • η) (𝓝[≠] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (zero_smul ℝ η)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((h6.eventually h5).and self_mem_nhdsWithin).exists
  exact ht (smul_ne_zero ht0 hη) (by simp [hηv, hηv'])

/-- **Pseudoconvex levels near a critical point.**  Let `g` have pseudoconvex levels near the
non-degenerate critical point `z`, and let `q` be critical at `z` and strictly plurisubharmonic.
Then the small perturbations `g + ε q` have pseudoconvex levels near `z`, and they are strictly
plurisubharmonic at `z` itself. -/
theorem eventually_isLeviPositive_add_smul (hg : ContDiffAt ℝ 2 g z) (h0 : fderiv ℝ g z = 0)
    (hnd : ∀ u, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ g) z u v ≠ 0)
    (hlevel : ∀ᶠ y in 𝓝[≠] z, IsLeviPositive (fderiv ℝ g y) (fderiv ℝ (fderiv ℝ g) y))
    (hq : ContDiffAt ℝ 2 q z) (hq0 : fderiv ℝ q z = 0)
    (hqpos : IsLeviPositive 0 (fderiv ℝ (fderiv ℝ q) z)) :
    ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 z, IsLeviPositive (fderiv ℝ g p.2 + p.1 • fderiv ℝ q p.2)
      (fderiv ℝ (fderiv ℝ g) p.2 + p.1 • fderiv ℝ (fderiv ℝ q) p.2) := by
  have hg1 : ContDiffAt ℝ 1 (fderiv ℝ g) z := hg.fderiv_right le_rfl
  have hq1 : ContDiffAt ℝ 1 (fderiv ℝ q) z := hq.fderiv_right le_rfl
  have hg2 : ContinuousAt (fderiv ℝ (fderiv ℝ g)) z :=
    (hg1.fderiv_right (m := 0) le_rfl).continuousAt
  have hq2 : ContinuousAt (fderiv ℝ (fderiv ℝ q)) z :=
    (hq1.fderiv_right (m := 0) le_rfl).continuousAt
  -- the differential of `q` is bounded by that of `g`
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 < C ∧ ∀ᶠ y in 𝓝 z, ‖fderiv ℝ q y‖ ≤ C * ‖fderiv ℝ g y‖ := by
    have h1 := (hq1.differentiableAt one_ne_zero).hasFDerivAt.isBigO_sub
    have h2 := ((hg1.differentiableAt one_ne_zero).hasFDerivAt.isTheta_sub
      (LinearMap.isClosedEmbedding_of_injective (ker_range_fderiv_fderiv hnd).1).isInducing).2
    simp only [hq0, h0, sub_zero] at h1 h2
    obtain ⟨C, hC, hO⟩ := (h1.trans h2).exists_pos
    exact ⟨C, hC, hO.bound⟩
  -- the Levi form of `g` is not negative on the complex tangent lines
  have hnonneg : ∀ᶠ y in 𝓝 z, ∀ v, fderiv ℝ g y v = 0 → fderiv ℝ g y (Complex.I • v) = 0 →
      0 ≤ fderiv ℝ (fderiv ℝ g) y v v +
        fderiv ℝ (fderiv ℝ g) y (Complex.I • v) (Complex.I • v) := by
    filter_upwards [eventually_nhdsWithin_iff.1 hlevel] with y hy v hv hv'
    rcases eq_or_ne y z with rfl | hne
    · exact levi_nonneg hg h0 hnd hlevel v
    · rcases eq_or_ne v 0 with rfl | hv0
      · simp
      · exact (hy hne v hv0 hv hv').le
  have hsymm : ∀ᶠ y in 𝓝 z, IsSymmSndFDerivAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy => hy.isSymmSndFDerivAt (by simp)
  refine eventually_isLeviPositive fun v hv => ?_
  let L : (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ) × (ℂ × ℂ) → ℝ := fun p =>
    p.1 p.2 p.2 + p.1 (Complex.I • p.2) (Complex.I • p.2)
  have hL : Continuous L := by fun_prop
  have hprod : ∀ {p : (ℂ × ℂ) × (ℂ × ℂ) → Prop}, (∀ᶠ q in 𝓝 (z, v), p q) →
      ∀ᶠ q : (ℝ × (ℂ × ℂ)) × (ℂ × ℂ) in (𝓝[>] 0 ×ˢ 𝓝 z) ×ˢ 𝓝 v, p (q.1.2, q.2) := fun hp => by
    rw [nhds_prod_eq] at hp
    exact (tendsto_snd.prodMap tendsto_id).eventually hp
  have hfst : ∀ {p : ℝ → Prop}, (∀ᶠ t in 𝓝[>] 0, p t) →
      ∀ᶠ q : (ℝ × (ℂ × ℂ)) × (ℂ × ℂ) in (𝓝[>] 0 ×ˢ 𝓝 z) ×ˢ 𝓝 v, p q.1.1 := fun hp =>
    (tendsto_fst.comp tendsto_fst).eventually hp
  have hLc : ∀ {B : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ}, ContinuousAt B z → ∀ {c : ℝ},
      c < L (B z, v) → ∀ᶠ q : (ℂ × ℂ) × (ℂ × ℂ) in 𝓝 (z, v), c < L (B q.1, q.2) := fun hB _ hc =>
    (hL.continuousAt.comp ((hB.comp (x := (z, v)) continuousAt_fst).prodMk
      continuousAt_snd)).eventually (lt_mem_nhds hc)
  obtain ⟨m, hm⟩ : ∃ m, m = L (fderiv ℝ (fderiv ℝ q) z, v) := ⟨_, rfl⟩
  have hmpos : 0 < m := hm ▸ hqpos v hv rfl rfl
  rcases (levi_nonneg hg h0 hnd hlevel v).lt_or_eq with hlt | heq
  · filter_upwards [hprod (hLc hg2 hlt), hprod (hLc hq2 (hmpos.trans_eq hm)),
      hfst self_mem_nhdsWithin] with p h1 h2 h3 _ _
    have h4 := add_pos h1 (mul_pos h3 h2)
    simp only [L, add_apply, smul_apply, smul_eq_mul] at h4 ⊢
    linarith
  -- the mixed terms of the Levi form vanish on `v`, since it is not negative
  let J : ℂ × ℂ →L[ℝ] ℂ × ℂ := Complex.I • ContinuousLinearMap.id ℝ (ℂ × ℂ)
  let T : (ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ) × (ℂ × ℂ) → ℂ × ℂ →L[ℝ] ℝ := fun p =>
    p.1 p.2 + (p.1 (Complex.I • p.2)).comp J
  have hT : Continuous T := by fun_prop
  have hexp : ∀ {y : ℂ × ℂ}, IsSymmSndFDerivAt ℝ g y → ∀ (u w : ℂ × ℂ) (t : ℝ),
      L (fderiv ℝ (fderiv ℝ g) y, u + t • w) = L (fderiv ℝ (fderiv ℝ g) y, w) * (t * t) +
        2 * T (fderiv ℝ (fderiv ℝ g) y, u) w * t + L (fderiv ℝ (fderiv ℝ g) y, u) := by
    intro y hy u w t
    have h1 := hy.eq w u
    have h2 := hy.eq (Complex.I • w) (Complex.I • u)
    simp only [L, T, J, smul_add, smul_comm Complex.I t, map_add, map_smul, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul, h1, h2]
    ring
  have hT0 : T (fderiv ℝ (fderiv ℝ g) z, v) = 0 := ContinuousLinearMap.ext fun w => by
    have h1 := discrim_le_zero fun t => (levi_nonneg hg h0 hnd hlevel (v + t • w)).trans_eq
      (hexp hsymm.self_of_nhds v w t)
    have h2 : L (fderiv ℝ (fderiv ℝ g) z, v) = 0 := heq.symm
    rw [discrim, h2, mul_zero, sub_zero] at h1
    have h3 := pow_eq_zero_iff two_ne_zero |>.1 (h1.antisymm (sq_nonneg _))
    rw [zero_apply]
    linarith
  -- the constants of the estimate
  obtain ⟨A, hA⟩ : ∃ A, A = 4 * C * (‖v‖ + 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (‖fderiv ℝ (fderiv ℝ g) z‖ + 1) := ⟨_, rfl⟩
  have hA0 : 0 < A := hA ▸ by positivity
  have hM0 : 0 < M := hM ▸ by positivity
  have h1 : ∀ᶠ q : (ℂ × ℂ) × (ℂ × ℂ) in 𝓝 (z, v),
      ‖T (fderiv ℝ (fderiv ℝ g) q.1, q.2)‖ < m / (8 * A) := by
    have hc : ContinuousAt (fun q : (ℂ × ℂ) × (ℂ × ℂ) => ‖T (fderiv ℝ (fderiv ℝ g) q.1, q.2)‖)
        (z, v) := (hT.continuousAt.comp ((hg2.comp (x := (z, v)) continuousAt_fst).prodMk
      continuousAt_snd)).norm
    exact hc.eventually (gt_mem_nhds (by
      show ‖T (fderiv ℝ (fderiv ℝ g) z, v)‖ < _
      rw [hT0, norm_zero]
      positivity))
  have h2 : ∀ᶠ y in 𝓝 z, ‖fderiv ℝ (fderiv ℝ g) y‖ < ‖fderiv ℝ (fderiv ℝ g) z‖ + 1 := by
    have hc := hg2.norm (E := ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ)
    exact hc.eventually (gt_mem_nhds (lt_add_one _))
  have h3 : ∀ᶠ u in 𝓝 v, ‖u‖ < ‖v‖ + 1 :=
    continuous_norm.continuousAt.tendsto.eventually_lt_const (lt_add_one _)
  have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < m / (4 * M * A ^ 2) :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity))
  have h5 : 3 / 4 * m < L (fderiv ℝ (fderiv ℝ q) z, v) := by
    rw [← hm]
    linarith
  filter_upwards [hprod h1, hprod (continuousAt_fst.eventually (h2.and (hC.and (hnonneg.and
    hsymm)))), hprod (continuousAt_snd.eventually h3), hfst h4, hfst self_mem_nhdsWithin,
    hprod (hLc hq2 h5)] with ⟨⟨t, y⟩, u⟩ h1 ⟨h2, hC, hnonneg, hsymm⟩ h3 h4 h5 h6 h7 h8
  replace h5 : 0 < t := h5
  obtain ⟨w, hw, hw1, hw2⟩ := exists_norm_le_apply_sub_eq_zero hC0.le hC h5.le h7 h8
  replace hw : ‖w‖ ≤ A * t := hw.trans (by
    rw [hA]
    gcongr)
  have h9 := hnonneg _ hw1 hw2
  have h10 := hexp hsymm u w (-1)
  have h11 : L (fderiv ℝ (fderiv ℝ g) y, w) ≤ m / 4 * t := by
    have h12 : ∀ a : ℂ × ℂ, fderiv ℝ (fderiv ℝ g) y a a ≤ ‖fderiv ℝ (fderiv ℝ g) y‖ * ‖a‖ * ‖a‖ :=
      fun a => (le_abs_self _).trans ((fderiv ℝ (fderiv ℝ g) y).le_opNorm₂ a a)
    have h13 := add_le_add (h12 w) (h12 (Complex.I • w))
    rw [norm_smul, Complex.norm_I, one_mul] at h13
    calc L (fderiv ℝ (fderiv ℝ g) y, w) ≤ M * (A * t) ^ 2 := by
          refine h13.trans ?_
          rw [hM]
          have h14 : ‖fderiv ℝ (fderiv ℝ g) y‖ * ‖w‖ * ‖w‖ ≤
            (‖fderiv ℝ (fderiv ℝ g) z‖ + 1) * (A * t) * (A * t) := by gcongr
          linarith
      _ = t * (4 * M * A ^ 2) * t / 4 := by ring
      _ ≤ m * t / 4 := by
          gcongr
          exact ((lt_div_iff₀ (by positivity)).1 h4).le
      _ = m / 4 * t := by ring
  have h12 : -(m / 8 * t) ≤ T (fderiv ℝ (fderiv ℝ g) y, u) w := by
    have h13 := (abs_le.1 ((T (fderiv ℝ (fderiv ℝ g) y, u)).le_opNorm w)).1
    have h14 : ‖T (fderiv ℝ (fderiv ℝ g) y, u)‖ * ‖w‖ ≤ m / (8 * A) * (A * t) := by gcongr
    have h15 : m / (8 * A) * (A * t) = m / 8 * t := by
      field_simp
    linarith
  have h13 : 3 / 4 * m * t < L (fderiv ℝ (fderiv ℝ q) y, u) * t := mul_lt_mul_of_pos_right h6 h5
  have h14 : u + (-1 : ℝ) • w = u - w := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h14] at h10
  have h15 : 0 < L (fderiv ℝ (fderiv ℝ g) y, u) + L (fderiv ℝ (fderiv ℝ q) y, u) * t := by
    have h16 : 0 ≤ L (fderiv ℝ (fderiv ℝ g) y, u - w) := h9
    have h17 := mul_pos hmpos h5
    linarith
  simp only [L, add_apply, smul_apply, smul_eq_mul] at h15 ⊢
  linarith

end Manifold3.SteinFillable
