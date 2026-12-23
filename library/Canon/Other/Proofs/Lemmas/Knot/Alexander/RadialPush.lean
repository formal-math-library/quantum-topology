import Canon.Other.Proofs.Lemmas.Knot.Alexander.Shear
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Radial pushes

A small motion of the horizontal planes along the radii, by an amount depending on the height,
tilts vertical lines: it pulls the vertical vector back to a radial multiple of it. Diffeomorphisms
fixed outside disjoint sets act together as one.

## Main results

* `Canon.Alexander.exists_radialPush`
* `Canon.Alexander.exists_diffeomorph_disjoint`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Alexander

/-- A diffeomorphism fixed outside a set maps it into itself. -/
lemma mem_of_fixed {X : Type*} {f : X → X} (hf : Injective f) {U : Set X}
    (hfix : ∀ x ∉ U, f x = x) {x : X} (hx : x ∈ U) : f x ∈ U :=
  by_contra fun h => h (by rw [hf (hfix _ h)]; exact hx)

/-- Diffeomorphisms fixed outside pairwise disjoint sets act together as one. -/
theorem exists_diffeomorph_disjoint {ι E : Type*} [Finite ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : ι → E ≃ₘ[ℝ] E) (U : ι → Set E) (hU : Pairwise (Disjoint on U))
    (hfix : ∀ i, ∀ x ∉ U i, Φ i x = x) :
    ∃ Ψ : E ≃ₘ[ℝ] E, (∀ i x, (∀ k, k ≠ i → x ∉ U k) → Ψ x = Φ i x) ∧
      ∀ x, (∀ k, x ∉ U k) → Ψ x = x := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ s : Finset ι, ∃ Ψ : E ≃ₘ[ℝ] E,
      (∀ i ∈ s, ∀ x ∈ U i, Ψ x = Φ i x) ∧ ∀ x, (∀ i ∈ s, x ∉ U i) → Ψ x = x by
    obtain ⟨Ψ, h1, h2⟩ := h Finset.univ
    refine ⟨Ψ, fun i x hx => ?_, fun x hx => h2 x fun k _ => hx k⟩
    by_cases hi : x ∈ U i
    · exact h1 i (Finset.mem_univ i) x hi
    · rw [hfix i x hi]
      exact h2 x fun k _ => (eq_or_ne k i).elim (fun e => e ▸ hi) (hx k)
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl _ _ _, by simp, fun x _ => rfl⟩
  | insert a s ha ih =>
    obtain ⟨Ψ, h1, h2⟩ := ih
    refine ⟨(Φ a).trans Ψ, fun i hi x hx => ?_, fun x hx => ?_⟩
    · show Ψ (Φ a x) = _
      rcases Finset.mem_insert.1 hi with rfl | hi
      · have hm := mem_of_fixed (Φ i).injective (hfix i) hx
        exact h2 _ fun k hk => disjoint_left.1 (hU (fun e : i = k => ha (e ▸ hk))) hm
      · rw [hfix a x fun h => disjoint_left.1 (hU (fun e : a = i => ha (e ▸ hi))) h hx]
        exact h1 i hi x hx
    · show Ψ (Φ a x) = x
      rw [hfix a x (hx a (Finset.mem_insert_self a s))]
      exact h2 x fun i hi => hx i (Finset.mem_insert_of_mem hi)

/-- A small radial push by an amount that depends on the height is a diffeomorphism, and it pulls
the vertical vector back to a radial multiple plus the vertical one. -/
theorem exists_radialPush {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {B : ℝ} (hB : ∀ t, |θ t| ≤ B)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ Φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ),
      (∀ q, Φ q = ((1 + ε * θ q.2 * χ q.1) • q.1, q.2)) ∧
      (∀ y t, |ε * θ t * χ y| < 1) ∧
      ∀ y t, 0 < 1 + ε * θ t * χ y + ε * θ t * fderiv ℝ χ y y ∧
        fderiv ℝ Φ.symm (Φ (y, t)) (0, 1) = ((-(ε * deriv θ t * χ y) /
          (1 + ε * θ t * χ y + ε * θ t * fderiv ℝ χ y y)) • y, 1) := by
  set w : ℂ → ℂ := fun y => χ y • y
  have hw : ContDiff ℝ ∞ w := hχ.smul contDiff_id
  have hws : HasCompactSupport w := hχs.smul_right
  obtain ⟨C, hC⟩ := (hw.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hws.fderiv (𝕜 := ℝ))
  obtain ⟨M, hM⟩ := hχ.continuous.bounded_above_of_compact_support hχs
  have h0 : Tendsto (fun ε : ℝ => |ε| * (|B| * (|C| + |M| + 1))) (𝓝 0) (𝓝 0) :=
    (continuous_abs.mul continuous_const).tendsto' 0 0 (by simp)
  filter_upwards [h0.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
  have hεθ : ∀ t (c : ℝ), |c| ≤ |C| + |M| + 1 → |ε * θ t| * |c| ≤ 1 / 2 := fun t c hc => by
    rw [abs_mul, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul ((hB t).trans (le_abs_self B)) hc (abs_nonneg _) (abs_nonneg _))
      (abs_nonneg _)) hε.le
  set v : ℂ × ℝ → ℂ := fun q => (ε * θ q.2) • w q.1
  have hv : ContDiff ℝ ∞ v :=
    (contDiff_const.mul (hθ.comp contDiff_snd)).smul (hw.comp contDiff_fst)
  have hvd : ∀ q a, fderiv ℝ v q (a, 0) = (ε * θ q.2) • fderiv ℝ w q.1 a := fun q a => by
    have h : HasFDerivAt v ((ε * θ q.2) • (fderiv ℝ w q.1).comp (.fst ℝ ℂ ℝ) +
        ((ε • fderiv ℝ θ q.2).comp (.snd ℝ ℂ ℝ)).smulRight (w q.1)) q :=
      (((hθ.differentiable (by simp) q.2).hasFDerivAt.const_mul ε).comp q hasFDerivAt_snd).smul
        ((hw.differentiable (by simp) q.1).hasFDerivAt.comp q hasFDerivAt_fst)
    rw [h.fderiv]
    simp
  have hsmall : ∀ q a, ‖fderiv ℝ v q (a, 0)‖ ≤ 1 / 2 * ‖a‖ := fun q a => by
    rw [hvd, norm_smul, Real.norm_eq_abs]
    have h1 : ‖fderiv ℝ w q.1 a‖ ≤ |C| * ‖a‖ := ((fderiv ℝ w q.1).le_opNorm a).trans
      (mul_le_mul_of_nonneg_right ((hC _).trans (le_abs_self C)) (norm_nonneg _))
    have h2 := hεθ q.2 |C| (by rw [abs_abs]; linarith [abs_nonneg M])
    rw [abs_abs] at h2
    calc |ε * θ q.2| * ‖fderiv ℝ w q.1 a‖ ≤ |ε * θ q.2| * (|C| * ‖a‖) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |ε * θ q.2| * |C| * ‖a‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_horizontal hv hsmall
  have hΦ' : ∀ q, Φ q = ((1 + ε * θ q.2 * χ q.1) • q.1, q.2) := fun q => by
    rw [hΦ]
    refine Prod.ext ?_ rfl
    simp only [v, w, smul_smul, add_smul, one_smul]
  have hone : ∀ y t, |ε * θ t * χ y| < 1 := fun y t => by
    rw [abs_mul]
    have := hεθ t (χ y) (by
      have := (Real.norm_eq_abs (χ y)).symm.le.trans ((hM y).trans (le_abs_self M))
      linarith [abs_nonneg C])
    linarith
  refine ⟨Φ, hΦ', hone, fun y t => ?_⟩
  set D := 1 + ε * θ t * χ y + ε * θ t * fderiv ℝ χ y y with hD
  have hwy : fderiv ℝ w y y = (χ y + fderiv ℝ χ y y) • y := by
    have h : HasFDerivAt w (χ y • ContinuousLinearMap.id ℝ ℂ + (fderiv ℝ χ y).smulRight y) y :=
      (hχ.differentiable (by simp) y).hasFDerivAt.smul (hasFDerivAt_id y)
    rw [h.fderiv]
    simp [add_smul]
  have hD0 : 0 < D := by
    rcases eq_or_ne y 0 with rfl | hy
    · have := abs_lt.1 (hone 0 t)
      rw [hD]
      simp only [map_zero, mul_zero, add_zero]
      linarith
    · have h := hsmall (y, t) y
      rw [hvd] at h
      simp only [hwy, norm_smul, Real.norm_eq_abs] at h
      rw [← mul_assoc] at h
      have h' := le_of_mul_le_mul_right h (norm_pos_iff.2 hy)
      rw [← abs_mul, abs_le] at h'
      rw [hD]
      nlinarith
  refine ⟨hD0, ?_⟩
  set c := -(ε * deriv θ t * χ y) / D
  have hd : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm (Φ (y, t))) (Φ (y, t)) :=
    (Φ.symm.contDiff.differentiable (by simp) _).hasFDerivAt
  have hid : (fderiv ℝ Φ.symm (Φ (y, t))).comp (fderiv ℝ Φ (y, t)) = .id ℝ _ :=
    (hd.comp (y, t) (Φ.contDiff.differentiable (by simp) _).hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq (Eventually.of_forall Φ.symm_apply_apply))
  have hfwd : fderiv ℝ Φ (y, t) (c • y, 1) = ((0 : ℂ), (1 : ℝ)) := by
    -- along the line through the point in that direction
    have hl : HasDerivAt (fun r : ℝ => (y + r • (c • y), t + r)) (c • y, (1 : ℝ)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (c • y)).const_add y).prodMk
        ((hasDerivAt_id (0 : ℝ)).const_add t)
    have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (y, t)) (y + (0 : ℝ) • (c • y), t + 0) := by
      simpa using (Φ.contDiff.differentiable (by simp) (y, t)).hasFDerivAt
    have h1 := hΦd.comp_hasDerivAt (f := fun r : ℝ => (y + r • (c • y), t + r)) (0 : ℝ) hl
    have hline : HasDerivAt (fun r : ℝ => y + r • (c • y)) (c • y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (c • y)).const_add y
    have hθd : HasDerivAt (fun r : ℝ => θ (t + r)) (deriv θ t) 0 := by
      have := (hθ.differentiable (by simp) t).hasDerivAt
      exact (by simpa using this : HasDerivAt θ (deriv θ t) (t + 0)).comp_const_add t 0
    have hwl : HasDerivAt (fun r : ℝ => w (y + r • (c • y))) (fderiv ℝ w y (c • y)) 0 := by
      have : HasFDerivAt w (fderiv ℝ w y) (y + (0 : ℝ) • (c • y)) := by
        simpa using (hw.differentiable (by simp) y).hasFDerivAt
      exact this.comp_hasDerivAt (f := fun r : ℝ => y + r • (c • y)) (0 : ℝ) hline
    have h2 : HasDerivAt (fun r : ℝ => (y + r • (c • y) + (ε * θ (t + r)) • w (y + r • (c • y)),
        t + r)) ((c • y + ((ε * θ (t + 0)) • fderiv ℝ w y (c • y) +
          (ε * deriv θ t) • w (y + (0 : ℝ) • (c • y)))), (1 : ℝ)) 0 :=
      (hline.add ((hθd.const_mul ε).smul hwl)).prodMk
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_add t)
    have h3 : (Φ ∘ fun r : ℝ => (y + r • (c • y), t + r)) =
        fun r : ℝ => (y + r • (c • y) + (ε * θ (t + r)) • w (y + r • (c • y)), t + r) :=
      funext fun r => hΦ _
    rw [h3] at h1
    rw [h1.unique h2, add_zero, zero_smul, add_zero, map_smul, hwy]
    refine Prod.ext ?_ rfl
    show c • y + ((ε * θ t) • c • (χ y + fderiv ℝ χ y y) • y + (ε * deriv θ t) • χ y • y) = 0
    simp only [smul_smul, ← add_smul]
    rw [show c + (ε * θ t * (c * (χ y + fderiv ℝ χ y y)) + ε * deriv θ t * χ y) =
      c * D + ε * deriv θ t * χ y by rw [hD]; ring, div_mul_cancel₀ _ hD0.ne']
    simp
  have := DFunLike.congr_fun hid (c • y, 1)
  rwa [ContinuousLinearMap.comp_apply, hfwd] at this

end Canon.Alexander

end
