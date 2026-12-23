/-
Derivatives of small functions on the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedFields
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv

/-!
# Derivatives of small functions

A function with bounded derivatives that is at most `ε` at the distance `s` of a point has a
derivative of size `ε / s + s ^ 2` there: compare its values on both sides of the point.

## Main result

* `SeibergWitten.VortexSurface.HasBoundedDerivs.exists_norm_pathDeriv_le`
-/

open Manifold Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The difference of the values on both sides of a point is given by the derivative there, up to a
term of third order. -/
private theorem norm_sub_sub_smul_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f f₁ f₂ f₃ : ℝ → W} (h1 : ∀ t, HasDerivAt f (f₁ t) t) (h2 : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (h3 : ∀ t, HasDerivAt f₂ (f₃ t) t) {K s : ℝ} (hK : ∀ t, ‖f₃ t‖ ≤ K) (hs : 0 ≤ s) :
    ‖f s - f (-s) - (2 * s) • f₁ 0‖ ≤ 2 * K * s ^ 3 := by
  have hK0 := (norm_nonneg _).trans (hK 0)
  have hn {g g' : ℝ → W} (h : ∀ t, HasDerivAt g (g' t) t) (t : ℝ) :
      HasDerivAt (fun t => g (-t)) (-g' (-t)) t := by
    have h4 := (h (-t)).scomp t (hasDerivAt_neg t)
    rwa [neg_one_smul] at h4
  have h0 : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs⟩
  have h4 (t : ℝ) (ht : t ∈ Icc 0 s) : ‖f₂ t - f₂ (-t)‖ ≤ 2 * K * s := by
    refine (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ =>
      (h3 t).hasDerivWithinAt) (fun t _ => hK t) (mem_univ (-t)) (mem_univ t)).trans ?_
    rw [Real.norm_of_nonneg (by linarith [ht.1])]
    nlinarith [ht.2]
  have h5 (t : ℝ) (ht : t ∈ Icc 0 s) : ‖f₁ t + f₁ (-t) - (2 : ℝ) • f₁ 0‖ ≤ 2 * K * s * s := by
    have h6 := (convex_Icc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => f₁ t + f₁ (-t)) (fun t _ => ((h2 t).add (hn h2 t)).hasDerivWithinAt)
      (C := 2 * K * s) (fun t ht => by simpa [sub_eq_add_neg] using h4 t ht) h0 ht
    simp only [neg_zero, ← two_smul ℝ (f₁ 0), sub_zero] at h6
    refine h6.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Real.norm_of_nonneg ht.1]
    exact ht.2
  have h6 := (convex_Icc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => f t - f (-t) - (2 * t) • f₁ 0) (fun t _ => (((h1 t).sub (hn h1 t)).sub
      (((hasDerivAt_id t).const_mul 2).smul_const (f₁ 0))).hasDerivWithinAt)
    (C := 2 * K * s * s) (fun t ht => by simpa using h5 t ht) h0 ⟨hs, le_rfl⟩
  simp only [neg_zero, sub_self, mul_zero, zero_smul, sub_zero, Real.norm_of_nonneg hs] at h6
  exact h6.trans_eq (by ring)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

include he in
/-- The curves whose velocity has constant components in the frame. -/
private theorem exists_isMIntegralCurve [T2Space Y] [CompactSpace Y] (h : ℍ[ℝ]) (p : ℝ × Y) :
    ∃ γ : ℝ → ℝ × Y, γ 0 = p ∧ (∀ s, (γ s).1 = p.1 + s * h.re) ∧
      IsMIntegralCurve (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) γ fun q => tangentVector e q h := by
  have h1 (k : Fin 3) := contMDiffOn_univ.1 (he.contMDiffOn k)
  obtain ⟨β, hβ0, hβ⟩ := exists_isMIntegralCurve_of_compactSpace (I := 𝓡 3)
    (v := fun y => h.imI • e 0 y + h.imJ • e 1 y + h.imK • e 2 y)
    (((((h1 0).const_smul_section (a := h.imI)).add_section
      ((h1 1).const_smul_section (a := h.imJ))).add_section
        ((h1 2).const_smul_section (a := h.imK))).of_le (by simp)) p.2
  refine ⟨fun s => (p.1 + s * h.re, β s), by simp [hβ0], fun s => rfl, fun s => ?_⟩
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => p.1 + s * h.re) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight h.re) := by
    refine hasMFDerivAt_iff_hasFDerivAt.2 ?_
    have h3 := (((hasDerivAt_id s).mul_const h.re).const_add p.1).hasFDerivAt
    rw [one_mul] at h3
    exact h3
  exact h2.prodMk (hβ s)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative of a function along such a curve. -/
private theorem hasDerivAt_comp {h : ℍ[ℝ]} {γ : ℝ → ℝ × Y}
    (hγ : IsMIntegralCurve (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) γ fun q => tangentVector e q h)
    {f : ℝ → Y → W} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => f p.1 p.2)
    (s : ℝ) : HasDerivAt (fun s => f (γ s).1 (γ s).2) (pathDeriv e f (γ s).1 (γ s).2 h) s := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] W,
      HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun q : ℝ × Y => f q.1 q.2) (γ s) L :=
    ⟨_, (hf.mdifferentiableAt (by simp)).hasMFDerivAt⟩
  let v : ℝ × EuclideanSpace ℝ (Fin 3) := tangentVector e (γ s) h
  have h1 : HasFDerivAt (fun s => f (γ s).1 (γ s).2) (L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) s :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hL.comp s (hγ s))
  rw [pathDeriv_eq_mfderiv hL]
  exact h1.hasDerivAt.congr_deriv (congrArg L (one_smul ℝ v))

include he in
/-- **The derivatives of small functions**: if `f` is at most `ε` at the distance `s` of a point, as
measured by the time and a function `G`, then its derivative there has the size `ε / s + s ^ 2`. -/
theorem HasBoundedDerivs.exists_norm_pathDeriv_le [T2Space Y] [CompactSpace Y] {f : ℝ → Y → W}
    {G : ℝ → Y → V} (hf : HasBoundedDerivs e f) (hG : HasBoundedDerivs e G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ × Y) (s ε : ℝ), 0 < s →
      (∀ q : ℝ × Y, |q.1 - p.1| ≤ s → ‖G q.1 q.2 - G p.1 p.2‖ ≤ C * s → ‖f q.1 q.2‖ ≤ ε) →
        ∀ h : ℍ[ℝ], ‖VortexSurface.pathDeriv e f p.1 p.2 h‖ ≤ C * (ε / s + s ^ 2) * ‖h‖ := by
  choose K hK using fun k : Fin 4 => hf.exists_norm_le [k, k, k]
  choose M hM using fun k : Fin 4 => hG.exists_norm_le [k]
  have h1 (K : Fin 4 → ℝ) (k : Fin 4) : K k ≤ ∑ k, |K k| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |K k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  have hK0 : 0 ≤ ∑ k, |K k| := by positivity
  have hM0 : 0 ≤ ∑ k, |M k| := by positivity
  refine ⟨4 * (1 + ∑ k, |K k|) + ∑ k, |M k|, by positivity, fun p s ε hs hε h => ?_⟩
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε p (by simpa using hs.le) (by
    rw [sub_self, norm_zero]
    positivity))
  refine (norm_pathDeriv_le (C := ε / s + (∑ k, |K k|) * s ^ 2) (fun k => ?_) h).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
  · obtain ⟨γ, rfl, h2, hγ⟩ := exists_isMIntegralCurve he (unit k) p
    have h3 (r : ℝ) (hr : |r| = s) : ‖f (γ r).1 (γ r).2‖ ≤ ε := by
      refine hε _ ?_ ?_
      · rw [h2, add_sub_cancel_left, abs_mul, hr]
        exact mul_le_of_le_one_right hs.le ((abs_imPart_le _ 0).2.trans_eq (norm_unit k))
      · have h4 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s _ => (hasDerivAt_comp hγ hG.contMDiff s).hasDerivWithinAt)
          (fun s _ => hM k (γ s).1 (γ s).2) (mem_univ 0) (mem_univ r)
        rw [sub_zero, Real.norm_eq_abs, hr] at h4
        refine h4.trans (mul_le_mul_of_nonneg_right ?_ hs.le)
        linarith [h1 M k]
    have h4 (l : List (Fin 4)) := hasDerivAt_comp hγ (contMDiff_pathDerivs he hf.contMDiff l)
    have h5 := norm_sub_sub_smul_le (h4 []) (h4 [k]) (h4 [k, k])
      (fun s => hK k (γ s).1 (γ s).2) hs.le
    have h6 := h3 s (abs_of_pos hs)
    have h7 := h3 (-s) (by rw [abs_neg, abs_of_pos hs])
    change ‖f (γ s).1 (γ s).2 - f (γ (-s)).1 (γ (-s)).2 -
      (2 * s) • VortexSurface.pathDeriv e f (γ 0).1 (γ 0).2 (unit k)‖ ≤ _ at h5
    set D := VortexSurface.pathDeriv e f (γ 0).1 (γ 0).2 (unit k)
    have h8 : ‖(2 * s) • D‖ ≤ 2 * ε + 2 * (∑ k, |K k|) * s ^ 3 := by
      have h9 := norm_le_norm_add_norm_sub (f (γ s).1 (γ s).2 - f (γ (-s)).1 (γ (-s)).2)
        ((2 * s) • D)
      have h10 := norm_sub_le (f (γ s).1 (γ s).2) (f (γ (-s)).1 (γ (-s)).2)
      have h11 := mul_le_mul_of_nonneg_right (h1 K k) (pow_pos hs 3).le
      linarith
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h8
    rw [div_add' _ _ _ hs.ne', le_div_iff₀ hs]
    linarith
  · have h2 : 0 ≤ ε / s := div_nonneg hε0 hs.le
    nlinarith [sq_nonneg s, mul_nonneg hK0 h2, mul_nonneg hM0 h2, mul_nonneg hM0 (sq_nonneg s)]

end SeibergWitten.VortexSurface
