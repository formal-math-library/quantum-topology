/-
Solutions of adjoint equations along curves from solutions up to a set of errors.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.DualCover
import Canon.Lemmas.SeibergWitten.VortexSurface.DualSolvable

/-!
# Solvable adjoint equations from nearly solvable ones

The adjoint of the linearised equation of a holomorphic curve can be solved up to a combination of
finitely many normal fields and a small error if this is so up to a set of normal fields, and for
these fields.

## Main results

* `SeibergWitten.VortexSurface.IsNearlyDualSolvable.isDualSolvable`
* `SeibergWitten.VortexSurface.IsNearlyDualSolvable.isDualSolvable_of_eq_zero`: nothing is left
  over.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

section Errors

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
    ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))

include hn hn1 hv hvl hv1 hσ hd hc

/-- A spinor of length zero on the curve has no products. -/
private theorem curveIntegral_inner_eq_zero {Z : Set (ℝ × Y)} (hZ : IsClosed Z) (hZΩ : Z ⊆ Ω)
    {g η : ℝ → Y → ℍ[ℝ]} (hg : IsCompactPath g) (hη : IsCompactPath η)
    (hgZ : ∀ t y, σ t y = 0 → g t y ≠ 0 → (t, y) ∈ Z)
    (hηZ : ∀ t y, σ t y = 0 → η t y ≠ 0 → (t, y) ∈ Z)
    (h0 : curveIntegral e σ foot (fun t y => ‖g t y‖ ^ 2) = 0) :
    curveIntegral e σ foot (fun t y => ⟪g t y, η t y⟫) = 0 := by
  have h1 := isCurveFunction_inner hZ hZΩ hg.1 hg fun t y h0 hy =>
    .inl (not_imp_comm.1 (hgZ t y h0) hy)
  have h2 := isCurveFunction_inner hZ hZΩ hg.1 hη fun t y h0 hy =>
    .inl (not_imp_comm.1 (hgZ t y h0) hy)
  have h3 := isCurveFunction_inner hZ hZΩ hη.1 hη fun t y h0 hy =>
    .inl (not_imp_comm.1 (hηZ t y h0) hy)
  simp only [real_inner_self_eq_norm_sq] at h1 h3
  set A := curveIntegral e σ foot fun t y => ⟪g t y, η t y⟫
  set J := curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2
  have key (r : ℝ) : 2 * r * A ≤ J := by
    have h4 := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc h1 h2 (-r ^ 2) (2 * r)
      fun _ _ _ => rfl
    rw [h0, mul_zero, zero_add] at h4
    refine h4.ge.trans (curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc (h1.of_eq_zero h2
      ((h1.1.const_mul _).add (h2.1.const_mul _)) fun t y h h' => ?_) h3 fun t y _ => ?_)
    · rw [h, h', mul_zero, mul_zero, add_zero]
    · have h5 : 0 ≤ ‖r • g t y - η t y‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, mul_pow, Real.norm_eq_abs,
        sq_abs] at h5
      linarith
  by_contra hA
  have h5 := key ((J + 1) / (2 * A))
  have h6 : 2 * ((J + 1) / (2 * A)) * A = J + 1 := by field_simp
  linarith

/-- **Solutions of the adjoint equation** from solutions up to a set of errors. -/
theorem IsNearlyDualSolvable.isDualSolvable {Z₀ Z Z' : Set (ℝ × Y)}
    (hZ₀ : IsClosed Z₀ ∧ Z₀ ⊆ interior Ω) (hZ : IsClosed Z ∧ Z ⊆ interior Ω)
    (hZ' : IsClosed Z' ∧ Z' ⊆ interior Ω) {K K' δ δ' : ℝ} (hK : 0 ≤ K ∧ 0 ≤ K' ∧ 0 ≤ δ ∧ 0 ≤ δ')
    {m : ℕ} {q : Fin m → ℝ → Y → ℍ[ℝ]} (hq : ∀ i, Continuous fun p : ℝ × Y => q i p.1 p.2)
    {S : Set (ℝ → Y → ℍ[ℝ])} (h : IsNearlyDualSolvable he u v σ P B d foot
      (curveRegion σ d foot Z₀) (curveRegion σ d foot Z) (curveRegion σ d foot Z') K δ S)
    (hS : ∀ s ∈ S, IsTestField univ s ∧ (∀ t y, σ t y = 0 → s t y ≠ 0 → (t, y) ∈ Z') ∧
      ∃ (w : ℝ → Y → ℍ[ℝ]) (a : Fin m → ℝ), IsTestField univ w ∧
        IsTestField (curveRegion σ d foot Z') (spread σ d foot w) ∧ IsConormal he u v σ w ∧
        ∑ i, a i ^ 2 + curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤ K' ^ 2 ∧
        IsDualValue he u v σ P B d foot (curveRegion σ d foot Z₀) w
          (fun t y => s t y - ∑ i, a i • q i t y) δ') :
    IsDualSolvable he u v σ P B d foot q (curveRegion σ d foot Z₀) (curveRegion σ d foot Z)
      (curveRegion σ d foot Z') (K + K') (δ + δ') := by
  intro g hg hgs hgv
  have hgZ (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : g t y ≠ 0) : (t, y) ∈ Z :=
    mem_of_isTestField_spread hd hgs h0 hy
  set I := curveIntegral e σ foot fun t y => ‖g t y‖ ^ 2 with hI
  have hI0 : 0 ≤ I := hg.isCompactPath.curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hZ.1
    (hZ.2.trans interior_subset) hgZ
  have hIc : √I ^ 2 = I := Real.sq_sqrt hI0
  have hc0 : 0 ≤ √I := Real.sqrt_nonneg I
  set c := √I
  have hsm (c : ℝ) (f : ℝ → Y → ℍ[ℝ]) : spread σ d foot (fun t y => c • f t y) =
      fun t y => c • spread σ d foot f t y := funext fun t => funext fun y => smul_comm _ _ _
  have hss (f g : ℝ → Y → ℍ[ℝ]) : spread σ d foot (fun t y => f t y - g t y) =
      fun t y => spread σ d foot f t y - spread σ d foot g t y :=
    funext fun t => funext fun y => smul_sub _ _ _
  -- the solution up to an element of `S`
  obtain ⟨s, hs, w, h1, h2, h3, h4, h5⟩ := h (fun t y => c⁻¹ • g t y) (hg.smul _)
    (hsm _ g ▸ hgs.smul _) (fun t y => by rw [mul_smul_comm, hgv, smul_mul_assoc]) (by
      rw [curveIntegral_norm_smul_sq hn hn1 hv hvl hv1 hσ hd hc hZ.1 (hZ.2.trans interior_subset)
        hg.isCompactPath hgZ, ← hI, ← hIc, ← mul_pow]
      exact pow_le_one₀ (by positivity) inv_mul_le_one)
  obtain ⟨hs1, hs2, w₁, a, h1', h2', h3', h4', h5'⟩ := hS s hs
  refine ⟨fun t y => c • (w t y - w₁ t y), fun i => -(c * a i), (h1.sub h1').smul c, ?_,
    fun t y h0 b b' hb hb' => ?_, ?_, fun η w' e1 e2 e3 e4 e5 => ?_⟩
  · rw [hsm c fun t y => w t y - w₁ t y, hss]
    exact (h2.sub h2').smul c
  · rw [real_inner_smul_left, inner_sub_left, h3 t y h0 b b' hb hb', h3' t y h0 b b' hb hb',
      sub_zero, mul_zero]
  · have hwZ (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : w t y - w₁ t y ≠ 0) : (t, y) ∈ Z' := by
      by_contra hZ
      exact hy (by rw [not_imp_comm.1 (mem_of_isTestField_spread hd h2 h0) hZ,
        not_imp_comm.1 (mem_of_isTestField_spread hd h2' h0) hZ, sub_zero])
    have h6 := sqrt_curveIntegral_le_add hn hn1 hv hvl hv1 hσ hd hc hZ'.1
      (hZ'.2.trans interior_subset) h1.isCompactPath h1'.isCompactPath (h1.sub h1').isCompactPath
      (fun t y => mem_of_isTestField_spread hd h2) (fun t y => mem_of_isTestField_spread hd h2')
      fun t y _ => norm_sub_le _ _
    rw [curveIntegral_norm_smul_sq hn hn1 hv hvl hv1 hσ hd hc hZ'.1 (hZ'.2.trans interior_subset)
      (h1.sub h1').isCompactPath hwZ, hIc]
    have h7 := Real.sqrt_le_iff.2 ⟨hK.1, h4⟩
    have h8 := h1'.isCompactPath.curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hZ'.1
      (hZ'.2.trans interior_subset) fun t y => mem_of_isTestField_spread hd h2'
    have h9 := (h1.sub h1').isCompactPath.curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc
      hZ'.1 (hZ'.2.trans interior_subset) hwZ
    have h10 : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h11 := Real.sqrt_le_iff.2 ⟨hK.2.1, (le_add_of_nonneg_left h10).trans h4'⟩
    have h12 : ∑ i, (-(c * a i)) ^ 2 = I * ∑ i, a i ^ 2 := by
      rw [Finset.mul_sum, ← hIc]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h12, ← mul_add, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hI0
    have h13 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h6.trans (add_le_add_left h7 _)) 2
    rw [Real.sq_sqrt h9, add_sq, Real.sq_sqrt h8] at h13
    linarith [mul_le_mul_of_nonneg_left h11 hK.1]
  · have hZ₁ : IsClosed (Z₀ ∪ Z') := hZ₀.1.union hZ'.1
    have hZ₁Ω : Z₀ ∪ Z' ⊆ Ω := (union_subset hZ₀.2 hZ'.2).trans interior_subset
    have hf {x w : ℝ → Y → ℍ[ℝ]} (hx : Continuous fun p : ℝ × Y => x p.1 p.2)
        (hw : IsTestField univ w)
        (hws : IsTestField (curveRegion σ d foot Z') (spread σ d foot w)) :
        IsCurveFunction σ Ω fun t y => ⟪x t y, η t y⟫ - ⟪w t y, w' t y⟫ :=
      isCurveFunction_inner_sub hZ₁ hZ₁Ω hx e1.isCompactPath hw.1.continuous e4.isCompactPath
        fun t y h0 hy => ⟨.inr (not_imp_comm.1 (mem_of_isTestField_spread hd e2 h0)
          fun h => hy (.inl h)), not_imp_comm.1 (mem_of_isTestField_spread hd hws h0)
            fun h => hy (.inr h)⟩
    have hJ := e1.isCompactPath.curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ hd hc hZ₀.1
      (hZ₀.2.trans interior_subset) fun t y => mem_of_isTestField_spread hd e2
    rcases eq_or_ne c 0 with h0 | h0
    · have h6 := curveIntegral_inner_eq_zero hn hn1 hv hvl hv1 hσ hd hc (hZ.1.union hZ₀.1)
        ((union_subset hZ.2 hZ₀.2).trans interior_subset) hg.isCompactPath e1.isCompactPath
        (fun t y h0 hy => .inl (hgZ t y h0 hy))
        (fun t y h0 hy => .inr (mem_of_isTestField_spread hd e2 h0 hy))
        (by rw [← hI, ← hIc, h0, zero_pow two_ne_zero])
      simp only [h0, zero_mul, neg_zero, zero_smul, Finset.sum_const_zero, sub_zero,
        inner_zero_left, h6]
      rw [zero_pow two_ne_zero]
      positivity
    · have h6 := curveIntegral_add hn hn1 hv hvl hv1 hσ hd hc
        (hf (x := fun t y => c⁻¹ • g t y + s t y)
          ((hg.1.continuous.const_smul c⁻¹).add hs1.1.continuous) h1 h2)
        (hf (x := fun t y => s t y - ∑ i, a i • q i t y) (hs1.1.continuous.sub
          (continuous_finsetSum _ fun i _ => (hq i).const_smul (a i))) h1' h2') c (-c)
        (h := fun t y => ⟪g t y - ∑ i, -(c * a i) • q i t y, η t y⟫ -
          ⟪c • (w t y - w₁ t y), w' t y⟫) fun t y _ => ?_
      · have h7 := h5 η w' e1 e2 e3 e4 e5
        have h8 := h5' η w' e1 e2 e3 e4 e5
        have h9 := (abs_sub _ _).trans ((add_le_add h7 h8).trans_eq (add_mul _ _ _).symm)
        have h10 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h9 2) hI0
        rw [sq_abs, mul_pow, Real.sq_sqrt hJ, ← mul_assoc, mul_comm I ((δ + δ') ^ 2)] at h10
        rw [h6]
        refine le_of_eq_of_le ?_ h10
        rw [← hIc]
        ring
      · have h7 : g t y - ∑ i, -(c * a i) • q i t y =
            c • (c⁻¹ • g t y + s t y) - c • (s t y - ∑ i, a i • q i t y) := by
          simp only [smul_add, smul_inv_smul₀ h0, smul_sub, Finset.smul_sum, smul_smul, neg_smul,
            Finset.sum_neg_distrib]
          abel
        rw [h7, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          inner_sub_left (w t y)]
        ring

end Errors

/-- **Solutions of the adjoint equation** from solutions up to fields that vanish on the curve. -/
theorem IsNearlyDualSolvable.isDualSolvable_of_eq_zero (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {Z₀ Z Z' : Set (ℝ × Y)} (hZ₀ : IsClosed Z₀ ∧ Z₀ ⊆ interior Ω)
    (hZ : IsClosed Z ∧ Z ⊆ interior Ω) (hZ' : IsClosed Z' ∧ Z' ⊆ interior Ω) {K δ : ℝ}
    (hK : 0 ≤ K ∧ 0 ≤ δ) {m : ℕ} {q : Fin m → ℝ → Y → ℍ[ℝ]}
    (hq : ∀ i, Continuous fun p : ℝ × Y => q i p.1 p.2) {S : Set (ℝ → Y → ℍ[ℝ])}
    (h : IsNearlyDualSolvable he u v σ P B d foot (curveRegion σ d foot Z₀) (curveRegion σ d foot Z)
      (curveRegion σ d foot Z') K δ S)
    (h0 : ∀ s ∈ S, IsTestField univ s ∧ ∀ t y, σ t y = 0 → s t y = 0) :
    IsDualSolvable he u v σ P B d foot q (curveRegion σ d foot Z₀) (curveRegion σ d foot Z)
      (curveRegion σ d foot Z') K δ := by
  have hz0 (Ω : Set (ℝ × Y)) : IsTestField Ω fun _ _ => (0 : ℍ[ℝ]) :=
    ⟨contMDiff_const, .zero, by simp [tsupport]⟩
  have hzs (Ω : Set (ℝ × Y)) : IsTestField Ω (spread σ d foot fun _ _ => (0 : ℍ[ℝ])) := by
    convert hz0 Ω using 2
    funext y
    simp [spread]
  have hI {f : ℝ → Y → ℝ} (hf : ∀ t y, σ t y = 0 → f t y = 0) : curveIntegral e σ foot f = 0 :=
    hS.isRetraction.curveIntegral_eq_zero hf
  have h1 := h.isDualSolvable (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hZ₀ hZ hZ' (K' := 0) (δ' := 0) ⟨hK.1, le_rfl, hK.2, le_rfl⟩ hq fun s hs =>
      ⟨(h0 s hs).1, fun t y h hy => absurd ((h0 s hs).2 t y h) hy, fun _ _ => 0, 0, hz0 univ,
        hzs _, fun t y _ b b' _ _ => by simp, by simp [hI], fun η w' _ _ _ _ _ => by
          rw [hI fun t y h => by simp [(h0 s hs).2 t y h], abs_zero, zero_mul]⟩
  rwa [add_zero, add_zero] at h1

end SeibergWitten.VortexSurface
