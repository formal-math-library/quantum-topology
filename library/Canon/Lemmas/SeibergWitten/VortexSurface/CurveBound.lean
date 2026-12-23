/-
Bounds for variations near a part of a curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveAdjointCut
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting

/-!
# Bounds for variations near a curve

At thin vortices along a holomorphic curve the linearised Seiberg-Witten equations bound a variation
on a part of the curve if the linearised equation of the curve, or its adjoint, can be solved there.
We collect the form that these bounds have for both signs. The equations can be bordered: on the
right there may be combinations of given fields near the curve, and on the left there may be
products with such fields.

## Main definitions

* `SeibergWitten.VortexSurface.IsConcentrated`: fields that are concentrated on a curve.
* `SeibergWitten.VortexSurface.HasCurveBound`: variations are bounded near a part of a curve.

## Main results

* `SeibergWitten.VortexSurface.IsSolvable.hasCurveBound`: this is so for the adjoint equation, if
  the linearised equation of the curve can be solved.
* `SeibergWitten.VortexSurface.IsSolvableWith.hasCurveBound`: the adjoint equation with columns.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The fields `G i ρ` are bounded in the mean, and for large `ρ` they are concentrated on the part
`Z` of the zeros of `σ`. -/
structure IsConcentrated (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (σ : ℝ → Y → ℍ[ℝ])
    (Z : Set (ℝ × Y)) {ι : Type*} (G : ι → ℝ → ℝ → Y → SpinorPair) : Prop where
  isTestField (i : ι) (ρ : ℝ) (hρ : 1 ≤ ρ) : IsTestField univ (G i ρ)
  exists_pathMean_le : ∃ C, ∀ i ρ, 1 ≤ ρ → pathMean e (G i ρ) ≤ C
  exists_pathMean_smul_le (χ : ℝ → Y → ℝ) (hχ : HasBoundedDerivs e χ)
    (h0 : ∀ t y, (t, y) ∈ Z → σ t y = 0 → χ t y = 0) :
    ∃ C, ∀ i ρ, 1 ≤ ρ → ρ * pathMean e (fun t y => χ t y • G i ρ t y) ≤ C

/-- No fields at all are concentrated. -/
theorem IsConcentrated.of_isEmpty {σ : ℝ → Y → ℍ[ℝ]} {Z : Set (ℝ × Y)} {ι : Type*} [IsEmpty ι]
    {G : ι → ℝ → ℝ → Y → SpinorPair} : IsConcentrated e σ Z G :=
  ⟨isEmptyElim, ⟨0, isEmptyElim⟩, fun _ _ _ => ⟨0, isEmptyElim⟩⟩

/-- At the explicit fields along the zeros of `σ`, variations are bounded on the part `Z` of the
curve by the values of the linearised equations near the part `Z'`. The sign `s` is one for the
linearised equations and minus one for the adjoint. The equations are bordered by the fields `G` and
`H`. The errors have the factor `δ`, and one that tends to zero with the size of the vortices. -/
def HasCurveBound (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (κ : ℝ) (g : ℂ → ℝ)
    (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ) (foot : ℝ × Y → ℝ × Y) (s : ℝ) {ι ι' : Type*} [Fintype ι]
    [Fintype ι'] (G : ι → ℝ → ℝ → Y → SpinorPair) (H : ι' → ℝ → ℝ → Y → SpinorPair)
    (Z Z' : Set (ℝ × Y)) (K δ : ℝ) : Prop :=
  ∀ (Ω : Set (ℝ × Y)) (β f : ℝ → Y → ℝ), IsNormalSection he u v Ω σ P B →
    (∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω) →
    curveRegion σ d foot Z' ⊆ Ω → HasBoundedDerivs e β → (∀ t y, β t y ∈ Icc (0 : ℝ) 1) →
    (∀ p ∈ tsupport fun p : ℝ × Y => β p.1 p.2, σ p.1 p.2 = 0 → p ∈ Z) →
    Continuous (fun p : ℝ × Y => f p.1 p.2) → (∀ p ∈ curveRegion σ d foot Z', f p.1 p.2 = 1) →
    ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ (V : ℝ → Y → SpinorPair) (c : ι → ℝ), IsTestField Ω V →
      let L := pathHessian he u s (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) V
      pathMean e (fun t y => β t y • V t y) + ‖c‖ ≤
        K * (pathMean e (fun t y => f t y • (L t y + ∑ i, c i • G i ρ t y)) +
          ∑ i, |∫ p : ℝ × Y, ⟪H i ρ p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))|) +
        δ * (pathMean e V + ‖c‖) + C / ρ * (pathMean e V + ‖c‖ + pathMean e L)

section Concentrated

variable [CompactSpace Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {σ : ℝ → Y → ℍ[ℝ]} {Z : Set (ℝ × Y)} {ι : Type*} [Fintype ι] {G : ι → ℝ → ℝ → Y → SpinorPair}

include he

/-- Combinations of fields are bounded by their coefficients. -/
private theorem pathMean_sum_le {F : ι → ℝ → Y → SpinorPair} (hF : ∀ i, IsTestField univ (F i))
    {C : ℝ} (hC : ∀ i, pathMean e (F i) ≤ C) (c : ι → ℝ) :
    pathMean e (fun t y => ∑ i, c i • F i t y) ≤ Fintype.card ι * |C| * ‖c‖ := by
  have h1 (i : ι) : IsCompactPath fun t y => c i • F i t y :=
    (hF i).isCompactPath.of_eq_zero ((hF i).1.continuous.const_smul (c i)) fun t y h => by
      rw [h, smul_zero]
  refine (IsCompactPath.pathMean_sum_le he Finset.univ fun i _ => h1 i).trans ?_
  refine (Finset.sum_le_sum fun i _ => (?_ : _ ≤ ‖c‖ * |C|)).trans_eq ?_
  · refine (VortexSurface.pathMean_le_mul he (norm_nonneg c) (hF i) fun t y => ?_).trans
      (mul_le_mul_of_nonneg_left ((hC i).trans (le_abs_self C)) (norm_nonneg c))
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm c i) (norm_nonneg _)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

/-- Combinations of concentrated fields are bounded by their coefficients. -/
theorem IsConcentrated.exists_pathMean_sum_le (h : IsConcentrated e σ Z G) :
    ∃ C, 0 ≤ C ∧ ∀ ρ (c : ι → ℝ), 1 ≤ ρ →
      pathMean e (fun t y => ∑ i, c i • G i ρ t y) ≤ C * ‖c‖ := by
  obtain ⟨C, hC⟩ := h.exists_pathMean_le
  exact ⟨Fintype.card ι * |C|, by positivity, fun ρ c hρ =>
    pathMean_sum_le he (fun i => h.isTestField i ρ hρ) (fun i => hC i ρ hρ) c⟩

omit he [CompactSpace Y] in
/-- Combinations of concentrated fields are test fields. -/
theorem IsConcentrated.isTestField_sum (h : IsConcentrated e σ Z G) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (c : ι → ℝ) : IsTestField univ fun t y => ∑ i, c i • G i ρ t y := by
  have h1 (i : ι) : IsTestField univ fun t y => c i • G i ρ t y :=
    (h.isTestField i ρ hρ).of_eq_zero ((contDiff_const_smul (c i)).comp_contMDiff
      (h.isTestField i ρ hρ).1) fun t y h => by rw [h, smul_zero]
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ℝ × Y => ∑ i, c i • G i ρ p.1 p.2 :=
    contMDiff_finsetSum fun i _ => (h1 i).1
  exact ⟨h2, (IsCompactPath.sum Finset.univ fun i _ => (h1 i).isCompactPath).2, subset_univ _⟩

/-- Concentrated fields hardly change under cut-offs that are one on the curve. -/
theorem IsConcentrated.exists_cutoff_le (h : IsConcentrated e σ Z G) {χ : ℝ → Y → ℝ}
    (hχ : HasBoundedDerivs e χ) (h1 : ∀ t y, (t, y) ∈ Z → σ t y = 0 → χ t y = 1) :
    ∃ C, 0 ≤ C ∧ ∀ ρ, 1 ≤ ρ →
      (∀ c : ι → ℝ, ρ * pathMean e (fun t y => (1 - χ t y) • ∑ i, c i • G i ρ t y) ≤ C * ‖c‖) ∧
      ∀ U : ℝ → Y → SpinorPair, IsTestField univ U →
        ∑ i, |∫ p : ℝ × Y, ⟪G i ρ p.1 p.2, χ p.1 p.2 • U p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
          ∑ i, |∫ p : ℝ × Y, ⟪G i ρ p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))| +
            C / ρ * pathMean e U := by
  obtain ⟨C, hC⟩ := h.exists_pathMean_smul_le (fun t y => 1 - χ t y)
    (hχ.comp he (contDiff_const.sub contDiff_id)) fun t y h2 h3 => by rw [h1 t y h2 h3, sub_self]
  refine ⟨Fintype.card ι * |C|, by positivity, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h2 (i : ι) : IsTestField univ fun t y => (1 - χ t y) • G i ρ t y :=
    (h.isTestField i ρ hρ).of_eq_zero ((contMDiff_const.sub hχ.contMDiff).smul
      (h.isTestField i ρ hρ).1) fun t y h => by rw [h, smul_zero]
  have h3 (i : ι) : pathMean e (fun t y => (1 - χ t y) • G i ρ t y) ≤ |C| / ρ := by
    rw [le_div_iff₀' hρ0]
    exact (hC i ρ hρ).trans (le_abs_self C)
  refine ⟨fun c => ?_, fun U hU => ?_⟩
  · have h4 := pathMean_sum_le he h2 h3 c
    rw [abs_of_nonneg (by positivity : 0 ≤ |C| / ρ)] at h4
    simp only [Finset.smul_sum, smul_comm (1 - χ _ _)]
    refine (mul_le_mul_of_nonneg_left h4 hρ0.le).trans_eq ?_
    field_simp
  · have h4 (i : ι) : |∫ p : ℝ × Y, ⟪G i ρ p.1 p.2, χ p.1 p.2 • U p.1 p.2⟫
        ∂(volume.prod (frameVolume e))| ≤
          |∫ p : ℝ × Y, ⟪G i ρ p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))| +
            |C| / ρ * pathMean e U := by
      have h5 := (h2 i).isCompactPath.abs_integral_inner_le he hU.isCompactPath
      have h6 : ∫ p : ℝ × Y, ⟪G i ρ p.1 p.2, χ p.1 p.2 • U p.1 p.2⟫
          ∂(volume.prod (frameVolume e)) =
            (∫ p : ℝ × Y, ⟪G i ρ p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))) -
              ∫ p : ℝ × Y, ⟪(1 - χ p.1 p.2) • G i ρ p.1 p.2, U p.1 p.2⟫
                ∂(volume.prod (frameVolume e)) := by
        rw [← integral_sub ((h.isTestField i ρ hρ).isCompactPath.integrable_inner he
          hU.isCompactPath) ((h2 i).isCompactPath.integrable_inner he hU.isCompactPath)]
        refine integral_congr_ae (.of_forall fun p => ?_)
        simp only [real_inner_smul_left, real_inner_smul_right]
        ring
      rw [h6]
      exact (abs_sub _ _).trans (add_le_add_right (h5.trans (mul_le_mul_of_nonneg_right (h3 i)
        (pathMean_nonneg U))) _)
    refine (Finset.sum_le_sum fun i _ => h4 i).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

end Concentrated

variable [T2Space Y] [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {κ d : ℝ} {g : ℂ → ℝ}
  {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- A bound for a vector and coefficients, if the coefficients have a small factor on the right. -/
private theorem add_norm_le_of_sqrt_le {m : ℕ} (c : Fin m → ℝ) {x y r δ : ℝ} (hx : 0 ≤ x)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (h : √(y ^ 2 + ∑ i, c i ^ 2) ≤
      r + δ * √(x ^ 2 + ∑ i, c i ^ 2)) : y + ‖c‖ ≤ 2 * (r + δ * x) := by
  have h1 : ‖c‖ ≤ √(∑ i, c i ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    Real.abs_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (c i)) (Finset.mem_univ i))
  obtain ⟨b, hb, hb2⟩ : ∃ b, 0 ≤ b ∧ ∑ i, c i ^ 2 = b ^ 2 :=
    ⟨_, Real.sqrt_nonneg _, (Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (c i))).symm⟩
  rw [hb2, Real.sqrt_sq hb] at h1
  rw [hb2] at h
  have h2 : √(x ^ 2 + b ^ 2) ≤ x + b :=
    Real.sqrt_le_iff.2 ⟨add_nonneg hx hb, by linarith [mul_nonneg hx hb]⟩
  have h3 : b ≤ √(y ^ 2 + b ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg y])
  have h4 : y + b ≤ 3 / 2 * √(y ^ 2 + b ^ 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg (y - b), sq_nonneg y, sq_nonneg b]
  have h5 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h3 x)) hδ
  linarith [mul_le_mul_of_nonneg_right hδ1 (Real.sqrt_nonneg (y ^ 2 + b ^ 2))]

/-- **The adjoint equation bounds variations** where the linearised equation of the curve can be
solved. -/
theorem IsSolvable.hasCurveBound (hS : IsCurveSetting he u v Ω σ P B d foot R) (hg : IsProfile κ g)
    (hκ : 0 < κ) {Z Z' : Set (ℝ × Y)} {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (h : IsSolvable he u v σ P B d foot (curveRegion σ d foot Z) (curveRegion σ d foot Z') K δ)
    {ι ι' : Type*} [Fintype ι] [IsEmpty ι] [Fintype ι'] [IsEmpty ι']
    {G : ι → ℝ → ℝ → Y → SpinorPair} {H : ι' → ℝ → ℝ → Y → SpinorPair} :
    HasCurveBound he u v κ g σ P B d foot (-1) G H Z Z' K δ := by
  intro Ω' β f hσ hΩ hΩ' hβ hβ01 hβZ hf hf1
  choose D hD using fun k => hβ.exists_norm_le [k]
  obtain ⟨D', hD'⟩ := Finite.exists_le D
  have h' : IsSolvableWith he u v σ P B d foot (fun i : Fin 0 => i.elim0) (curveRegion σ d foot Z)
      (curveRegion σ d foot Z') K δ := fun w c hw hwZ hwc => by simpa using h w hw hwZ hwc
  obtain ⟨C, ρ₀, h1⟩ := h'.exists_sqrt_le hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hσ hg hκ hS.isRetraction hS.exists_norm_le hΩ
    hΩ' (fun i => i.elim0) hK hδ hβ.contMDiff hβ01 ⟨D', fun t y k => (hD k t y).trans (hD' k)⟩
    (fun p hp hpβ hp' => hβZ _ hpβ (hS.isRetraction.eq_zero p hp)) hf hf1
  refine ⟨C, ρ₀, fun ρ hρ V c hV => ?_⟩
  have h2 : ‖c‖ = 0 := by rw [Subsingleton.elim c 0, norm_zero]
  have h3 := h1 ρ hρ V 0 hV
  simp only [norm_zero] at h3
  simpa [h2, Real.sqrt_sq (pathMean_nonneg _)] using h3

/-- **The adjoint equation with columns** bounds variations along the curve, if the linearised
equation of the curve can be solved with given products with the fields `q i`. -/
theorem IsSolvableWith.hasCurveBound (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {Z Z' : Set (ℝ × Y)} {m : ℕ} {q : Fin m → ℝ → Y → ℍ[ℝ]} (hq : ∀ i, IsTestField univ (q i) ∧
      (∀ t y, imQ (v t y) * q i t y = q i t y * imQ (direction he u y)) ∧
      ∀ t y, σ t y = 0 → q i t y ≠ 0 → (t, y) ∈ Z') (hg : IsProfile κ g) (hκ : 0 < κ)
    {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (h : IsSolvableWith he u v σ P B d foot q (curveRegion σ d foot Z) (curveRegion σ d foot Z')
      K δ) {ι' : Type*} [Fintype ι'] [IsEmpty ι'] {H : ι' → ℝ → ℝ → Y → SpinorPair} :
    HasCurveBound he u v κ g σ P B d foot (-1) (fun i ρ => unitMode he u v κ g σ d foot (q i) ρ) H
      Z Z' (2 * K) (2 * δ) := by
  intro Ω' β f hσ hΩ hΩ' hβ hβ01 hβZ hf hf1
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hd := hS.isRetraction
  choose D hD using fun k => hβ.exists_norm_le [k]
  obtain ⟨D', hD'⟩ := Finite.exists_le D
  have hqΩ (i : Fin m) : IsTestField (closure Ω') (spread σ d foot (q i)) := by
    obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap hS.exists_norm_le
    have h0 (p : ℝ × Y) (hp : p ∈ closure {p : ℝ × Y | σ p.1 p.2 = 0 ∧ q i p.1 p.2 ≠ 0}) :
        σ p.1 p.2 = 0 ∧ p ∈ closure Ω' :=
      ⟨closure_minimal (t := {p : ℝ × Y | σ p.1 p.2 = 0}) (fun p hp => hp.1)
        (isClosed_eq hσ.contMDiff.continuous continuous_const) hp, closure_mono (fun p hp => hΩ'
          fun _ => (hd.eq_self p (And.left hp)).symm ▸ (hq i).2.2 _ _ (And.left hp) hp.2) hp⟩
    have h1 := isTestField_spread (Ω := univ) hσ.contMDiff hσ.imQ_mul hn hn1 hS.contMDiff
      hS.dotProduct_self hd hC0 hC (hq i).1.1
      ((hq i).1.2.1.isCompact.of_isClosed_subset isClosed_closure (closure_mono fun p hp => hp.2))
      (fun p hp => (hσ.closure hn hn1 hS.contMDiff hS.dotProduct_self).mem_regularSet hn1
        hS.dotProduct_self (h0 p hp).2 (h0 p hp).1)
      (fun t y h hy => subset_closure ⟨h, hy⟩) fun _ _ _ => mem_univ _
    refine ⟨h1.1, h1.2.1, closure_mono fun p hp => hΩ' fun hpd => ?_⟩
    refine (hq i).2.2 _ _ (hd.eq_zero p hpd) fun h => hp ?_
    simp only [spread, h, smul_zero]
  obtain ⟨C, ρ₀, h1⟩ := h.exists_sqrt_le hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hσ hg hκ hd hS.exists_norm_le hΩ hΩ'
    (fun i => ⟨(hq i).1, hqΩ i, (hq i).2.1⟩) hK hδ hβ.contMDiff hβ01
    ⟨D', fun t y k => (hD k t y).trans (hD' k)⟩
    (fun p hp hpβ hp' => hβZ _ hpβ (hd.eq_zero p hp)) hf hf1
  refine ⟨2 * C, ρ₀, fun ρ hρ V c hV => ?_⟩
  intro L
  have h2 := add_norm_le_of_sqrt_le c (pathMean_nonneg (e := e) V) hδ hδ1
    ((h1 ρ hρ V c hV).trans_eq (add_right_comm _ _ _))
  rw [Fintype.sum_empty, add_zero, mul_div_assoc]
  linarith [mul_nonneg hδ (norm_nonneg c)]

end SeibergWitten.VortexSurface
