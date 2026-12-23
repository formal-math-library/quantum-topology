/-
The adjoint of the linearised equation on a union of open parts of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DualCover
import Canon.Lemmas.SeibergWitten.VortexSurface.DualPart
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableParts

/-!
# The adjoint equation on a union of parts

If the adjoint of the linearised equation of a holomorphic curve can be solved on finitely many open
parts, up to finitely many normal fields, then also on their union.

## Main result

* `SeibergWitten.VortexSurface.IsDualSolvablePart.iUnion`
-/

open Filter Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set Topology
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω Z' : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The triangle inequality for pairs of a vector and a number. -/
private theorem sum_sq_add_sq_le {ι : Type*} [Fintype ι] {m : ℕ} {c : ι → Fin m → ℝ} {x K : ι → ℝ}
    {y r : ℝ} (hK : ∀ j, 0 ≤ K j) (hr : 0 ≤ r)
    (h : ∀ j, ∑ i, c j i ^ 2 + x j ^ 2 ≤ K j ^ 2 * r) (hy0 : 0 ≤ y) (hy : y ≤ ∑ j, x j) :
    ∑ i, (∑ j, c j i) ^ 2 + y ^ 2 ≤ (∑ j, K j) ^ 2 * r := by
  let z (j : ι) : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ) :=
    WithLp.toLp 2 (WithLp.toLp 2 (c j), x j)
  have h1 (a : Fin m → ℝ) (b : ℝ) :
      ‖(WithLp.toLp 2 (WithLp.toLp 2 a, b) : WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))‖ ^ 2 =
        ∑ i, a i ^ 2 + b ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [EuclideanSpace.norm_sq_eq]
  have h2 (j : ι) : ‖z j‖ ≤ K j * √r := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (hK j) (Real.sqrt_nonneg r))
    rw [h1, mul_pow, Real.sq_sqrt hr]
    exact h j
  have h3 : ∑ j, z j = WithLp.toLp 2 (WithLp.toLp 2 fun i => ∑ j, c j i, ∑ j, x j) := by
    refine (WithLp.toLp_sum 2 _ _ _).symm.trans (congrArg _ (Prod.ext ?_ Prod.snd_sum))
    exact Prod.fst_sum.trans ((WithLp.toLp_sum 2 _ _ _).symm.trans
      (congrArg _ (funext fun i => Finset.sum_apply _ _ _)))
  have h4 := pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le Finset.univ z).trans
    (Finset.sum_le_sum fun j _ => h2 j)) 2
  rw [h3, h1, ← Finset.sum_mul, mul_pow, Real.sq_sqrt hr] at h4
  have h5 := pow_le_pow_left₀ hy0 hy 2
  linarith

/-- The bound and the error may grow. -/
theorem IsDualSolvable.mono (hS : IsCurveSetting he u v Ω σ P B d foot R) {Z : Set (ℝ × Y)}
    (hZ : IsClosed Z ∧ Z ⊆ interior Ω) (hZ' : IsClosed Z' ∧ Z' ⊆ interior Ω) {m : ℕ}
    {q : Fin m → ℝ → Y → ℍ[ℝ]} {Ω' : Set (ℝ × Y)} {K K' δ δ' : ℝ}
    (h : IsDualSolvable he u v σ P B d foot q (curveRegion σ d foot Z') (curveRegion σ d foot Z) Ω'
      K δ) (hK : |K| ≤ K') (hδ : |δ| ≤ δ') :
    IsDualSolvable he u v σ P B d foot q (curveRegion σ d foot Z') (curveRegion σ d foot Z) Ω' K'
      δ' := by
  intro g hg hgs hgv
  obtain ⟨w, c, h1, h2, h3, h4, h5⟩ := h g hg hgs hgv
  have h6 := hS.curveIntegral_norm_sq_nonneg hZ.1 hZ.2 hg hgs
  exact ⟨w, c, h1, h2, h3,
    h4.trans (mul_le_mul_of_nonneg_right (sq_le_sq.2 (hK.trans (le_abs_self K'))) h6),
    fun η w' e1 e2 e3 e4 e5 => (h5 η w' e1 e2 e3 e4 e5).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sq_le_sq.2 (hδ.trans (le_abs_self δ'))) h6)
        (hS.curveIntegral_norm_sq_nonneg hZ'.1 hZ'.2 e1 e2))⟩

/-- The bound and the error may grow. -/
theorem IsDualSolvablePart.mono (hS : IsCurveSetting he u v Ω σ P B d foot R) (hZ' : IsClosed Z')
    (hΩ : Z' ⊆ interior Ω) {m : ℕ} {q : Fin m → ℝ → Y → ℍ[ℝ]} {E : Set (ℝ × Y)} {K K' δ δ' : ℝ}
    (h : IsDualSolvablePart he u v σ P B d foot q E Z' K δ) (hK : 0 ≤ K) (hK' : K ≤ K') (hδ : 0 ≤ δ)
    (hδ' : δ ≤ δ') : IsDualSolvablePart he u v σ P B d foot q E Z' K' δ' :=
  ⟨h.eventually_mem, fun Z hZ hZZ' hZE => (h.isDualSolvable Z hZ hZZ' hZE).mono hS
    ⟨hZ, hZZ'.trans hΩ⟩ ⟨hZ', hΩ⟩ (by rwa [abs_of_nonneg hK]) (by rwa [abs_of_nonneg hδ])⟩

/-- The adjoint equation can be solved on a **union of parts** of a curve. The bounds and the errors
add up. -/
theorem IsDualSolvablePart.iUnion {ι : Type*} [Fintype ι]
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hZ' : IsClosed Z') (hΩ : Z' ⊆ interior Ω) {m : ℕ}
    {q : Fin m → ℝ → Y → ℍ[ℝ]} (hq : ∀ i, Continuous fun p : ℝ × Y => q i p.1 p.2)
    {E : ι → Set (ℝ × Y)} {K δ : ι → ℝ} (hK : ∀ i, 0 ≤ K i ∧ 0 ≤ δ i)
    (h : ∀ i, IsDualSolvablePart he u v σ P B d foot q (E i) Z' (K i) (δ i)) :
    IsDualSolvablePart he u v σ P B d foot q (⋃ i, E i) Z' (∑ i, K i) (∑ i, δ i) := by
  refine ⟨fun p hp => ?_, fun Z hZ hZZ' hZE => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact ((h i).eventually_mem p hi).mono fun x hx h0 => mem_iUnion.2 ⟨i, hx h0⟩
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hv := hS.contMDiff
  have hvl := hS.exists_norm_pathDerivs_le
  have hv1 := hS.dotProduct_self
  have hσ := hS.isNormalSection
  have hd := hS.isRetraction
  have hc := hS.exists_norm_le
  have hZΩ := hZZ'.trans hΩ
  obtain ⟨χ, hχ, hχ1, hχE⟩ := exists_cutoffs_of_cover hσ.contMDiff.continuous hZ
    (fun i => (h i).eventually_mem) hZE
  intro g hg hgs hgv
  have hgZ (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : g t y ≠ 0) : (t, y) ∈ Z :=
    mem_of_isTestField_spread hd hgs h0 hy
  have hgj (j : ι) := isTestField_cutoff hn hn1 hv hvl hv1 hσ hd hc ⟨hZ, hZΩ⟩
    (hZ.inter (isClosed_tsupport (χ j))) (hχ j).1 (hχ j).2
    (fun p hp _ hi => ⟨hp, subset_tsupport _ hi⟩) hg hgs
  have hw (j : ι) := (h j).isDualSolvable (Z ∩ tsupport (χ j)) (hZ.inter (isClosed_tsupport _))
    (inter_subset_left.trans hZZ') (fun p hp => hχE j p hp.2) (fun t y => χ j (t, y) • g t y)
    (hgj j).1 (hgj j).2.1 fun t y => by rw [mul_smul_comm, hgv, smul_mul_assoc]
  choose w c h1 h2 h3 h4 h5 using hw
  have hwZ (j : ι) (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : w j t y ≠ 0) : (t, y) ∈ Z' :=
    mem_of_isTestField_spread hd (h2 j) h0 hy
  have hws : IsTestField (curveRegion σ d foot Z') (spread σ d foot fun t y => ∑ j, w j t y) := by
    have h6 : spread σ d foot (fun t y => ∑ j, w j t y) =
        fun t y => ∑ j, spread σ d foot (w j) t y := by
      funext t y
      simp only [spread, Finset.smul_sum]
    rw [h6]
    exact .sum h2
  have hI {x : ℝ → Y → ℍ[ℝ]} := hS.curveIntegral_norm_sq_nonneg (x := x) hZ' hΩ
  have hg0 := hI hg ⟨hgs.1, hgs.2.1, hgs.2.2.trans fun p hp hpd => hZZ' (hp hpd)⟩
  refine ⟨fun t y => ∑ j, w j t y, fun i => ∑ j, c j i, .sum h1, hws,
    fun t y h0 a b ha hb => ?_, ?_, fun η w' e1 e2 e3 e4 e5 => ?_⟩
  · rw [sum_inner]
    exact Finset.sum_eq_zero fun j _ => h3 j t y h0 a b ha hb
  · rw [← Real.sq_sqrt (hI (.sum h1) hws)]
    refine sum_sq_add_sq_le (fun j => (hK j).1) hg0 (fun j => ?_) (Real.sqrt_nonneg _)
      (sqrt_curveIntegral_le_sum hn hn1 hv hvl hv1 hσ hd hc hZ' (hΩ.trans interior_subset)
        (fun j => (h1 j).isCompactPath) (IsTestField.sum h1).isCompactPath hwZ
          fun t y _ => norm_sum_le _ _)
    rw [Real.sq_sqrt (hI (h1 j) (h2 j))]
    exact (h4 j).trans (mul_le_mul_of_nonneg_left (hgj j).2.2 (sq_nonneg _))
  · have hη := hI e1 e2
    have hf (j : ι) : IsCurveFunction σ Ω fun t y =>
        ⟪χ j (t, y) • g t y - ∑ i, c j i • q i t y, η t y⟫ - ⟪w j t y, w' t y⟫ :=
      isCurveFunction_inner_sub hZ' (hΩ.trans interior_subset)
        (x := fun t y => χ j (t, y) • g t y - ∑ i, c j i • q i t y)
        ((hgj j).1.1.continuous.sub (continuous_finsetSum _ fun i _ => (hq i).const_smul (c j i)))
        e1.isCompactPath (h1 j).1.continuous e4.isCompactPath fun t y h0 hp =>
          ⟨.inr (not_imp_comm.1 (mem_of_isTestField_spread hd e2 h0) hp),
            not_imp_comm.1 (hwZ j t y h0) hp⟩
    rw [curveIntegral_sum hn hn1 hv hvl hv1 hσ hd hc hf fun t y h0 => ?_]
    · have h6 (j : ι) := abs_le_of_sq_le_sq (b := δ j * √(curveIntegral e σ foot (fun t y =>
        ‖g t y‖ ^ 2) * curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2)) ((h5 j η w' e1 e2 e3 e4
          e5).trans (by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hg0 hη), mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hgj j).2.2 hη)
              (sq_nonneg _))) (mul_nonneg (hK j).2 (Real.sqrt_nonneg _))
      have h7 := pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h6 j)) 2
      rwa [sq_abs, ← Finset.sum_mul, mul_pow, Real.sq_sqrt (mul_nonneg hg0 hη), ← mul_assoc] at h7
    · have h6 : g t y = ∑ j, χ j (t, y) • g t y := by
        by_cases hy : g t y = 0
        · simp [hy]
        · rw [← Finset.sum_smul, hχ1 _ (hgZ t y h0 hy) h0, one_smul]
      have h7 : ∑ i, (∑ j, c j i) • q i t y = ∑ j, ∑ i, c j i • q i t y := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
      beta_reduce
      conv_lhs => rw [h6, h7, ← Finset.sum_sub_distrib, sum_inner, sum_inner,
        ← Finset.sum_sub_distrib]

end SeibergWitten.VortexSurface
