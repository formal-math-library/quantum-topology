/-
Tangent vectors of three-space under windings about the axis.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SpaceFrames
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedFields

/-!
# Directions under windings

A winding of three-space carries vectors that lead away from the axis, or to the plane `p 2 = 0`, to
such vectors.

## Main results

* `SeibergWitten.HeegaardPlug.IsWinding.isOutward`: **these vectors.**
* `SeibergWitten.HeegaardPlug.det_fderiv_pos_of_eq`: windings keep the orientation.
* `SeibergWitten.HeegaardPlug.exists_forall_norm_fderiv_le`: bounds for their differentials.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d r l C₀ : ℝ}
  {Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}

/-- A winding moves no other points to the plane `p 2 = 0`. -/
private theorem IsWinding.eq_zero_of_apply_two (h : IsWinding r l Ψ) (hl : 0 < l)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : Ψ p 2 = 0) : p 2 = 0 := by
  let q (t : ℝ) : EuclideanSpace ℝ (Fin 3) := Ψ p + t • EuclideanSpace.single 2 1
  have hq (t : ℝ) : q t 2 = t := by simp [q, hp]
  have h1 (t : ℝ) (ht : l ≤ |t|) : Ψ.symm (q t) 2 = t := by
    have h2 : Ψ (Ψ.symm (q t)) 2 = t := by rw [Ψ.apply_symm_apply, hq]
    refine (h.apply_two _ (.inr (not_lt.1 fun h3 => ht.not_gt ?_))).symm.trans h2
    exact (congrArg _ h2).symm.trans_lt (h.abs_apply_two_lt _ h3)
  have h2 : Continuous fun t => Ψ.symm (q t) 2 := by
    have h3 := Ψ.symm.continuous
    have h4 : Continuous q := by fun_prop
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (h3.comp h4)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (a := -l) (b := l) (by linarith) h2.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [h1 _ (by simp [abs_of_pos hl])]; linarith,
      by rw [h1 _ (le_abs_self l)]; exact hl.le⟩)
  have h3 := h.apply_two_eq_zero _ ht
  rw [Ψ.apply_symm_apply, hq] at h3
  subst h3
  simpa [q] using ht

private theorem hasDerivAt_curve (p y : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => Ψ (p + t • y) k) (fderiv ℝ Ψ p y k) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => p + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add p
  have h2 : HasFDerivAt Ψ (fderiv ℝ Ψ p) (p + (0 : ℝ) • y) := by
    simpa using (Ψ.contMDiff.contDiff.differentiable (by simp) p).hasFDerivAt
  exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (h2.comp_hasDerivAt (0 : ℝ) h1)

/-- A winding turns the lines that lead away from the axis, or to the plane. -/
theorem IsWinding.isOutward {H : Handle w d} (h : IsWinding (H.radius 1) l Ψ) (hl : 0 < l)
    {C C' : ℝ} {p y : EuclideanSpace ℝ (Fin 3)} (hy : H.IsOutward l C p y) (hC : C ≤ C')
    (hC' : ‖fderiv ℝ Ψ p y‖ ≤ C') : H.IsOutward l C' (Ψ p) (fderiv ℝ Ψ p y) := by
  have h0 : 0 ≤ C := (norm_nonneg y).trans hy.norm_le
  have h1 : Ψ p 0 * fderiv ℝ Ψ p y 0 + Ψ p 1 * fderiv ℝ Ψ p y 1 = p 0 * y 0 + p 1 * y 1 := by
    have h1 := ((hasDerivAt_curve (Ψ := Ψ) p y 0).pow 2).add
      ((hasDerivAt_curve (Ψ := Ψ) p y 1).pow 2)
    have h2 (k : Fin 3) : HasDerivAt (fun t : ℝ => p k + t * y k) (y k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y k)).const_add (p k)
    have h3 := h1.unique ((((h2 0).pow 2).add ((h2 1).pow 2)).congr_of_eventuallyEq
      (.of_forall fun t => h.sq_add_sq (p + t • y)))
    simp at h3
    linarith
  have h2 (h3 : l ≤ |p 2|) : Ψ p 2 = p 2 ∧ fderiv ℝ Ψ p y 2 = y 2 := by
    refine ⟨h.apply_two p (.inr h3), ?_⟩
    have h4 : HasDerivWithinAt (fun t : ℝ => p 2 + t * y 2) (y 2) (Iic 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (y 2)).const_add (p 2)).hasDerivWithinAt
    refine (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _
      (hasDerivAt_curve (Ψ := Ψ) p y 2).hasDerivWithinAt (h4.congr (fun t ht => ?_) ?_)
    · refine h.apply_two (p + t • y) (.inr (h3.trans (sq_le_sq.1 ?_)))
      change p 2 ^ 2 ≤ (p 2 + t * y 2) ^ 2
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show t ≤ 0 from ht) (hy.nonpos h3),
        sq_nonneg (t * y 2)]
    · simpa using h.apply_two p (.inr h3)
  have h3 (h4 : l ≤ |Ψ p 2|) : l ≤ |p 2| := not_lt.1 fun h5 => (h.abs_apply_two_lt p h5).not_ge h4
  refine ⟨hC', fun h4 => ?_, h1.symm ▸ hy.nonneg, fun h4 => ?_, fun h4 => ?_, fun h4 h5 => ?_⟩
  · have h5 := h.eq_zero_of_apply_two hl h4
    have h6 := hy.apply_two_eq_zero h5
    refine (hasDerivAt_curve (Ψ := Ψ) p y 2).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun t => h.apply_two_eq_zero _ ?_))
    simp [h5, h6]
  · obtain ⟨h5, h6⟩ := h2 (h3 h4)
    rw [h5, h6]
    exact hy.nonpos (h3 h4)
  · rw [h.sq_add_sq] at h4
    rw [h1]
    exact (hy.one_le h4).trans (mul_le_mul_of_nonneg_right hC hy.nonneg)
  · rw [h.sq_add_sq] at h4
    obtain ⟨h6, h7⟩ := h2 (h3 (by linarith))
    rw [h6] at h5 ⊢
    rw [h7]
    linarith [hy.one_le_neg h4 h5, mul_le_mul_of_nonpos_right hC (hy.nonpos (by linarith))]

/-- A diffeomorphism of three-space with compact support keeps the orientation. -/
theorem det_fderiv_pos_of_eq (hΨ : ∀ p, C₀ ≤ ‖p‖ → Ψ p = p) (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (Matrix.of fun i j : Fin 3 => fderiv ℝ Ψ p (EuclideanSpace.single i 1) j).det := by
  let δ (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    (Matrix.of fun i j : Fin 3 => fderiv ℝ Ψ p (EuclideanSpace.single i 1) j).det
  have h1 : Continuous δ := Continuous.matrix_det (continuous_matrix fun i j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      ((Ψ.contMDiff.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const))
  have h2 (p : EuclideanSpace ℝ (Fin 3)) : δ p ≠ 0 := fun h => by
    obtain ⟨v, hv, h1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    have h2 : fderiv ℝ Ψ p (WithLp.toLp 2 v) = 0 := by
      rw [← sum_smul_single (WithLp.toLp 2 v), map_sum]
      ext j
      simpa [Matrix.vecMul, dotProduct] using congrFun h1 j
    rw [← mfderiv_eq_fderiv] at h2
    have h3 := ((Ψ.mfderivToContinuousLinearEquiv (by simp) p).injective
      (h2.trans (map_zero _).symm))
    exact hv (congrArg WithLp.ofLp h3)
  have h3 : δ (EuclideanSpace.single 0 (|C₀| + 1)) = 1 := by
    have h4 : Ψ =ᶠ[𝓝 (EuclideanSpace.single 0 (|C₀| + 1))] id := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show C₀ < ‖(EuclideanSpace.single 0 (|C₀| + 1) : EuclideanSpace ℝ (Fin 3))‖ by
          rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
          linarith [le_abs_self C₀])] with q hq using hΨ q (le_of_lt hq)
    simp only [δ, h4.fderiv_eq, fderiv_id]
    rw [← Matrix.det_one (n := Fin 3) (R := ℝ)]
    congr 1
    ext i j
    simp [Matrix.one_apply, eq_comm]
  by_contra! h
  obtain ⟨q, hq⟩ := mem_range_of_exists_le_of_exists_ge h1 ⟨p, h⟩ ⟨_, h3.symm ▸ zero_le_one⟩
  exact h2 q hq

/-- Bounds for the differentials of a family of diffeomorphisms. -/
theorem exists_forall_norm_fderiv_le
    {Ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Ψ p.1 p.2)
    (C₀ : ℝ) : ∃ K, 0 ≤ K ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ p y : EuclideanSpace ℝ (Fin 3), ‖p‖ ≤ C₀ →
      ‖fderiv ℝ (Ψ s) p y‖ ≤ K * ‖y‖ ∧ ‖y‖ ≤ K * ‖fderiv ℝ (Ψ s) p y‖ := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Ψ p.1 p.2 := by
    rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hΨ
  have h2 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (Ψ p.1).symm p.2 := by
    rw [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact fun p => contMDiffAt_symm_family hΨ BoundarylessManifold.isInteriorPoint
  have h3 {Ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
      (h : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Ψ p.1 p.2) :
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => fderiv ℝ (Ψ p.1) p.2 := by
    have h4 (p : ℝ × EuclideanSpace ℝ (Fin 3)) : fderiv ℝ (Ψ p.1) p.2 =
        (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Ψ p.1 p.2) p).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))) :=
      (HasFDerivAt.comp (f := fun q => (p.1, q)) p.2 (h.differentiable (by simp) p).hasFDerivAt
        (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
    rw [funext h4]
    exact (h.continuous_fderiv (by simp)).clm_comp continuous_const
  have h4 := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) C₀)
  obtain ⟨K₁, hK₁⟩ := h4.exists_bound_of_continuousOn (h3 h1).continuousOn
  obtain ⟨K₂, hK₂⟩ := h4.exists_bound_of_continuousOn
    ((h3 (Ψ := fun s => (Ψ s).symm) h2).comp (continuous_fst.prodMk h1.continuous)).continuousOn
  refine ⟨|K₁| + |K₂|, by positivity, fun s hs p y hp => ⟨?_, ?_⟩⟩
  · refine (ContinuousLinearMap.le_opNorm _ y).trans (mul_le_mul_of_nonneg_right
      ((hK₁ (s, p) ⟨hs, mem_closedBall_zero_iff.2 hp⟩).trans ?_) (norm_nonneg y))
    linarith [le_abs_self K₁, abs_nonneg K₂]
  · have h5 : fderiv ℝ (Ψ s).symm (Ψ s p) (fderiv ℝ (Ψ s) p y) = y := by
      have h5 := (((Ψ s).symm.contMDiff.contDiff.differentiable (by simp)
        (Ψ s p)).hasFDerivAt.comp p
          ((Ψ s).contMDiff.contDiff.differentiable (by simp) p).hasFDerivAt).fderiv
      have h6 : (Ψ s).symm ∘ Ψ s = id := funext fun x => (Ψ s).symm_apply_apply x
      rw [h6, fderiv_id] at h5
      exact (DFunLike.congr_fun h5 y).symm
    refine (congrArg _ h5).symm.trans_le ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right
        ((hK₂ (s, p) ⟨hs, mem_closedBall_zero_iff.2 hp⟩).trans ?_) (norm_nonneg _)))
    linarith [le_abs_self K₂, abs_nonneg K₁]

theorem eventually_sqrt_lt_and_abs_lt {r l : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : √(p 0 ^ 2 + p 1 ^ 2) < r) (hp' : |p 2| < l) :
    ∀ᶠ q : EuclideanSpace ℝ (Fin 3) in 𝓝 p, √(q 0 ^ 2 + q 1 ^ 2) < r ∧ |q 2| < l :=
  (ContinuousAt.eventually_lt (f := fun q : EuclideanSpace ℝ (Fin 3) => √(q 0 ^ 2 + q 1 ^ 2))
    (by fun_prop) continuousAt_const hp).and (ContinuousAt.eventually_lt
      (f := fun q : EuclideanSpace ℝ (Fin 3) => |q 2|) (by fun_prop) continuousAt_const hp')

/-- The one-form of a linear zero does not change under rotations about the axis. -/
theorem mul_sub_fderiv_eq_of_rotation {r l β : ℝ}
    {Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hΨ : ∀ p, √(p 0 ^ 2 + p 1 ^ 2) ≤ r → |p 2| ≤ 2 * l → Ψ p =
      !₂[Real.cos β * p 0 - Real.sin β * p 1, Real.sin β * p 0 + Real.cos β * p 1, p 2])
    {p : EuclideanSpace ℝ (Fin 3)} (hp : √(p 0 ^ 2 + p 1 ^ 2) < r) (hp' : |p 2| < 2 * l)
    (y : EuclideanSpace ℝ (Fin 3)) :
    Ψ p 2 * (Ψ p 0 * fderiv ℝ Ψ p y 1 - Ψ p 1 * fderiv ℝ Ψ p y 0) =
      p 2 * (p 0 * y 1 - p 1 * y 0) := by
  have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), Ψ (p + t • y) =
      !₂[Real.cos β * (p 0 + t * y 0) - Real.sin β * (p 1 + t * y 1),
        Real.sin β * (p 0 + t * y 0) + Real.cos β * (p 1 + t * y 1), p 2 + t * y 2] := by
    have h1 : Tendsto (fun t : ℝ => p + t • y) (𝓝 0) (𝓝 p) := by
      have h1 : Continuous fun t : ℝ => p + t • y := by fun_prop
      simpa using h1.tendsto 0
    filter_upwards [h1.eventually (eventually_sqrt_lt_and_abs_lt hp hp')] with t ht
    exact hΨ _ ht.1.le ht.2.le
  have h1 (k : Fin 3) : HasDerivAt (fun t : ℝ => p k + t * y k) (y k) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y k)).const_add (p k)
  have h2 : fderiv ℝ Ψ p y 0 = Real.cos β * y 0 - Real.sin β * y 1 :=
    (hasDerivAt_curve (Ψ := Ψ) p y 0).unique ((((h1 0).const_mul _).sub
      ((h1 1).const_mul _)).congr_of_eventuallyEq (h0.mono fun t ht => congrArg (· 0) ht))
  have h3 : fderiv ℝ Ψ p y 1 = Real.sin β * y 0 + Real.cos β * y 1 :=
    (hasDerivAt_curve (Ψ := Ψ) p y 1).unique ((((h1 0).const_mul _).add
      ((h1 1).const_mul _)).congr_of_eventuallyEq (h0.mono fun t ht => congrArg (· 1) ht))
  rw [h2, h3, hΨ p hp.le hp'.le]
  change p 2 * ((Real.cos β * p 0 - Real.sin β * p 1) * _ -
    (Real.sin β * p 0 + Real.cos β * p 1) * _) = _
  linear_combination p 2 * (p 0 * y 1 - p 1 * y 0) * Real.sin_sq_add_cos_sq β

end SeibergWitten.HeegaardPlug
