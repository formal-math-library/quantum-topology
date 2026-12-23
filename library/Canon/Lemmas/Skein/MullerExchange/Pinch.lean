/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CrossSmoothings
import Canon.Lemmas.Skein.Wall.SmoothingExists

/-!
# The pictures at the boundary pinched at one point

The pictures of two crossed strands at the boundary have their two ends at the boundary points
`(0, -1)` and `(0, 1)`.  The map `(x₀, x₁) ↦ (l x₀, l x₀ x₁)` of the half-plane is injective off
the boundary line, preserves the orientation there, and carries the whole line to the origin.
Composed with it, the pictures become pictures of strands with ends over one boundary point, and
the ball of the crossing stays an oriented coordinate ball.

## Main definitions and results

* `Skein.MullerExchange.blowDown l`: the map of the half-plane;
* `Skein.MullerExchange.boxHeight c ρ`: the heights `s ↦ c + 4 ρ s`;
* `Skein.MullerExchange.pinch ψ l c ρ`: the pictures read in a chart `ψ` at a boundary point;
* `Skein.MullerExchange.eq_of_pinch_eq`: it is injective off the boundary line;
* `Skein.MullerExchange.isOrientedBall_pinch`: the ball of the crossing.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.MullerExchange

open HalfPlaneBand

/-- The map `(x₀, x₁) ↦ (l x₀, l x₀ x₁)` of the half-plane, which pinches the boundary line to
the origin. -/
def blowDown (l : ℝ) (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  pt (l * x.1 0) (l * x.1 0 * x.1 1)

/-- The heights of the pictures: `s ↦ c + 4 ρ s`. -/
def boxHeight (c ρ s : ℝ) : ℝ :=
  c + 4 * ρ * s

/-- The first coordinate of a pinched point. -/
theorem blowDown_val_zero {l : ℝ} (hl : 0 ≤ l) (x : EuclideanHalfSpace 2) :
    (blowDown l x).val 0 = l * x.1 0 := by
  rw [blowDown, pt_val_zero, max_eq_left (mul_nonneg hl x.2)]

/-- The second coordinate of a pinched point. -/
theorem blowDown_val_one (l : ℝ) (x : EuclideanHalfSpace 2) :
    (blowDown l x).val 1 = l * x.1 0 * x.1 1 :=
  pt_val_one _ _

/-- The boundary line goes to the origin. -/
theorem blowDown_of_val_zero (l : ℝ) {x : EuclideanHalfSpace 2} (hx : x.1 0 = 0) :
    blowDown l x = pt 0 0 := by
  simp [blowDown, hx]

/-- A pinched point with first coordinate at most `2` and second at most `3/2` in absolute value
lies in the standard half-disc. -/
theorem blowDown_mem_standardHalfDisc {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1)
    {x : EuclideanHalfSpace 2} (h0 : x.1 0 ≤ 2) (h1 : |x.1 1| ≤ 3 / 2) :
    blowDown l x ∈ standardHalfDisc := by
  have hx : 0 ≤ x.1 0 := x.2
  have hlx : l * x.1 0 ≤ 2 := (mul_le_of_le_one_left hx hl1).trans h0
  intro k
  fin_cases k
  · change |(blowDown l x).val 0| ≤ 3
    rw [blowDown_val_zero hl, abs_of_nonneg (mul_nonneg hl hx)]
    linarith
  · change |(blowDown l x).val 1| ≤ 3
    rw [blowDown_val_one, abs_mul, abs_of_nonneg (mul_nonneg hl hx)]
    calc l * x.1 0 * |x.1 1| ≤ 2 * (3 / 2) :=
          mul_le_mul hlx h1 (abs_nonneg _) (by norm_num)
      _ = 3 := by norm_num

/-- The heights of the pictures are a change of heights. -/
theorem isHeightChange_boxHeight (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsHeightChange (boxHeight c ρ) := by
  refine ⟨contDiff_const.add (contDiff_const.mul contDiff_id), fun t => ?_⟩
  have h : HasDerivAt (boxHeight c ρ) (4 * ρ) t :=
    (((hasDerivAt_id t).const_mul (4 * ρ)).const_add c).congr_deriv (mul_one _)
  rw [h.deriv]
  positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The pictures read in the chart `ψ`, pinched and with the heights `boxHeight c ρ`. -/
def pinch (ψ : EuclideanHalfSpace 2 → S) (l c ρ : ℝ) (q : EuclideanHalfSpace 2 × ℝ) : S × ℝ :=
  (ψ (blowDown l q.1), boxHeight c ρ q.2)

omit [TopologicalSpace S] in
/-- The pinched points over the boundary line lie over the centre of the chart. -/
theorem pinch_of_val_zero (ψ : EuclideanHalfSpace 2 → S) (l c ρ : ℝ)
    {q : EuclideanHalfSpace 2 × ℝ} (hq : q.1.1 0 = 0) :
    pinch ψ l c ρ q = (ψ (pt 0 0), boxHeight c ρ q.2) := by
  rw [pinch, blowDown_of_val_zero l hq]

variable [IsManifold I ∞ S] {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S}
    {l c ρ : ℝ}

omit [FiniteDimensional ℝ E] in
/-- A point of the pictures goes to the boundary exactly when it is on the boundary line. -/
theorem pinch_fst_mem_boundary_iff (hψ : IsOrientedHalfDisc o ψ) (hl : 0 < l)
    {q : EuclideanHalfSpace 2 × ℝ} :
    (pinch ψ l c ρ q).1 ∈ I.boundary S ↔ q.1.1 0 = 0 := by
  rw [pinch, hψ.2.2.2, blowDown_val_zero hl.le, mul_eq_zero, or_iff_right hl.ne']

omit [FiniteDimensional ℝ E] in
/-- **The pinch is injective off the boundary line.** -/
theorem eq_of_pinch_eq (hψ : IsOrientedHalfDisc o ψ) (hl : 0 < l) (hl1 : l ≤ 1) (hρ : 0 < ρ)
    {q q' : EuclideanHalfSpace 2 × ℝ} (h0 : q.1.1 0 ≤ 2) (h1 : |q.1.1 1| ≤ 3 / 2)
    (h0' : q'.1.1 0 ≤ 2) (h1' : |q'.1.1 1| ≤ 3 / 2) (hpos : 0 < q.1.1 0)
    (e : pinch ψ l c ρ q = pinch ψ l c ρ q') : q = q' := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have eb := hψ.2.2.1 (blowDown_mem_standardHalfDisc hl.le hl1 h0 h1)
    (blowDown_mem_standardHalfDisc hl.le hl1 h0' h1') e1
  have f0 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 0) eb
  have f1 := congrArg (fun x : EuclideanHalfSpace 2 => x.val 1) eb
  simp only [blowDown_val_zero hl.le, blowDown_val_one] at f0 f1
  have g0 : q.1.1 0 = q'.1.1 0 := mul_left_cancel₀ hl.ne' f0
  rw [← g0] at f1
  refine Prod.ext (PuncturedHalfPlane.ext_val g0
    (mul_left_cancel₀ (mul_pos hl hpos).ne' f1)) ?_
  simp only [boxHeight, add_right_inj, mul_eq_mul_left_iff] at e2
  exact e2.resolve_right (by positivity)

/-- The chart of the crossing followed by the pinch, in the plane. -/
theorem blowDown_crossHalfPlane (l : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    blowDown l (crossHalfPlane q) =
      pt (l * scaledCompress (11 / 8) (1 / 8) 1 (11 / 8 + (q 0 - q 1) / 16))
        (l * scaledCompress (11 / 8) (1 / 8) 1 (11 / 8 + (q 0 - q 1) / 16) *
          twistCoord (q 1 - q 0) (q 0 + q 1)) := by
  rw [blowDown, crossHalfPlane_val_zero, crossHalfPlane_val_one]

/-- The pinched chart of the crossing is smooth and preserves the orientation. -/
theorem contMDiff_preserves_blowDown_crossHalfPlane (hl : 0 < l) :
    ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (blowDown l ∘ crossHalfPlane) ∧
      (Manifold.Orientation.euclidean 2).Preserves halfPlaneOrientation
        (blowDown l ∘ crossHalfPlane) := by
  set X : EuclideanSpace ℝ (Fin 2) → ℝ := fun q =>
    scaledCompress (11 / 8) (1 / 8) 1 (11 / 8 + (q 0 - q 1) / 16) with hX
  set T : EuclideanSpace ℝ (Fin 2) → ℝ := fun q => twistCoord (q 1 - q 0) (q 0 + q 1) with hT
  have he : blowDown l ∘ crossHalfPlane = fun q => pt (l * X q) (l * X q * T q) :=
    funext fun q => blowDown_crossHalfPlane l q
  have hXs : ContDiff ℝ ∞ X := (contDiff_scaledCompress _ _ _).comp (by fun_prop)
  have hTs : ContDiff ℝ ∞ T := contDiff_twistCoord
  have hpos : ∀ q, 0 < X q := fun q => scaledCompress_cross_pos _
  have hlX : ContDiff ℝ ∞ fun q => l * X q := contDiff_const.mul hXs
  refine ⟨?_, fun x => ?_⟩
  · rw [he]
    exact contMDiffOn_univ.1 (contMDiffOn_pt hlX.contDiffOn (hlX.mul hTs).contDiffOn
      fun q _ => (mul_pos hl (hpos q)).le)
  · have hXd : HasFDerivAt X
        ((deriv (scaledCompress (11 / 8) (1 / 8) 1) (11 / 8 + (x 0 - x 1) / 16) * (1 / 16)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
      have hin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => 11 / 8 + (q 0 - q 1) / 16)
          ((1 / 16 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) -
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
        have h := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)).const_mul
            (1 / 16 : ℝ)).const_add (11 / 8)
        refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
        change 11 / 8 + (q 0 - q 1) / 16 = 11 / 8 + 1 / 16 * (q 0 - q 1)
        ring
      have h := (((contDiff_scaledCompress (11 / 8) (1 / 8) 1).differentiable (by simp)
        _).hasDerivAt).comp_hasFDerivAt x hin
      rw [smul_smul] at h
      exact h
    have hlXd := hXd.const_mul l
    have hY := hlXd.mul (hTs.differentiable (by simp) x).hasFDerivAt
    have hd := hasMFDerivWithinAt_pt (E' := EuclideanSpace ℝ (Fin 2)) (mem_univ x)
      hlXd.hasFDerivWithinAt hY.hasFDerivWithinAt fun q _ => (mul_pos hl (hpos q)).le
    rw [he]
    refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (hasMFDerivWithinAt_univ.1 hd).mfderiv ?_
    have hd1 := deriv_scaledCompress_pos (m := 11 / 8) (w := 1 / 8) (ε := 1) (by norm_num)
      one_pos (11 / 8 + (x 0 - x 1) / 16)
    have hy := fderiv_twistCoord_diag_pos x
    rw [map_add] at hy
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, planeMap_apply_zero, planeMap_apply_one]
    have h := mul_pos (mul_pos (mul_pos (mul_pos hl hl) (hpos x))
      (mul_pos hd1 (by norm_num : (0 : ℝ) < 16⁻¹))) hy
    simp only [← hT, one_div] at h ⊢
    linarith [h]

/-- **The ball of the crossing, pinched, is an oriented coordinate ball.** -/
theorem isOrientedBall_pinch (hψ : IsOrientedHalfDisc o ψ) (hl : 0 < l) (hl1 : l ≤ 1)
    (hρ : 0 < ρ) :
    IsOrientedBall (thickenedOrientation o) fun p => pinch ψ l c ρ (crossModel p) := by
  obtain ⟨hs, hp⟩ := contMDiff_preserves_blowDown_crossHalfPlane hl
  have h1 : ContMDiff (𝓡 2) I ∞ (ψ ∘ blowDown l ∘ crossHalfPlane) := hψ.1.comp hs
  have h2 : (Manifold.Orientation.euclidean 2).Preserves o
      (ψ ∘ blowDown l ∘ crossHalfPlane) := fun x =>
    (hψ.2.1 _).comp (hp x) (hψ.1.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
  have h3 : InjOn (ψ ∘ blowDown l ∘ crossHalfPlane) {q | ∀ i, |q i| ≤ 3} := by
    intro q hq q' hq' e
    have hb : √2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    obtain ⟨h0, h0', h0''⟩ := crossHalfPlane_mem hq
    obtain ⟨h1, h1', h1''⟩ := crossHalfPlane_mem hq'
    refine injective_crossHalfPlane (congrArg Prod.fst
      (eq_of_pinch_eq (c := c) (q := (crossHalfPlane q, 0)) (q' := (crossHalfPlane q', 0))
        hψ hl hl1 hρ (h0'.trans (by norm_num)) (h0''.le.trans hb)
        (h1'.trans (by norm_num)) (h1''.le.trans hb) (zero_lt_one.trans_le h0) ?_))
    exact Prod.ext e rfl
  exact TangleStack.isOrientedBall_push (isOrientedBall_surfaceChart h1 h2 h3)
    (isHeightChange_boxHeight c hρ).1 (isHeightChange_boxHeight c hρ).2

end Skein.MullerExchange
