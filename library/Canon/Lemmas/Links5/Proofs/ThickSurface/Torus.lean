/-
Diffeomorphisms of the torus which carry a round disc close to a level disc.
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Manifold.BallStretch
import Canon.Lemmas.Manifold.DiscTheoremLarge
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Manifold3.MappingTorus
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.ThickSurface
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Round discs and level discs of the torus

The points `(exp (i x), exp (i y))` of the torus with `cos x + cos y > 1` form a disc around
`(1, 1)`.  So do those with `x ^ 2 + y ^ 2 < 4`.

## Main results

* `Links5.ThickSurface.exists_diffeomorph`: a diffeomorphism of the torus which carries the
  boundary of the second disc to that of the first, and the concentric disc of half the radius to
  most of the first disc.
-/

open Set Function Metric Manifold Filter Module
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.ThickSurface

/-- The splitting of the plane into its coordinate lines preserves the orientation. -/
theorem preserves_planeSplit :
    (Orientation.euclidean 2).Preserves (Manifold3.realLine.prod Manifold3.realLine)
      FlatTorus.planeSplit := by
  intro x
  have hx : HasMFDerivAt (𝓡 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) FlatTorus.planeSplit x
      (FlatTorus.planeSplit : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact FlatTorus.planeSplit.hasFDerivAt.hasMFDerivAt
  refine Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
    (show finrank ℝ (ℝ × ℝ) = 2 by simp)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Module.Basis.finTwoProd ℝ)
    (Module.Basis.orientation_reindex _ _).symm _root_.Orientation.prod_singleton_orientation ?_
  rw [hx.mfderiv]
  have h : ((Basis.finTwoProd ℝ).det fun i =>
      FlatTorus.planeSplit ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = 1 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, Module.Basis.finTwoProd, FlatTorus.planeSplit]
  exact one_pos.trans_eq h.symm

/-- The point of the torus with the angles `α (v 0)` and `α (v 1)`. -/
def anglePoint (α : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) : Circle × Circle :=
  (Circle.exp (α (v 0)), Circle.exp (α (v 1)))

/-- Increasing functions of the two coordinates are angles of a positive parametrisation. -/
theorem preservesAt_anglePoint {α : ℝ → ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ i, 0 < deriv α (v i)) :
    (Orientation.euclidean 2).PreservesAt Surface.torusOrientation (anglePoint α) v := by
  have hd (i) : DifferentiableAt ℝ α (v i) := differentiableAt_of_deriv_ne_zero (h i).ne'
  have h1 (i) : Manifold3.realLine.PreservesAt Surface.circleOrientation (Circle.exp ∘ α) (v i) :=
    (Surface.preserves_circleExp _).comp
      (Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hd i).hasDerivAt (h i) _)
      (mdifferentiableAt_circleExp _) (hd i).mdifferentiableAt
  have h2 (i) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ α) (v i) :=
    (mdifferentiableAt_circleExp _).comp _ (hd i).mdifferentiableAt
  exact Orientation.PreservesAt.comp (f := FlatTorus.planeSplit)
    (g := Prod.map (Circle.exp ∘ α) (Circle.exp ∘ α))
    (Orientation.PreservesAt.prodMap (h1 0) (h1 1) (h2 0) (h2 1)) (preserves_planeSplit v)
    ((h2 0).prodMap (h2 1))
    (FlatTorus.isLocalDiffeomorph_planeSplit.mdifferentiable (by simp) v)

/-- Smooth functions of the two coordinates are angles of a smooth map. -/
theorem contMDiffAt_anglePoint {α : ℝ → ℝ} {v : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ i, ContDiffAt ℝ ∞ α (v i)) :
    ContMDiffAt (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ (anglePoint α) v := by
  have h1 (i : Fin 2) : ContMDiffAt (𝓡 2) (𝓡 1) ∞
      (fun u : EuclideanSpace ℝ (Fin 2) => Circle.exp (α (u i))) v :=
    contMDiff_circleExp.contMDiffAt.comp v ((h i).comp v
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt).contMDiffAt
  exact (h1 0).prodMk (h1 1)

/-- Increasing functions with values between `-π` and `π` are angles of an embedding. -/
theorem isLocalDiffeomorph_anglePoint_comp {α : ℝ → ℝ} {r : ℝ}
    (hs : ∀ t ∈ Ioo (-r) r, ContDiffAt ℝ ∞ α t) (hd : ∀ t ∈ Ioo (-r) r, 0 < deriv α t)
    (hπ : ∀ t ∈ Ioo (-r) r, α t ∈ Ioo (-π) π)
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ) (hφi : Injective φ)
    (hφo : (Orientation.euclidean 2).Preserves (Orientation.euclidean 2) φ)
    (hφr : ∀ v, φ v ∈ ball 0 r) :
    IsLocalDiffeomorph (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ (anglePoint α ∘ φ) ∧
      Injective (anglePoint α ∘ φ) ∧
      (Orientation.euclidean 2).Preserves Surface.torusOrientation (anglePoint α ∘ φ) := by
  have hr (v i) : φ v i ∈ Ioo (-r) r :=
    abs_lt.1 ((PiLp.norm_apply_le (φ v) i).trans_lt (mem_ball_zero_iff.1 (hφr v)))
  have hc : ContMDiff (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ (anglePoint α ∘ φ) := fun v =>
    (contMDiffAt_anglePoint fun i => hs _ (hr v i)).comp v (hφ.contMDiff v)
  have ho : (Orientation.euclidean 2).Preserves Surface.torusOrientation (anglePoint α ∘ φ) :=
    fun v => (preservesAt_anglePoint fun i => hd _ (hr v i)).comp (hφo v)
      ((contMDiffAt_anglePoint fun i => hs _ (hr v i)).mdifferentiableAt (by simp))
      (hφ.mdifferentiable (by simp) v)
  have hm : StrictMonoOn α (Ioo (-r) r) := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t ht => (hs t ht).continuousAt.continuousWithinAt) fun t ht => hd t (interior_subset ht)
  have hexp {s t : ℝ} (hs : s ∈ Ioo (-r) r) (ht : t ∈ Ioo (-r) r)
      (h : Circle.exp (α s) = Circle.exp (α t)) : s = t := by
    refine hm.injOn hs ht ?_
    rw [← Circle.arg_exp (hπ s hs).1 (hπ s hs).2.le, h, Circle.arg_exp (hπ t ht).1 (hπ t ht).2.le]
  refine ⟨ho.isLocalDiffeomorph hc, fun u v h => hφi ?_, ho⟩
  ext i
  fin_cases i
  · exact hexp (hr u 0) (hr v 0) (congrArg Prod.fst h)
  · exact hexp (hr u 1) (hr v 1) (congrArg Prod.snd h)

/-- The angle with cosine `1 - t ^ 2 / 4`. -/
def levelAngle (t : ℝ) : ℝ := 2 * Real.arcsin (t / (2 * √2))

private theorem div_mem {t : ℝ} (ht : t ∈ Ioo (-(5 / 2) : ℝ) (5 / 2)) :
    t / (2 * √2) ∈ Ioo (-1 : ℝ) 1 := by
  have h : (5 / 4 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h0 : (0 : ℝ) < 2 * √2 := by positivity
  exact ⟨by rw [lt_div_iff₀ h0]; linarith [ht.1], by rw [div_lt_iff₀ h0]; linarith [ht.2]⟩

/-- The cosine of the level angle. -/
theorem cos_levelAngle {t : ℝ} (ht : t ∈ Ioo (-(5 / 2) : ℝ) (5 / 2)) :
    Real.cos (levelAngle t) = 1 - t ^ 2 / 4 := by
  rw [levelAngle, Real.cos_two_mul, Real.cos_sq',
    Real.sin_arcsin (div_mem ht).1.le (div_mem ht).2.le, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
  ring

/-- The level angle is smooth. -/
theorem contDiffAt_levelAngle {t : ℝ} (ht : t ∈ Ioo (-(5 / 2) : ℝ) (5 / 2)) :
    ContDiffAt ℝ ∞ levelAngle t :=
  contDiffAt_const.mul (ContDiffAt.comp (g := Real.arcsin) t
    (Real.contDiffAt_arcsin (div_mem ht).1.ne' (div_mem ht).2.ne) (contDiffAt_id.div_const _))

/-- The level angle increases. -/
theorem deriv_levelAngle_pos {t : ℝ} (ht : t ∈ Ioo (-(5 / 2) : ℝ) (5 / 2)) :
    0 < deriv levelAngle t := by
  have h := ((Real.hasDerivAt_arcsin (div_mem ht).1.ne' (div_mem ht).2.ne).comp t
    ((hasDerivAt_id t).div_const (2 * √2))).const_mul 2
  rw [show levelAngle = fun t => 2 * (Real.arcsin ∘ fun t => id t / (2 * √2)) t from rfl, h.deriv]
  have h1 : 0 < 1 - (t / (2 * √2)) ^ 2 := by nlinarith [(div_mem ht).1, (div_mem ht).2]
  have h2 : 0 < √(1 - (id t / (2 * √2)) ^ 2) := Real.sqrt_pos.2 h1
  positivity

/-- The level angle lies between `-π` and `π`. -/
theorem levelAngle_mem {t : ℝ} (ht : t ∈ Ioo (-(5 / 2) : ℝ) (5 / 2)) :
    levelAngle t ∈ Ioo (-π) π := by
  have h1 := Real.neg_pi_div_two_lt_arcsin.2 (div_mem ht).1
  have h2 := Real.arcsin_lt_pi_div_two.2 (div_mem ht).2
  exact ⟨by rw [levelAngle]; linarith, by rw [levelAngle]; linarith⟩

/-- The square of the distance from the centre of the level disc. -/
theorem re_add_re_anglePoint {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ ball 0 (5 / 2)) :
    ((anglePoint levelAngle w).1 : ℂ).re + ((anglePoint levelAngle w).2 : ℂ).re =
      2 - ‖w‖ ^ 2 / 4 := by
  have hr (i) : w i ∈ Ioo (-(5 / 2) : ℝ) (5 / 2) :=
    abs_lt.1 ((PiLp.norm_apply_le w i).trans_lt (mem_ball_zero_iff.1 hw))
  have h (i) : (Circle.exp (levelAngle (w i)) : ℂ).re = 1 - w i ^ 2 / 4 := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_levelAngle (hr i)]
  rw [anglePoint, h, h, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  ring

/-- Every point of the torus has level angles. -/
theorem exists_anglePoint_eq (p : Circle × Circle) : ∃ w : EuclideanSpace ℝ (Fin 2),
    ‖w‖ ^ 2 = 8 - 4 * ((p.1 : ℂ).re + (p.2 : ℂ).re) ∧ anglePoint levelAngle w = p := by
  have h0 : (2 * √2 : ℝ) ≠ 0 := by positivity
  have h1 (z : Circle) : levelAngle (2 * √2 * Real.sin (Complex.arg z / 2)) = Complex.arg z := by
    rw [levelAngle, mul_div_cancel_left₀ _ h0, Real.arcsin_sin]
    · ring
    · linarith [Complex.neg_pi_lt_arg (z : ℂ)]
    · linarith [Complex.arg_le_pi (z : ℂ)]
  have h2 (z : Circle) : (2 * √2 * Real.sin (Complex.arg z / 2)) ^ 2 = 4 - 4 * (z : ℂ).re := by
    have h3 : (z : ℂ).re = Real.cos (Complex.arg z) := by
      conv_lhs => rw [← Circle.exp_arg z, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have h4 := Real.cos_sq' (Complex.arg z / 2)
    have h5 := Real.cos_sq (Complex.arg z / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h5
    rw [h3, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    linarith
  refine ⟨!₂[2 * √2 * Real.sin (Complex.arg p.1 / 2), 2 * √2 * Real.sin (Complex.arg p.2 / 2)],
    ?_, ?_⟩
  · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    show (2 * √2 * Real.sin (Complex.arg p.1 / 2)) ^ 2 +
      (2 * √2 * Real.sin (Complex.arg p.2 / 2)) ^ 2 = _
    rw [h2, h2]
    ring
  · show (Circle.exp (levelAngle (2 * √2 * Real.sin (Complex.arg p.1 / 2))),
      Circle.exp (levelAngle (2 * √2 * Real.sin (Complex.arg p.2 / 2)))) = p
    rw [h1, h1, Circle.exp_arg, Circle.exp_arg]

/-- **Round discs and level discs.**  For `1 < c` a diffeomorphism of the torus carries the disc of
radius `1` in angle coordinates into the disc `cos x + cos y > 1`, onto a neighbourhood of the part
`cos x + cos y ≥ c`, and the circle of radius `2` to the circle `cos x + cos y = 1`. -/
theorem exists_diffeomorph {c : ℝ} (hc : 1 < c) :
    ∃ g : (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle),
      Surface.torusOrientation.Preserves Surface.torusOrientation g ∧
      (∀ p ∉ Canon.CassonHeegaard.puncture, ((g p).1 : ℂ).re + ((g p).2 : ℂ).re < c) ∧
      (∀ p ∈ Canon.CassonHeegaard.puncture, 1 < ((g p).1 : ℂ).re + ((g p).2 : ℂ).re) ∧
      g '' range (fun t : ℝ => (Circle.exp (2 * Real.cos t), Circle.exp (2 * Real.sin t))) =
        {p | (p.1 : ℂ).re + (p.2 : ℂ).re = 1} := by
  obtain ⟨φ, hφ, hφi, hφo, hφr, hφ2⟩ :=
    exists_isLocalDiffeomorph_smul (n := 2) (r := 2) (b := 5 / 2) two_pos (by norm_num)
  obtain ⟨hi, hii, hio⟩ := isLocalDiffeomorph_anglePoint_comp (α := id) (r := 5 / 2)
    (fun _ _ => contDiffAt_id) (fun t _ => by simp)
    (fun t ht => ⟨by linarith [ht.1, Real.pi_gt_three, id_eq t],
      by linarith [ht.2, Real.pi_gt_three, id_eq t]⟩) hφ hφi hφo hφr
  obtain ⟨hi', hii', hio'⟩ := isLocalDiffeomorph_anglePoint_comp (α := levelAngle) (r := 5 / 2)
    (fun _ => contDiffAt_levelAngle) (fun _ => deriv_levelAngle_pos) (fun _ => levelAngle_mem)
    hφ hφi hφo hφr
  set t := min (1 / 2) ((c - 1) / 2) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
  have ht1 : t ≤ 1 / 2 := min_le_left _ _
  have ht2 : t ≤ (c - 1) / 2 := min_le_right _ _
  obtain ⟨R, -, hRs, hRl, hR1, hRa⟩ := exists_radialStretch (E := EuclideanSpace ℝ (Fin 2))
    (ε := 1 / 2) (a := 1 - t) (b := 1) (by norm_num) (by linarith) (by linarith)
  obtain ⟨g₁, hg₁o, hg₁, -⟩ := exists_diffeomorph_extend_ball hi hii R
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    fun v hv => hRl v (not_le.1 fun h => hv (mem_closedBall_zero_iff.2 h)).le
  obtain ⟨g₂, hg₂o, -, hg₂⟩ := exists_diffeomorph_eqOn_ball_of_isPreconnected
    Surface.torusOrientation isOpen_univ isPreconnected_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hi hii hio (fun _ => mem_univ _) hi' hii'
    hio' fun _ => mem_univ _
  have hg (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1) :
      g₂ (g₁ (anglePoint id (φ v))) = anglePoint levelAngle (φ (R v)) :=
    (congrArg g₂ (hg₁ v)).trans (hg₂ _ (mem_closedBall_zero_iff.2 (hR1 v hv)))
  have hF (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ ≤ 1) :
      ((anglePoint levelAngle (φ u)).1 : ℂ).re + ((anglePoint levelAngle (φ u)).2 : ℂ).re =
        2 - ‖u‖ ^ 2 := by
    rw [re_add_re_anglePoint (hφr u), hφ2 u (mem_closedBall_zero_iff.2 hu), norm_smul,
      Real.norm_two]
    ring
  have hs (q : Circle × Circle) (hq : 1 ≤ (q.1 : ℂ).re + (q.2 : ℂ).re) :
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ 1 ∧ ‖u‖ ^ 2 = 2 - ((q.1 : ℂ).re + (q.2 : ℂ).re) ∧
        g₂ (g₁ (anglePoint id (φ (R.symm u)))) = q ∧ ‖R.symm u‖ ≤ 1 := by
    obtain ⟨w, hw, rfl⟩ := exists_anglePoint_eq q
    have h1 : ‖(2 : ℝ)⁻¹ • w‖ ^ 2 = 2 - (((anglePoint levelAngle w).1 : ℂ).re +
        ((anglePoint levelAngle w).2 : ℂ).re) := by
      rw [norm_smul, mul_pow, hw, norm_inv, Real.norm_two]
      ring
    have h2 : ‖(2 : ℝ)⁻¹ • w‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)
    have h3 : ‖R.symm ((2 : ℝ)⁻¹ • w)‖ ≤ 1 := by
      by_contra h
      have h4 := hRl _ (not_le.1 h).le
      rw [R.apply_symm_apply] at h4
      rw [← h4] at h
      exact h h2
    refine ⟨_, h2, h1, ?_, h3⟩
    rw [hg _ h3, R.apply_symm_apply, hφ2 _ (mem_closedBall_zero_iff.2 h2),
      smul_inv_smul₀ two_ne_zero]
  have hp (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ 1) :
      anglePoint id (φ v) = (Circle.exp (2 * v 0), Circle.exp (2 * v 1)) := by
    rw [hφ2 v (mem_closedBall_zero_iff.2 hv)]
    rfl
  refine ⟨g₁.trans g₂, (hg₂o _).comp (hg₁o _) (g₂.mdifferentiable (by simp))
    (g₁.mdifferentiable (by simp)), fun p hpD => ?_, fun p hpD => ?_, ?_⟩
  · by_contra! h
    obtain ⟨u, -, hu, hgu, hu1⟩ := hs (g₂ (g₁ p)) (hc.le.trans h)
    have h1 := g₁.injective (g₂.injective hgu)
    refine hpD ⟨(2 * R.symm u 0, 2 * R.symm u 1), ?_, (hp _ hu1).symm.trans h1⟩
    have h2 : ‖R.symm u‖ ≤ 1 / 2 := by
      by_contra! h3
      have h4 := hRa _ h3.le
      rw [R.apply_symm_apply] at h4
      have h5 : (1 - t) ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
      have h6 : c ≤ ((g₂ (g₁ p)).1 : ℂ).re + ((g₂ (g₁ p)).2 : ℂ).re := h
      nlinarith
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h3
    show (2 * R.symm u 0) ^ 2 + (2 * R.symm u 1) ^ 2 ≤ 1
    linarith
  · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hpD
    have hxy' : x ^ 2 + y ^ 2 ≤ 1 := hxy
    let v : EuclideanSpace ℝ (Fin 2) := !₂[x / 2, y / 2]
    have h1 : ‖v‖ ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      show (x / 2) ^ 2 + (y / 2) ^ 2 ≤ _
      linarith
    have h2 : ‖v‖ ≤ 1 / 2 := le_of_sq_le_sq h1 (by norm_num)
    have h3 : (Circle.exp x, Circle.exp y) = anglePoint id (φ v) := by
      rw [hp v (h2.trans (by norm_num))]
      show _ = (Circle.exp (2 * (x / 2)), Circle.exp (2 * (y / 2)))
      rw [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero]
    have h4 : ‖R v‖ < 1 := by
      rw [hRs v h2, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by norm_num))]
      nlinarith
    show 1 < ((g₂ (g₁ (Circle.exp x, Circle.exp y))).1 : ℂ).re +
      ((g₂ (g₁ (Circle.exp x, Circle.exp y))).2 : ℂ).re
    rw [h3, hg v (h2.trans (by norm_num)), hF _ h4.le]
    nlinarith [norm_nonneg (R v)]
  · ext q
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      let v : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos s, Real.sin s]
      have h1 : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        exact Real.cos_sq_add_sin_sq s
      have h2 : ‖v‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 h1
      have h3 := hg v h2.le
      rw [hRl v h2.ge, hp v h2.le] at h3
      have h4 := hF v h2.le
      rw [← h3, h1] at h4
      exact h4.trans (by norm_num)
    · intro hq
      obtain ⟨u, hu1, hu, hgu, -⟩ := hs q (ge_of_eq hq)
      rw [show (q.1 : ℂ).re + (q.2 : ℂ).re = 1 from hq] at hu
      have h1 : ‖u‖ ^ 2 = 1 := hu.trans (by norm_num)
      have h2 : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).1 h1
      have h3 : R.symm u = u := by
        conv_lhs => rw [← hRl u h2.ge]
        exact R.symm_apply_apply u
      rw [h3, hp u hu1] at hgu
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h1
      have h4 : ‖(⟨u 0, u 1⟩ : ℂ)‖ = 1 := by
        rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h1, Real.sqrt_one]
      have h5 : (⟨u 0, u 1⟩ : ℂ) ≠ 0 := norm_ne_zero_iff.1 (h4.trans_ne one_ne_zero)
      refine ⟨_, ⟨Complex.arg ⟨u 0, u 1⟩, rfl⟩, ?_⟩
      show g₂ (g₁ (Circle.exp (2 * Real.cos _), Circle.exp (2 * Real.sin _))) = q
      rw [Complex.cos_arg h5, Complex.sin_arg, h4, div_one, div_one]
      exact hgu

end Links5.ThickSurface
