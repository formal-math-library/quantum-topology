/-
The maximum principle for the spinor of a smooth monopole.
-/
import Canon.Lemmas.SeibergWitten.Compactness.APriori
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.SpinorMaximum.Basic
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.SpinorMaximum.Core
import Canon.Lemmas.Manifold.LeviFormMaximum
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The maximum principle for spinors

For a harmonic spinor `f` of a connection `(S, P)` in a frame, the derivative of `|f|²` is a curl
of the pairings `⟪f, εₖ W j⟫`.  So the identity behind the integrated square of the Dirac
operator gives the Laplacian of `|f|²` at every point.  For a smooth monopole this bounds the
spinor everywhere, and its covariant derivative in mean square against a test function, by the
bound of the remainder field and of the perturbation alone.

## Main results

* `SeibergWitten.frameLaplacian_norm_sq`: the pointwise formula.
* `SeibergWitten.frameLaplacian_nonpos_of_isMax`: the second derivative test.
* `SeibergWitten.norm_pow_four_le_of_monopole`: the bound of the spinor.
* `SeibergWitten.integral_mul_sq_spinorDeriv_le`: the bound of the derivative.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold MeasureTheory Filter

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace SeibergWitten

/-- One component of the contraction, rotated: the projection of `W i` on `f`. -/
theorem inner_eq_clifford_curl (f : ℍ[ℝ]) (W : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    ⟪f, W i⟫ = cliffordCLM (i + 2) f (W (i + 1)) - cliffordCLM (i + 1) f (W (i + 2))
      - cliffordCLM i f (∑ j, clifford (Pi.single j 1) (W j)) := by
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [clifford, cliffordCLM_apply, Quaternion.inner_def, Fin.sum_univ_three]
  fin_cases i <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, e11, e12, e21, e22] <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The Laplacian of the square norm of a harmonic spinor.** -/
theorem frameLaplacian_norm_sq (he : IsLocalFrameOn I E ∞ e univ) {S P : Fin 3 → M → ℍ[ℝ]}
    {f : M → ℍ[ℝ]} (hS : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (S i)) (hS0 : ∀ i x, (S i x).re = 0)
    (hP : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (P i)) (hP0 : ∀ i x, (P i x).re = 0)
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f)
    (hD : ∀ y, ∑ i, clifford (Pi.single i 1) (covariantField S P f e y i) = 0) (x : M) :
    ∑ i, (frameDeriv e i (frameDeriv e i fun y => ⟪f y, f y⟫) x
        + frameDivergence he i x * frameDeriv e i (fun y => ⟪f y, f y⟫) x) =
      2 * ((∑ i, ‖covariantField S P f e x i‖ ^ 2)
        + ∑ k, (⟪f x, squareRemainder (fun i j m => structureFunction he i j m x)
            (fun i => frameDivergence he i x) (fun i => S i x)
            (fun i j => frameDeriv e i (S j) x) k (f x, covariantField S P f e x)⟫
          + cliffordCLM k (f x) (f x * rightCurvature (fun i j m => structureFunction he i j m x)
            (fun i => P i x) (fun i j => frameDeriv e i (P j) x) k))) := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hei : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle I M) := fun i =>
    contMDiff_totalSpace_of_isLocalFrameOn he i
  have hdf : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e i f) := fun i =>
    contMDiff_frameDeriv (hei i) hf
  set W := covariantField S P f e
  have hW : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => W x j := fun j =>
    ((hdf j).add (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
      (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hS j) hf))).add
        (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf (hP j))
  set h : Fin 3 → Fin 3 → M → ℝ := fun k j x => cliffordCLM k (f x) (W x j) with hh
  have hhs : ∀ k j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (h k j) := fun k j =>
    contMDiff_bilin (cliffordCLM k) hf (hW j)
  -- the derivative of the square norm is a curl
  have hg : ∀ i y, frameDeriv e i (fun z => ⟪f z, f z⟫) y =
      2 * h (i + 2) (i + 1) y - 2 * h (i + 1) (i + 2) y := fun i y => by
    have h1 : frameDeriv e i (fun z => ⟪f z, f z⟫) y =
        ⟪frameDeriv e i f y, f y⟫ + ⟪f y, frameDeriv e i f y⟫ :=
      frameDeriv_fun_bilin e i (innerSL ℝ) (hf.mdifferentiableAt h0) (hf.mdifferentiableAt h0)
    have h2 : ⟪f y, frameDeriv e i f y⟫ = h (i + 2) (i + 1) y - h (i + 1) (i + 2) y := by
      rw [← inner_covariantJet (S := fun j => S j y) (P := fun j => P j y) (hS0 · y) (hP0 · y)
        (f y) (fun j => frameDeriv e j f y) i]
      rw [inner_eq_clifford_curl]
      simp only [hh, W, covariantField] at hD ⊢
      rw [hD y, map_zero, sub_zero]
    rw [h1, real_inner_comm (f y), h2]
    ring
  have hgg : ∀ i, frameDeriv e i (frameDeriv e i fun z => ⟪f z, f z⟫) x =
      2 * frameDeriv e i (h (i + 2) (i + 1)) x - 2 * frameDeriv e i (h (i + 1) (i + 2)) x :=
    fun i => by
    have hm : ∀ k j, MDifferentiableAt I 𝓘(ℝ) (fun y => (2 : ℝ) • h k j y) x := fun k j =>
      (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp (hhs k j)).mdifferentiableAt h0
    have hc : ∀ k j, frameDeriv e i (fun y => (2 : ℝ) • h k j y) x =
        2 * frameDeriv e i (h k j) x := fun k j =>
      frameDeriv_clm_apply e i ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
        ((hhs k j).mdifferentiableAt h0)
    have h3 := frameDeriv_fun_add e i
      ((hm (i + 2) (i + 1)).sub (hm (i + 1) (i + 2))) (hm (i + 1) (i + 2))
    simp only [Pi.sub_apply, sub_add_cancel, hc] at h3
    rw [funext (hg i), eq_sub_iff_add_eq]
    exact h3.symm
  have hd : ∀ i j k, frameDeriv e i (h k j) x =
      cliffordCLM k (frameDeriv e i f x) (W x j)
        + cliffordCLM k (f x) (frameDeriv e i (fun y => W y j) x) := fun i j k =>
    frameDeriv_fun_bilin e i (cliffordCLM k) (hf.mdifferentiableAt h0)
      ((hW j).mdifferentiableAt h0)
  have hskew := fun k => skew_derivative_covariantJet (fun i j m => structureFunction he i j m x)
      (fun i => frameDivergence he i x) (fun i => S i x) (fun i => P i x)
      (fun i j => frameDeriv e i (S j) x) (fun i j => frameDeriv e i (P j) x) (f x)
      (fun i => frameDeriv e i f x) (fun i j => frameDeriv e i (frameDeriv e j f) x)
      (fun i => hP0 i x) k (frameDeriv_frameDeriv_sub he (k + 1) (k + 2) hf x)
  have hsq := norm_sq_sum_clifford (W x)
  rw [hD x, norm_zero] at hsq
  simp only [hgg, hg, hd]
  simp only [hh, W, frameDeriv_covariantField S P f hS hP hf hdf]
  simp only [W, covariantField] at hskew hsq ⊢
  have k0 := hskew 0
  have k1 := hskew 1
  have k2 := hskew 2
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Fin.sum_univ_three, zero_add, e11, e12, e21, e22] at k0 k1 k2 hsq ⊢
  linarith

/-- **The second derivative test along the frame.** -/
theorem frameLaplacian_nonpos_of_isMax (he : IsLocalFrameOn I E ∞ e univ) {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) {q : M} (hmax : ∀ y, g y ≤ g q) :
    ∑ i, (frameDeriv e i (frameDeriv e i g) q + frameDivergence he i q * frameDeriv e i g q)
      ≤ 0 := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  refine Finset.sum_nonpos fun i _ => ?_
  have hX := contMDiff_totalSpace_of_isLocalFrameOn he i
  obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt (t₀ := 0)
    ((hX q).of_le (by norm_num)) (BoundarylessManifold.isInteriorPoint (I := I) (x := q))
  have hcomp : ∀ {w : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ w → ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (w ∘ γ) (frameDeriv e i w (γ t)) t := fun {w} hw => by
    filter_upwards [hγ] with t h1
    have h3 : HasFDerivAt (w ∘ γ) ((mvfderiv I w (γ t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (e i (γ t)))) t :=
      hasMFDerivAt_iff_hasFDerivAt.mp
        ((hw.mdifferentiableAt (by simp)).hasMFDerivAt.comp t h1)
    have h4 := h3.hasDerivAt
    have h5 : HasDerivAt (w ∘ γ) (mvfderiv I w (γ t) (e i (γ t))) t := by simpa using h4
    exact h5
  have hloc : IsLocalMax (g ∘ γ) 0 := Eventually.of_forall fun t => by
    show g (γ t) ≤ g (γ 0)
    rw [hγ0]
    exact hmax _
  obtain ⟨h1, h2⟩ := hloc.eq_zero_and_nonpos_of_hasDerivAt (hcomp hg)
    (g' := fun t => frameDeriv e i g (γ t))
    ((hcomp (contMDiff_frameDeriv hX hg)).self_of_nhds)
  simp only [hγ0] at h1 h2
  rw [h1, mul_zero, add_zero]
  exact h2

/-! ### Monopoles -/

variable {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}
  {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {w : M → ℍ[ℝ] × (Fin 3 → ℝ)} {K : ℝ}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The curvature equation, in the pairings of the spinor. -/
theorem curvature_eq_of_seibergWittenAt {x : M}
    {J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))}
    (h : seibergWittenAt he u η x J = 0) (k : Fin 3) :
    curvature he u x J.1.2 (fun m => (J.2 m).2) (k + 1) (k + 2) =
      -η x ![e (k + 1) x, e (k + 2) x]
        - (1 / 4) * cliffordCLM k J.1.1 (J.1.1 * imQ (direction he u x)) := by
  have h' := congrFun (congrArg Prod.snd h) k
  simp only [seibergWittenAt, Prod.snd_zero, Pi.zero_apply, im_quadratic_eq_cliffordCLM] at h'
  linarith

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- **The curvature of a monopole is bounded by the spinor and the perturbation.** -/
theorem sum_curvature_sq_le_of_monopole {x : M}
    (hn : direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))}
    (h : seibergWittenAt he u η x J = 0) :
    ∑ k : Fin 3, curvature he u x J.1.2 (fun m => (J.2 m).2) (k + 1) (k + 2) ^ 2 ≤
      2 * (∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2) + (1 / 8) * ‖J.1.1‖ ^ 4 := by
  rw [← sum_cliffordCLM_sq hn, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [curvature_eq_of_seibergWittenAt h k]
  nlinarith [sq_nonneg (η x ![e (k + 1) x, e (k + 2) x]
    - (1 / 4) * cliffordCLM k J.1.1 (J.1.1 * imQ (direction he u x)))]

variable (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
  (hK0 : 0 ≤ K) (hK : ∀ k x, ‖spinorRemainder he u k x‖ ≤ K)
  (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w)
  (heq : ∀ x, seibergWittenAt he u η x (w x, fun i => frameDeriv e i w x) = 0)

include hdir hn hw heq in
/-- **The formula of Weitzenböck for a smooth monopole.** -/
theorem frameLaplacian_norm_sq_monopole (x : M) :
    ∑ i, (frameDeriv e i (frameDeriv e i fun y => ⟪(w y).1, (w y).1⟫) x
        + frameDivergence he i x * frameDeriv e i (fun y => ⟪(w y).1, (w y).1⟫) x) =
      2 * ((∑ i, ‖spinorDeriv he u x (w x).2 (w x).1 (fun j => (frameDeriv e j w x).1) i‖ ^ 2)
        - (1 / 2) * (∑ k : Fin 3, curvature he u x (w x).2 (fun m => (frameDeriv e m w x).2)
            (k + 1) (k + 2) * cliffordCLM k (w x).1 ((w x).1 * imQ (direction he u x)))
        + ∑ k, ⟪(w x).1, spinorRemainder he u k x
            ((w x).1, fun i =>
              spinorDeriv he u x (w x).2 (w x).1 (fun j => (frameDeriv e j w x).1) i)⟫) := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set π₁ := ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)
  set π₂ : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] ℝ := fun j =>
    (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  have hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => π₁ (w x) := π₁.contMDiff.comp hw
  have ha : ∀ j, ContMDiff I 𝓘(ℝ) ∞ fun x => π₂ j (w x) := fun j => (π₂ j).contMDiff.comp hw
  have hN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) :=
    imQCLM.contMDiff.comp hdir
  set L : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (1 / 2 : ℝ) • ContinuousLinearMap.lsmul ℝ ℝ with hL
  have hLapply : ∀ (r : ℝ) (q : ℍ[ℝ]), L r q = (r / 2) • q := fun r q => by
    simp [hL, smul_smul]
    ring_nf
  have hP : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞
      fun x => baseConnection he u i x - L (π₂ i (w x)) (imQ (direction he u x)) := fun i =>
    (contMDiff_baseConnection hdir i).sub (contMDiff_bilin L (ha i) hN)
  have hdf : ∀ i y, frameDeriv e i (fun y => π₁ (w y)) y = (frameDeriv e i w y).1 := fun i y =>
    frameDeriv_clm_apply e i π₁ (hw.mdifferentiableAt h0)
  have hV : ∀ y, covariantField (spinCoeff he)
      (fun i x => baseConnection he u i x - L (π₂ i (w x)) (imQ (direction he u x)))
      (fun x => π₁ (w x)) e y =
      fun i => spinorDeriv he u y (w y).2 (w y).1 (fun i => (frameDeriv e i w y).1) i := fun y => by
    funext i
    rw [spinorDeriv_eq_covariantJet]
    simp only [covariantField, hdf, hLapply]
    rfl
  have key := frameLaplacian_norm_sq he (S := spinCoeff he)
    (P := fun i x => baseConnection he u i x - L (π₂ i (w x)) (imQ (direction he u x)))
    (f := fun x => π₁ (w x)) (fun i => contMDiff_spinCoeff i) (fun _ _ => rfl) hP (fun i x => by
      obtain ⟨-, hrel⟩ := direction_relations hdir hn x
      simp [hLapply, (hrel i).2, imQ_re]) hf
    (fun y => by rw [hV y, ← dirac_eq_sum]; exact congrArg Prod.fst (heq y)) x
  refine key.trans (congrArg (fun r : ℝ => 2 * r) ?_)
  have hdP : ∀ i j, frameDeriv e i
      (fun y => baseConnection he u j y - L (π₂ j (w y)) (imQ (direction he u y))) x =
      frameDeriv e i (baseConnection he u j) x
        - ((π₂ j (w x) / 2) • frameDeriv e i (fun y => imQ (direction he u y)) x
          + (π₂ j (frameDeriv e i w x) / 2) • imQ (direction he u x)) := by
    intro i j
    have hb : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ])
        (fun y => L (π₂ j (w y)) (imQ (direction he u y))) x :=
      (contMDiff_bilin L (ha j) hN).mdifferentiableAt h0
    have hsum := frameDeriv_fun_add e i
      (((contMDiff_baseConnection hdir j).sub (contMDiff_bilin L (ha j) hN)).mdifferentiableAt
        (x := x) h0) hb
    simp only [sub_add_cancel] at hsum
    rw [eq_sub_iff_add_eq, hsum, frameDeriv_fun_bilin e i L ((ha j).mdifferentiableAt h0)
      (hN.mdifferentiableAt h0), frameDeriv_clm_apply e i (π₂ j) (hw.mdifferentiableAt h0)]
    simp only [hLapply]
    abel
  rw [hV x]
  simp only [hdP]
  simp only [hLapply]
  have hG : ∀ k, rightCurvature (fun i j m => structureFunction he i j m x)
      (fun i => baseConnection he u i x - (π₂ i (w x) / 2) • imQ (direction he u x))
      (fun i j => frameDeriv e i (baseConnection he u j) x
        - ((π₂ j (w x) / 2) • frameDeriv e i (fun y => imQ (direction he u y)) x
          + (π₂ j (frameDeriv e i w x) / 2) • imQ (direction he u x))) k =
      baseRemainder he u k x - (1 / 2 : ℝ) • (curvature he u x (w x).2
        (fun i => (frameDeriv e i w x).2) (k + 1) (k + 2) • imQ (direction he u x)) := fun k =>
    rightCurvature_eq hdir hn x (w x).2 (fun i => (frameDeriv e i w x).2) k
  simp only [hG]
  rw [sub_add, Finset.mul_sum, ← Finset.sum_sub_distrib, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
  simp only [spinorRemainder, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst',
    inner_add_right, ← cliffordCLM_apply, mul_sub, map_sub, mul_smul_comm, map_smul, smul_eq_mul,
    π₁]
  ring

include hdir hn hK0 hw heq in
/-- The Laplacian of the square norm dominates the derivative and the fourth power, by the bound
of the remainder field at the point. -/
theorem le_frameLaplacian_norm_sq_monopole (x : M)
    (hK : ∀ k, ‖spinorRemainder he u k x‖ ≤ K) :
    (∑ i, ‖spinorDeriv he u x (w x).2 (w x).1 (fun j => (frameDeriv e j w x).1) i‖ ^ 2)
        + (1 / 8) * ‖(w x).1‖ ^ 4
        - (16 * (3 * K + 14 * K ^ 2) ^ 2 + 4 * ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2) ≤
      ∑ i, (frameDeriv e i (frameDeriv e i fun y => ⟪(w y).1, (w y).1⟫) x
        + frameDivergence he i x * frameDeriv e i (fun y => ⟪(w y).1, (w y).1⟫) x) := by
  rw [frameLaplacian_norm_sq_monopole hdir hn hw heq]
  set ψ := (w x).1
  set V : Fin 3 → ℍ[ℝ] := fun i =>
    spinorDeriv he u x (w x).2 (w x).1 (fun j => (frameDeriv e j w x).1) i
  have hR : ∀ k, -⟪ψ, spinorRemainder he u k x (ψ, V)⟫ ≤
      K * ‖ψ‖ * (‖ψ‖ + ∑ i, ‖V i‖) := fun k => by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [mul_comm K, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((spinorRemainder he u k x).le_opNorm _).trans
      (mul_le_mul (hK k) ?_ (norm_nonneg _) hK0)) (norm_nonneg _)
    refine norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg _),
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
    exact (Finset.single_le_sum (fun i _ => norm_nonneg (V i)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  have h4 := sum_cliffordCLM_sq (hn x) ψ
  have key := weitzenbock_pointwise_le (V := fun i => ‖V i‖)
    (η := fun k => η x ![e (k + 1) x, e (k + 2) x])
    (β := fun k => cliffordCLM k ψ (ψ * imQ (direction he u x))) (p := ‖ψ‖) (K := K) h4
  have hc := fun k => curvature_eq_of_seibergWittenAt (heq x) k
  have habs : ∀ k, -(η x ![e (k + 1) x, e (k + 2) x] *
      cliffordCLM k ψ (ψ * imQ (direction he u x))) ≤
      |η x ![e (k + 1) x, e (k + 2) x] * cliffordCLM k ψ (ψ * imQ (direction he u x))| :=
    fun k => neg_le_abs _
  have hR0 := hR 0; have hR1 := hR 1; have hR2 := hR 2
  have ha0 := habs 0; have ha1 := habs 1; have ha2 := habs 2
  simp only [hc]
  simp only [Fin.sum_univ_three] at key h4 hR0 hR1 hR2 ⊢
  linarith

include hdir hn hK0 hK hw heq in
/-- **The spinor of a smooth monopole is bounded everywhere.** -/
theorem norm_pow_four_le_of_monopole [CompactSpace M] {B : ℝ}
    (hB : ∀ x, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ≤ B) (x : M) :
    ‖(w x).1‖ ^ 4 ≤ 128 * (3 * K + 14 * K ^ 2) ^ 2 + 32 * B := by
  have hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (w y).1 :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hw
  have hg : ContMDiff I 𝓘(ℝ) ∞ fun y => ⟪(w y).1, (w y).1⟫ :=
    contMDiff_bilin (innerSL ℝ) hψ hψ
  have : Nonempty M := ⟨x⟩
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg.continuous.continuousOn
  have hmax : ∀ y, ⟪(w y).1, (w y).1⟫ ≤ ⟪(w q).1, (w q).1⟫ := fun y => hq (mem_univ y)
  have h1 := le_frameLaplacian_norm_sq_monopole hdir hn hK0 hw heq q (hK · q)
  have h2 := frameLaplacian_nonpos_of_isMax he hg hmax
  have h3 : 0 ≤ ∑ i, ‖spinorDeriv he u q (w q).2 (w q).1 (fun j => (frameDeriv e j w q).1) i‖ ^ 2 :=
    by positivity
  have h4 : ‖(w x).1‖ ^ 4 ≤ ‖(w q).1‖ ^ 4 := by
    have := hmax x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    nlinarith [sq_nonneg ‖(w x).1‖]
  linarith [hB q]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M]

include hdir hn hK0 hK hw heq in
/-- **The covariant derivative is bounded in mean square against test functions.** -/
theorem integral_mul_sq_spinorDeriv_le {B : ℝ}
    (hB : ∀ x, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ≤ B) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχ0 : ∀ x, 0 ≤ χ x) :
    ∫ x, χ x * ∑ i, ‖spinorDeriv he u x (w x).2 (w x).1
        (fun j => (frameDeriv e j w x).1) i‖ ^ 2 ∂frameVolume e ≤
      (16 * (3 * K + 14 * K ^ 2) ^ 2 + 4 * B) * ∫ x, χ x ∂frameVolume e
        + √(128 * (3 * K + 14 * K ^ 2) ^ 2 + 32 * B) * ∫ x, |∑ i,
          (frameDeriv e i (frameDeriv e i χ) x
            + frameDivergence he i x * frameDeriv e i χ x)| ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hei : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle I M) := fun i =>
    contMDiff_totalSpace_of_isLocalFrameOn he i
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f (frameVolume e) := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (w y).1 :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hw
  set g : M → ℝ := fun y => ⟪(w y).1, (w y).1⟫ with hgdef
  have hg : ContMDiff I 𝓘(ℝ) ∞ g := contMDiff_bilin (innerSL ℝ) hψ hψ
  set Δ : (M → ℝ) → M → ℝ := fun f x => ∑ i, (frameDeriv e i (frameDeriv e i f) x
    + frameDivergence he i x * frameDeriv e i f x) with hΔ
  have hΔc : ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ f → Continuous (Δ f) := fun hf =>
    continuous_finsetSum _ fun i _ =>
      (contMDiff_frameDeriv (hei i) (contMDiff_frameDeriv (hei i) hf)).continuous.add
        ((continuous_frameDivergence he i).mul (contMDiff_frameDeriv (hei i) hf).continuous)
  set V : M → ℝ := fun x => ∑ i, ‖spinorDeriv he u x (w x).2 (w x).1
    (fun j => (frameDeriv e j w x).1) i‖ ^ 2 with hVdef
  have hVc : Continuous V := by
    have hd : ∀ i, Continuous (frameDeriv e i w) := fun i =>
      (contMDiff_frameDeriv (hei i) hw).continuous
    have hs := fun i => (contMDiff_spinCoeff (he := he) i).continuous
    have hb := fun i => (contMDiff_baseConnection hdir i).continuous
    have hN : Continuous fun y => imQ (direction he u y) := continuous_imQ.comp hdir.continuous
    have hwc := hw.continuous
    simp only [hVdef, spinorDeriv_eq_covariantJet, covariantJet]
    fun_prop
  have hpt : ∀ x, χ x * V x ≤ (16 * (3 * K + 14 * K ^ 2) ^ 2 + 4 * B) * χ x + χ x * Δ g x :=
    fun x => by
    have h1 := le_frameLaplacian_norm_sq_monopole hdir hn hK0 hw heq x (hK · x)
    have h2 : 0 ≤ ‖(w x).1‖ ^ 4 := by positivity
    have h3 : V x ≤ (16 * (3 * K + 14 * K ^ 2) ^ 2 + 4 * B) + Δ g x := by
      simp only [hVdef, hΔ, hgdef]
      linarith [hB x]
    nlinarith [mul_le_mul_of_nonneg_left h3 (hχ0 x)]
  have hsup : ∀ x, g x * Δ χ x ≤ √(128 * (3 * K + 14 * K ^ 2) ^ 2 + 32 * B) * |Δ χ x| := fun x => by
    have hg0 : 0 ≤ g x := by rw [hgdef]; exact real_inner_self_nonneg
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) hg0).trans
      (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ?_) (abs_nonneg _))
    simp only [hgdef, real_inner_self_eq_norm_sq, ← pow_mul]
    exact norm_pow_four_le_of_monopole hdir hn hK0 hK hw heq hB x
  have i1 : Integrable (fun x => χ x * V x) (frameVolume e) := hint (hχ.continuous.mul hVc)
  have i2 : Integrable (fun x => (16 * (3 * K + 14 * K ^ 2) ^ 2 + 4 * B) * χ x) (frameVolume e) :=
    hint (continuous_const.mul hχ.continuous)
  have i3 : Integrable (fun x => χ x * Δ g x) (frameVolume e) :=
    hint (hχ.continuous.mul (hΔc hg))
  refine (integral_mono i1 (i2.add i3) hpt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i2 i3, integral_const_mul]
  refine add_le_add le_rfl ?_
  rw [integral_mul_frameLaplacian_comm he hg hχ, ← integral_const_mul]
  exact integral_mono (hint (hg.continuous.mul (hΔc hχ)))
    (hint (continuous_const.mul (hΔc hχ).abs)) hsup

end SeibergWitten
