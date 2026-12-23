/-
The integrated square of the spin-c Dirac operator of the frame model.
-/
import Canon.Lemmas.SeibergWitten.Compactness.DiracSquare
import Canon.Lemmas.SeibergWitten.Direction

/-!
# The integrated square of the spin-c Dirac operator

In the frame model the covariant derivatives of spinors are those of the connection
`(spinCoeff, P)` with `P i = -(1/2) (e i n) n - (a i / 2) n`, whose curvature is `-(1/2) F_A n` up
to a term that does not depend on `a`.  Hence, for smooth `ψ` and `a`,
`∫ |D_A ψ|² = ∫ ∑ |∇ ψ|² - (1/2) ∫ ∑ F_k β_k + ∫ ∑ ⟪ψ, R_k (ψ, ∇ ψ)⟫` with `β_k = ⟪ψ, εₖ ψ n⟫`
and `R_k` a field of linear maps with continuous coefficients.

## Main definitions and results

* `SeibergWitten.spinorRemainder`: the field `R_k`.
* `SeibergWitten.continuous_spinorRemainder`: its continuity.
* `SeibergWitten.weitzenbockDensity`: the function of the first jet with integral zero.
* `SeibergWitten.integral_mul_weitzenbockDensity_of_contMDiff`: the identity for smooth fields
  against a function of compact support.
* `SeibergWitten.integral_weitzenbockDensity_of_contMDiff`: the identity for smooth fields.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

/-! ### Algebra of the imaginary unit `n` -/

/-- The quadratic map in terms of the form `cliffordCLM`. -/
theorem im_quadratic_eq_cliffordCLM (n : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (k : Fin 3) :
    (quadratic n ψ (Pi.single k 1)).im = -(1 / 2) * cliffordCLM k ψ (ψ * imQ n) := by
  simp only [quadratic, spinorInner, spinorSMul, clifford, cliffordCLM_apply, Quaternion.inner_def]
  fin_cases k <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring

/-- The three pairings `⟪ψ, εₖ ψ n⟫` have squares summing to `|ψ|⁴` for a unit vector `n`. -/
theorem sum_cliffordCLM_sq {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (ψ : ℍ[ℝ]) :
    ∑ k, cliffordCLM k ψ (ψ * imQ n) ^ 2 = ‖ψ‖ ^ 4 := by
  have h : ‖ψ‖ ^ 4 = (ψ.re ^ 2 + ψ.imI ^ 2 + ψ.imJ ^ 2 + ψ.imK ^ 2) ^ 2
      * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) := by
    rw [hn, mul_one, ← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self]
    ring
  rw [h]
  simp only [cliffordCLM_apply, Quaternion.inner_def, Fin.sum_univ_three]
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The cancellation of the cross terms in the curvature of `Q - (a/2) N`, for `N² = -1` and `D`
anticommuting with `N`. -/
theorem cross_term_connection {N D : ℍ[ℝ]} (hN : N * N = -1) (hD : D * N = -(N * D)) :
    (-(1 / 2 : ℝ) • (D * N)) * N - N * (-(1 / 2 : ℝ) • (D * N)) = D := by
  have h1 : D * N * N = -D := by rw [mul_assoc, hN, mul_neg, mul_one]
  have h2 : N * (D * N) = D := by
    rw [← mul_assoc, ← neg_neg (N * D), ← hD, neg_mul, h1, neg_neg]
  rw [smul_mul_assoc, mul_smul_comm, h1, h2, smul_neg, ← neg_smul, neg_neg, ← sub_smul]
  norm_num

/-- The part of the connection on spinors that does not depend on the gauge field: `-(1/2)`
times the derivative of `n` times `n`, as a quaternion. -/
def baseConnection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (i : Fin 3) (x : M) : ℍ[ℝ] :=
  -(1 / 2 : ℝ) • (frameDeriv e i (fun y => imQ (direction he u y)) x * imQ (direction he u x))

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)

/-- The curvature of the connection on spinors at `A₀` minus its part along `n`: the part of
the curvature that enters the remainder. -/
def baseRemainder (k : Fin 3) (x : M) : ℍ[ℝ] :=
  rightCurvature (fun i j m => structureFunction he i j m x) (fun i => baseConnection he u i x)
      (fun i j => frameDeriv e i (baseConnection he u j) x) k
    + (1 / 2 : ℝ) • (curvature he u x 0 0 (k + 1) (k + 2) • imQ (direction he u x))

/-- The field `R_k` of the integrated square of the Dirac operator. -/
def spinorRemainder (k : Fin 3) (x : M) : (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) →L[ℝ] ℍ[ℝ] :=
  squareRemainder (fun i j m => structureFunction he i j m x)
      (fun i => frameDivergence he i x) (fun i => spinCoeff he i x)
      (fun i j => frameDeriv e i (spinCoeff he j) x) k
    + ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single k 1))).comp
        ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (baseRemainder he u k x))).comp
      (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ]))

/-- The function of the first jet `J` of a configuration whose integral vanishes:
`|D_A ψ|² - ∑ |∇ ψ|² + (1/2) ∑ F_k β_k - ∑ ⟪ψ, R_k (ψ, ∇ ψ)⟫`. -/
def weitzenbockDensity (x : M) (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) : ℝ :=
  ‖dirac he u x J.1.2 J.1.1 (fun i => (J.2 i).1)‖ ^ 2
    - (∑ i, ‖spinorDeriv he u x J.1.2 J.1.1 (fun i => (J.2 i).1) i‖ ^ 2)
    + (1 / 2) * (∑ k : Fin 3, curvature he u x J.1.2 (fun i => (J.2 i).2) (k + 1) (k + 2)
        * cliffordCLM k J.1.1 (J.1.1 * imQ (direction he u x)))
    - ∑ k, ⟪J.1.1, spinorRemainder he u k x
        (J.1.1, fun i => spinorDeriv he u x J.1.2 J.1.1 (fun i => (J.2 i).1) i)⟫

variable {he u}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [BoundarylessManifold I M] in
/-- The derivatives of the direction, as imaginary quaternions, anticommute with it. -/
theorem direction_relations (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (x : M) :
    imQ (direction he u x) * imQ (direction he u x) = -1 ∧
      ∀ i, frameDeriv e i (fun y => imQ (direction he u y)) x * imQ (direction he u x) =
          -(imQ (direction he u x) * frameDeriv e i (fun y => imQ (direction he u y)) x) ∧
        (baseConnection he u i x).re = 0 := by
  have hsq : ∀ y, imQ (direction he u y) * imQ (direction he u y) = -1 := fun y => by
    have := hn y
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> nlinarith
  refine ⟨hsq x, fun i => ?_⟩
  have hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u y)) x :=
    (imQCLM.contMDiff.comp hdir).mdifferentiableAt (by simp)
  have h := frameDeriv_fun_mul e i hd hd
  simp only [hsq] at h
  rw [frameDeriv_fun_const] at h
  have hanti := eq_neg_of_add_eq_zero_right h.symm
  refine ⟨hanti, ?_⟩
  have h2 := congrArg QuaternionAlgebra.re hanti
  simp only [baseConnection]
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h2 ⊢
  linarith

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [BoundarylessManifold I M] in
/-- The covariant derivative of spinors is the one of the connection
`(spinCoeff, baseConnection - (a/2) n)`. -/
theorem spinorDeriv_eq_covariantJet (x : M) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ])
    (i : Fin 3) :
    spinorDeriv he u x a ψ dψ i = covariantJet (fun i => spinCoeff he i x)
      (fun i => baseConnection he u i x - (a i / 2) • imQ (direction he u x)) ψ dψ i := by
  simp only [spinorDeriv, covariantJet, baseConnection, mul_sub, mul_smul_comm, mul_assoc]
  module

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [BoundarylessManifold I M] in
/-- The curvature of `baseConnection - (a/2) n` is `-(1/2) F_A n` plus the base remainder less
its part along `n`. -/
theorem rightCurvature_eq (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (x : M) (a : Fin 3 → ℝ) (da : Fin 3 → Fin 3 → ℝ) (k : Fin 3) :
    rightCurvature (fun i j m => structureFunction he i j m x)
        (fun i => baseConnection he u i x - (a i / 2) • imQ (direction he u x))
        (fun i j => frameDeriv e i (baseConnection he u j) x
          - ((a j / 2) • frameDeriv e i (fun y => imQ (direction he u y)) x
            + (da i j / 2) • imQ (direction he u x))) k =
      baseRemainder he u k x
        - (1 / 2 : ℝ) • (curvature he u x a da (k + 1) (k + 2) • imQ (direction he u x)) := by
  obtain ⟨hsq, hrel⟩ := direction_relations hdir hn x
  have hF : curvature he u x a da (k + 1) (k + 2) = da (k + 1) (k + 2) - da (k + 2) (k + 1)
      - (∑ m, structureFunction he (k + 1) (k + 2) m x * a m)
      + curvature he u x 0 0 (k + 1) (k + 2) := by
    simp only [curvature, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_self]
    ring
  have hc := fun i => cross_term_connection hsq (hrel i).1
  have h1 := hc (k + 1)
  have h2 := hc (k + 2)
  simp only [← show ∀ i, baseConnection he u i x = -(1 / 2 : ℝ) •
      (frameDeriv e i (fun y => imQ (direction he u y)) x * imQ (direction he u x)) from
    fun i => rfl] at h1 h2
  simp only [baseRemainder, rightCurvature, hF]
  rw [← h1, ← h2]
  simp only [mul_sub, sub_mul, smul_sub, smul_add, add_smul, sub_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul, Finset.sum_sub_distrib,
    Fin.sum_univ_three]
  module

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- The spin coefficients are smooth. -/
theorem contMDiff_spinCoeff (i : Fin 3) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (spinCoeff he i) := by
  have hg : ∀ p q r, ContMDiff I 𝓘(ℝ) ∞ (frameLeviCivitaCoeff he p q r) := fun p q r => by
    have h := (((contMDiff_structureFunction he p q r).sub (contMDiff_structureFunction he q r p)).add
      (contMDiff_structureFunction he r p q)).div_const 2
    exact h
  refine imQCLM.contMDiff.comp (f := fun x => ![frameLeviCivitaCoeff he i 1 2 x,
    frameLeviCivitaCoeff he i 2 0 x, frameLeviCivitaCoeff he i 0 1 x]) (contMDiff_pi_space.2 fun j => ?_)
  fin_cases j <;> exact hg _ _ _

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
/-- The base connection is smooth. -/
theorem contMDiff_baseConnection [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (i : Fin 3) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (baseConnection he u i) := by
  have hN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) :=
    imQCLM.contMDiff.comp hdir
  exact ((-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
    (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hN) hN)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The field `R_k` is continuous. -/
theorem continuous_spinorRemainder (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (k : Fin 3) : Continuous (spinorRemainder he u k) := by
  have hei : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle I M) := fun i =>
    contMDiff_totalSpace_of_isLocalFrameOn he i
  have hc : ∀ i j m, Continuous (structureFunction he i j m) := fun i j m =>
    (contMDiff_structureFunction he i j m).continuous
  have hδ := fun i => continuous_frameDivergence he i
  have hS := fun i => (contMDiff_spinCoeff (he := he) i).continuous
  have hdS : ∀ i j, Continuous (frameDeriv e i (spinCoeff he j)) := fun i j =>
    (contMDiff_frameDeriv (hei i) (contMDiff_spinCoeff j)).continuous
  have hQ := fun i => (contMDiff_baseConnection hdir i).continuous
  have hdQ : ∀ i j, Continuous (frameDeriv e i (baseConnection he u j)) := fun i j =>
    (contMDiff_frameDeriv (hei i) (contMDiff_baseConnection hdir j)).continuous
  have hN : Continuous fun y => imQ (direction he u y) :=
    continuous_imQ.comp hdir.continuous
  have hd : ∀ i, Continuous (frameDeriv e i (direction he u)) := fun i =>
    (contMDiff_frameDeriv (hei i) hdir).continuous
  have hn := hdir.continuous
  unfold spinorRemainder squareRemainder baseRemainder rightCurvature leftCurvature curvature
  simp only [dotProduct, cross_apply, Fin.sum_univ_three]
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- The Dirac operator is the Clifford contraction of the covariant derivative. -/
theorem dirac_eq_sum (x : M) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac he u x a ψ dψ = ∑ i, clifford (Pi.single i 1) (spinorDeriv he u x a ψ dψ i) := rfl

/-- **The square of the Dirac operator against a function of compact support, smooth case.** -/
theorem integral_mul_weitzenbockDensity_of_contMDiff [T2Space M] [SigmaCompactSpace M]
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {w : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ) :
    ∫ x, χ x * weitzenbockDensity he u x (w x, fun i => frameDeriv e i w x) ∂frameVolume e =
      ∫ x, ∑ k : Fin 3,
        (frameDeriv e (k + 1) χ x * cliffordCLM k (w x).1
            (spinorDeriv he u x (w x).2 (w x).1 (fun i => (frameDeriv e i w x).1) (k + 2))
          - frameDeriv e (k + 2) χ x * cliffordCLM k (w x).1
            (spinorDeriv he u x (w x).2 (w x).1 (fun i => (frameDeriv e i w x).1) (k + 1)))
        ∂frameVolume e := by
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
  have key := integral_mul_norm_sq_dirac_eq (spinCoeff he)
    (fun i x => baseConnection he u i x - L (π₂ i (w x)) (imQ (direction he u x)))
    (fun x => π₁ (w x)) he (fun i => contMDiff_spinCoeff i) hP (fun i x => by
      obtain ⟨-, hrel⟩ := direction_relations hdir hn x
      simp [hLapply, (hrel i).2, imQ_re]) hf hχ hχc
  have hdf : ∀ x i, frameDeriv e i (fun y => π₁ (w y)) x = (frameDeriv e i w x).1 := fun x i =>
    frameDeriv_clm_apply e i π₁ (hw.mdifferentiableAt h0)
  have hV : ∀ x, covariantField (spinCoeff he)
      (fun i x => baseConnection he u i x - L (π₂ i (w x)) (imQ (direction he u x)))
      (fun x => π₁ (w x)) e x =
      fun i => spinorDeriv he u x (w x).2 (w x).1 (fun i => (frameDeriv e i w x).1) i := by
    intro x
    funext i
    rw [spinorDeriv_eq_covariantJet]
    simp only [covariantField, hdf, hLapply]
    rfl
  refine ((integral_congr_ae (ae_of_all _ fun x => congrArg (χ x * ·) ?_)).trans key).trans ?_
  swap
  · simp only [hV]
    rfl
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
  simp only [weitzenbockDensity, dirac_eq_sum]
  have hG : ∀ k, rightCurvature (fun i j m => structureFunction he i j m x)
      (fun i => baseConnection he u i x - (π₂ i (w x) / 2) • imQ (direction he u x))
      (fun i j => frameDeriv e i (baseConnection he u j) x
        - ((π₂ j (w x) / 2) • frameDeriv e i (fun y => imQ (direction he u y)) x
          + (π₂ j (frameDeriv e i w x) / 2) • imQ (direction he u x))) k =
      baseRemainder he u k x - (1 / 2 : ℝ) • (curvature he u x (w x).2
        (fun i => (frameDeriv e i w x).2) (k + 1) (k + 2) • imQ (direction he u x)) := fun k =>
    rightCurvature_eq hdir hn x (w x).2 (fun i => (frameDeriv e i w x).2) k
  simp only [hG]
  rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  refine eq_sub_of_add_eq ?_
  rw [add_assoc, ← Finset.sum_add_distrib, add_eq_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [spinorRemainder, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst',
    inner_add_right, ← cliffordCLM_apply, mul_sub, map_sub, mul_smul_comm, map_smul, smul_eq_mul,
    π₁]
  ring

/-- **The integrated square of the Dirac operator, smooth case.** -/
theorem integral_weitzenbockDensity_of_contMDiff [T2Space M] [CompactSpace M]
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {w : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w) :
    ∫ x, weitzenbockDensity he u x (w x, fun i => frameDeriv e i w x) ∂frameVolume e = 0 := by
  have hc : ∀ (i : Fin 3) (x : M), frameDeriv e i (fun _ => (1 : ℝ)) x = 0 := fun i x => by
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  simpa [hc] using integral_mul_weitzenbockDensity_of_contMDiff hdir hn hw
    (contMDiff_const (c := (1 : ℝ))) (HasCompactSupport.of_compactSpace _)

end Fields

end SeibergWitten
