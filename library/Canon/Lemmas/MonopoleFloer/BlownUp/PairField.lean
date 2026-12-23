/-
The terms of order zero of the monopole equations on a three-manifold have formal adjoints.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.DividedField
import Canon.Lemmas.MonopoleFloer.BlownUp.FlowExists

/-!
# The terms of order zero of the gradient in every order

On the triples `(ξ, a, Φ)` the gradient with the direction of the gauge orbit of `ξ` is a linear
operator of order one, a polynomial of degree two without derivatives and the perturbation.  The
polynomial is a product with constant coefficients of the triple and of `(0, 0, i Φ)`, so its
derivatives have formal adjoints of the same form in every order from the second on.  The
derivatives of a tame perturbation are symmetric.

## Main definition

* `MonopoleFloer.quadraticTerm he u w`: the polynomial.

## Main results

* `MonopoleFloer.exists_adjoint_lift`: products of sections have formal adjoints in every order.
* `MonopoleFloer.exists_pairField`: **the terms of order zero** and the formal adjoints of their
  derivatives are smooth in every order.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields jetNorm jetNorm_nonneg exists_jetNorm_bilin_le)
open FarTopology.InstantonClosed.Cylinder (inclusion_pow_embed_self)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul imQ imQ_re imQ_imI imQ_imJ imQ_imK)
open SemilinearFlow (IsFormalAdjoint)
open FurtherProofs.MonopoleKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

section Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The terms of degree two of the gradient with the action of the gauge group. -/
def quadraticTerm (w : Extended Y) : Field Y :=
  quadraticPart he u w.2 + (0, fun y => w.1 y • spinorSMul (direction he u y) Complex.I (w.2.2 y))

/-- The polynomial is a product with constant coefficients. -/
theorem extendedSection_quadraticTerm (w : Extended Y) (y : Y) :
    extendedSection (0, quadraticTerm he u w) y = WithLp.toLp 2
      ((1 / 2 : ℝ) • (spinorSMul (direction he u y) Complex.I (w.2.2 y) * star (w.2.2 y)),
        -((extendedSection w y).fst * spinorSMul (direction he u y) Complex.I (w.2.2 y))) := by
  have h2 : ∀ q : ℍ[ℝ], ∑ i, (w.2.1 y i / 2) • (imQ (Pi.single i 1) * q) =
      (1 / 2 : ℝ) • (imQ (w.2.1 y) * q) := fun q => by
    have h3 : imQ (w.2.1 y) = ∑ i, w.2.1 y i • imQ (Pi.single i 1) := by
      ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    rw [h3, Finset.sum_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, smul_smul]; ring_nf
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · ext <;> simp [extendedSection_apply, quadraticTerm, quadraticPart,
      imQ_re, imQ_imI, imQ_imJ, imQ_imK, spinorSMul, SeibergWitten.cliffordCLM_apply,
      Quaternion.inner_def] <;> ring1
  · simp [extendedSection_apply, quadraticTerm, quadraticPart, h2, spinorSMul]
    rw [sub_mul, smul_mul_assoc, Quaternion.coe_mul_eq_smul, sub_eq_add_neg]

end Algebra

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}

/-- **Products of sections** are bilinear in every order from the second on. -/
theorem exists_bilinear_lift {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] {T : Module.End ℝ (FrameFields e.isFrame P)} {hT : SolvableOperator T}
    (h : IsJetScale hT) (β : P →L[ℝ] P →L[ℝ] P) {n : ℕ} (hn : 2 ≤ n) :
    ∃ B : Completion (FrameFields e.isFrame P) →L[ℝ] Completion (FrameFields e.isFrame P) →L[ℝ]
        Completion (FrameFields e.isFrame P), ∀ v w, B (hT.embed n v) (hT.embed n w) =
      hT.embed n (.mk e.isFrame (fun y => β (v y) (w y))
        (contMDiff_bilin β v.contMDiff w.contMDiff)) := by
  let B : FrameFields e.isFrame P →ₗ[ℝ] FrameFields e.isFrame P →ₗ[ℝ]
      FrameFields e.isFrame P := LinearMap.mk₂ ℝ
    (fun w v => .mk e.isFrame (fun y => β (w y) (v y)) (contMDiff_bilin β w.contMDiff v.contMDiff))
    (fun w w' v => FrameFields.ext' (funext fun y => by simp))
    (fun c w v => FrameFields.ext' (funext fun y => by simp))
    (fun w v v' => FrameFields.ext' (funext fun y => by simp))
    (fun c w v => FrameFields.ext' (funext fun y => by simp))
  obtain ⟨C, hC0, hC⟩ := exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin β n hn
  obtain ⟨N, hN⟩ := h.exists_norm_embed_le n
  obtain ⟨R, hR⟩ := h.exists_jetNorm_le n
  have h0 (w : FrameFields e.isFrame P) : 0 ≤ jetNorm e.toFun n ⇑w := jetNorm_nonneg _ _
  have h1 (w : FrameFields e.isFrame P) :
      jetNorm e.toFun n ⇑w ≤ |R| * ‖(hT.shiftEquiv ^ n) w‖ := by
    rw [← hT.norm_embed]
    exact (hR w).trans (mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg _))
  have hB : hT.IsScaleBounded₂ n n n B := by
    refine ⟨|N| * (C * (|R| * |R|)), fun w v => ?_⟩
    rw [← hT.norm_embed]
    refine ((hN _).trans (mul_le_mul (le_abs_self N) (hC _ w.contMDiff _ v.contMDiff) (h0 _)
      (abs_nonneg N))).trans ?_
    rw [mul_assoc, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((mul_le_mul (h1 w) (h1 v) (h0 v)
      (by positivity)).trans_eq (by ring)) hC0) (abs_nonneg N)
  exact ⟨SolvableOperator.scaleMap₂ hB, SolvableOperator.scaleMap₂_embed hB⟩

/-- Bilinear maps have adjoints in the first argument. -/
theorem exists_adjoint_bilinear {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] (β : P →L[ℝ] P →L[ℝ] P) :
    ∃ β' : P →L[ℝ] P →L[ℝ] P, ∀ v w k, ⟪β v w, k⟫ = ⟪v, β' w k⟫ := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  let f : P →ₗ[ℝ] P →ₗ[ℝ] P := LinearMap.mk₂ ℝ
    (fun w k => ContinuousLinearMap.adjoint (β.flip w) k)
    (fun w w' k => by simp only [map_add, add_apply])
    (fun c w k => by simp only [map_smul, smul_apply])
    (fun w k k' => map_add _ _ _) (fun c w k => map_smul _ _ _)
  exact ⟨f.toContinuousBilinearMap, fun v w k =>
    (ContinuousLinearMap.adjoint_inner_right (β.flip w) v k).symm⟩

/-- **Products of sections** have formal adjoints in both arguments, in every order from the second
on. -/
theorem exists_adjoint_lift {P : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] {T : Module.End ℝ (FrameFields e.isFrame P)} {hT : SolvableOperator T}
    (h : IsJetScale hT) (β : P →L[ℝ] P →L[ℝ] P) {n : ℕ} (hn : 2 ≤ n) :
    ∃ B B₁ B₂ : Completion (FrameFields e.isFrame P) →L[ℝ]
        Completion (FrameFields e.isFrame P) →L[ℝ] Completion (FrameFields e.isFrame P),
      (∀ v w, B (hT.embed n v) (hT.embed n w) = hT.embed n (.mk e.isFrame
        (fun y => β (v y) (w y)) (contMDiff_bilin β v.contMDiff w.contMDiff))) ∧
      (∀ x, IsFormalAdjoint (hT.inclusion ^ n) (B.flip x) (B₁ x)) ∧
      ∀ x, IsFormalAdjoint (hT.inclusion ^ n) (B x) (B₂ x) := by
  obtain ⟨β₁, h1⟩ := exists_adjoint_bilinear β
  obtain ⟨β₂, h2⟩ := exists_adjoint_bilinear β.flip
  have hB := exists_bilinear_lift h β hn
  have hB₁ := exists_bilinear_lift h β₁ hn
  have hB₂ := exists_bilinear_lift h β₂ hn
  obtain ⟨B, hB⟩ := hB
  obtain ⟨B₁, hB₁⟩ := hB₁
  obtain ⟨B₂, hB₂⟩ := hB₂
  refine ⟨B, B₁, B₂, hB, .of_embed hT B.flip.continuous B₁.continuous (fun x v => hB v x) hB₁
    fun x v k => ?_, .of_embed hT B.continuous B₂.continuous hB hB₂ fun x v k => ?_⟩
  · rw [FrameFields.inner_def, FrameFields.inner_def]
    exact integral_congr_ae (ae_of_all _ fun y => h1 _ _ _)
  · rw [FrameFields.inner_def, FrameFields.inner_def]
    exact integral_congr_ae (ae_of_all _ fun y => h2 _ _ _)

/-- The product which gives the terms of degree two. -/
theorem exists_quadratic : ∃ β : SpinorPair →L[ℝ] SpinorPair →L[ℝ] SpinorPair, ∀ v w, β v w =
    WithLp.toLp 2 ((1 / 2 : ℝ) • (w.snd * star v.snd), -(v.fst * w.snd)) := by
  let f : SpinorPair →ₗ[ℝ] SpinorPair →ₗ[ℝ] SpinorPair := LinearMap.mk₂ ℝ
    (fun v w => WithLp.toLp 2 ((1 / 2 : ℝ) • (w.snd * star v.snd), -(v.fst * w.snd)))
    (fun v v' w => by
      rw [WithLp.add_snd, WithLp.add_fst, star_add, mul_add, smul_add, add_mul, neg_add]
      rfl)
    (fun c v w => by
      rw [WithLp.smul_snd, WithLp.smul_fst, Quaternion.star_smul, mul_smul_comm, smul_comm,
        smul_mul_assoc, ← smul_neg]
      rfl)
    (fun v w w' => by
      rw [WithLp.add_snd, add_mul, smul_add, mul_add, neg_add]
      rfl)
    (fun c v w => by
      rw [WithLp.smul_snd, smul_mul_assoc, smul_comm, mul_smul_comm, ← smul_neg]
      rfl)
  exact ⟨f.toContinuousBilinearMap, fun v w => rfl⟩

section Lift

variable {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}

include hu hu0

/-- **The terms of order zero** of the gradient with the direction of the gauge orbit are smooth in
every order from the second on, and so are the formal adjoints of their derivatives. -/
theorem exists_pairField
    (hJ : ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
      ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
        ∀ n, J (hT.embed n v) = hT.embed n w) (hJJ : ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫)
    {q : Field Y → Field Y} (hq : IsTame e.isFrame u q) {n : ℕ} (hn2 : 2 ≤ n) :
    ∃ (E : Completion (FrameFields e.isFrame SpinorPair) →
        Completion (FrameFields e.isFrame SpinorPair))
      (E' : Completion (FrameFields e.isFrame SpinorPair) →
        Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
          Completion (FrameFields e.isFrame SpinorPair)), ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ E' ∧
      (∀ x, IsFormalAdjoint (hT.inclusion ^ n) (fderiv ℝ E x) (E' x)) ∧
      ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
        ⇑w = extendedSection (0, gradient e.isFrame u (fun _ => 0) 0 +
          quadraticTerm e.isFrame u (extendedSection.symm ⇑v) + q (extendedSection.symm ⇑v).2) ∧
        E (hT.embed n v) = hT.embed n w := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hP := exists_contDiff_pairMap h hq hn2
  have hβ := exists_quadratic
  obtain ⟨β, hβ⟩ := hβ
  have hB := exists_adjoint_lift h β hn2
  obtain ⟨P, hPc, hPv, hPd⟩ := hP
  obtain ⟨B, B₁, B₂, hB, hB₁, hB₂⟩ := hB
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hG := isSmoothMap_gradient hn isSmoothMap_zero (he := e.isFrame) (u := u)
  let κ : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_extendedSection
    (w := (0, gradient e.isFrame u (fun _ => 0) 0)) ⟨contMDiff_const, isSmoothField_apply hG h0⟩)
  have hJR : IsFormalAdjoint (hT.inclusion ^ n) J (-J) := fun x y => by
    rw [← phase_inclusion_pow hJ, hJJ, neg_apply, map_neg, inner_neg_right,
      phase_inclusion_pow hJ]
  obtain ⟨L, -, hL⟩ := hq.exists_gradient
  have hPR : ∀ x, IsFormalAdjoint (hT.inclusion ^ n) (fderiv ℝ P x) (fderiv ℝ P x) :=
    .of_embed hT (hPc.continuous_fderiv (by simp)) (hPc.continuous_fderiv (by simp)) hPd hPd
      fun x v k => isSymmetric_perturbationOperator _ _ hL v k
  have hE := IsFormalAdjoint.add_quadratic hB₁ hB₂ hJR hPc hPR (hT.embed n κ)
  obtain ⟨A, h1, h2, h3⟩ := hE
  refine ⟨_, A, h1, h2, h3, fun v => ?_⟩
  have hjv := hJ v
  obtain ⟨j, hj, hJv⟩ := hjv
  let z : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_extendedSection
    (w := (0, q (extendedSection.symm ⇑v).2))
      ⟨contMDiff_const, isSmoothField_apply hq.smooth (isSmoothExtended_symm v.contMDiff).2⟩)
  have hjy (y : Y) : (j y).snd = spinorSMul (direction e.isFrame u y) Complex.I (v y).snd := by
    rw [hj, orbitDirection_one]
    rfl
  have h4 (a b c : Field Y) : extendedSection ((0 : Y → ℝ), a + b + c) =
      extendedSection (0, a) + extendedSection (0, b) + extendedSection (0, c) := by
    rw [← map_add, ← map_add]
    exact congrArg _ (Prod.ext (by simp) rfl)
  refine ⟨κ + .mk e.isFrame (fun y => β (v y) (j y))
    (contMDiff_bilin β v.contMDiff j.contMDiff) + z, funext fun y => ?_, ?_⟩
  · have h5 := extendedSection_quadraticTerm e.isFrame u (extendedSection.symm ⇑v) y
    rw [LinearEquiv.apply_symm_apply] at h5
    have h6 : β (v y) (j y) =
        extendedSection (0, quadraticTerm e.isFrame u (extendedSection.symm ⇑v)) y := by
      rw [h5, hβ, hjy]
      rfl
    exact (congrArg (fun r => κ y + r + z y) h6).trans (congrFun (h4 _ _ _) y).symm
  · refine Eq.trans ?_ ((map_add (hT.embed n) _ z).trans
      (congrArg (· + hT.embed n z) (map_add (hT.embed n) κ _))).symm
    exact congrArg₂ (· + ·) (congrArg (hT.embed n κ + ·)
      ((congrArg (B (hT.embed n v)) (hJv n)).trans (hB v j))) (hPv v z rfl)

end Lift

end MonopoleFloer
