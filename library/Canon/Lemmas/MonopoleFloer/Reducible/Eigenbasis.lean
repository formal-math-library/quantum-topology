/-
The eigenvectors of the perturbed Dirac operator at a reducible pair.
-/
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Canon.Lemmas.MonopoleFloer.FieldDerivative
import Canon.Lemmas.MonopoleFloer.Reducible.Operator
import Canon.Lemmas.SpectralFlow.ComplexEigenbasis

/-!
# The eigenvectors of the Dirac operator at a reducible pair

On a closed manifold the eigenvectors of the perturbed Dirac operator at a reducible pair can be
listed by the integers in the order of the eigenvalues, which are unbounded on both sides.  For the
latter a spinor is multiplied by the phases of a multiple of a function: this adds the multiple of a
fixed quadratic form to that of the Dirac operator, and the perturbation stays bounded.

## Main result

* `MonopoleFloer.exists_eigenbasis`: the list of eigenvectors.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module Filter
open FarTopology.InstantonClosed
open FurtherProofs.MonopoleKnot hiding clifford
open SeibergWitten (direction spinorSMul clifford contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a b : Y → Fin 3 → ℝ}

include he in
/-- Some smooth function is not constant. -/
private theorem exists_frameDeriv_ne_zero [CompactSpace Y] [T2Space Y] [Nonempty Y] :
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∃ y, frameDeriv e 0 f y ≠ 0 := by
  obtain ⟨n, F, hF, -, hi⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := Y)
  obtain ⟨y⟩ := ‹Nonempty Y›
  have h1 : frameDeriv e 0 F y ≠ 0 := fun h =>
    (he.linearIndependent (mem_univ y)).ne_zero 0 (hi y (h.trans (map_zero _).symm))
  obtain ⟨j, hj⟩ : ∃ j, frameDeriv e 0 F y j ≠ 0 := by
    by_contra! hc
    exact h1 (PiLp.ext hc)
  refine ⟨fun z => EuclideanSpace.proj (𝕜 := ℝ) j (F z),
    (EuclideanSpace.proj (𝕜 := ℝ) j).contMDiff.comp hF, y, ?_⟩
  rw [frameDeriv_clm_apply e 0 _ (hF.mdifferentiableAt (by simp))]
  exact hj

/-- The Dirac operator is affine in the connection. -/
private theorem diracOperator_add (s : ℝ) (φ : Y → ℍ[ℝ]) (y : Y) :
    diracOperator he u (fun z k => a z k + 2 * (s * b z k)) φ y = diracOperator he u a φ y -
      s • spinorSMul (direction he u y) Complex.I (clifford (b y) (φ y)) := by
  have h1 : (fun k => a y k + 2 * (s * b y k)) = a y + (2 * s) • b y :=
    funext fun k => by simp [mul_assoc]
  rw [diracOperator, diracOperator, h1, SeibergWitten.dirac_eq_add he u y (a y + (2 * s) • b y),
    SeibergWitten.dirac_eq_add he u y (a y), SeibergWitten.clifford_add_left,
    SeibergWitten.clifford_smul_left, SeibergWitten.spinorSMul_add, SeibergWitten.spinorSMul_smul]
  module

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))

/-- The complex structure on smooth spinors. -/
private def complexStructure : End ℝ (FrameFields he ℍ[ℝ]) where
  toFun φ := .mk he (fun y => spinorSMul (direction he u y) Complex.I (φ y))
    (contMDiff_spinorSMul hn contMDiff_const φ.contMDiff)
  map_add' φ ψ := FrameFields.ext' (funext fun y => by simp [SeibergWitten.spinorSMul_add])
  map_smul' c φ := FrameFields.ext' (funext fun y => by simp [SeibergWitten.spinorSMul_smul])

/-- The product with a one-form and the complex structure, on smooth spinors. -/
private def formOperator (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    End ℝ (FrameFields he ℍ[ℝ]) where
  toFun φ := .mk he (fun y => spinorSMul (direction he u y) Complex.I (clifford (b y) (φ y)))
    (contMDiff_spinorSMul hn contMDiff_const (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (SeibergWitten.imQCLM.contMDiff.comp hb) φ.contMDiff))
  map_add' φ ψ := FrameFields.ext' (funext fun y => by
    simp [SeibergWitten.clifford_add, SeibergWitten.spinorSMul_add])
  map_smul' c φ := FrameFields.ext' (funext fun y => by
    simp [SeibergWitten.clifford_smul, SeibergWitten.spinorSMul_smul])

private theorem inner_formOperator (n v : Fin 3 → ℝ) (p r : ℍ[ℝ]) :
    ⟪spinorSMul n Complex.I (clifford v p), r⟫ = ⟪p, spinorSMul n Complex.I (clifford v r)⟫ := by
  simp [Quaternion.inner_def, spinorSMul, clifford, SeibergWitten.imQ_re, SeibergWitten.imQ_imI,
    SeibergWitten.imQ_imJ, SeibergWitten.imQ_imK]
  ring

private theorem isSymmetric_formOperator (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
    (formOperator hn hb).IsSymmetric := fun φ ψ => by
  rw [FrameFields.inner_def, FrameFields.inner_def]
  exact integral_congr_ae (ae_of_all _ fun y => inner_formOperator _ _ _ _)

variable [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)

omit [T2Space Y] in
include hn hu0 ha in
/-- **Turned spinors**: the phases of `s f` add a multiple of a fixed form to that of the Dirac
operator. -/
private theorem exists_turned {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => frameDeriv e k f y)
    (φ : FrameFields he ℍ[ℝ]) (s : ℝ) : ∃ ψ : FrameFields he ℍ[ℝ], ‖ψ‖ = ‖φ‖ ∧
      ∫ y, ⟪diracOperator he u a ψ y, ψ y⟫ ∂frameVolume e =
        ∫ y, ⟪diracOperator he u a φ y, φ y⟫ ∂frameVolume e - s * ⟪formOperator hn hb φ, φ⟫ := by
  have hg := exp_mem_gaugeGroup hf s
  set g : Y → ℂ := fun y => Complex.exp ((s * f y : ℝ) * Complex.I)
  set a' : Y → Fin 3 → ℝ := fun y k => a y k + 2 * (s * frameDeriv e k f y) with ha'
  have ha's : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a' :=
    ha.add ((((2 * s) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hb).congr fun y =>
      funext fun k => by simp [mul_assoc])
  let ψ : FrameFields he ℍ[ℝ] := .mk he (fun y => spinorSMul (direction he u y) (g y) (φ y))
    (contMDiff_spinorSMul hn hg.1 φ.contMDiff)
  have h1 : gaugeField he u g (a', ⇑φ) = (a, ⇑ψ) := by
    refine Prod.ext ?_ rfl
    rw [gaugeField_exp hf]
    funext y k
    simp [orbitPath, ha']
  have h2 (y : Y) : diracOperator he u a ψ y =
      spinorSMul (direction he u y) (g y) (diracOperator he u a' φ y) := by
    have h3 := gradient_gaugeField_of_equivariant hu0 hn hg (q := fun _ => 0) (x := (a', ⇑φ))
      ⟨ha's, φ.contMDiff⟩ (Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul]))
    rw [h1] at h3
    simpa [gradient, turnField] using congrFun (congrArg Prod.snd h3) y
  have h4 (y : Y) (p r : ℍ[ℝ]) : ⟪spinorSMul (direction he u y) (g y) p,
      spinorSMul (direction he u y) (g y) r⟫ = ⟪p, r⟫ :=
    inner_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y) p r
  refine ⟨ψ, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, FrameFields.inner_def, FrameFields.inner_def]
    exact integral_congr_ae (ae_of_all _ fun y => h4 y _ _)
  · let D : FrameFields he ℍ[ℝ] := .mk he (diracOperator he u a φ)
      ((isSmoothField_gradient he hn (x := (a, ⇑φ)) ⟨ha, φ.contMDiff⟩).2.congr fun y => by
        simp [gradient])
    have h5 := integral_sub (FrameFields.integrable_inner D φ)
      ((FrameFields.integrable_inner (formOperator hn hb φ) φ).const_mul s)
    rw [integral_const_mul] at h5
    refine (integral_congr_ae (ae_of_all _ fun y => ?_)).trans h5
    show ⟪diracOperator he u a ψ y, ψ y⟫ = ⟪diracOperator he u a φ y, φ y⟫ - s * ⟪_, φ y⟫
    rw [h2]
    refine (h4 y _ _).trans ?_
    rw [ha', diracOperator_add, inner_sub_left, real_inner_smul_left]
    rfl

include hn hu0 ha in
/-- The quadratic form of the Dirac operator takes all values on spinors of some norm. -/
private theorem exists_integral_eq [Nonempty Y] : ∃ c, ∀ r, ∃ ψ : FrameFields he ℍ[ℝ], ‖ψ‖ = c ∧
    ∫ y, ⟪diracOperator he u a ψ y, ψ y⟫ ∂frameVolume e = r := by
  obtain ⟨f, hf, y, hy⟩ := exists_frameDeriv_ne_zero (he := he)
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => frameDeriv e k f y :=
    contMDiff_pi_space.2 fun k =>
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hf
  obtain ⟨φ, hφ⟩ : ∃ φ : FrameFields he ℍ[ℝ], ⟪formOperator hn hb φ, φ⟫ ≠ 0 := by
    by_contra! hc
    have h1 := (isSymmetric_formOperator hn hb).inner_map_self_eq_zero.1 hc
    have h2 : spinorSMul (direction he u y) Complex.I
        (clifford (fun k => frameDeriv e k f y) 1) = 0 :=
      congrArg (fun T : End ℝ (FrameFields he ℍ[ℝ]) => T (.mk he (fun _ => 1) contMDiff_const) y) h1
    have h3 := SeibergWitten.spinorSMul_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)) Complex.I (-Complex.I)
        (clifford (fun k => frameDeriv e k f y) 1)
    rw [h2] at h3
    refine hy (Eq.symm ?_)
    simpa [spinorSMul, clifford, SeibergWitten.imQ_imI] using congrArg QuaternionAlgebra.imI h3
  refine ⟨‖φ‖, fun r => ?_⟩
  obtain ⟨ψ, h1, h2⟩ := exists_turned hn hu0 ha hf hb φ
    ((∫ y, ⟪diracOperator he u a φ y, φ y⟫ ∂frameVolume e - r) / ⟪formOperator hn hb φ, φ⟫)
  refine ⟨ψ, h1, h2.trans ?_⟩
  rw [div_mul_cancel₀ _ hφ, sub_sub_cancel]

/-- The perturbation changes the quadratic form by a bounded one. -/
private theorem exists_abs_inner_sub_le : ∃ C, ∀ φ : FrameFields he ℍ[ℝ],
    |⟪reducibleOperator hu hu0 hq ha φ, φ⟫ -
      ∫ y, ⟪diracOperator he u a φ y, φ y⟫ ∂frameVolume e| ≤ C * ‖φ‖ ^ 2 := by
  have hn := contMDiff_direction he u hu hu0
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  obtain ⟨C, hC⟩ := exists_fieldNorm_fieldDerivative_le hq hx 0
  refine ⟨|C|, fun φ => ?_⟩
  have hh : IsSmoothField ((0, ⇑φ) : Field Y) := ⟨contMDiff_const, φ.contMDiff⟩
  have h1 := isSmoothField_fieldDerivative hq.smooth hx hh
  let w : FrameFields he ℍ[ℝ] := .mk he _ h1.2
  let D : FrameFields he ℍ[ℝ] := .mk he (diracOperator he u a φ)
    ((isSmoothField_gradient he hn (x := (a, ⇑φ)) ⟨ha, φ.contMDiff⟩).2.congr fun y => by
      simp [gradient])
  have h2 : ‖w‖ ≤ |C| * ‖φ‖ := by
    have h3 := (jetNorm_component_le he h1 0).1
    have h4 := fieldNorm_le_jetNorm he hh 0
    have h5 (v : FrameFields he ℍ[ℝ]) : jetNorm e 0 ⇑v = ‖v‖ := by
      simp [jetNorm, FrameFields.norm_eq]
    replace h3 := (h5 w).symm.trans_le h3
    have h6 : jetNorm e 0 (fun _ : Y => (0 : ℝ)) = 0 := by simp [jetNorm, meanNorm]
    simp only [Nat.cast_zero, zero_add, one_mul, Pi.zero_apply, h6, Finset.sum_const_zero,
      add_zero, h5] at h4
    rw [pow_zero, one_mul] at h3
    exact h3.trans ((hC _ hh).trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.sqrt_nonneg _)).trans (mul_le_mul_of_nonneg_left h4 (abs_nonneg C))))
  have h3 : reducibleOperator hu hu0 hq ha φ = D + w :=
    FrameFields.ext' (funext fun y => by
      simp [reducibleOperator, reducibleDirac, fieldDerivative_succ, fieldDerivative_zero, D, w])
  rw [h3, inner_add_left, FrameFields.inner_def D]
  refine (congrArg abs (add_sub_cancel_left _ _)).trans_le ((abs_real_inner_le_norm w φ).trans ?_)
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

include hu hu0 hq ha in
/-- **The eigenvectors of the Dirac operator** at a reducible pair, in the order of the eigenvalues.
Over the complex numbers they are orthonormal, and only zero is orthogonal to all of them. -/
theorem exists_eigenbasis [Nonempty Y] :
    ∃ (φ : ℤ → Y → ℍ[ℝ]) (μ : ℤ → ℝ), Monotone μ ∧ Tendsto μ atTop atTop ∧ Tendsto μ atBot atBot ∧
      (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ k) ∧ reducibleDirac he u q a (φ k) = μ k • φ k) ∧
      (∀ j k, ∫ y, ⟪φ j y, φ k y⟫ ∂frameVolume e = if j = k then 1 else 0) ∧
      (∀ j k, ∫ y, ⟪spinorSMul (direction he u y) Complex.I (φ j y), φ k y⟫ ∂frameVolume e = 0) ∧
      ∀ ψ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
        (∀ k, ∫ y, ⟪φ k y, ψ y⟫ ∂frameVolume e = 0 ∧
          ∫ y, ⟪spinorSMul (direction he u y) Complex.I (φ k y), ψ y⟫ ∂frameVolume e = 0) →
        ψ = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hd (y : Y) := SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)
  obtain ⟨c, hc⟩ := exists_integral_eq hn hu0 ha
  obtain ⟨C, hC⟩ := exists_abs_inner_sub_le hu hu0 hq ha
  have hJ (v : FrameFields he ℍ[ℝ]) : complexStructure hn (complexStructure hn v) = -v :=
    FrameFields.ext' (funext fun y => (SeibergWitten.spinorSMul_spinorSMul (hd y) _ _ _).trans
      (by simp [spinorSMul] : _ = -v y))
  have hJJ (v w : FrameFields he ℍ[ℝ]) :
      ⟪complexStructure hn v, complexStructure hn w⟫ = ⟪v, w⟫ := by
    rw [FrameFields.inner_def, FrameFields.inner_def]
    exact integral_congr_ae (ae_of_all _ fun y => inner_spinorSMul (hd y) Complex.norm_I _ _)
  have hTJ (v : FrameFields he ℍ[ℝ]) : reducibleOperator hu hu0 hq ha (complexStructure hn v) =
      complexStructure hn (reducibleOperator hu hu0 hq ha v) :=
    FrameFields.ext' (reducibleDirac_spinorSMul hu hu0 hq ha v.contMDiff Complex.I)
  obtain ⟨φ, μ, h1, h2, h3, h4, h5, h6, h7⟩ :=
    (solvableOperator_reducibleOperator hu hu0 hq ha).exists_complex_eigenbasis hJ hJJ hTJ
      (fun N => by
        obtain ⟨ψ, hψ, h1⟩ := hc (N * c ^ 2 + C * c ^ 2 + 1)
        have h2 := neg_le_of_abs_le (hC ψ)
        rw [h1, hψ] at h2
        exact ⟨ψ, by rw [hψ]; linarith⟩)
      fun N => by
        obtain ⟨ψ, hψ, h1⟩ := hc (N * c ^ 2 - C * c ^ 2 - 1)
        have h2 := le_of_abs_le (hC ψ)
        rw [h1, hψ] at h2
        exact ⟨ψ, by rw [hψ]; linarith⟩
  refine ⟨fun k => φ k, μ, h1, h2, h3, fun k => ⟨(φ k).contMDiff,
    congrArg (fun v : FrameFields he ℍ[ℝ] => ⇑v) (h4 k)⟩, fun j k => ?_, h6, fun ψ hψ h =>
      congrArg (fun v : FrameFields he ℍ[ℝ] => ⇑v) (h7 (.mk he ψ hψ) h)⟩
  rw [← h5, FrameFields.inner_def]

end MonopoleFloer
