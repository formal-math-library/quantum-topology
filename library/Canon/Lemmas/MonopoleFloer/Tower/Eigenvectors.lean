/-
The eigenvectors of the Dirac operator at a reducible pair.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Operator
import Canon.Lemmas.MonopoleFloer.Tower.Basic
import Canon.Lemmas.SpectralFlow.ComplexEigenbasis

/-!
# Eigenvectors of the Dirac operator

The Dirac operator at a reducible pair has infinitely many positive and infinitely many negative
eigenvalues: rapidly turning gauge transformations move its form on one spinor to plus and to minus
infinity.

## Main result

* `MonopoleFloer.HasOneZero.nonempty_diracBasis`: eigenvectors numbered by the integers.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot Filter
open SeibergWitten (direction spinorSMul contMDiff_direction direction_sq_add_sq_add_sq)
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}

omit [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Some smooth function has a derivative at the point `x` along a frame field. -/
private theorem exists_frameDeriv_ne_zero
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (i : Fin 3) (x : Y) :
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ frameDeriv e i f x ≠ 0 := by
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) (V := EuclideanSpace ℝ (Fin 3))
    (x := e i x) ((he.linearIndependent (mem_univ x)).ne_zero i)
  have h0 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => ℓ (extChartAt (𝓡 3) x y))
      (chartAt (EuclideanSpace ℝ (Fin 3)) x).source :=
    ℓ.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
  obtain ⟨f, hf, hfx⟩ := exists_contMDiff_eventuallyEq (eventually_of_mem
    ((chartAt (EuclideanSpace ℝ (Fin 3)) x).open_source.mem_nhds (mem_chart_source _ x))
      fun y hy => h0.contMDiffAt ((chartAt _ x).open_source.mem_nhds hy))
  have h1 := hasMFDerivAt_extChartAt (I := 𝓡 3) (mem_chart_source (EuclideanSpace ℝ (Fin 3)) x)
  rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ x)] at h1
  have h2 := (ℓ.hasFDerivAt.hasMFDerivAt.comp x h1).mfderiv
  refine ⟨f, hf, ((congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (e i x))
    (hfx.mfderiv_eq.trans h2)).trans ((congrArg ℓ
      (tangentCoordChange_self (mem_extChartAt_source x))).trans hℓ)).trans_ne one_ne_zero⟩

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)

omit [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
include hu hu0 ha in
/-- The form of the Dirac operator on a spinor that is turned by `exp (i s f)`. -/
private theorem inner_diracOperator_exp {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {φ ψ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (s : ℝ) (hψ : ψ = fun y =>
      spinorSMul (direction he u y) (Complex.exp ((s * f y : ℝ) * Complex.I)) (φ y)) (y : Y) :
    ⟪diracOperator he u a ψ y, ψ y⟫ = ⟪diracOperator he u a φ y, φ y⟫ - s *
      ⟪spinorSMul (direction he u y) Complex.I
        (SeibergWitten.clifford (fun k => frameDeriv e k f y) (φ y)), φ y⟫ := by
  have hn := contMDiff_direction he u hu hu0
  have hg := exp_mem_gaugeGroup hf s
  set b : Y → Fin 3 → ℝ := fun y k => a y k + 2 * (s * frameDeriv e k f y)
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b := contMDiff_pi_space.2 fun k =>
    (contMDiff_pi_space.1 ha k).add (contMDiff_const.mul (contMDiff_const.mul
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hf)))
  have h1 : gaugeField he u (fun y => Complex.exp ((s * f y : ℝ) * Complex.I)) (b, φ) = (a, ψ) :=
    Prod.ext ((congrArg Prod.fst (gaugeField_exp hf (b, φ) s)).trans
      (funext fun y => funext fun k => add_sub_cancel_right _ _)) hψ.symm
  have h2 := congrFun (congrArg Prod.snd (gradient_gaugeField_of_equivariant hu0 hn hg
    (q := fun _ => 0) (x := (b, φ)) ⟨hb, hφ⟩ (Prod.ext rfl (funext fun y => by
      simp [turnField, spinorSMul])))) y
  rw [h1] at h2
  simp only [gradient, turnField, Prod.snd_zero, Pi.zero_apply, add_zero] at h2
  have h3 : diracOperator he u b φ y = diracOperator he u a φ y - s • spinorSMul (direction he u y)
      Complex.I (SeibergWitten.clifford (fun k => frameDeriv e k f y) (φ y)) := by
    have h4 : b y = a y + (2 * s) • fun k => frameDeriv e k f y :=
      funext fun k => congrArg _ (mul_assoc 2 s _).symm
    simp only [diracOperator]
    rw [SeibergWitten.dirac_eq_add he u y (b y), SeibergWitten.dirac_eq_add he u y (a y), h4,
      SeibergWitten.clifford_add_left, SeibergWitten.clifford_smul_left,
      SeibergWitten.spinorSMul_add, SeibergWitten.spinorSMul_smul]
    module
  rw [h2, hψ, inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) (hg.2 y), h3,
    inner_sub_left, real_inner_smul_left]

/-- The form of the Dirac operator comes near every number on the spinors of one norm. -/
private theorem exists_abs_inner_reducibleOperator_sub_le : ∃ c k : ℝ, ∀ r : ℝ,
    ∃ v : FrameFields he ℍ[ℝ], ‖v‖ ^ 2 = k ∧
      |⟪reducibleOperator hu hu0 hq ha v, v⟫ - r| ≤ c * ‖v‖ ^ 2 := by
  have hn := contMDiff_direction he u hu hu0
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  obtain ⟨x⟩ : Nonempty Y := inferInstance
  obtain ⟨f, hf, hfx⟩ := exists_frameDeriv_ne_zero he 0 x
  have hc (φ : FrameFields he ℍ[ℝ]) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => spinorSMul
      (direction he u y) Complex.I (SeibergWitten.clifford (fun k => frameDeriv e k f y) (φ y)) :=
    contMDiff_spinorSMul hn contMDiff_const (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (SeibergWitten.imQCLM.contMDiff.comp (contMDiff_pi_space.2 fun k =>
        contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k) hf)) φ.contMDiff)
  let A : Module.End ℝ (FrameFields he ℍ[ℝ]) :=
    { toFun := fun φ => .mk he _ (hc φ)
      map_add' := fun φ η => FrameFields.ext' (funext fun y => by
        simp [SeibergWitten.clifford_add, SeibergWitten.spinorSMul_add])
      map_smul' := fun r φ => FrameFields.ext' (funext fun y => by
        simp [SeibergWitten.clifford_smul, SeibergWitten.spinorSMul_smul]) }
  have hA : A.IsSymmetric := fun φ η => integral_congr_ae (ae_of_all _ fun y => by
    simp only [A, LinearMap.coe_mk, AddHom.coe_mk, FrameFields.coe_mk, SeibergWitten.spinorSMul_I,
      SeibergWitten.clifford, Quaternion.inner_def]
    simp [SeibergWitten.imQ_re, SeibergWitten.imQ_imI, SeibergWitten.imQ_imJ,
      SeibergWitten.imQ_imK]
    ring)
  obtain ⟨φ, hφ⟩ : ∃ φ, ⟪A φ, φ⟫ ≠ 0 := by
    by_contra! h
    have h1 := DFunLike.congr_fun (congrArg (fun L : Module.End ℝ (FrameFields he ℍ[ℝ]) =>
      L (.mk he (fun _ => 1) contMDiff_const)) (hA.inner_map_self_eq_zero.1 h)) x
    simp only [A, LinearMap.coe_mk, AddHom.coe_mk, FrameFields.coe_mk, SeibergWitten.spinorSMul_I,
      SeibergWitten.clifford, LinearMap.zero_apply, FrameFields.coe_zero, Pi.zero_apply, mul_one,
      neg_eq_zero] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hfx (congrArg QuaternionAlgebra.imI h2)
    · have h3 := direction_sq_add_sq_add_sq he u (hu0 x)
      rw [← SeibergWitten.imQ_imI (direction he u x), ← SeibergWitten.imQ_imJ (direction he u x),
        ← SeibergWitten.imQ_imK (direction he u x), h2] at h3
      simp at h3
  have hK (φ : FrameFields he ℍ[ℝ]) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fieldDerivative q ![((0, ⇑φ) : Field Y)] (a, 0)).2 :=
    (isSmoothField_fieldDerivative hq.smooth hx ⟨contMDiff_const, φ.contMDiff⟩).2
  obtain ⟨C, hC⟩ := exists_fieldNorm_fieldDerivative_le hq hx 0
  have hKC (φ : FrameFields he ℍ[ℝ]) : ‖FrameFields.mk he _ (hK φ)‖ ≤ C * ‖φ‖ := by
    have h1 : IsSmoothField ((0, ⇑φ) : Field Y) := ⟨contMDiff_const, φ.contMDiff⟩
    have h2 := (jetNorm_component_le he (isSmoothField_fieldDerivative hq.smooth hx h1) 0).1
    have h3 : fieldNorm e 0 ((0, ⇑φ) : Field Y) = ‖φ‖ := by
      have h4 : 0 ≤ fieldNorm e 0 ((0, ⇑φ) : Field Y) := Real.sqrt_nonneg _
      rw [← sq_eq_sq₀ h4 (norm_nonneg _), fieldNorm_zero_sq,
        ← real_inner_self_eq_norm_sq, FrameFields.inner_def]
      simp
    rw [pow_zero, one_mul] at h2
    rw [FrameFields.norm_eq, ← h3]
    exact h2.trans (hC _ h1)
  set T := reducibleOperator hu hu0 hq ha
  have hT (φ : FrameFields he ℍ[ℝ]) (y : Y) :
      (T φ - .mk he _ (hK φ)) y = diracOperator he u a φ y := by
    simp [T, reducibleOperator, reducibleDirac, fieldDerivative]
  refine ⟨C, ‖φ‖ ^ 2, fun r => ?_⟩
  set s := (⟪T φ - .mk he _ (hK φ), φ⟫ - r) / ⟪A φ, φ⟫
  set ψ : FrameFields he ℍ[ℝ] :=
    .mk he _ (contMDiff_spinorSMul hn (exp_mem_gaugeGroup hf s).1 φ.contMDiff)
  have h1 : ‖ψ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact integral_congr_ae (ae_of_all _ fun y => inner_spinorSMul
      (direction_sq_add_sq_add_sq he u (hu0 y)) ((exp_mem_gaugeGroup hf s).2 y) _ _)
  have h2 : ⟪T ψ - .mk he _ (hK ψ), ψ⟫ = ⟪T φ - .mk he _ (hK φ) - s • A φ, φ⟫ :=
    integral_congr_ae (ae_of_all _ fun y => by
      simp only [FrameFields.coe_sub (T φ - _), FrameFields.coe_smul, Pi.sub_apply, Pi.smul_apply,
        inner_sub_left, real_inner_smul_left, hT]
      exact inner_diracOperator_exp hu hu0 ha hf φ.contMDiff s rfl y)
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hφ, sub_sub_cancel,
    sub_eq_iff_eq_add] at h2
  refine ⟨ψ, h1, ?_⟩
  rw [h2, add_sub_cancel_left, sq, ← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hKC ψ) (norm_nonneg _))

/-- **The eigenvectors of the Dirac operator**, numbered by the integers. -/
theorem HasOneZero.nonempty_diracBasis (h : HasOneZero he u q a) :
    Nonempty (DiracBasis he u q a) := by
  obtain ⟨hu, hu0, hq, -, ha, -, -, hs, -⟩ := h
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := direction_sq_add_sq_add_sq he u (hu0 y)
  set T := reducibleOperator hu hu0 hq ha
  have hT : SpectralFlow.SolvableOperator T := solvableOperator_reducibleOperator hu hu0 hq ha
  let J : Module.End ℝ (FrameFields he ℍ[ℝ]) :=
    { toFun := fun φ => .mk he _ (contMDiff_spinorSMul hn (contMDiff_const (c := Complex.I))
        φ.contMDiff)
      map_add' := fun φ η => FrameFields.ext' (funext fun y => by
        simp [SeibergWitten.spinorSMul_add])
      map_smul' := fun r φ => FrameFields.ext' (funext fun y => by
        simp [SeibergWitten.spinorSMul_smul]) }
  obtain ⟨c, k, hck⟩ := exists_abs_inner_reducibleOperator_sub_le hu hu0 hq ha
  have hJ (v : FrameFields he ℍ[ℝ]) : J (J v) = -v := FrameFields.ext' (funext fun y => by
    refine (SeibergWitten.spinorSMul_spinorSMul (hn1 y) _ _ (v y)).trans ?_
    rw [Complex.I_mul_I]
    exact (by simp [spinorSMul] : spinorSMul _ (-1) (v y) = -v y))
  have hJJ (v w : FrameFields he ℍ[ℝ]) : ⟪J v, J w⟫ = ⟪v, w⟫ :=
    integral_congr_ae (ae_of_all _ fun y => inner_spinorSMul (hn1 y) Complex.norm_I _ _)
  have hTJ (v : FrameFields he ℍ[ℝ]) : T (J v) = J (T v) :=
    FrameFields.ext' (reducibleDirac_spinorSMul hu hu0 hq ha v.contMDiff _)
  obtain ⟨φ, μ, hμ, htop, hbot, hTφ, hφ, hJφ, h0⟩ :=
    hT.toRegularOperator.exists_complex_eigenbasis hJ hJJ hTJ (fun N => by
      obtain ⟨v, rfl, hv⟩ := hck (N * k + c * k + 1)
      exact ⟨v, by linarith [neg_le_of_abs_le hv]⟩) fun N => by
      obtain ⟨v, rfl, hv⟩ := hck (N * k - c * k - 1)
      exact ⟨v, by linarith [le_of_abs_le hv]⟩
  have hφ0 (n : ℤ) : ⇑(φ n) ≠ 0 := fun h => by
    have h1 := hφ n n
    rw [if_pos rfl, show φ n = 0 from FrameFields.ext' h, inner_zero_left] at h1
    exact zero_ne_one h1
  have heig (n : ℤ) : reducibleDirac he u q a (φ n) = μ n • ⇑(φ n) :=
    congrArg DFunLike.coe (hTφ n)
  have hμ0 (n : ℤ) : μ n ≠ 0 :=
    (hs _ _ _ (φ n).contMDiff (φ n).contMDiff (hφ0 n) (heig n) (heig n)).1
  -- distinct eigenvectors have distinct eigenvalues
  have hμi : StrictMono μ := hμ.strictMono_of_injective fun i j hij => by
    by_contra hne
    obtain ⟨-, z, hz⟩ := hs _ _ _ (φ i).contMDiff (φ j).contMDiff (hφ0 i) (heig i) (hij ▸ heig j)
    have h1 : φ j = z.re • φ i + z.im • J (φ i) := FrameFields.ext' (hz.trans (funext fun y =>
      spinorSMul_re_add_im _ _ _))
    have h2 := hφ j j
    rw [if_pos rfl] at h2
    nth_rw 1 [h1] at h2
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hφ, hJφ, if_neg hne, mul_zero,
      mul_zero, add_zero] at h2
    exact zero_ne_one h2
  obtain ⟨m, hm, hmin⟩ : ∃ m, 0 < μ m ∧ ∀ n, 0 < μ n → m ≤ n := by
    obtain ⟨b, hb⟩ := (hbot.eventually_lt_atBot 0).exists
    exact Int.exists_least_of_bdd ⟨b, fun n hn => (hμi.lt_iff_lt.1 (hb.trans hn)).le⟩
      (htop.eventually_gt_atTop 0).exists
  have horth {ν ν' : ℝ} {v w : FrameFields he ℍ[ℝ]} (hw : T w = ν • w) (hv : T v = ν' • v)
      (h : ν ≠ ν') : ⟪w, v⟫ = 0 := by
    have h1 := hT.isSymmetric w v
    rw [hw, hv, real_inner_smul_left, real_inner_smul_right, ← sub_eq_zero, ← sub_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 h)
  refine ⟨fun n => μ (n + m), fun n => φ (n + m), fun i j hij => hμi (by simpa using hij),
    fun n hn => hm.trans_le (hμ (by omega)), fun n hn => lt_of_le_of_ne (not_lt.1 fun h => ?_)
      (hμ0 _), fun n => (φ _).contMDiff, fun n => ?_, fun n => heig _, fun ν v hv hv0 hvν => ?_,
        fun v hv hv0 => ?_⟩
  · have := hmin _ h
    omega
  · exact (integral_congr_ae (ae_of_all _ fun y => (real_inner_self_eq_norm_sq _).symm)).trans
      ((hφ _ _).trans (if_pos rfl))
  · obtain ⟨n, rfl⟩ : ∃ n, ν = μ n := by
      by_contra! hne
      have h1 : T (.mk he v hv) = ν • .mk he v hv := FrameFields.ext' hvν
      refine hv0 (congrArg DFunLike.coe (h0 (.mk he v hv) fun k =>
        ⟨horth (hTφ k) h1 (hne k).symm, horth ?_ h1 (hne k).symm⟩))
      rw [hTJ, hTφ, map_smul]
    obtain ⟨-, z, hz⟩ := hs _ _ _ (φ n).contMDiff hv (hφ0 n) (heig n) hvν
    exact ⟨n - m, z, by rw [sub_add_cancel], by rwa [sub_add_cancel]⟩
  · refine congrArg DFunLike.coe (h0 (.mk he v hv) fun k => ⟨?_, ?_⟩)
    · have h1 := hv0 (k - m) 1
      rw [sub_add_cancel] at h1
      rw [FrameFields.inner_def]
      simpa [spinorSMul] using h1
    · have h1 := hv0 (k - m) Complex.I
      rwa [sub_add_cancel] at h1

end MonopoleFloer
