/-
The perturbed Dirac operator at reducible pairs.
-/
import Canon.Lemmas.MonopoleFloer.Reducible
import Canon.Lemmas.MonopoleFloer.SectionDeriv
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Morse
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Gauge

/-!
# The Dirac operator at a reducible pair

At a pair `(a, 0)` the derivative of the perturbed gradient splits: it takes one-forms to one-forms
and spinors to spinors.  On spinors it is the perturbed Dirac operator, which is symmetric, complex
linear and gauge equivariant.  An equation for it with a smooth right hand side can be solved if the
right hand side is orthogonal to the solutions of the homogeneous equation.

## Main results

* `MonopoleFloer.fieldDerivative_reducible`: the derivative of the gradient.
* `MonopoleFloer.integral_inner_reducibleDirac`: the operator is symmetric.
* `MonopoleFloer.reducibleDirac_gaugeField`: the operator is gauge equivariant.
* `MonopoleFloer.exists_reducibleDirac_sub_eq`: solutions of equations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {a b : Y → Fin 3 → ℝ} {φ η : Y → ℍ[ℝ]}

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- A multiple of a smooth map is smooth. -/
private theorem contMDiff_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Y → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (c : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (c • f) :=
  (c • ContinuousLinearMap.id ℝ V).contMDiff.comp hf

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- On the boundary of the blow-up the perturbed Dirac operator is the one at the reducible pair. -/
theorem spinorGradient_reducible :
    spinorGradient he u q ⟨a, 0, φ⟩ = reducibleDirac he u q a φ := by
  funext y
  simp [spinorGradient, blownPerturbation, reducibleDirac]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
  (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η)

include hu hu0 hq ha

/-- At a reducible pair the gradient has no spinor. -/
theorem gradient_reducible_snd : (gradient he u q (a, 0)).2 = 0 := by
  funext y
  have h1 := congrFun (apply_snd_eq_zero hq hu0 (contMDiff_direction he u hu hu0) ha) y
  have h2 := diracOperator_smul (he := he) (u := u) a 0 (φ := 0) contMDiff_const y
  rw [zero_smul, zero_smul] at h2
  simp [gradient, h1, h2]

section Spinor

include hφ

/-- The derivative of the gradient on spinors at a reducible pair is the Dirac operator. -/
theorem fieldDerivative_reducible_spinor : fieldDerivative (gradient he u q)
    ![((0, φ) : Field Y)] (a, 0) = (0, reducibleDirac he u q a φ) := by
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  refine Prod.ext (fst_fieldDerivative_gradient hu hu0 hq hx rfl hφ) ?_
  rw [← spinorGradient_reducible]
  exact (spinorGradient_eq_fieldDerivative hq hx rfl hφ).symm

/-- The Dirac operator takes smooth spinors to smooth spinors. -/
theorem contMDiff_reducibleDirac :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (reducibleDirac he u q a φ) := by
  have h := isSmoothField_fieldDerivative (isSmoothMap_gradient (contMDiff_direction he u hu hu0)
    hq.smooth) (x := (a, 0)) (h := (0, φ)) ⟨ha, contMDiff_const⟩ ⟨contMDiff_const, hφ⟩
  rw [fieldDerivative_reducible_spinor hu hu0 hq ha hφ] at h
  exact h.2

include hb in
/-- **The derivative of the gradient** at a reducible pair splits. -/
theorem fieldDerivative_reducible : fieldDerivative (gradient he u q) ![((b, φ) : Field Y)] (a, 0) =
    ((fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] (a, 0)).1,
      reducibleDirac he u q a φ) := by
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have h1 := (isSmoothMap_gradient (contMDiff_direction he u hu hu0) hq.smooth).fieldDerivative_add
    hx (h := (b, 0)) (k := (0, φ)) ⟨hb, contMDiff_const⟩ ⟨contMDiff_const, hφ⟩
  rw [Prod.mk_add_mk, add_zero, zero_add, fieldDerivative_reducible_spinor hu hu0 hq ha hφ] at h1
  refine h1.trans (Prod.ext (add_zero _) (funext fun y => ?_))
  have h2 (s : ℝ) : (gradient he u q ((a, 0) + s • ((b, 0) : Field Y))).2 y = 0 := by
    have h3 := gradient_reducible_snd hu hu0 hq (a := a + s • b) (ha.add (contMDiff_smul hb s))
    rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
    exact congrFun h3 y
  have h3 : (fieldDerivative (gradient he u q) ![((b, 0) : Field Y)] (a, 0)).2 y = 0 := by
    refine (congrArg (fun f : ℝ → ℍ[ℝ] => deriv f 0) (funext h2)).trans (deriv_const _ _)
  exact (congrArg (· + _) h3).trans (zero_add _)

/-- The Dirac operator is homogeneous. -/
theorem reducibleDirac_smul (c : ℝ) :
    reducibleDirac he u q a (c • φ) = c • reducibleDirac he u q a φ := by
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have h := (isSmoothMap_gradient (contMDiff_direction he u hu hu0) hq.smooth).fieldDerivative_smul
    hx (h := (0, φ)) ⟨contMDiff_const, hφ⟩ c
  rw [Prod.smul_mk, smul_zero, fieldDerivative_reducible_spinor hu hu0 hq ha hφ,
    fieldDerivative_reducible_spinor hu hu0 hq ha (contMDiff_smul hφ c)] at h
  exact congrArg Prod.snd h

/-- **The Dirac operator is gauge equivariant.** -/
theorem reducibleDirac_gaugeField {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    reducibleDirac he u q (gaugeField he u g (a, 0)).1
      (fun y => spinorSMul (direction he u y) (g y) (φ y)) =
        fun y => spinorSMul (direction he u y) (g y) (reducibleDirac he u q a φ y) := by
  have hn := contMDiff_direction he u hu hu0
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have h := fieldDerivative_gradient_gaugeField hu0 hn hq hg hx (h := (0, φ)) ⟨contMDiff_const, hφ⟩
  have h1 : gaugeField he u g (a, 0) = ((gaugeField he u g (a, 0)).1, 0) :=
    Prod.ext rfl (funext fun y => by simp [gaugeField, spinorSMul])
  rw [h1, turnField, fieldDerivative_reducible_spinor hu hu0 hq ha hφ,
    fieldDerivative_reducible_spinor hu hu0 hq (isSmoothField_gaugeField hn hg hx).1
      (contMDiff_spinorSMul hn hg.1 hφ)] at h
  exact congrArg Prod.snd h

include hη in
/-- The Dirac operator is additive. -/
theorem reducibleDirac_add : reducibleDirac he u q a (φ + η) =
    reducibleDirac he u q a φ + reducibleDirac he u q a η := by
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have h := (isSmoothMap_gradient (contMDiff_direction he u hu hu0) hq.smooth).fieldDerivative_add
    hx (h := (0, φ)) (k := (0, η)) ⟨contMDiff_const, hφ⟩ ⟨contMDiff_const, hη⟩
  rw [Prod.mk_add_mk, zero_add, fieldDerivative_reducible_spinor hu hu0 hq ha hφ,
    fieldDerivative_reducible_spinor hu hu0 hq ha hη,
    fieldDerivative_reducible_spinor hu hu0 hq ha (hφ.add hη)] at h
  exact congrArg Prod.snd h

/-- The Dirac operator is complex linear. -/
theorem reducibleDirac_spinorSMul (z : ℂ) :
    reducibleDirac he u q a (fun y => spinorSMul (direction he u y) z (φ y)) =
      fun y => spinorSMul (direction he u y) z (reducibleDirac he u q a φ y) := by
  have h := reducibleDirac_gaugeField hu hu0 hq ha hφ (const_mem_gaugeGroup Complex.norm_I)
  have h1 : (gaugeField he u (fun _ => Complex.I) (a, 0)).1 = a :=
    funext fun y => funext fun k => by simp [gaugeField, FrameHodge.frameDeriv_constant]
  have h2 : (fun y => spinorSMul (direction he u y) z (φ y)) =
      z.re • φ + z.im • fun y => spinorSMul (direction he u y) Complex.I (φ y) :=
    funext fun y => spinorSMul_re_add_im _ _ _
  have hI := contMDiff_spinorSMul (contMDiff_direction he u hu hu0)
    (contMDiff_const (c := Complex.I)) hφ
  rw [h1] at h
  rw [h2, reducibleDirac_add hu hu0 hq ha (contMDiff_smul hφ _) (contMDiff_smul hI _),
    reducibleDirac_smul hu hu0 hq ha hφ, reducibleDirac_smul hu hu0 hq ha hI, h]
  exact funext fun y => (spinorSMul_re_add_im _ _ _).symm

include hη in
/-- **The Dirac operator is symmetric.** -/
theorem integral_inner_reducibleDirac :
    ∫ y, ⟪reducibleDirac he u q a φ y, η y⟫ ∂frameVolume e =
      ∫ y, ⟪φ y, reducibleDirac he u q a η y⟫ ∂frameVolume e := by
  obtain ⟨L, hL⟩ := exists_isGradientOf_gradient hu hu0 hq
  have h := hL.fieldInner_fieldDerivative he (isSmoothMap_gradient
    (contMDiff_direction he u hu hu0) hq.smooth) (x := (a, 0)) (h := (0, φ)) (k := (0, η))
      ⟨ha, contMDiff_const⟩ ⟨contMDiff_const, hφ⟩ ⟨contMDiff_const, hη⟩
  rw [fieldDerivative_reducible_spinor hu hu0 hq ha hφ,
    fieldDerivative_reducible_spinor hu hu0 hq ha hη] at h
  simpa [fieldInner, real_inner_comm] using h

end Spinor

/-- **The Fredholm alternative** for the Dirac operator at a reducible pair. -/
theorem exists_reducibleDirac_sub_eq (μ : ℝ) {ρ : Y → ℍ[ℝ]} (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ρ)
    (h : ∀ ψ, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → reducibleDirac he u q a ψ = μ • ψ →
      ∫ y, ⟪ρ y, ψ y⟫ ∂frameVolume e = 0) :
    ∃ η, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η ∧ reducibleDirac he u q a η - μ • η = ρ := by
  have hn := contMDiff_direction he u hu hu0
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have key (v : FrameFields he SpinorPair) :
      (extendedSection.symm ⇑(sliceOperator hn hq.smooth hx v)).2.2 =
        reducibleDirac he u q a (extendedSection.symm ⇑v).2.2 := by
    have hv := isSmoothExtended_symm v.contMDiff
    rw [show ⇑(sliceOperator hn hq.smooth hx v) = _ from coe_sliceOperator hn hq.smooth hx v,
      LinearEquiv.symm_apply_apply]
    funext y
    have h1 := congrFun (congrArg Prod.snd (fieldDerivative_reducible hu hu0 hq ha hv.2.1 hv.2.2)) y
    simpa [pairHessian, orbitDirection, spinorSMul] using h1
  let f : FrameFields he SpinorPair := .mk he (extendedSection (0, (0, ρ)))
    (contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, hρ⟩)
  obtain ⟨v, hv, -⟩ := (solvableOperator_sliceOperator hq.smooth hx hq hu hu0
    hn).exists_apply_sub_eq μ (f := f) fun z hz => by
      refine Eq.trans ?_ (h _ (isSmoothExtended_symm z.contMDiff).2.2 ?_)
      · rw [FrameFields.inner_def]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        have h1 := inner_extendedSection (0, (0, ρ)) (extendedSection.symm ⇑z) y
        rw [LinearEquiv.apply_symm_apply] at h1
        exact h1.trans (by simp)
      · rw [← key, hz, FrameFields.coe_smul, map_smul]
        rfl
  refine ⟨_, (isSmoothExtended_symm v.contMDiff).2.2, ?_⟩
  rw [← key]
  have h1 : extendedSection.symm ⇑(sliceOperator hn hq.smooth hx v) -
      μ • extendedSection.symm ⇑v = (0, (0, ρ)) := by
    rw [← map_smul, ← map_sub, ← FrameFields.coe_smul, ← FrameFields.coe_sub, hv]
    exact extendedSection.symm_apply_apply _
  exact congrArg (fun w : Extended Y => w.2.2) h1

end MonopoleFloer
