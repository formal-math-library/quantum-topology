/-
Generic perturbations make the spectrum of the Dirac operator at a reducible pair simple.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Operator
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Sum
import Canon.Lemmas.SpectralFlow.SimpleSpectrum

/-!
# Generic simple spectra at reducible pairs

The critical points of the blow-up over a reducible zero are non-degenerate only if the perturbed
Dirac operator there has no kernel and its eigenspaces are complex lines.  A family of tame
perturbations achieves this for generic parameters if the terms of first order in the spinor are
rich enough.

## Main result

* `MonopoleFloer.exists_isGδ_hasSimpleSpectrum`: generic parameters.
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
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of the perturbations of a family are bounded by the parameter. -/
theorem exists_fieldNorm_fieldDerivative_family_le (Q : TameFamily he u E) {x h : Field Y}
    (hx : IsSmoothField x) (hh : IsSmoothField h) :
    ∃ C : ℝ, ∀ ε, fieldNorm e 0 (fieldDerivative (Q.map ε) ![h] x) ≤ C * ‖ε‖ := by
  have hz := isSmoothFamily_add_smul hx hh
  obtain ⟨A, hA, h1⟩ := exists_fieldNorm_le_pathNormNat he 0
  obtain ⟨C, hC⟩ := Q.exists_pathNormNat_le 2 _ hz
  refine ⟨A * C, fun ε => ?_⟩
  have hw : IsSmoothFamily fun s : ℝ => Q.map ε (x + s • h) :=
    IsSmoothMap.isSmoothFamily (Q.isTame ε).smooth hz
  have h2 := h1 _ (MonopoleFloer.isSmoothFamily_timeDeriv hw 1) 0 (by simp)
  rw [timeDeriv_one] at h2
  rw [mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_left ((pathNormNat_succ_le he hw 1).2.1.trans (hC ε)) hA)

/-- **Generic simple spectra.**  At the reducible pair `(a, 0)` and a spinor `φ` let the derivatives
of the perturbations of the family see all spinors except the real multiples of `i φ`.  Then for
generic parameters the perturbed Dirac operator at `(a, 0)` has no kernel and its eigenspaces are
complex lines. -/
theorem exists_isGδ_hasSimpleSpectrum
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    [CompleteSpace E] {Q : TameFamily he u E} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hQ : ∀ φ η : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ η →
      φ ≠ 0 →
      (∀ ε, ∫ y, ⟪(fieldDerivative (Q.map ε) ![(0, φ)] (a, 0)).2 y, η y⟫ ∂frameVolume e = 0) →
      ∃ s : ℝ, η = fun y => s • spinorSMul (direction he u y) Complex.I (φ y)) :
    ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ ε ∈ G, HasSimpleSpectrum he u (q + Q.map ε) a := by
  have hn := contMDiff_direction he u hu hu0
  have hx : IsSmoothField ((a, 0) : Field Y) := ⟨ha, contMDiff_const⟩
  have hφ (φ : FrameFields he ℍ[ℝ]) : IsSmoothField ((0, φ) : Field Y) :=
    ⟨contMDiff_const, φ.contMDiff⟩
  have hs (ε) : IsSmoothMap (Q.map ε) := (Q.isTame ε).smooth
  have hD (ε) (φ : FrameFields he ℍ[ℝ]) := isSmoothField_fieldDerivative (hs ε) hx (hφ φ)
  have hq' (ε) : IsTame he u (q + Q.map ε) := isTame_add hu hu0 hq (Q.isTame ε)
  -- the terms of the perturbations and the complex structure
  let B : E →ₗ[ℝ] Module.End ℝ (FrameFields he ℍ[ℝ]) :=
    { toFun := fun ε =>
        { toFun := fun φ =>
            .mk he (fieldDerivative (Q.map ε) ![((0, φ) : Field Y)] (a, 0)).2 (hD ε φ).2
          map_add' := fun φ η => FrameFields.ext' (by
            have h := (hs ε).fieldDerivative_add hx (hφ φ) (hφ η)
            rw [Prod.mk_add_mk, add_zero] at h
            exact congrArg Prod.snd h)
          map_smul' := fun c φ => FrameFields.ext' (by
            have h := (hs ε).fieldDerivative_smul hx (hφ φ) c
            rw [Prod.smul_mk, smul_zero] at h
            exact congrArg Prod.snd h) }
      map_add' := fun ε δ => LinearMap.ext fun φ => FrameFields.ext' (by
        simp only [FrameFields.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          FrameFields.coe_add, map_add]
        exact congrArg Prod.snd (fieldDerivative_fun_add (hs ε) (hs δ) hx (hφ φ)))
      map_smul' := fun c ε => LinearMap.ext fun φ => FrameFields.ext' (by
        simp only [FrameFields.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          FrameFields.coe_smul, map_smul, RingHom.id_apply]
        exact funext fun y => (((hs ε).hasDerivAt_line hx (hφ φ) y).2.const_smul c).deriv) }
  let J : Module.End ℝ (FrameFields he ℍ[ℝ]) :=
    { toFun := fun φ => .mk he (fun y => spinorSMul (direction he u y) Complex.I (φ y))
        (contMDiff_spinorSMul hn contMDiff_const φ.contMDiff)
      map_add' := fun φ η => FrameFields.ext' (funext fun y => SeibergWitten.spinorSMul_add _ _ _ _)
      map_smul' := fun c φ =>
        FrameFields.ext' (funext fun y => SeibergWitten.spinorSMul_smul _ _ _ _) }
  have hT (ε) : reducibleOperator hu hu0 hq ha + B ε = reducibleOperator hu hu0 (hq' ε) ha := by
    refine LinearMap.ext fun φ => FrameFields.ext' ?_
    have h1 := fieldDerivative_reducible_spinor hu hu0 hq ha φ.contMDiff
    have h2 := fieldDerivative_reducible_spinor hu hu0 (hq' ε) ha φ.contMDiff
    have h3 : fieldDerivative (q + Q.map ε) ![((0, φ) : Field Y)] (a, 0) = _ :=
      fieldDerivative_fun_add hq.smooth (hs ε) hx (hφ φ)
    rw [fieldDerivative_gradient_eq_add hn (hq' ε).smooth hx (hφ φ), h3, ← add_assoc,
      ← fieldDerivative_gradient_eq_add hn hq.smooth hx (hφ φ), h1] at h2
    exact congrArg Prod.snd h2
  have hB (φ) : ∃ C : ℝ, ∀ ε, ‖B ε φ‖ ≤ C * ‖ε‖ := by
    obtain ⟨C, hC⟩ := exists_fieldNorm_fieldDerivative_family_le Q hx (hφ φ)
    refine ⟨C, fun ε => le_trans (le_of_eq ?_) ((sqrt_integral_spinor_le he (hD ε φ)).trans (hC ε))⟩
    rw [norm_eq_sqrt_real_inner, FrameFields.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    rfl
  obtain ⟨G, hG, hGd, h⟩ := SpectralFlow.exists_isGδ_simple (T := reducibleOperator hu hu0 hq ha)
    (J := J) (fun ε => hT ε ▸ solvableOperator_reducibleOperator hu hu0 (hq' ε) ha) hB
    (fun φ => integral_eq_zero_of_ae (ae_of_all _ fun y =>
      (real_inner_comm _ _).trans (inner_spinorSMul_I _)))
    (fun ε φ => hT ε ▸
      FrameFields.ext' (reducibleDirac_spinorSMul hu hu0 (hq' ε) ha φ.contMDiff _))
    fun φ η hφ0 h => (hQ φ η φ.contMDiff η.contMDiff (fun h0 => hφ0 (FrameFields.ext' h0)) h).imp
      fun s hs => FrameFields.ext' hs
  refine ⟨G, hG, hGd, fun ε hε μ φ η hφ hη hφ0 hφ' hη' => ?_⟩
  obtain ⟨hμ, s, t, hst⟩ := h ε hε μ (.mk he φ hφ) (.mk he η hη) (fun h0 => hφ0 (congrArg (⇑) h0))
    (hT ε ▸ FrameFields.ext' hφ') (hT ε ▸ FrameFields.ext' hη')
  exact ⟨hμ, ⟨s, t⟩, (congrArg (⇑) hst).trans (funext fun y =>
    (spinorSMul_re_add_im (direction he u y) ⟨s, t⟩ (φ y)).symm)⟩

end MonopoleFloer
