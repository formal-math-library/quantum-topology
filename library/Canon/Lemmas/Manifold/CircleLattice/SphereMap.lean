/-
Pull-backs of classes of the two-sphere to a three-manifold.
-/
import Canon.Lemmas.Manifold.AngularForm.SphereArea
import Canon.Lemmas.Manifold.CircleLattice.TwoForms
import Canon.Lemmas.Manifold.DeRhamPeriods.Naturality
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge
import Canon.Lemmas.FurtherNotions.WeightFiltration.DeRham.ClosedManifold
import Canon.Lemmas.SeibergWitten.ChernFormClosed
import Canon.Lemmas.SeibergWitten.ChernFormClosed.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Maps of a three-manifold to the two-sphere and the second cohomology

If the pull-back of the area form of the sphere has zero products with the angular forms of a
closed oriented three-manifold, the map kills the second real cohomology of the sphere.

## Main results

* `CircleLattice.map_sphere_eq_zero`.
-/

open Set Module Manifold Manifold.LocalCohomology Manifold.DeRhamPeriods AlgebraicTopology
open FurtherNotions.WeightFiltration (isPeriodDetermined_manifold mem_cocyclesOn_unrestricted)
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace CircleLattice

/-- The area form of the unit sphere. -/
def areaForm : (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
    TangentSpace (𝓡 2) v [⋀^Fin 2]→L[ℝ] ℝ :=
  pullback (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) (fun v => (v : EuclideanSpace ℝ (Fin 3)).ofLp)
    SeibergWitten.solidAngle

theorem contMDiff_ofLp_coe : ContMDiff (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) ∞
    fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (v : EuclideanSpace ℝ (Fin 3)).ofLp :=
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  (EuclideanSpace.equiv (Fin 3) ℝ).contDiff.contMDiff.comp contMDiff_coe_sphere

/-- The integral of the area form is `4 π`. -/
theorem integral_areaForm :
    Manifold.integral (𝓡 2) (Manifold.sphereOrientation 2) areaForm = 4 * Real.pi := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [AngularForm.integral_sphere_det (n := 2) (b := areaForm) fun v η => ?_]
  · rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
      one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
    push_cast
    ring
  · set L := mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      EuclideanSpace ℝ (Fin 3)) v
    have hL : ∀ w, mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ)
        (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          (v : EuclideanSpace ℝ (Fin 3)).ofLp) v w = (L w).ofLp := fun w => by
      have h1 := mfderiv_comp v (g := EuclideanSpace.equiv (Fin 3) ℝ)
        (EuclideanSpace.equiv (Fin 3) ℝ).differentiableAt.mdifferentiableAt
        ((contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiable (by simp) v)
      refine (DFunLike.congr_fun h1 w).trans ?_
      show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, Fin 3 → ℝ)
        (EuclideanSpace.equiv (Fin 3) ℝ) _ _ = _
      rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
      rfl
    have h2 : areaForm v η = SeibergWitten.solidAngleForm (v : EuclideanSpace ℝ (Fin 3)).ofLp
        ![(L (η 0)).ofLp, (L (η 1)).ofLp] := by
      rw [areaForm, pullback_apply]
      refine congrArg (SeibergWitten.solidAngleForm _) (funext fun i => ?_)
      fin_cases i
      · exact hL _
      · exact hL _
    rw [h2, SeibergWitten.solidAngleForm_apply, Basis.det_apply, Matrix.det_fin_three,
      Fin.sum_univ_three]
    have e2 : (Fin.cons (v : EuclideanSpace ℝ (Fin 3)) fun i => L (η i) :
      Fin 3 → EuclideanSpace ℝ (Fin 3)) 2 = L (η 1) := rfl
    simp [Basis.toMatrix_apply, e2]
    ring

/-- The integral of the area form is not zero. -/
theorem integral_areaForm_ne_zero :
    Manifold.integral (𝓡 2) (Manifold.sphereOrientation 2) areaForm ≠ 0 := by
  rw [integral_areaForm]
  positivity

/-- **A form of top degree is exact** on a closed connected manifold when its integral vanishes. -/
theorem exists_extDeriv_eq_of_integral_eq_zero {k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (k + 1))) M]
    [IsManifold (𝓡 (k + 1)) ∞ M] (o : Manifold.Orientation (𝓡 (k + 1)) M)
    {ν : (x : M) → TangentSpace (𝓡 (k + 1)) x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hν : IsSmoothForm (𝓡 (k + 1)) ν) (h0 : Manifold.integral (𝓡 (k + 1)) o ν = 0) :
    ∃ β : (x : M) → TangentSpace (𝓡 (k + 1)) x [⋀^Fin k]→L[ℝ] ℝ,
      IsSmoothForm (𝓡 (k + 1)) β ∧ Manifold.extDeriv (𝓡 (k + 1)) β = ν := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1 := finrank_euclideanSpace_fin
  have hc : ν ∈ cocyclesOn (I := 𝓡 (k + 1)) unrestricted univ (k + 1) :=
    mem_cocyclesOn_unrestricted.2
      ⟨hν, eq_zero_of_finrank_lt (by omega) _⟩
  obtain ⟨β, hβ, hβd⟩ := mem_coboundariesOn_of_pairing_eq_zero (q := 0)
    (isDualityDetermined_of_isCompact (o := o) isCompact_univ) hfin.symm hc fun θ hθ => by
      obtain ⟨hθs, hθd⟩ := mem_cocyclesOn_unrestricted.1 hθ
      obtain ⟨x₀⟩ : Nonempty M := inferInstance
      have h1 : pairing o ν θ = pairing o θ ν := by
        rw [pairing, wedgeForms_comm, Nat.mul_zero, pow_zero, one_smul, integral_castForm]
        rfl
      rw [h1, pairing_degree_zero (t := θ x₀ ![]) (by omega) fun x => Or.inl
        (eq_of_extDeriv_eq_zero hθs hθd x x₀), h0, mul_zero]
  exact ⟨β, isSmoothForm_of_forall_contDiffWithinAt fun x => (hβ x (mem_univ x)).1,
    funext fun x => hβd x (mem_univ x)⟩

/-- A two-form of the sphere is a multiple of the area form up to an exact form. -/
theorem exists_eq_smul_areaForm_add {η : (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      TangentSpace (𝓡 2) v [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 2) η) :
    ∃ (t : ℝ) (β : (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      TangentSpace (𝓡 2) v [⋀^Fin 1]→L[ℝ] ℝ),
      IsSmoothForm (𝓡 2) β ∧ η = t • areaForm + Manifold.extDeriv (𝓡 2) β := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have ha : IsSmoothForm (𝓡 2) areaForm :=
    SeibergWitten.isSmoothForm_solidAngle.pullback contMDiff_ofLp_coe
  set t := Manifold.integral (𝓡 2) (Manifold.sphereOrientation 2) η /
    Manifold.integral (𝓡 2) (Manifold.sphereOrientation 2) areaForm with ht
  have hνs : IsSmoothForm (𝓡 2) (η - t • areaForm) := hη.sub (ha.const_smul t)
  obtain ⟨β, hβ, hβd⟩ := exists_extDeriv_eq_of_integral_eq_zero (k := 1)
    (Manifold.sphereOrientation 2) hνs (by
      have h1 := integral_add_of_continuousInCharts (I := 𝓡 2) (Manifold.sphereOrientation 2)
        hνs.continuousInCharts (ha.const_smul t).continuousInCharts hfin.symm
      rw [integral_smul_form (I := 𝓡 2) _ t areaForm hfin.symm, ht,
        div_mul_cancel₀ _ integral_areaForm_ne_zero] at h1
      have h2 : (fun x => (η - t • areaForm) x + (t • areaForm) x) = η :=
        sub_add_cancel η (t • areaForm)
      rw [h2] at h1
      linarith)
  exact ⟨t, β, hβ, by rw [hβd, add_sub_cancel]⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **A map to the sphere kills the second cohomology** when the products of the pull-back of the
area form with the angular forms have zero integral. -/
theorem map_sphere_eq_zero (o : Manifold.Orientation (𝓡 3) M)
    {f : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hf : ContMDiff (𝓡 3) (𝓡 2) ∞ f)
    (h : ∀ F : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F → (∀ x, ‖F x‖ = 1) →
      Manifold.integral (𝓡 3) o (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
        (angularForm (𝓡 3) F) (pullback (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ)
          (fun x => (f x : EuclideanSpace ℝ (Fin 3)).ofLp) SeibergWitten.solidAngle)) = 0)
    (ξ : relativeCohomology ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ ∅ 2) :
    relativeCohomology.map ℝ ℝ 2 ⟨f, hf.continuous⟩ (mapsTo_empty _ _) ξ = 0 := by
  have hcomp : pullback (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ)
      (fun x => (f x : EuclideanSpace ℝ (Fin 3)).ofLp) SeibergWitten.solidAngle =
        pullback (𝓡 3) (𝓡 2) f areaForm :=
    pullback_comp (contMDiff_ofLp_coe.mdifferentiable (by simp)) (hf.mdifferentiable (by simp)) _
  have ha : IsSmoothForm (𝓡 2) areaForm :=
    SeibergWitten.isSmoothForm_solidAngle.pullback contMDiff_ofLp_coe
  have hda : Manifold.extDeriv (𝓡 2) areaForm = 0 :=
    eq_zero_of_finrank_lt (by rw [finrank_euclideanSpace_fin]; omega) _
  rw [hcomp] at h
  obtain ⟨γ, hγ, hγd⟩ := exists_extDeriv_eq_of_integral_angularForm o (ha.pullback hf)
    (by rw [extDeriv_pullback ha hf, hda, pullback_zero]) h
  obtain ⟨η, hη, hξ⟩ := (isPeriodDetermined_manifold (n := 2)).exists_cocycle_hasPeriods ξ
  obtain ⟨t, β, hβ, rfl⟩ := exists_eq_smul_areaForm_add (mem_cocyclesOn_unrestricted.1 hη).1
  refine (isPeriodDetermined_manifold (n := 3)).eq_zero_of_hasPeriods_zero fun z hz => ?_
  have hvan : IntegralVanishesOn (I := 𝓡 3) unrestricted (∅ : Set M) := fun k U _ η _ c hc => by
    have hc0 : c = 0 := Finsupp.support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem
      fun σ hσ => (hc.2 hσ ⟨stdSimplex.vertex 0, rfl⟩).2
    rw [hc0, map_zero]
  have hβ' := hβ.pullback hf
  rw [hξ.map hf (mapsTo_empty _ _) z hz, schainIntegral_zero]
  have hex : pullback (𝓡 3) (𝓡 2) f (t • areaForm + Manifold.extDeriv (𝓡 2) β) ∈
      coboundariesOn (I := 𝓡 3) unrestricted univ 2 := by
    refine ⟨t • γ + pullback (𝓡 3) (𝓡 2) f β, IsSmoothForm.mem_smoothFormsOn_unrestricted
      ((hγ.const_smul t).add hβ') univ, fun x _ => ?_⟩
    rw [extDeriv_add (hγ.const_smul t) hβ', Manifold.extDeriv_smul, hγd, extDeriv_pullback hβ hf,
      pullback_add, pullback_smul]
  exact schainIntegral_eq_zero_of_mem_coboundariesOn hvan isOpen_univ hex hz

end CircleLattice
