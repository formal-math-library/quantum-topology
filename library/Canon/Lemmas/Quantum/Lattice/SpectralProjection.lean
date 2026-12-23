/-
Spectral projections of volume Hamiltonians as functional calculus.
-/
import Canon.Lemmas.LatticeDynamics.GapProjectionEigen
import Canon.Quantum.GroundSpace
import Canon.Quantum.Lattice.SpectralFlow

/-!
# Spectral projections and ground spaces

The spectral projection of a half-line of a Hermitian operator on `ℂ^ι` is its functional calculus
by the indicator of the half-line, the projection onto the ground space is the one at the lowest
spectral value, and the energy above a lower bound is small on the states below a level.

* `Quantum.SpectralFlow.spectralProjection_eq_gapProjection`
* `Quantum.SpectralFlow.starProjection_groundSpace_eq_gapProjection`
* `LatticeDynamics.norm_sub_smul_mul_gapProjection_le`
* `LatticeDynamics.exists_star_mul_self_eq_cfc`
-/

open Set

namespace LatticeDynamics

variable {A : Type*} [CStarAlgebra A]

/-- A function that is nonnegative and continuous on the spectrum gives an element `b⋆ b`. -/
theorem exists_star_mul_self_eq_cfc (z : A) (g : ℝ → ℝ) (hg : ContinuousOn g (spectrum ℝ z))
    (hnn : ∀ r ∈ spectrum ℝ z, 0 ≤ g r) : ∃ b, cfc g z = star b * b := by
  refine ⟨cfc (fun r => Real.sqrt (g r)) z, ?_⟩
  rw [(cfc_predicate (fun r => Real.sqrt (g r)) z : IsSelfAdjoint _).star_eq,
    ← cfc_mul _ _ z hg.sqrt hg.sqrt]
  exact cfc_congr fun r hr => (Real.mul_self_sqrt (hnn r hr)).symm

/-- A self-adjoint element above a lower bound `e` of its spectrum is `e + b⋆ b`. -/
theorem exists_star_mul_self_eq_sub_smul {H : A} (hH : IsSelfAdjoint H) {e : ℝ}
    (he : ∀ x ∈ spectrum ℝ H, e ≤ x) : ∃ b, H - (e : ℂ) • (1 : A) = star b * b := by
  obtain ⟨b, hb⟩ := exists_star_mul_self_eq_cfc H (fun x => x - e) (by fun_prop)
    fun x hx => sub_nonneg.2 (he x hx)
  exact ⟨b, by rw [← hb, cfc_sub _ _ H, cfc_id' ℝ H hH, cfc_const e H hH,
    Algebra.algebraMap_eq_smul_one, Complex.coe_smul]⟩

/-- Below the level `μ` the energy above a lower bound `e` of the spectrum is at most `μ - e`. -/
theorem norm_sub_smul_mul_gapProjection_le {H : A} (hH : IsSelfAdjoint H)
    (hfin : (spectrum ℝ H).Finite) {e μ : ℝ} (he : ∀ x ∈ spectrum ℝ H, e ≤ x) (heμ : e ≤ μ) :
    ‖(H - (e : ℂ) • (1 : A)) * gapProjection H μ‖ ≤ μ - e := by
  have h : (H - (e : ℂ) • (1 : A)) = cfc (fun x => x - e) H := by
    rw [cfc_sub _ _ H, cfc_id' ℝ H hH, cfc_const e H hH, Algebra.algebraMap_eq_smul_one,
      Complex.coe_smul]
  rw [h, gapProjection, ← cfc_mul _ _ H (hfin.continuousOn _) (hfin.continuousOn _)]
  refine norm_cfc_le (sub_nonneg.2 heμ) fun x hx => ?_
  by_cases hxμ : x ≤ μ
  · rw [indicator_of_mem (mem_Iic.2 hxμ), Pi.one_apply, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (he x hx))]
    linarith
  · rw [indicator_of_notMem (fun h => hxμ (mem_Iic.1 h)), mul_zero, norm_zero]
    linarith

/-- No spectrum in a gap above a level, from the gap condition above the lowest value. -/
theorem inter_Ioo_eq_empty_of_sInf_gap {S : Set ℝ} {γ : ℝ}
    (h : ∀ e ∈ S, e ≠ sInf S → sInf S + γ ≤ e) : S ∩ Ioo (sInf S) (sInf S + γ) = ∅ :=
  eq_empty_iff_forall_notMem.2 fun e ⟨he, h1, h2⟩ => (h e he h1.ne').not_gt h2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] {H : E →L[ℂ] E}

/-- The real spectrum of a self-adjoint operator in finite dimension is the set of its real
eigenvalues. -/
theorem mem_spectrum_real_iff_hasEigenvalue (hH : IsSelfAdjoint H) (e : ℝ) :
    e ∈ spectrum ℝ H ↔ Module.End.HasEigenvalue H.toLinearMap (e : ℂ) := by
  constructor
  · intro he
    have hne : pointProjection H e ≠ 0 := by
      intro h0
      rw [← cfc_zero ℝ H, pointProjection] at h0
      have h := eqOn_of_cfc_eq_cfc h0 ((finite_spectrum_real H).continuousOn _)
        ((finite_spectrum_real H).continuousOn _) hH he
      simp at h
    obtain ⟨v, hv⟩ : ∃ v, pointProjection H e v ≠ 0 := by
      by_contra! hall
      exact hne (ContinuousLinearMap.ext fun v => by rw [hall v, zero_apply])
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := pointProjection H e v)
      ⟨Module.End.mem_eigenspace_iff.2 (apply_pointProjection_apply hH e v), hv⟩
  · intro he hu
    obtain ⟨v, hv⟩ := he.exists_hasEigenvector
    have hv' : H v = (e : ℂ) • v := Module.End.mem_eigenspace_iff.1 hv.1
    obtain ⟨u, hu⟩ := hu
    apply hv.2
    have h0 : (algebraMap ℝ (E →L[ℂ] E) e - H) v = 0 := by
      rw [sub_apply, hv', Algebra.algebraMap_eq_smul_one, smul_apply,
        one_apply_eq_self, Complex.coe_smul, sub_self]
    rw [← hu] at h0
    have := congrArg (u⁻¹ : (E →L[ℂ] E)ˣ).val h0
    rwa [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self, map_zero] at this

end LatticeDynamics

namespace Quantum.SpectralFlow

open LatticeDynamics

variable {ι : Type*} [Fintype ι] {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}

/-- The spectral projection of a half-line is the functional calculus by its indicator. -/
theorem spectralProjection_eq_gapProjection (hH : IsSelfAdjoint H) (μ : ℝ) :
    spectralProjection H (Iic μ) = gapProjection H μ := by
  refine ContinuousLinearMap.IsStarProjection.ext isStarProjection_starProjection
    (isStarProjection_gapProjection H (finite_spectrum_real H) μ) ?_
  rw [spectralProjection, Submodule.range_starProjection, range_gapProjection hH]

/-- The ground energy of a Hermitian operator is the least point of its spectrum. -/
theorem groundEnergy_eq_sInf_spectrum (hH : IsSelfAdjoint H) :
    groundEnergy H = sInf (spectrum ℝ H) :=
  congrArg sInf (Set.ext fun e => (mem_spectrum_real_iff_hasEigenvalue hH e).symm)

/-- The projection onto the ground space is the spectral projection at the lowest spectral
value. -/
theorem starProjection_groundSpace_eq_gapProjection (hH : IsSelfAdjoint H) :
    (groundSpace H).starProjection = gapProjection H (sInf (spectrum ℝ H)) := by
  rw [← spectralProjection_eq_gapProjection hH, spectralProjection]
  congr 1
  rw [groundSpace, if_pos hH, groundEnergy_eq_sInf_spectrum hH]
  refine le_antisymm (le_iSup₂_of_le (sInf (spectrum ℝ H)) (mem_Iic.2 le_rfl) le_rfl)
    (iSup₂_le fun e he => ?_)
  rcases (mem_Iic.1 he).lt_or_eq with hlt | rfl
  · have h : ¬ Module.End.HasEigenvalue H.toLinearMap (e : ℂ) := fun h =>
      hlt.not_ge (csInf_le (finite_spectrum_real H).bddBelow
        ((mem_spectrum_real_iff_hasEigenvalue hH e).2 h))
    rw [Module.End.hasEigenvalue_iff, not_not] at h
    exact h.le.trans bot_le
  · exact le_rfl

end Quantum.SpectralFlow
