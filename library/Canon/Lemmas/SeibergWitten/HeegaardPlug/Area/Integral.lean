/-
The integral of two-forms of a closed Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.Integral.Positive
import Canon.Lemmas.Manifold.Integral.ProductStokes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Area.Forms

/-!
# The integral of two-forms

* `SeibergWitten.HeegaardPlug.exists_integral`: on the two-forms of a closed Riemann surface there
  is a functional that vanishes on the exact ones and is positive on the nonnegative ones but zero.
-/

open Filter Set Topology FloerAnalysis.CPT
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

variable (S) in
/-- The smooth two-forms. -/
def smoothDensity : Submodule ℝ (S → ℝ) where
  carrier := {c | IsSmoothDensity c}
  zero_mem' := fun _ _ => contDiffOn_const.congr fun _ _ => zero_mul _
  add_mem' := fun ha hb e he => ((ha e he).add (hb e he)).congr fun _ _ => add_mul _ _ _
  smul_mem' := fun r _ ha e he => (contDiffOn_const.mul (ha e he)).congr fun _ _ => mul_assoc r _ _

/-- The area form is the determinant in the basis `1, i`. -/
theorem basisOneI_det (w : Fin 2 → ℂ) :
    Complex.basisOneI.det w = Manifold.ScalePlane.areaTwoForm w := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, w = ![a, b] := ⟨w 0, w 1, by ext i; fin_cases i <;> rfl⟩
  rw [Manifold.ScalePlane.areaTwoForm_apply, Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply]

/-- The integral of two-forms. -/
theorem exists_integral [CompactSpace S] : ∃ J : (S → ℝ) →ₗ[ℝ] ℝ,
    (∀ lam : S → ℂ →L[ℝ] ℝ, IsSmoothForm lam → J (curl lam) = 0) ∧
      ∀ c : S → ℝ, IsSmoothDensity c → (∀ p, 0 ≤ c p) → (∃ p, c p ≠ 0) → 0 < J c := by
  obtain ⟨o, ho⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation S
  have h2 : 2 = Module.finrank ℝ ℂ := Complex.finrank_real_complex.symm
  have hcont : ∀ {c : S → ℝ}, IsSmoothDensity c →
      Manifold.ContinuousInCharts 𝓘(ℝ, ℂ) (toTwoForm c) := fun hc =>
    (isSmoothForm_toTwoForm hc).continuousInCharts
  let J₀ : smoothDensity S →ₗ[ℝ] ℝ :=
    { toFun := fun c => Manifold.integral 𝓘(ℝ, ℂ) o (toTwoForm c)
      map_add' := fun a b => by
        rw [← Manifold.integral_add_of_continuousInCharts 𝓘(ℝ, ℂ) o (hcont a.2) (hcont b.2) h2]
        exact congrArg _ (funext fun p => add_smul _ _ _)
      map_smul' := fun r a => by
        refine Eq.trans (congrArg _ (funext fun p => ?_))
          (Manifold.integral_smul_top o h2 r (toTwoForm (a : S → ℝ)))
        exact mul_smul _ _ _ }
  obtain ⟨J, hJ⟩ := J₀.exists_extend
  have hJ' : ∀ {c : S → ℝ}, IsSmoothDensity c → J c = Manifold.integral 𝓘(ℝ, ℂ) o (toTwoForm c) :=
    fun {c} hc => DFunLike.congr_fun hJ (⟨c, hc⟩ : smoothDensity S)
  refine ⟨J, fun lam hlam => ?_, fun c hc h0 ⟨p, hp⟩ => ?_⟩
  · rw [hJ' (isSmoothDensity_curl hlam), ← extDeriv_toForm hlam]
    exact Manifold.integral_extDeriv_eq_zero o h2 (isSmoothForm_toForm hlam)
  · have hpos : ∀ (x : S) (v : Module.Basis (Fin (Module.finrank ℝ ℂ)) ℝ (TangentSpace 𝓘(ℝ, ℂ) x)),
        v.orientation = o.toFun x → 0 ≤ toTwoForm c x fun i => v (Fin.cast h2 i) := by
      intro x v hv
      rw [ho x] at hv
      have h1 := (Module.Basis.orientation_eq_iff_det_pos _ _).1 hv.symm
      refine mul_nonneg (h0 x) (h1.le.trans_eq ?_)
      exact (Module.Basis.det_reindex _ _ _).trans (basisOneI_det _)
    rw [hJ' hc]
    refine (Manifold.integral_nonneg_of_nonneg o (by simp) h2 hpos).lt_of_ne' fun h => hp ?_
    have h1 := Manifold.eq_zero_of_integral_eq_zero o (by simp) h2 hpos (hcont hc) h
    have h3 : c p * 1 = 0 := by
      have h4 := DFunLike.congr_fun (congrFun h1 p) ![(1 : ℂ), Complex.I]
      refine Eq.trans (congrArg (c p * ·) ?_) h4
      exact Eq.trans (by simp) (Manifold.ScalePlane.areaTwoForm_apply 1 Complex.I).symm
    simpa using h3

end SeibergWitten.HeegaardPlug
