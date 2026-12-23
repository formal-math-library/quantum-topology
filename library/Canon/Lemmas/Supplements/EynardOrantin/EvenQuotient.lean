/-
A curve in the variables `m` and `ℓ` and the same curve in the variables `m²` and `ℓ`.
-/
import Canon.Lemmas.Supplements.EynardOrantin.Exponent

/-!
# The two smooth models of `m² = (ℓ + 4) (ℓ + 1)²`

In the variables `m` and `ℓ` the smooth model of this curve is a sphere, and in the variables `m²`
and `ℓ` it is another one, of which the first is a double cover.

## Main results

* `Supplements.EvenCurve.exists_curves`: both are spectral curves of `u = log m` and `v = log ℓ`.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin
open scoped Topology Manifold OnePoint

namespace Supplements.EvenCurve

open Canon.Models.RiemannSphereOnePoint FurtherTheory FurtherTheory.SphereForms

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- In the variables `m²` and `ℓ` the smooth model of the curve is the sphere with the coordinate
`ℓ`. -/
theorem nonempty_spectralCurve_x {A B : Fin 0 → ℝ → OnePoint ℂ} :
    Nonempty (SpectralCurve x Parabola.ℓ A B) := by
  refine (nonempty_spectralCurve_iff (FurtherTheory.Sphere.isMarking A B)
    (fun p => ⟨meromorphicAt_x p, Parabola.meromorphicAt_ℓ p⟩) ⟨_, finite_singleton _,
      Parabola.injOn_of_injective fun s t e => congrArg Prod.snd e⟩ ⟨(1 : ℂ), ?_, ?_⟩).2
      fun p hp => ?_
  · show AnalyticAt ℂ (fun s : ℂ => s) _
    fun_prop
  · exact one_ne_zero
  obtain rfl := (pos_iff_x p).1 hp
  have h1 : HasDerivAt (fun z : ℂ => 3 * (z + 3) / ((z + 4) * (z + 1)) / 2) (-3 / 4) (-3) := by
    have h2 : HasDerivAt (fun z : ℂ => (z + 4) * (z + 1)) (-1) (-3) :=
      (((hasDerivAt_id _).add_const 4).mul ((hasDerivAt_id _).add_const 1)).congr_deriv
        (by norm_num)
    exact (((((hasDerivAt_id _).add_const 3).const_mul 3).fun_div h2 (by norm_num)).div_const
      2).congr_deriv (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change deriv (chartCoeff (fun p => dlog x p / 2) _) _ ≠ 0
    rw [chartCoeff_dlog_x, SphereForms.extChartAt_coe,
      (eventuallyEq_dlog_x (by norm_num)).deriv_eq, h1.deriv]
    norm_num
  · show AnalyticAt ℂ (fun s : ℂ => s) _
    fun_prop
  · show (-3 : ℂ) ≠ 0
    norm_num
  · rw [dlog, SphereForms.extChartAt_coe]
    show logDeriv (fun s : ℂ => s) (-3) ≠ 0
    simp [logDeriv_apply]

/-- **The two models of the curve `m² = (ℓ + 4) (ℓ + 1)²`**: the sphere is a spectral curve of
`u = log m` and `v = log ℓ` for the functions `m` and `ℓ` and, in another way, for `m²` and `ℓ`.
The double cover of the second by the first carries the functions, and the ramification points are
the preimages of those of the second. -/
theorem exists_curves {A B : Fin 0 → ℝ → OnePoint ℂ} :
    ∃ (S₁ : SpectralCurve m ℓ A B 1) (S₂ : SpectralCurve x Parabola.ℓ A B),
      Function.Surjective cover ∧ (∀ s t : ℂ, cover s = cover t ↔ t = s ∨ t = -s) ∧
        ∀ p, x (cover p) = m p ^ 2 ∧ Parabola.ℓ (cover p) = ℓ p ∧
          (p ∈ S₁.ramification ↔ cover p ∈ S₂.ramification) := by
  obtain ⟨S₁⟩ := nonempty_spectralCurve (A := A) (B := B)
  obtain ⟨S₂⟩ := nonempty_spectralCurve_x (A := A) (B := B)
  refine ⟨S₁, S₂, surjective_cover, cover_coe_eq_iff, fun p => ⟨x_cover p, ℓ_cover p, ?_⟩⟩
  have h : (fun p => dlog m p / (1 : ℕ)) = dlog m := funext fun p => by simp
  rw [S₁.mem_ramification, h, pos_iff]
  refine Iff.trans ?_ ((S₂.mem_ramification _).trans (pos_iff_x _)).symm
  induction p using OnePoint.rec with
  | infty => simp [cover]
  | coe s =>
    have h1 : cover s = (-3 : ℂ) ↔ s ^ 2 - 4 = -3 := OnePoint.coe_eq_coe
    rw [h1, OnePoint.coe_eq_coe, OnePoint.coe_eq_coe, ← sq_eq_one_iff]
    exact ⟨fun e => by rw [e]; norm_num, fun e => by linear_combination e⟩

end Supplements.EvenCurve

end
