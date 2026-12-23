/-
The standard framed sphere in the four-dimensional half-space.
-/
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The standard framed sphere in the half-space

The map `(x, v) ↦ (e^{v₁}, e^{v₀} x)` of `S² × ℝ²` into the interior of the half-space of `ℝ⁴`
is injective, with bijective differential: an explicit inverse recovers `x` in `ℝ³` and `v`.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.HalfSpace.SphereModel

/-- Space has dimension three. -/
theorem fact_finrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank

/-- The framed sphere in coordinates, as a map of `ℝ³ × ℝ²`. -/
def ambientCoord (q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![Real.exp (q.2 1), Real.exp (q.2 0) * q.1 0, Real.exp (q.2 0) * q.1 1,
    Real.exp (q.2 0) * q.1 2]

/-- The framed sphere in coordinates. -/
def coord (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  ambientCoord ((p.1 : EuclideanSpace ℝ (Fin 3)), p.2)

theorem contDiff_ambientCoord : ContDiff ℝ ∞ ambientCoord := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [ambientCoord] <;> fun_prop

/-- The framed sphere is smooth. -/
theorem contMDiff_coord :
    ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ coord :=
  contDiff_ambientCoord.comp_contMDiff
    (((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).comp contMDiff_fst).prodMk_space contMDiff_snd)

/-- The last three coordinates. -/
def tail (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![y 1, y 2, y 3]

/-- The inverse, with values in `ℝ³ × ℝ²`. -/
def inverse (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) :=
  (‖tail y‖⁻¹ • tail y, WithLp.toLp 2 ![Real.log ‖tail y‖, Real.log (y 0)])

theorem tail_coord (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    tail (coord p) = Real.exp (p.2 0) • (p.1 : EuclideanSpace ℝ (Fin 3)) := by
  ext i
  fin_cases i <;> simp [tail, coord, ambientCoord]

theorem norm_tail_coord
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    ‖tail (coord p)‖ = Real.exp (p.2 0) := by
  have h1 : ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  rw [tail_coord, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), h1, mul_one]

theorem coord_zero (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    coord p 0 = Real.exp (p.2 1) :=
  rfl

/-- The inverse recovers the point. -/
theorem inverse_coord
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    inverse (coord p) = ((p.1 : EuclideanSpace ℝ (Fin 3)), p.2) := by
  refine Prod.ext ?_ ?_
  · show ‖tail (coord p)‖⁻¹ • tail (coord p) = _
    rw [norm_tail_coord, tail_coord, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
  · ext i
    fin_cases i
    · show Real.log ‖tail (coord p)‖ = _
      rw [norm_tail_coord, Real.log_exp]
      rfl
    · show Real.log (coord p 0) = _
      rw [coord_zero, Real.log_exp]
      rfl

/-- The framed sphere is injective. -/
theorem injective_coord : Injective coord := by
  intro p q h
  have := congrArg inverse h
  rw [inverse_coord, inverse_coord, Prod.mk.injEq] at this
  exact Prod.ext (Subtype.ext this.1) this.2

theorem differentiableAt_inverse
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ inverse (coord p) := by
  have ht : DifferentiableAt ℝ tail (coord p) := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i <;> simp [tail] <;> fun_prop
  have hne : tail (coord p) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_tail_coord]
    exact (Real.exp_pos _).ne'
  have hn : DifferentiableAt ℝ (fun y => ‖tail y‖) (coord p) := ht.norm ℝ hne
  refine ((hn.inv (norm_ne_zero_iff.2 hne)).smul ht).prodMk ?_
  rw [differentiableAt_euclidean]
  intro i
  fin_cases i
  · exact hn.log (norm_ne_zero_iff.2 hne)
  · have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) => y 0) (coord p) := by fun_prop
    exact h0.log (by rw [coord_zero]; exact (Real.exp_pos _).ne')

/-- The differential of the framed sphere is injective. -/
theorem injective_mfderiv_coord
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    Injective (mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) coord p) := by
  intro v w hvw
  have key : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : EuclideanSpace ℝ (Fin 4) → F)
      (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → F),
      DifferentiableAt ℝ g (coord p) → h = g ∘ coord →
      mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, F) h p v = mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, F) h p w := by
    intro F _ _ g h hg hh
    subst hh
    rw [mfderiv_comp p hg.mdifferentiableAt ((contMDiff_coord p).mdifferentiableAt (by simp))]
    exact congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, F) g (coord p)) hvw
  have hd := differentiableAt_inverse p
  have hι : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) p.1 :=
    ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := 1))
      p.1).mdifferentiableAt (by simp)
  have h1 := key (fun y => (inverse y).1)
    (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) ∘ Prod.fst)
    hd.fst (funext fun q => by simp [inverse_coord])
  rw [mfderiv_comp p hι mdifferentiableAt_fst, mfderiv_fst] at h1
  have h2 := key (fun y => (inverse y).2) Prod.snd hd.snd (funext fun q => by simp [inverse_coord])
  rw [mfderiv_snd] at h2
  exact Prod.ext (injective_mvfderiv_subtypeVal_sphere p.1 h1) h2

/-- The differential of the framed sphere is bijective. -/
theorem bijective_mfderiv_coord
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) coord p) := by
  refine ⟨injective_mfderiv_coord p, ?_⟩
  let L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) coord p).toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) (by simp)).1
    (injective_mfderiv_coord p)

/-- The framed sphere in the half-space. -/
def framed (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    EuclideanHalfSpace 4 :=
  (𝓡∂ 4).symm (coord p)

/-- The coordinates of the framed sphere. -/
theorem val_framed
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    (framed p).1 = coord p :=
  val_symm (by rw [coord_zero]; exact (Real.exp_pos _).le)

end Manifold.HalfSpace.SphereModel
