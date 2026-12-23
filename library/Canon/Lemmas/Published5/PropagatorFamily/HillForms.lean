/-
One-forms on pairs of points of the three-sphere.
-/
import Canon.Lemmas.Manifold3.KKT.Primitive.Existence
import Canon.Lemmas.Published5.PropagatorFamily.TimeComponent
import Canon.Lemmas.Published5.PropagatorFamily.TurnedFrames

/-!
# One-forms on pairs of points of the three-sphere

From the function `ψ` on the three-sphere, which vanishes near infinity, come two one-forms on the
pairs of points: `ψ(x) dψ(y) - ψ(y) dψ(x)`, which is not closed and vanishes on the boundary of the
configuration space, and `dψ(y) - dψ(x)`, which is closed and does not vanish where one of the
points is at infinity.  Both change sign under the exchange of the points.

## Main definitions

* `Published5.crossForm`: the first form.
* `Published5.riseForm`: the second form.
-/

open Set Filter Module Manifold Manifold.PropagatorSanity Manifold3.KKT
open scoped ContDiff Topology

noncomputable section

namespace Published5

open PropagatorWitnesses (end₃ inv₃)
attribute [local instance] PropagatorWitnesses.chartedSpace PropagatorWitnesses.isManifold

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E × E) (ModelProd E E) := (𝓡 3).prod (𝓡 3)

/-- The function `ψ` of the first point. -/
def hillFirst (p : S × S) : ℝ := hill p.1

/-- The function `ψ` of the second point. -/
def hillSecond (p : S × S) : ℝ := hill p.2

/-- The function of the first point is smooth. -/
theorem contMDiff_hillFirst : ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ hillFirst := contMDiff_hill.comp contMDiff_fst

/-- The function of the second point is smooth. -/
theorem contMDiff_hillSecond : ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ hillSecond :=
  contMDiff_hill.comp contMDiff_snd

/-- The derivative of `ψ` at a point, on a vector. -/
def slope (x : S) (a : E) : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) hill x a

/-- The differential of the function of the first point. -/
theorem differential_hillFirst_apply (p : S × S) (v : E × E) :
    differential I₂ hillFirst p ![v] = slope p.1 v.1 := by
  refine (differential_apply (contMDiff_hillFirst.mdifferentiable (by simp) p) v).trans ?_
  exact congrArg (fun L : E × E →L[ℝ] ℝ => L v)
    ((contMDiff_hill.mdifferentiable (by simp) p.1).hasMFDerivAt.comp p
      (hasMFDerivAt_fst p)).mfderiv

/-- The differential of the function of the second point. -/
theorem differential_hillSecond_apply (p : S × S) (v : E × E) :
    differential I₂ hillSecond p ![v] = slope p.2 v.2 := by
  refine (differential_apply (contMDiff_hillSecond.mdifferentiable (by simp) p) v).trans ?_
  exact congrArg (fun L : E × E →L[ℝ] ℝ => L v)
    ((contMDiff_hill.mdifferentiable (by simp) p.2).hasMFDerivAt.comp p
      (hasMFDerivAt_snd p)).mfderiv

/-- The form `ψ(x) dψ(y) - ψ(y) dψ(x)`. -/
def crossForm : (p : S × S) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ :=
  (fun p => hillFirst p • differential I₂ hillSecond p) -
    fun p => hillSecond p • differential I₂ hillFirst p

/-- The form `dψ(y) - dψ(x)`. -/
def riseForm : (p : S × S) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ :=
  differential I₂ hillSecond - differential I₂ hillFirst

/-- The values of the first form. -/
theorem crossForm_apply (p : S × S) (v : E × E) :
    crossForm p ![v] = hill p.1 * slope p.2 v.2 - hill p.2 * slope p.1 v.1 := by
  refine Eq.trans ?_ (congrArg₂ (fun a b : ℝ => hill p.1 * a - hill p.2 * b)
    (differential_hillSecond_apply p v) (differential_hillFirst_apply p v))
  rfl

/-- The values of the second form. -/
theorem riseForm_apply (p : S × S) (v : E × E) :
    riseForm p ![v] = slope p.2 v.2 - slope p.1 v.1 :=
  congrArg₂ (fun a b : ℝ => a - b) (differential_hillSecond_apply p v)
    (differential_hillFirst_apply p v)

/-- The first form is smooth. -/
theorem isSmoothForm_crossForm : IsSmoothForm I₂ crossForm :=
  ((isSmoothForm_differential contMDiff_hillSecond).fun_smul contMDiff_hillFirst).sub
    ((isSmoothForm_differential contMDiff_hillFirst).fun_smul contMDiff_hillSecond)

/-- The second form is smooth. -/
theorem isSmoothForm_riseForm : IsSmoothForm I₂ riseForm :=
  (isSmoothForm_differential contMDiff_hillSecond).sub
    (isSmoothForm_differential contMDiff_hillFirst)

/-- The second form is closed. -/
theorem extDeriv_riseForm (p : S × S) : Manifold.extDeriv I₂ riseForm p = 0 := by
  rw [riseForm, ((isSmoothForm_differential contMDiff_hillSecond).isSmoothFormOn univ).extDeriv_sub
    ((isSmoothForm_differential contMDiff_hillFirst).isSmoothFormOn univ) (mem_univ p),
    differential, differential, extDeriv_extDeriv (isSmoothForm_functionForm contMDiff_hillSecond),
    extDeriv_extDeriv (isSmoothForm_functionForm contMDiff_hillFirst)]
  exact sub_self _

/-- The exterior derivative of the first form is twice `dψ(x) ∧ dψ(y)`. -/
theorem extDeriv_crossForm_apply (p : S × S) (a b : E) :
    Manifold.extDeriv I₂ crossForm p ![((a, 0) : E × E), ((0, b) : E × E)] =
      2 * (slope p.1 a * slope p.2 b) := by
  have h₁ := isSmoothForm_differential contMDiff_hillFirst
  have h₂ := isSmoothForm_differential contMDiff_hillSecond
  have hd : ∀ {f g : S × S → ℝ}, ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ f → ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ g →
      Manifold.extDeriv I₂ (fun p => f p • differential I₂ g p) =
        wedgeOne I₂ (ContinuousLinearMap.mul ℝ ℝ) (differential I₂ f) (differential I₂ g) :=
    fun {f g} hf hg => by
      have h0 : (fun p => f p • Manifold.extDeriv I₂ (differential I₂ g) p) = 0 := by
        rw [differential, extDeriv_extDeriv (isSmoothForm_functionForm hg)]
        exact funext fun p => smul_zero (f p)
      rw [Manifold.extDeriv_fun_smul hf (isSmoothForm_differential hg), h0, add_zero]
  have h0 : ∀ x, slope x 0 = 0 := fun x => map_zero (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) hill x)
  rw [crossForm, ((h₂.fun_smul contMDiff_hillFirst).isSmoothFormOn univ).extDeriv_sub
    ((h₁.fun_smul contMDiff_hillSecond).isSmoothFormOn univ) (mem_univ p),
    hd contMDiff_hillFirst contMDiff_hillSecond, hd contMDiff_hillSecond contMDiff_hillFirst]
  refine (congrArg₂ (fun x y : ℝ => x - y) (wedgeOne_apply_one _ _ _ p (a, 0) (0, b))
    (wedgeOne_apply_one _ _ _ p (a, 0) (0, b))).trans ?_
  simp only [differential_hillFirst_apply, differential_hillSecond_apply, h0,
    ContinuousLinearMap.mul_apply']
  ring

/-- There are two points, different from each other and from infinity, at which `ψ` is not
stationary. -/
theorem exists_slope_ne_zero :
    ∃ (x y a b : E), x ≠ y ∧ slope (x : S) a ≠ 0 ∧ slope (y : S) b ≠ 0 := by
  have hs : ∀ x : E, (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) hill (x : S) : E →L[ℝ] ℝ) = fderiv ℝ bump x := by
    intro x
    have h := ((contMDiff_hill.mdifferentiable (by simp) (x : S)).hasMFDerivAt.comp x
      (PropagatorWitnesses.hasMFDerivAt_coe x)).mfderiv
    exact h.symm.trans mfderiv_eq_fderiv
  have hb : Continuous (fderiv ℝ bump) := contDiff_bump.continuous_fderiv (by simp)
  have hU : IsOpen {x | fderiv ℝ bump x ≠ 0} := isOpen_ne_fun hb continuous_const
  obtain ⟨x, hx⟩ : ∃ x, fderiv ℝ bump x ≠ 0 := by
    by_contra! h
    have h1 := is_const_of_fderiv_eq_zero (contDiff_bump.differentiable (by simp)) h 0
      (EuclideanSpace.single 0 1)
    rw [bump_zero, bump_eq_zero (x := EuclideanSpace.single 0 1) (by simp)] at h1
    exact one_ne_zero h1
  obtain ⟨y, hy, hyx⟩ : ∃ y, fderiv ℝ bump y ≠ 0 ∧ y ≠ x := by
    have : (𝓝[≠] x).NeBot := Module.punctured_nhds_neBot ℝ E x
    exact (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx))
      (self_mem_nhdsWithin (s := {x}ᶜ)) |> Filter.nonempty_of_mem)
  have he : ∀ {z : E}, fderiv ℝ bump z ≠ 0 → ∃ a, slope (z : S) a ≠ 0 := fun {z} hz => by
    by_contra! h
    exact hz (ContinuousLinearMap.ext fun a =>
      (congrArg (fun L : E →L[ℝ] ℝ => L a) (hs z)).symm.trans (h a))
  obtain ⟨a, ha⟩ := he hx
  obtain ⟨b, hb⟩ := he hy
  exact ⟨x, y, a, b, hyx.symm, ha, hb⟩

end Published5
