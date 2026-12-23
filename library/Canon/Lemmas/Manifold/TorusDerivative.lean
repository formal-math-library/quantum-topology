/-
Lemmas only: the differentials of a map of the two-torus by its partial derivatives.
-/
import Canon.Lemmas.Manifold.CircleExp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Differentials of maps of the two-torus

In the parameters `(s, t) ↦ (exp (i s), exp (i t))` the differential of a smooth map of the
two-torus consists of the linear combinations of its two partial derivatives.

## Main results

* `Manifold.contMDiff_torus`: smooth functions of two complex variables are smooth on the torus.
* `Manifold.exists_bijective_mfderiv_torus`: the formula.
* `Manifold.injective_mfderiv_torus`, `Manifold.forall_mfderiv_torus`: two consequences, in the
  form in which examples use them.
-/

open scoped Manifold ContDiff

namespace Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : Circle × Circle → V}

/-- The restriction to the two-torus of a smooth function of two complex variables is smooth. -/
theorem contMDiff_torus {g : ℂ × ℂ → V} (hg : ContDiff ℝ ∞ g) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V) ∞ fun x : Circle × Circle => g (x.1, x.2) := by
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_circle_coe
  exact hg.contMDiff.comp ((hc.comp (contMDiff_fst (I := 𝓡 1) (J := 𝓡 1))).prodMk_space
    (hc.comp (contMDiff_snd (I := 𝓡 1) (J := 𝓡 1))))

/-- The differential of a smooth map of the two-torus at `(exp (i a), exp (i b))` consists of the
linear combinations of the partial derivatives `A` and `B`. -/
theorem exists_bijective_mfderiv_torus (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V) ∞ φ)
    {a b : ℝ} {A B : V} (hA : HasDerivAt (fun s => φ (Circle.exp s, Circle.exp b)) A a)
    (hB : HasDerivAt (fun t => φ (Circle.exp a, Circle.exp t)) B b) :
    ∃ L : ℝ × ℝ → TangentSpace ((𝓡 1).prod (𝓡 1)) (Circle.exp a, Circle.exp b),
      Function.Bijective L ∧ ∀ s t,
        mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V) φ (Circle.exp a, Circle.exp b) (L (s, t)) =
          s • A + t • B := by
  have he : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t := fun t =>
    ((contMDiff_circleExp (m := ∞)) t).mdifferentiableAt (by simp)
  have hD : ∀ t, Function.Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) := fun t =>
    ((isLocalDiffeomorph_circleExp (n := ∞) t).mfderivToContinuousLinearEquiv
      (by simp)).bijective
  let F : ℝ × ℝ → V := φ ∘ Prod.map Circle.exp Circle.exp
  have hF : ContDiff ℝ ∞ F :=
    contMDiff_iff_contDiff.1 (hφ.comp ((contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
      (contMDiff_circleExp.comp contDiff_snd.contMDiff)))
  have hd := (hF.differentiable (by simp) (a, b)).hasFDerivAt
  have e1 : HasDerivAt (fun s => F (s, b)) (fderiv ℝ F (a, b) (1, 0)) a :=
    hd.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))
  have e2 : HasDerivAt (fun t => F (a, t)) (fderiv ℝ F (a, b) (0, 1)) b :=
    hd.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))
  have h1 := e1.unique hA
  have h2 := e2.unique hB
  refine ⟨fun v => (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp a v.1,
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp b v.2), (hD a).prodMap (hD b), fun s t => ?_⟩
  have hc := mfderiv_comp (a, b) (hφ.mdifferentiable (by simp) (Prod.map Circle.exp
    Circle.exp (a, b))) ((he a).prodMap (he b))
  rw [mfderiv_prodMap (he a) (he b)] at hc
  simp only [Prod.map_apply] at hc
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv] at hc
  refine (DFunLike.congr_fun hc (s, t)).symm.trans ?_
  rw [← h1, ← h2, ← map_smul, ← map_smul, ← map_add]
  exact congrArg _ (Prod.ext (by simp) (by simp))

/-- The differential is injective where the partial derivatives are linearly independent. -/
theorem injective_mfderiv_torus (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V) ∞ φ) {a b : ℝ}
    {A B : V} (hA : HasDerivAt (fun s => φ (Circle.exp s, Circle.exp b)) A a)
    (hB : HasDerivAt (fun t => φ (Circle.exp a, Circle.exp t)) B b)
    (h : ∀ s t : ℝ, s • A + t • B = 0 → s = 0 ∧ t = 0) :
    Function.Injective
      (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V) φ (Circle.exp a, Circle.exp b)) := by
  obtain ⟨L, hL, e⟩ := exists_bijective_mfderiv_torus hφ hA hB
  intro v w hvw
  obtain ⟨⟨s, t⟩, rfl⟩ := hL.2 v
  obtain ⟨⟨s', t'⟩, rfl⟩ := hL.2 w
  have h1 : s • A + t • B = s' • A + t' • B := (e s t).symm.trans (hvw.trans (e s' t'))
  obtain ⟨h2, h3⟩ := h (s - s') (t - t') (by
    rw [sub_smul, sub_smul, sub_add_sub_comm, h1, sub_self])
  rw [sub_eq_zero.1 h2, sub_eq_zero.1 h3]

/-- What holds for all linear combinations of the partial derivatives holds for all values of the
differential. -/
theorem forall_mfderiv_torus (hφ : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V) ∞ φ) {a b : ℝ}
    {A B : V} (hA : HasDerivAt (fun s => φ (Circle.exp s, Circle.exp b)) A a)
    (hB : HasDerivAt (fun t => φ (Circle.exp a, Circle.exp t)) B b) {P : V → Prop}
    (h : ∀ s t : ℝ, P (s • A + t • B))
    (v : TangentSpace ((𝓡 1).prod (𝓡 1)) (Circle.exp a, Circle.exp b)) :
    P (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, V) φ (Circle.exp a, Circle.exp b) v) := by
  obtain ⟨L, hL, e⟩ := exists_bijective_mfderiv_torus hφ hA hB
  obtain ⟨⟨s, t⟩, rfl⟩ := hL.2 v
  rw [e]
  exact h s t

end Manifold
