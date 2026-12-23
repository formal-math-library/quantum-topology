/-
A ribbon that crosses a sphere along which two balls are glued keeps its direction.
-/
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Directions across a glued sphere

Let `f` and `g` embed space in a manifold such that `f x = g (x / ‖x‖²)` off the origin.  A ribbon
that leaves the unit ball of `f` at a point of the unit sphere enters the unit ball of `g` there, so
it does not leave both.

* `Published5.notMem_strands_of_inversion`
-/

universe v u

open CategoryTheory MonoidalCategory Metric RibbonGraphB
open scoped Manifold ContDiff Topology

namespace Published5

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

omit [IsManifold I ∞ M] in
/-- The outward direction of the first ball is the inward direction of the second. -/
theorem mfderiv_eq_neg_of_inversion {f g : EuclideanSpace ℝ (Fin 3) → M}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) (hg : MDifferentiableAt (𝓡 3) I g x)
    (h : ∀ y, y ≠ 0 → f y = g (EuclideanGeometry.inversion 0 1 y)) :
    (mfderiv (𝓡 3) I f x x : E) = -(mfderiv (𝓡 3) I g x x : E) := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  have hinv : EuclideanGeometry.inversion 0 1 x = x :=
    EuclideanGeometry.inversion_of_mem_sphere (mem_sphere_zero_iff_norm.2 hx)
  have hd :=
    EuclideanGeometry.hasFDerivAt_inversion (c := (0 : EuclideanSpace ℝ (Fin 3))) (R := 1) hx0
  have he : f =ᶠ[𝓝 x] g ∘ EuclideanGeometry.inversion 0 1 := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy using h y hy
  have hg' : MDifferentiableAt (𝓡 3) I g (EuclideanGeometry.inversion 0 1 x) := by rwa [hinv]
  have hdx : ((1 / dist x 0) ^ 2 • ((ℝ ∙ (x - 0))ᗮ.reflection : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3))) x = -x := by
    simp [hx, Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  have hc := mfderiv_comp x hg' hd.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hd.fderiv] at hc
  rw [he.mfderiv_eq, hc]
  show (mfderiv (𝓡 3) I g (EuclideanGeometry.inversion 0 1 x)
    (((1 / dist x 0) ^ 2 • ((ℝ ∙ (x - 0))ᗮ.reflection :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) x) : E) = _
  rw [hdx, hinv]
  exact map_neg (mfderiv (𝓡 3) I g x) x

/-- A ribbon graph has no ribbon that leaves both balls at a point of the glued sphere. -/
theorem notMem_strands_of_inversion (T : InManifold C o) {f g : EuclideanSpace ℝ (Fin 3) → M}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) (hg : IsLocalDiffeomorphAt (𝓡 3) I ∞ g x)
    (h : ∀ y, y ≠ 0 → f y = g (EuclideanGeometry.inversion 0 1 y)) {a : ℝ} (ha : a ≠ 0)
    {n : TangentSpace I (f x)} {n' : TangentSpace I (g x)} {X X' : C}
    (h₁ : (⟨f x, mfderiv (𝓡 3) I f x (a • x), n, X⟩ :
      Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands) :
    (⟨g x, mfderiv (𝓡 3) I g x (a • x), n', X'⟩ :
      Σ x : M, TangentSpace I x × TangentSpace I x × C) ∉ T.strands := fun h₂ => by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  have hfg : f x = g x := by
    rw [h x hx0, EuclideanGeometry.inversion_of_mem_sphere (mem_sphere_zero_iff_norm.2 hx)]
  have h₃ : (⟨g x, mfderiv (𝓡 3) I f x (a • x), n, X⟩ :
      Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands := by
    rwa [sigma_tangent_ext hfg rfl] at h₁
  obtain ⟨-, t, ht, h₄⟩ := T.eq_of_mem_strands h₃ h₂
  have h₅ : (mfderiv (𝓡 3) I f x (a • x) : E) = -(mfderiv (𝓡 3) I g x (a • x) : E) :=
    (map_smul (mfderiv (𝓡 3) I f x) a x).trans ((congrArg (fun w : E => a • w)
      (mfderiv_eq_neg_of_inversion hx (hg.mdifferentiableAt (by simp)) h)).trans
      ((smul_neg a (mfderiv (𝓡 3) I g x x : E)).trans
        (congrArg Neg.neg (map_smul (mfderiv (𝓡 3) I g x) a x).symm)))
  have key : ∀ A B : E, B = t • A → A = -B → B = 0 := fun A B h h' => by
    rw [h', smul_neg, eq_neg_iff_add_eq_zero] at h
    have h₆ : (1 + t) • B = 0 := by rw [add_smul, one_smul, h]
    exact (smul_eq_zero.1 h₆).resolve_left (by positivity)
  exact smul_ne_zero ha hx0 ((hg.mfderivToContinuousLinearEquiv (by simp)).injective
    ((key _ _ h₄ h₅).trans (map_zero (mfderiv (𝓡 3) I g x)).symm))

end Published5
