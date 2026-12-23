/-
The Levi-Civita derivative is the only metric covariant derivative without torsion.
-/
import Canon.Lemmas.Manifold.LeviCivita
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# The Levi-Civita connection is the torsion-free metric connection

A derivative of vector fields on a Riemannian manifold that has no torsion and preserves the metric
is given by Koszul's formula.  So there is only one, the Levi-Civita derivative.

## Main results

* `Manifold.leviCivita.two_mul_inner_eq`: **Koszul's formula**.
* `Manifold.leviCivita.eq_iff_torsion_eq_zero`: **the torsion-free metric connection**.
-/

open Bundle VectorField
open scoped Manifold ContDiff

namespace Manifold.leviCivita

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- **Koszul's formula**: if a derivative `D` of vector fields has no torsion and preserves the
metric, then `2 g(D_X Y, Z)` is
`X g(Y, Z) + Y g(X, Z) - Z g(X, Y) + g([X, Y], Z) - g([X, Z], Y) - g(X, [Y, Z])`. -/
theorem two_mul_inner_eq {x : M}
    {D : (Π y : M, TangentSpace (𝓡 n) y) → TangentSpace (𝓡 n) x → TangentSpace (𝓡 n) x}
    (ht : ∀ X Y : Π y : M, TangentSpace (𝓡 n) y,
      MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 n) M)) x →
      MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x →
      D Y (X x) - D X (Y x) = mlieBracket (𝓡 n) X Y x)
    (hg : ∀ Y Z : Π y : M, TangentSpace (𝓡 n) y,
      MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x →
      MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) x →
      ∀ v, (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => g.inner y (Y y) (Z y)) x v) =
        g.inner x (D Y v) (Z x) + g.inner x (Y x) (D Z v))
    {X Y Z : Π y : M, TangentSpace (𝓡 n) y}
    (hX : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 n) M)) x)
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x)
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) x) :
    2 * g.inner x (D Y (X x)) (Z x) =
      (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => g.inner y (Y y) (Z y)) x (X x)) +
      (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => g.inner y (X y) (Z y)) x (Y x)) -
      (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => g.inner y (X y) (Y y)) x (Z x)) +
      g.inner x (mlieBracket (𝓡 n) X Y x) (Z x) - g.inner x (mlieBracket (𝓡 n) X Z x) (Y x) -
      g.inner x (X x) (mlieBracket (𝓡 n) Y Z x) := by
  rw [← ht X Y hX hY, ← ht X Z hX hZ, ← ht Y Z hY hZ, hg Y Z hY hZ, hg X Z hX hZ, hg X Y hX hY,
    g.symm x (Y x)]
  simp only [map_sub, sub_apply]
  ring

/-- **The Levi-Civita derivative is the torsion-free metric connection**: a covariant derivative of
the tangent bundle has no torsion and preserves the metric exactly when it is the Levi-Civita
derivative on all differentiable vector fields. -/
theorem eq_iff_torsion_eq_zero
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)) :
    (∀ (Y : Π y : M, TangentSpace (𝓡 n) y) (x : M),
      MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x →
      ∀ v, cov Y x v = leviCivita g Y x v) ↔
    cov.torsion = 0 ∧ ∀ (Y Z : Π y : M, TangentSpace (𝓡 n) y) (x : M),
      MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x →
      MDifferentiableAt (𝓡 n) (𝓡 n).tangent (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) x →
      ∀ v, (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y => g.inner y (Y y) (Z y)) x v) =
        g.inner x (cov Y x v) (Z x) + g.inner x (Y x) (cov Z x v) := by
  let : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have hLC (Y Z : Π y : M, TangentSpace (𝓡 n) y) (x : M)
      (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
        (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x)
      (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
        (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) x) :=
    mfderiv_inner_eq_leviCivita g hY hZ (hY.inner_bundle hZ)
  refine ⟨fun h => ⟨cov.torsion_eq_zero_iff.2 fun {X Y x} hX hY => ?_, fun Y Z x hY hZ v => ?_⟩,
    fun ⟨ht, hg⟩ Y x hY v => ?_⟩
  · rw [h Y x hY, h X x hX, leviCivita_sub_leviCivita]
  · rw [h Y x hY, h Z x hZ, hLC Y Z x hY hZ]
  · have hv := FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) v
    refine sub_eq_zero.1 (by_contra fun hw => (g.pos x _ hw).ne' ?_)
    have hw := FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (cov Y x v - leviCivita g Y x v)
    have h1 := two_mul_inner_eq g (D := fun Y => cov Y x)
      (fun _ _ => cov.torsion_eq_zero_iff.1 ht) (fun Y Z => hg Y Z x) hv hY hw
    have h2 := two_mul_inner_eq g (D := fun Y => leviCivita g Y x)
      (fun X Y _ _ => leviCivita_sub_leviCivita g X Y x) (fun Y Z => hLC Y Z x) hv hY hw
    have h3 := mul_left_cancel₀ two_ne_zero (h1.trans h2.symm)
    simp only [FiberBundle.extend_apply_self] at h3
    rw [map_sub, sub_eq_zero, g.symm x _ (cov Y x v), h3, g.symm]

end Manifold.leviCivita
