/-
Triangular charts of the standard ball of `ℝ³`.
-/
import Canon.Lemmas.Skein.TwistSurgery
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# Triangular charts of `ℝ³`

A *triangular chart* `Skein.KCF.shearChart a b k κ ζ` of `ℝ³` sends the point `(x, y, z)` to
`(a z + k z * x, b z + κ z * y, ζ * z)`: the horizontal plane at the height `ζ z` is translated
by `(a z, b z)` and rescaled by `k z` and `κ z` along the two axes.  With positive scales it is
an oriented coordinate ball of `ℝ³`, and its image of the standard ball is a sheared slab.
Composed with an oriented coordinate ball of a manifold (`Skein.IsOrientedBall.comp_euclidean`)
these are the charts of one-strand strip surgeries (`Skein.StripSurgery.IsWide`) in which the
slab passes under, or over, the other strands.

## Main definitions and statements

* `Skein.KCF.shearChart`: the triangular chart.
* `Skein.KCF.isOrientedBall_shearChart`: with positive scales it is an oriented coordinate ball.
* `Skein.KCF.shearChart_image_subset`: the image of the standard ball lies in the standard ball
  when every layer lies over the square `[-3, 3]²` and `ζ ≤ 1`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

/-- A triangular chart of `ℝ³`: the horizontal plane at the height `ζ z` is translated by
`(a z, b z)` and rescaled by `k z` and `κ z` along the two axes. -/
def shearChart (a b k κ : ℝ → ℝ) (ζ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[a (p 2) + k (p 2) * p 0, b (p 2) + κ (p 2) * p 1, ζ * p 2]

variable {a b k κ : ℝ → ℝ} {ζ : ℝ}

@[simp]
theorem shearChart_apply_zero (a b k κ : ℝ → ℝ) (ζ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shearChart a b k κ ζ p 0 = a (p 2) + k (p 2) * p 0 := rfl

@[simp]
theorem shearChart_apply_one (a b k κ : ℝ → ℝ) (ζ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shearChart a b k κ ζ p 1 = b (p 2) + κ (p 2) * p 1 := rfl

@[simp]
theorem shearChart_apply_two (a b k κ : ℝ → ℝ) (ζ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shearChart a b k κ ζ p 2 = ζ * p 2 := rfl

/-- A triangular chart with smooth coefficients is smooth. -/
theorem contDiff_shearChart (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hk : ContDiff ℝ ∞ k)
    (hκ : ContDiff ℝ ∞ κ) (ζ : ℝ) : ContDiff ℝ ∞ (shearChart a b k κ ζ) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (ha.comp (hp 2)).add ((hk.comp (hp 2)).mul (hp 0))
  · exact (hb.comp (hp 2)).add ((hκ.comp (hp 2)).mul (hp 1))
  · exact contDiff_const.mul (hp 2)

/-- A triangular chart with positive scales is injective. -/
theorem injective_shearChart (hk : ∀ z, 0 < k z) (hκ : ∀ z, 0 < κ z) (hζ : ζ ≠ 0) :
    Function.Injective (shearChart a b k κ ζ) := by
  intro p q hpq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hpq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hpq
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hpq
  simp only [shearChart_apply_zero, shearChart_apply_one, shearChart_apply_two] at h0 h1 h2
  have e2 : p 2 = q 2 := mul_left_cancel₀ hζ h2
  rw [e2] at h0 h1
  ext i
  fin_cases i
  · exact mul_left_cancel₀ (hk (q 2)).ne' (add_left_cancel h0)
  · exact mul_left_cancel₀ (hκ (q 2)).ne' (add_left_cancel h1)
  · exact e2

/-- The derivative of a triangular chart, in coordinates. -/
theorem fderiv_shearChart_apply (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hk : ContDiff ℝ ∞ k) (hκ : ContDiff ℝ ∞ κ) (ζ : ℝ) (x v : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    fderiv ℝ (shearChart a b k κ ζ) x v i =
      ![k (x 2) * v 0 + (deriv a (x 2) + deriv k (x 2) * x 0) * v 2,
        κ (x 2) * v 1 + (deriv b (x 2) + deriv κ (x 2) * x 1) * v 2, ζ * v 2] i := by
  have hd : DifferentiableAt ℝ (shearChart a b k κ ζ) x :=
    (contDiff_shearChart ha hb hk hκ ζ).differentiable (by simp) x
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt i).hasFDerivAt Filter.univ_mem
  have hp : ∀ j : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hc : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => f (y 2))
        (deriv f (x 2) • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x :=
    fun f hf => ((hf.differentiable (by simp) (x 2)).hasDerivAt).comp_hasFDerivAt x (hp 2)
  fin_cases i
  · have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => a (y 2) + k (y 2) * y 0) _ x :=
      (hc a ha).add ((hc k hk).mul (hp 0))
    have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) (h1.unique h2)
    simp at h3 ⊢
    rw [h3]
    ring
  · have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => b (y 2) + κ (y 2) * y 1) _ x :=
      (hc b hb).add ((hc κ hκ).mul (hp 1))
    have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) (h1.unique h2)
    simp at h3 ⊢
    rw [h3]
    ring
  · have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => ζ * y 2) _ x :=
      (hp 2).const_mul ζ
    have h3 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) (h1.unique h2)
    simpa using h3

/-- A triangular chart with positive scales is an oriented coordinate ball of `ℝ³`. -/
theorem isOrientedBall_shearChart (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hk : ContDiff ℝ ∞ k) (hκ : ContDiff ℝ ∞ κ) (hkpos : ∀ z, 0 < k z) (hκpos : ∀ z, 0 < κ z)
    (hζ : 0 < ζ) :
    IsOrientedBall (Manifold.Orientation.euclidean 3) (shearChart a b k κ ζ) := by
  refine ⟨(contDiff_shearChart ha hb hk hκ ζ).contMDiff, fun x => ?_,
    (injective_shearChart hkpos hκpos hζ.ne').injOn⟩
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ (shearChart a b k κ ζ) x (EuclideanSpace.single j (1 : ℝ))) =
      !![k (x 2), 0, deriv a (x 2) + deriv k (x 2) * x 0;
        0, κ (x 2), deriv b (x 2) + deriv κ (x 2) * x 1; 0, 0, ζ] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [fderiv_shearChart_apply ha hb hk hκ]
    fin_cases i <;> fin_cases j <;> simp
  rw [Module.Basis.det_apply, hM, Matrix.det_fin_three]
  simp
  exact mul_pos (mul_pos (hkpos _) (hκpos _)) hζ

/-- A triangular chart whose layers lie over the square `[-3, 3]²` and whose height is at most
`1` maps the standard ball into itself. -/
theorem shearChart_image_subset (hk : ∀ z, 0 < k z) (hκ : ∀ z, 0 < κ z) (hζ : 0 < ζ)
    (hζ1 : ζ ≤ 1) (ha : ∀ z, |z| ≤ 3 → |a z| + 3 * k z ≤ 3)
    (hb : ∀ z, |z| ≤ 3 → |b z| + 3 * κ z ≤ 3) :
    shearChart a b k κ ζ '' standardBall ⊆ standardBall := by
  rintro _ ⟨p, hp, rfl⟩ i
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have h2 := abs_le.1 (hp 2)
  have hka := ha (p 2) (hp 2)
  have hκb := hb (p 2) (hp 2)
  have hkp := hk (p 2)
  have hκp := hκ (p 2)
  fin_cases i
  · show |a (p 2) + k (p 2) * p 0| ≤ 3
    rw [abs_le]
    have ha' := abs_le.1 (le_refl |a (p 2)|)
    constructor <;> nlinarith [ha'.1, ha'.2]
  · show |b (p 2) + κ (p 2) * p 1| ≤ 3
    rw [abs_le]
    have hb' := abs_le.1 (le_refl |b (p 2)|)
    constructor <;> nlinarith [hb'.1, hb'.2]
  · show |ζ * p 2| ≤ 3
    rw [abs_le]
    constructor <;> nlinarith

end Skein.KCF
