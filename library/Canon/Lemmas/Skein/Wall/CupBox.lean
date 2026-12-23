/-
The chart of the box of a cup move: inverses of functions of the line with nowhere vanishing
derivative, and a change of coordinates in a wall chart which is a product of two such functions.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.Skein.Wall.SmoothInverse
import Canon.Lemmas.Skein.Wall.WallDisc

/-!
# The chart of the box of a cup move

## Main results

* `Skein.KRel.IsWallChart.isOrientedWallDisc_box`: the inverse of the base chart of a wall chart
  composed with `(x₀, x₁) ↦ (-xa x₀, G x₁)` is an oriented wall disc when `-xa G' > 0`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace KRel

/-! ### The change of coordinates `(x₀, x₁) ↦ (-xa x₀, G x₁)` -/

section Box

variable {xa : ℝ} {G : ℝ → ℝ}

/-- The change of coordinates is smooth. -/
theorem contDiff_boxChange (xa : ℝ) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) =>
      (!₂[-xa * x 0, G (x 1)] : EuclideanSpace ℝ (Fin 2)) := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_const.mul (contDiff_euclidean.1 contDiff_id 0)
  · exact hG.comp (contDiff_euclidean.1 contDiff_id 1)

/-- The derivative of the change of coordinates is diagonal. -/
theorem fderiv_boxChange_apply (xa : ℝ) (hG : ContDiff ℝ ∞ G) (x v : EuclideanSpace ℝ (Fin 2))
    (k : Fin 2) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) =>
      (!₂[-xa * x 0, G (x 1)] : EuclideanSpace ℝ (Fin 2))) x v k =
      ![-xa, deriv G (x 1)] k * v k := by
  have hd : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) =>
      (!₂[-xa * x 0, G (x 1)] : EuclideanSpace ℝ (Fin 2))) x :=
    (contDiff_boxChange xa hG).differentiable (by simp) x
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
  have hp : ∀ j : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) =>
      (!₂[-xa * y 0, G (y 1)] : EuclideanSpace ℝ (Fin 2)) k)
      ((![-xa, deriv G (x 1)] k : ℝ) •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    fin_cases k
    · exact (hp 0).const_mul (-xa)
    · have hG' : HasDerivAt G (deriv G (x 1)) (x 1) :=
        (hG.differentiable (by simp) (x 1)).hasDerivAt
      exact hG'.comp_hasFDerivAt x (hp 1)
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) h3
  simpa using h4

/-- The change of coordinates preserves the orientation of the plane when `-xa G' > 0`. -/
theorem preserves_boxChange (hG : ContDiff ℝ ∞ G) (hG' : ∀ x, 0 < -xa * deriv G x) :
    (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2)
      fun x : EuclideanSpace ℝ (Fin 2) =>
        (!₂[-xa * x 0, G (x 1)] : EuclideanSpace ℝ (Fin 2)) := by
  intro x
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hM : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 2) =>
        (!₂[-xa * x 0, G (x 1)] : EuclideanSpace ℝ (Fin 2))) x
          (EuclideanSpace.single j (1 : ℝ))) =
      Matrix.diagonal ![-xa, deriv G (x 1)] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [fderiv_boxChange_apply xa hG, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [Module.Basis.det_apply, hM, Matrix.det_diagonal]
  simpa [Fin.prod_univ_two] using hG' (x 1)

/-- The change of coordinates is injective when `-xa G' > 0`. -/
theorem injective_boxChange (hG : ContDiff ℝ ∞ G) (hG' : ∀ x, 0 < -xa * deriv G x) :
    Injective fun x : EuclideanSpace ℝ (Fin 2) =>
      (!₂[-xa * x 0, G (x 1)] : EuclideanSpace ℝ (Fin 2)) := by
  have hxa : xa ≠ 0 := by
    rintro rfl
    simpa using hG' 0
  have hGne : ∀ y, deriv G y ≠ 0 := by
    intro y hy
    simpa [hy] using hG' y
  have hGinj : Injective G := by
    rcases forall_deriv_pos_or_forall_deriv_neg hG hGne with hpos | hneg
    · exact (strictMono_of_deriv_pos hpos).injective
    · exact (strictAnti_of_deriv_neg hneg).injective
  intro x y hxy
  have h0 : -xa * x 0 = -xa * y 0 := congrFun (congrArg WithLp.ofLp hxy) 0
  have h1 : G (x 1) = G (y 1) := congrFun (congrArg WithLp.ofLp hxy) 1
  ext k
  fin_cases k
  · exact mul_left_cancel₀ (neg_ne_zero.2 hxa) h0
  · exact hGinj h1

end Box

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S] {o : Manifold.Orientation I S} {W : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- The chart of the box of a cup move: the inverse of the base chart of a wall chart composed
with `(x₀, x₁) ↦ (-xa x₀, G x₁)` is an oriented wall disc when `-xa G' > 0`. -/
theorem IsWallChart.isOrientedWallDisc_box (hψ : IsWallChart o W e ψ) {xa : ℝ} {G : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hG' : ∀ x, 0 < -xa * deriv G x) :
    IsOrientedWallDisc o W
      (e.symm ∘ fun x : EuclideanSpace ℝ (Fin 2) => !₂[-xa * x 0, G (x 1)]) := by
  have hxa : xa ≠ 0 := by
    rintro rfl
    simpa using hG' 0
  refine hψ.isOrientedWallDisc_comp (contDiff_boxChange xa hG) (preserves_boxChange hG hG')
    (injective_boxChange hG hG').injOn fun x => ?_
  show -xa * x 0 = 0 ↔ x 0 = 0
  rw [mul_eq_zero, neg_eq_zero]
  exact ⟨fun h => h.resolve_left hxa, Or.inr⟩

end KRel

end Skein
