/-
The two parts of the spinors of a path for a field that changes in time.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Parts
import Canon.Lemmas.SeibergWitten.MovingPath.Laplacian
import Canon.Lemmas.SeibergWitten.MovingPath.UnitPath

/-!
# The parts of the spinors

The parts of the spinors of a path along the vacuum and across it are smooth. Their derivatives are
in the same parts, up to terms of order zero.

## Main results

* `SeibergWitten.MovingPath.imQ_mul_covariantPath_alphaField`: the derivatives of `α`.
* `SeibergWitten.MovingPath.imQ_mul_covariantPath_betaField`: the derivatives of `β`.
-/

open Filter Manifold FurtherProofs.MonopoleKnot Set Topology SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}
  {t : ℝ} {y : Y}

theorem alphaField_add_betaField (t : ℝ) (y : Y) :
    alphaField he u v z t y + betaField he u v z t y = (z t).2 y := alphaPart_add_betaPart _ _ _

omit [IsManifold (𝓡 3) ∞ Y] in
theorem isSmoothFunctionFamily_imQ (hv : IsSmoothFunctionFamily v) :
    IsSmoothFunctionFamily fun t y => imQ (v t y) := imQCLM.contMDiff.comp hv

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hv : IsSmoothFunctionFamily v) (hz : MonopoleFloer.IsSmoothFamily z)

include hdir hv hz

theorem isSmoothFunctionFamily_alphaField : IsSmoothFunctionFamily (alphaField he u v z) := by
  have h1 : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  exact (h1.sub (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_imQ hv) h1)
    (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir)))).const_smul (1 / 2)

theorem isSmoothFunctionFamily_betaField : IsSmoothFunctionFamily (betaField he u v z) := by
  have h1 : IsSmoothFunctionFamily fun t => (z t).2 := hz.2
  exact (h1.add (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (isSmoothFunctionFamily_imQ hv) h1)
    (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir)))).const_smul (1 / 2)

variable (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv1 : ∀ᶠ p in 𝓝 (t, y), v p.1 p.2 ⬝ᵥ v p.1 p.2 = 1)

include hn hv1

/-- The derivatives of `α` are in the same part of the spinors, up to terms of order zero. -/
theorem imQ_mul_covariantPath_alphaField (i : Option (Fin 3)) :
    imQ (v t y) * covariantPath he u (fun t => (z t).1) i (alphaField he u v z) t y =
      covariantPath he u (fun t => (z t).1) i (alphaField he u v z) t y * imQ (direction he u y) -
        unitPath he i (fun t y => imQ (v t y)) t y * alphaField he u v z t y := by
  have hα := isSmoothFunctionFamily_alphaField (he := he) (u := u) hdir hv hz
  have h1 : ∀ᶠ p in 𝓝 (t, y), imQ (v p.1 p.2) * alphaField he u v z p.1 p.2 =
      alphaField he u v z p.1 p.2 * imQ (direction he u p.2) :=
    hv1.mono fun p hp => imQ_mul_alphaPart hp (hn p.2)
  have h2 := congrFun (congrFun (covariantPath_mul (he := he) (u := u) (a := fun t => (z t).1)
    (isSmoothFunctionFamily_imQ hv) hα i) t) y
  rw [covariantPath_congr (g := fun t y => alphaField he u v z t y * imQ (direction he u y)) h1,
    covariantPath_mul_direction hdir hn i hα] at h2
  exact eq_sub_of_add_eq' h2.symm

/-- The derivatives of `β` are in the same part of the spinors, up to terms of order zero. -/
theorem imQ_mul_covariantPath_betaField (i : Option (Fin 3)) :
    imQ (v t y) * covariantPath he u (fun t => (z t).1) i (betaField he u v z) t y =
      -(covariantPath he u (fun t => (z t).1) i (betaField he u v z) t y *
        imQ (direction he u y)) -
          unitPath he i (fun t y => imQ (v t y)) t y * betaField he u v z t y := by
  have hβ := isSmoothFunctionFamily_betaField (he := he) (u := u) hdir hv hz
  have hβn : IsSmoothFunctionFamily fun t y => betaField he u v z t y * imQ (direction he u y) :=
    isSmoothFunctionFamily_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hβ
      (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  have h1 : ∀ᶠ p in 𝓝 (t, y), imQ (v p.1 p.2) * betaField he u v z p.1 p.2 =
      (-1 : ℝ) • (betaField he u v z p.1 p.2 * imQ (direction he u p.2)) :=
    hv1.mono fun p hp => (imQ_mul_betaPart hp (hn p.2)).trans (neg_one_smul ℝ _).symm
  have h2 := congrFun (congrFun (covariantPath_mul (he := he) (u := u) (a := fun t => (z t).1)
    (isSmoothFunctionFamily_imQ hv) hβ i) t) y
  rw [covariantPath_congr (g := fun t y => (-1 : ℝ) • (betaField he u v z t y *
    imQ (direction he u y))) h1, covariantPath_const_smul (-1) i hβn,
    covariantPath_mul_direction hdir hn i hβ] at h2
  exact eq_sub_of_add_eq' (h2.symm.trans (neg_one_smul ℝ _))

end SeibergWitten.MovingPath
