/-
Frames of a three-manifold and quaternions in charts.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.LineChange
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv

/-!
# Quaternions as tangent vectors in charts

The tangent vectors of the product of the line with a framed three-manifold are quaternions. In a
chart this identification is a smooth family of linear isomorphisms.

## Main results

* `SeibergWitten.VortexSurface.tangentVector_ne_zero`: the components are unique.
* `SeibergWitten.VortexSurface.exists_tangentVector_inChart`: the smooth family.
-/

open EmbeddedContact EmbeddedContact.Ends FarFloer.Taubes Manifold Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The components of a tangent vector of the product are unique. -/
theorem tangentVector_ne_zero (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {p : ℝ × Y} {h : ℍ[ℝ]} (h0 : h ≠ 0) : tangentVector e p h ≠ 0 := fun hh => h0 <| by
  have h1 := Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ p.2))
    ![h.imI, h.imJ, h.imK] (by rw [Fin.sum_univ_three]; exact congrArg Prod.snd hh)
  exact QuaternionAlgebra.ext (congrArg Prod.fst hh) (h1 0) (h1 1) (h1 2)

/-- **Quaternions as tangent vectors in a chart.** -/
theorem exists_tangentVector_inChart
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (x₀ : Y) :
    ∃ G : Space → ℍ[ℝ] →L[ℝ] ℝ × Space, ContDiffOn ℝ ∞ G (extChartAt (𝓡 3) x₀).target ∧
      (∀ y ∈ (extChartAt (𝓡 3) x₀).target, (G y).IsInvertible) ∧
      ∀ p : ℝ × Y, p.2 ∈ (extChartAt (𝓡 3) x₀).source → ∀ h : ℍ[ℝ],
        lineChange p.2 x₀ p.2 (tangentVector e p h) = G (extChartAt (𝓡 3) x₀ p.2) h := by
  let φ := extChartAt (𝓡 3) x₀
  let V (k) := chartVectorField (e k) x₀
  have hV k : ContDiffOn ℝ ∞ (V k) φ.target :=
    contDiffOn_chartVectorField (fun x => (he.contMDiffOn k).contMDiffAt Filter.univ_mem) x₀
  let P (L : ℍ[ℝ] →ₗ[ℝ] ℝ) : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap L
  let G (y : Space) : ℍ[ℝ] →L[ℝ] ℝ × Space := (P (QuaternionAlgebra.reₗ (-1) 0 (-1))).prod
    ((P (QuaternionAlgebra.imIₗ (-1) 0 (-1))).smulRight (V 0 y) +
      (P (QuaternionAlgebra.imJₗ (-1) 0 (-1))).smulRight (V 1 y) +
        (P (QuaternionAlgebra.imKₗ (-1) 0 (-1))).smulRight (V 2 y))
  have hG : ContDiffOn ℝ ∞ G φ.target := contDiffOn_clm_apply.2 fun h => by
    have h1 (c : ℝ) k : ContDiffOn ℝ ∞ (fun y => c • V k y) φ.target :=
      (hV k).const_smul c
    have h2 : ContDiffOn ℝ ∞ (fun _ : Space => h.re) φ.target := contDiffOn_const
    exact h2.prodMk (((h1 h.imI 0).add (h1 h.imJ 1)).add (h1 h.imK 2))
  have hGe (p : ℝ × Y) (hp : p.2 ∈ φ.source) (h : ℍ[ℝ]) :
      lineChange p.2 x₀ p.2 (tangentVector e p h) = G (φ p.2) h := by
    have h1 k : tangentCoordChange (𝓡 3) p.2 x₀ p.2 (e k p.2) = V k (φ p.2) := by
      have h2 := tangentCoordChange_apply_eq_chartVectorField (e k) x₀ (φ.map_source hp)
      rwa [φ.left_inv hp] at h2
    have h2 (A : Space →L[ℝ] Space) (a b c : ℝ) (x y z : Space) :
        A (a • x + b • y + c • z) = a • A x + b • A y + c • A z := by
      simp only [map_add, map_smul]
    refine Prod.ext rfl ((h2 (tangentCoordChange (𝓡 3) p.2 x₀ p.2) h.imI h.imJ h.imK (e 0 p.2)
      (e 1 p.2) (e 2 p.2)).trans ?_)
    rw [h1, h1, h1]
    rfl
  refine ⟨G, hG, fun y hy => ?_, hGe⟩
  have h1 : Function.Injective (G y) := by
    refine (injective_iff_map_eq_zero (G y)).2 fun h hh => by_contra fun h0 => ?_
    have hs := φ.map_target hy
    refine lineChange_ne_zero (mem_extChartAt_source (φ.symm y)) hs
      (tangentVector_ne_zero he (p := (0, φ.symm y)) h0) ?_
    rw [hGe (0, φ.symm y) hs, φ.right_inv hy, hh]
  have h2 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (G y).toLinearMap) (by simp [Quaternion.finrank_eq_four])).1 h1
  exact ⟨(LinearEquiv.ofBijective (G y).toLinearMap ⟨h1, h2⟩).toContinuousLinearEquiv, rfl⟩

end SeibergWitten.VortexSurface
