/-
A twisted link whose 1-manifold is an arc with its ends on the link.
-/
import Canon.TopologicalTheories.Excision.Setting
import Canon.Lemmas.InstantonFloer.TorusWink

/-!
# An arc between two components of a link

In the flat three-torus two parallel circles and the straight arc between them form a twisted link
whose 1-manifold has boundary: it meets the link in the two ends of the arc and nowhere else.

## Main definitions

* `FarTopology.Excision.WinkModel.winkLink`: the twisted link.
-/

noncomputable section

namespace FarTopology.Excision.WinkModel

open scoped Manifold ContDiff
open Set InstantonFloer
open Manifold (FlatTorus)

/-- The orientation of the flat three-torus that has the standard basis positive everywhere. -/
def orientation : Manifold.Orientation (𝓡 3) (FlatTorus 3) where
  toFun _ := (Manifold.Orientation.euclidean 3).toFun 0
  locally_const x₀ := by
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x₀] with x hx
    refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)), fun v => ?_, ?_⟩
    · rw [Manifold.FlatTorus.tangentCoordChange_eq_id (mem_extChartAt_source x) hx]
      rfl
    · exact DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
        (M := EuclideanSpace ℝ (Fin 3)) _) _

/-- Two parallel coordinate circles form a smooth link. -/
theorem isSmoothLink_link : IsSmoothLink TorusWink.link := by
  refine ⟨2, fun i => TorusAxis.circle 0 (EuclideanSpace.single 1 (if i = 0 then 0 else 1 / 2 : ℝ)),
    fun i => TorusAxis.isSmoothEmbedding_circle _ _, ?_, ?_⟩
  · have hne : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
      rw [Ne, AddCircle.coe_eq_zero_iff]
      rintro ⟨n, hn⟩
      have h2 : (2 * n : ℤ) = 1 := by
        have : (2 * n : ℝ) = 1 := by
          simp only [zsmul_eq_mul, mul_one] at hn
          linarith
        exact_mod_cast this
      omega
    intro i j hij
    rw [disjoint_left]
    intro q hi hj
    rw [TorusAxis.range_circle_zero] at hi hj
    have h1 := hi.1.symm.trans hj.1
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, if_true, one_ne_zero, if_false] at h1 hij
    all_goals first
      | exact hij rfl
      | exact hne (by simpa using h1)
      | exact hne (by simpa using h1.symm)
  · ext q
    simp [TorusWink.link, TorusAxis.range_circle_zero, or_and_right]

/-- The two circles and the arc between them. -/
abbrev winkLink : TwistedLink where
  Y := FlatTorus 3
  orientation := orientation
  link := TorusWink.link
  curve := TorusWink.arc
  isSmoothLink := isSmoothLink_link
  isLinkLocus := ⟨TorusWink.isClosed_arc, TorusWink.exists_chart_interior,
    TorusWink.exists_chart_end⟩

/-- The 1-manifold meets the link in the two ends of the arc. -/
theorem curve_inter_link :
    winkLink.curve ∩ winkLink.link =
      {Manifold.FlatTorus.proj (TorusWink.pt 0 0),
        Manifold.FlatTorus.proj (TorusWink.pt 0 (1 / 2))} :=
  TorusWink.arc_inter_link

end FarTopology.Excision.WinkModel

end
