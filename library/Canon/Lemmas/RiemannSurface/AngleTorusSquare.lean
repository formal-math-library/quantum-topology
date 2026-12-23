import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.Clopen
import Canon.Lemmas.HeegaardFloer.AngleTorus

/-!
# The torus of two angles cut along its two coordinate circles

The complement of the two coordinate circles `u = 1` and `v = 1` in the torus of two angles is the
source of the chart at the point `(-1, -1)`, which maps it onto an open square of the plane. So it
is connected and contractible.
-/

open Set

namespace HeegaardFloer.AngleTorus

/-- The angle coordinate of the circle around the point `-1` is defined exactly away from the
point `1`. -/
theorem mem_angleChart_neg_one_source (u : Circle) : u ∈ (angleChart (-1)).source ↔ u ≠ 1 := by
  have h : ((u / -1 : Circle) : ℂ) = -(u : ℂ) := by
    rw [Circle.coe_div, Circle.coe_neg, Circle.coe_one, div_neg, div_one]
  rw [mem_angleChart_source, Complex.mem_slitPlane_iff, h, Complex.neg_re, Complex.neg_im]
  constructor
  · rintro h' rfl
    norm_num at h'
  · intro hu
    by_contra hc
    rw [not_or, not_lt, not_not, neg_nonpos, neg_eq_zero] at hc
    have hn : (u : ℂ).re * (u : ℂ).re + (u : ℂ).im * (u : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    refine hu (Circle.ext (Complex.ext ?_ hc.2))
    rw [hc.2] at hn
    rw [Circle.coe_one, Complex.one_re]
    nlinarith [hc.1]

/-- The complement of the two coordinate circles is the source of the chart at the point
`(-1, -1)`. -/
theorem compl_circles_eq_chart_source :
    {q : AngleTorus | q.1 = 1 ∨ q.2 = 1}ᶜ = (chart (mk (-1) (-1))).source := by
  ext q
  change ¬(q.1 = 1 ∨ q.2 = 1) ↔ q.1 ∈ (angleChart (-1)).source ∧ q.2 ∈ (angleChart (-1)).source
  rw [mem_angleChart_neg_one_source, mem_angleChart_neg_one_source, not_or]

/-- The target of every chart of the torus of two angles, an open square of the plane, is
convex. -/
theorem convex_chart_target (p : AngleTorus) : Convex ℝ (chart p).target :=
  ((convex_Ioo (-Real.pi) Real.pi).prod (convex_Ioo (-Real.pi) Real.pi)).linear_preimage
    Complex.equivRealProdCLM.toLinearMap

/-- The target of every chart of the torus of two angles is nonempty. -/
theorem nonempty_chart_target (p : AngleTorus) : (chart p).target.Nonempty :=
  ⟨chart p p, (chart p).map_source
    ⟨self_mem_angleChart_source p.1, self_mem_angleChart_source p.2⟩⟩

/-- The complement of the two coordinate circles is connected. -/
theorem isConnected_compl_circles : IsConnected {q : AngleTorus | q.1 = 1 ∨ q.2 = 1}ᶜ := by
  rw [compl_circles_eq_chart_source, ← (chart (mk (-1) (-1))).symm_image_target_eq_source]
  exact ((convex_chart_target _).isConnected (nonempty_chart_target _)).image _
    (chart (mk (-1) (-1))).continuousOn_symm

/-- The complement of the two coordinate circles is contractible: the chart at the point
`(-1, -1)` maps it onto an open square. -/
theorem contractibleSpace_compl_circles :
    ContractibleSpace ({q : AngleTorus | q.1 = 1 ∨ q.2 = 1}ᶜ : Set AngleTorus) := by
  rw [compl_circles_eq_chart_source]
  have := (convex_chart_target (mk (-1) (-1))).contractibleSpace (nonempty_chart_target _)
  exact (chart (mk (-1) (-1))).toHomeomorphSourceTarget.contractibleSpace

end HeegaardFloer.AngleTorus
