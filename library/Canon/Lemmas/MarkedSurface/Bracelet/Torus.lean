/-
An annular neighbourhood of the loop `Circle × {1}` of the torus.
-/
import Canon.Lemmas.MarkedSurface.Bracelet.Profile
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An annulus on the torus

The map `(u, y) ↦ (u, exp (i y))` of `Circle × ℝ` to the torus `Circle × Circle` embeds the
annulus `Circle × [-1, 1]` as a neighbourhood of the loop `Circle × {1}`.

* `MarkedSurface.torusAnnulus`: the map.
* `MarkedSurface.isEmbedding_torusAnnulus`, `MarkedSurface.isOpen_image_torusAnnulus`,
  `MarkedSurface.image_torusAnnulus_core`: it embeds the closed annulus, maps the open annulus
  onto an open set, and maps the core `Circle × {0}` onto the loop `Circle × {1}`.
-/

open Set Topology
open scoped Real

namespace MarkedSurface

/-- The map `(u, y) ↦ (u, exp (i y))` of `Circle × ℝ` to the torus. -/
noncomputable def torusAnnulus (q : Circle × ℝ) : Circle × Circle := (q.1, Circle.exp q.2)

/-- The map `(u, y) ↦ (u, exp (i y))` is continuous. -/
theorem continuous_torusAnnulus : Continuous torusAnnulus := by
  unfold torusAnnulus
  fun_prop

/-- The exponential of the circle is injective on `[-1, 1]`. -/
theorem injOn_circle_exp_Icc : InjOn Circle.exp (Icc (-1 : ℝ) 1) := by
  intro y hy y' hy' h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hpi := Real.pi_gt_three
  have hm0 : m = 0 := by
    have h1 : (m : ℝ) * (2 * π) ≤ 2 := by linarith [hy.2, hy'.1]
    have h2 : -2 ≤ (m : ℝ) * (2 * π) := by linarith [hy.1, hy'.2]
    have h3 : (m : ℝ) < 1 := by nlinarith
    have h4 : (-1 : ℝ) < m := by nlinarith
    have h5 : m < 1 := by exact_mod_cast h3
    have h6 : -1 < m := by exact_mod_cast h4
    omega
  rw [hm0] at hm
  simpa using hm

/-- The map `(u, y) ↦ (u, exp (i y))` embeds the closed annulus `Circle × [-1, 1]`. -/
theorem isEmbedding_torusAnnulus :
    IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict torusAnnulus) := by
  have hcomp : CompactSpace ↥((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_univ.prod isCompact_Icc)
  refine (Continuous.isClosedEmbedding (continuous_torusAnnulus.comp continuous_subtype_val)
    ?_).isEmbedding
  rintro ⟨⟨u, y⟩, _, hy⟩ ⟨⟨u', y'⟩, _, hy'⟩ heq
  have h1 : u = u' := congrArg Prod.fst heq
  have h2 : y = y' := injOn_circle_exp_Icc hy hy' (congrArg Prod.snd heq)
  exact Subtype.ext (Prod.ext h1 h2)

/-- The map `(u, y) ↦ (u, exp (i y))` maps the open annulus `Circle × (-1, 1)` onto an open
set. -/
theorem isOpen_image_torusAnnulus : IsOpen (torusAnnulus '' univ ×ˢ Ioo (-1 : ℝ) 1) := by
  have h : torusAnnulus '' univ ×ˢ Ioo (-1 : ℝ) 1 = univ ×ˢ (Circle.exp '' Ioo (-1 : ℝ) 1) := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨⟨u', y⟩, ⟨-, hy⟩, hq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      exact ⟨mem_univ _, y, hy, rfl⟩
    · rintro ⟨-, y, hy, rfl⟩
      exact ⟨(u, y), ⟨mem_univ _, hy⟩, rfl⟩
  rw [h]
  exact isOpen_univ.prod (isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo)

/-- The map `(u, y) ↦ (u, exp (i y))` maps the core `Circle × {0}` of the annulus onto the loop
`Circle × {1}` of the torus. -/
theorem image_torusAnnulus_core :
    torusAnnulus '' univ ×ˢ {0} = {q : Circle × Circle | q.2 = 1} := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨⟨u', y⟩, ⟨-, hy⟩, hq⟩
    obtain rfl : y = 0 := hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    exact Circle.exp_zero
  · intro hv
    refine ⟨(u, 0), ⟨mem_univ _, rfl⟩, Prod.ext rfl ?_⟩
    change Circle.exp 0 = v
    rw [Circle.exp_zero]
    exact hv.symm

end MarkedSurface
