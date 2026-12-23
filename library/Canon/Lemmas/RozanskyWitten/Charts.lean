/-
Changes of holomorphic coordinates and the transformation law of Christoffel symbols.
-/
import Canon.Manifold.AtiyahClass
import Canon.Lemmas.Manifold.Dolbeault.Naturality
import Canon.Lemmas.RozanskyWitten.AntilinearCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Changes of holomorphic coordinates

* `Manifold.chartChange a b`: the change of coordinates from the chart at `a` to that at `b`, on
  the open set `Manifold.chartOverlap a b`.
* `Manifold.christoffelInChart_eq_chartChange`: the transformation law of Christoffel symbols.
-/

open scoped Manifold ContDiff Topology
open Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The change of coordinates from the chart at `a` to the chart at `b`. -/
def chartChange (a b : X) : E → E :=
  extChartAt 𝓘(ℂ, E) b ∘ (extChartAt 𝓘(ℂ, E) a).symm

/-- The coordinates, in the chart at `a`, of the points that also lie in the chart at `b`. -/
def chartOverlap (a b : X) : Set E :=
  (extChartAt 𝓘(ℂ, E) a).target ∩ (extChartAt 𝓘(ℂ, E) a).symm ⁻¹' (extChartAt 𝓘(ℂ, E) b).source

theorem extChartAt_real_eq (a : X) : extChartAt 𝓘(ℝ, E) a = extChartAt 𝓘(ℂ, E) a := rfl

theorem isOpen_chartOverlap (a b : X) : IsOpen (chartOverlap (E := E) a b) :=
  (continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a)
    (isOpen_extChartAt_source b)

theorem extChartAt_self_mem_chartOverlap (x : X) :
    extChartAt 𝓘(ℂ, E) x x ∈ chartOverlap (E := E) x x :=
  ⟨mem_extChartAt_target x, by simp⟩

theorem mem_chartOverlap_self {a : X} {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) :
    z ∈ chartOverlap a ((extChartAt 𝓘(ℂ, E) a).symm z) :=
  ⟨hz, mem_extChartAt_source _⟩

theorem chartChange_mem_overlap {a b : X} {z : E} (hz : z ∈ chartOverlap (E := E) a b) :
    chartChange a b z ∈ chartOverlap b a := by
  refine ⟨(extChartAt 𝓘(ℂ, E) b).map_source hz.2, ?_⟩
  show (extChartAt 𝓘(ℂ, E) b).symm (extChartAt 𝓘(ℂ, E) b ((extChartAt 𝓘(ℂ, E) a).symm z)) ∈
    (extChartAt 𝓘(ℂ, E) a).source
  rw [(extChartAt 𝓘(ℂ, E) b).left_inv hz.2]
  exact (extChartAt 𝓘(ℂ, E) a).map_target hz.1

theorem symm_chartChange {a b : X} {z : E} (hz : z ∈ chartOverlap (E := E) a b) :
    (extChartAt 𝓘(ℂ, E) b).symm (chartChange a b z) = (extChartAt 𝓘(ℂ, E) a).symm z :=
  (extChartAt 𝓘(ℂ, E) b).left_inv hz.2

variable [IsManifold 𝓘(ℂ, E) ω X]

/-- The derivative of the change of coordinates from the chart at `a` to that at `b`, as a
function of the coordinates in the chart at `a`. -/
def chartChangeDeriv (a b : X) (z : E) : E →L[ℂ] E :=
  tangentCoordChange 𝓘(ℂ, E) a b ((extChartAt 𝓘(ℂ, E) a).symm z)

theorem contDiffOn_chartChange (a b : X) :
    ContDiffOn ℂ ω (chartChange a b) (chartOverlap (E := E) a b) := by
  refine (contDiffOn_ext_coord_change b a).mono fun z hz => ?_
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
  exact hz

theorem contDiffAt_chartChange {a b : X} {z : E} (hz : z ∈ chartOverlap (E := E) a b) :
    ContDiffAt ℂ ω (chartChange a b) z :=
  (contDiffOn_chartChange a b).contDiffAt ((isOpen_chartOverlap a b).mem_nhds hz)

theorem hasFDerivAt_chartChange {a b : X} {z : E} (hz : z ∈ chartOverlap (E := E) a b) :
    HasFDerivAt (chartChange a b) (chartChangeDeriv a b z) z := by
  have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ, E))
    (show (extChartAt 𝓘(ℂ, E) a).symm z ∈ (extChartAt 𝓘(ℂ, E) a).source ∩
      (extChartAt 𝓘(ℂ, E) b).source from ⟨(extChartAt 𝓘(ℂ, E) a).map_target hz.1, hz.2⟩)
  rw [(extChartAt 𝓘(ℂ, E) a).right_inv hz.1, ModelWithCorners.range_eq_univ,
    hasFDerivWithinAt_univ] at h
  exact h

theorem fderiv_chartChange {a b : X} {z : E} (hz : z ∈ chartOverlap (E := E) a b) :
    fderiv ℂ (chartChange a b) z = chartChangeDeriv a b z :=
  (hasFDerivAt_chartChange hz).fderiv

theorem contDiffAt_chartDeriv {a b : X} {z : E} (hz : z ∈ chartOverlap (E := E) a b) :
    ContDiffAt ℂ ω (chartChangeDeriv a b) z :=
  ((contDiffAt_chartChange hz).fderiv_right (m := ω) le_rfl).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_chartOverlap a b).mem_nhds hz)
      fun _ hy => (fderiv_chartChange hy).symm)

theorem chartDeriv_comp {a b c : X} {z : E} (hab : z ∈ chartOverlap (E := E) a b)
    (hac : z ∈ chartOverlap a c) (v : E) :
    chartChangeDeriv b c (chartChange a b z) (chartChangeDeriv a b z v) = chartChangeDeriv a c z v := by
  rw [chartChangeDeriv, symm_chartChange hab]
  exact tangentCoordChange_comp
    ⟨⟨(extChartAt 𝓘(ℂ, E) a).map_target hab.1, hab.2⟩, hac.2⟩

theorem chartDeriv_self {a : X} {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) (v : E) :
    chartChangeDeriv a a z v = v :=
  tangentCoordChange_self ((extChartAt 𝓘(ℂ, E) a).map_target hz)

theorem chartDeriv_inv {a b : X} {z : E} (hz : z ∈ chartOverlap (E := E) a b) (v : E) :
    chartChangeDeriv b a (chartChange a b z) (chartChangeDeriv a b z v) = v := by
  rw [chartDeriv_comp hz ⟨hz.1, (extChartAt 𝓘(ℂ, E) a).map_target hz.1⟩, chartDeriv_self hz.1]

theorem chartDeriv_inv' {a b : X} {z : E} (hz : z ∈ chartOverlap (E := E) a b) (v : E) :
    chartChangeDeriv a b z (chartChangeDeriv b a (chartChange a b z) v) = v := by
  have hz' := chartChange_mem_overlap hz
  have e : chartChange b a (chartChange a b z) = z := by
    show extChartAt 𝓘(ℂ, E) a ((extChartAt 𝓘(ℂ, E) b).symm (chartChange a b z)) = z
    rw [symm_chartChange hz, (extChartAt 𝓘(ℂ, E) a).right_inv hz.1]
  nth_rewrite 1 [← e]
  exact chartDeriv_inv hz' v

/-- The second derivative of a composite of changes of coordinates. -/
theorem fderiv_fderiv_chartChange_comp {a b c : X} {z : E} (hab : z ∈ chartOverlap (E := E) a b)
    (hac : z ∈ chartOverlap a c) (u v : E) :
    fderiv ℂ (fderiv ℂ (chartChange a c)) z u v =
      fderiv ℂ (fderiv ℂ (chartChange b c)) (chartChange a b z) (chartChangeDeriv a b z u)
          (chartChangeDeriv a b z v) +
        chartChangeDeriv b c (chartChange a b z) (fderiv ℂ (fderiv ℂ (chartChange a b)) z u v) := by
  have hbc : chartChange a b z ∈ chartOverlap b c :=
    ⟨(extChartAt 𝓘(ℂ, E) b).map_source hab.2, by
      rw [mem_preimage, symm_chartChange hab]; exact hac.2⟩
  have e : fderiv ℂ (chartChange a c) =ᶠ[𝓝 z] fun y =>
      (chartChangeDeriv b c (chartChange a b y)).comp (chartChangeDeriv a b y) :=
    Filter.eventually_of_mem (((isOpen_chartOverlap a b).inter (isOpen_chartOverlap a c)).mem_nhds
      ⟨hab, hac⟩) fun y hy => by
      ext w
      rw [fderiv_chartChange hy.2, ContinuousLinearMap.comp_apply, chartDeriv_comp hy.1 hy.2]
  have h1 := (contDiffAt_chartDeriv hab).differentiableAt (by simp)
  have h2 := (contDiffAt_chartDeriv hbc).differentiableAt (by simp)
  have hd := (h2.hasFDerivAt.comp z (hasFDerivAt_chartChange hab)).clm_comp h1.hasFDerivAt
  have e1 : fderiv ℂ (fderiv ℂ (chartChange a b)) z = fderiv ℂ (chartChangeDeriv a b) z :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
      ((isOpen_chartOverlap a b).mem_nhds hab) fun _ hy => fderiv_chartChange hy)
  have e2 : fderiv ℂ (fderiv ℂ (chartChange b c)) (chartChange a b z) =
      fderiv ℂ (chartChangeDeriv b c) (chartChange a b z) :=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem
      ((isOpen_chartOverlap b c).mem_nhds hbc) fun _ hy => fderiv_chartChange hy)
  rw [e.fderiv_eq]
  refine (DFunLike.congr_fun (DFunLike.congr_fun hd.fderiv u) v).trans ?_
  simp [e1, e2, add_comm]

/-- The second derivative of a change of coordinates is symmetric. -/
theorem fderiv_fderiv_chartChange_symm {a b : X} {z : E} (hz : z ∈ chartOverlap (E := E) a b)
    (u v : E) :
    fderiv ℂ (fderiv ℂ (chartChange a b)) z u v = fderiv ℂ (fderiv ℂ (chartChange a b)) z v u :=
  ((contDiffAt_chartChange hz).isSymmSndFDerivAt (by simp)).eq u v

theorem christoffelInChart_apply (Γ : X → E →L[ℂ] E →L[ℂ] E) (a : X) (z u v : E) :
    christoffelInChart Γ a z u v =
      tangentCoordChange 𝓘(ℂ, E) ((extChartAt 𝓘(ℂ, E) a).symm z) a
          ((extChartAt 𝓘(ℂ, E) a).symm z)
        (fderiv ℂ (fderiv ℂ (chartChange a ((extChartAt 𝓘(ℂ, E) a).symm z))) z u v +
          Γ ((extChartAt 𝓘(ℂ, E) a).symm z) (chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z u)
            (chartChangeDeriv a ((extChartAt 𝓘(ℂ, E) a).symm z) z v)) := rfl

/-- The transformation law of Christoffel symbols. -/
theorem christoffelInChart_eq_chartChange (Γ : X → E →L[ℂ] E →L[ℂ] E) {a b : X} {z : E}
    (hz : z ∈ chartOverlap (E := E) a b) (u v : E) :
    christoffelInChart Γ a z u v = chartChangeDeriv b a (chartChange a b z)
      (fderiv ℂ (fderiv ℂ (chartChange a b)) z u v +
        christoffelInChart Γ b (chartChange a b z) (chartChangeDeriv a b z u) (chartChangeDeriv a b z v)) := by
  obtain ⟨x, hx⟩ : ∃ x, (extChartAt 𝓘(ℂ, E) a).symm z = x := ⟨_, rfl⟩
  have hax : z ∈ chartOverlap a x := hx ▸ mem_chartOverlap_self hz.1
  have hbx : (extChartAt 𝓘(ℂ, E) b).symm (chartChange a b z) = x := by rw [symm_chartChange hz, hx]
  have hxa : x ∈ (extChartAt 𝓘(ℂ, E) a).source := hx ▸ (extChartAt 𝓘(ℂ, E) a).map_target hz.1
  have hxb : x ∈ (extChartAt 𝓘(ℂ, E) b).source := hx ▸ hz.2
  rw [christoffelInChart_apply, christoffelInChart_apply, hbx, hx,
    fderiv_fderiv_chartChange_comp hz hax, chartDeriv_comp hz hax, chartDeriv_comp hz hax]
  have hb : ∀ w, chartChangeDeriv b a (chartChange a b z) w = tangentCoordChange 𝓘(ℂ, E) b a x w :=
    fun w => by rw [chartChangeDeriv, hbx]
  have hq : ∀ w, chartChangeDeriv b x (chartChange a b z) w = tangentCoordChange 𝓘(ℂ, E) b x x w :=
    fun w => by rw [chartChangeDeriv, hbx]
  simp only [map_add, hb, hq]
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hxb⟩, hxa⟩,
    tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hxb⟩, hxa⟩,
    tangentCoordChange_comp ⟨⟨hxb, mem_extChartAt_source x⟩, hxa⟩]
  abel

/-- In the chart at a point, the symbols at that point are the given ones. -/
theorem christoffelInChart_self (Γ : X → E →L[ℂ] E →L[ℂ] E) (x : X) :
    christoffelInChart Γ x (extChartAt 𝓘(ℂ, E) x x) = Γ x := by
  have hx : (extChartAt 𝓘(ℂ, E) x).symm (extChartAt 𝓘(ℂ, E) x x) = x := extChartAt_to_inv x
  have h0 : fderiv ℂ (chartChange x x) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, E) x x)]
      fun _ => ContinuousLinearMap.id ℂ E := by
    refine Filter.eventually_of_mem ((isOpen_chartOverlap x x).mem_nhds
      (extChartAt_self_mem_chartOverlap x)) fun y hy => ?_
    ext v
    rw [fderiv_chartChange hy]
    exact chartDeriv_self hy.1 v
  ext u v
  have hs : ∀ w : E, tangentCoordChange 𝓘(ℂ, E) x x x w = w := fun w =>
    tangentCoordChange_self (mem_extChartAt_source x)
  rw [christoffelInChart_apply, hx, h0.fderiv_eq]
  simp only [chartChangeDeriv, hx, hs, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_add]

end Manifold

end
