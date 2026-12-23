/-
Connections of type `(1, 0)` exist on compact complex manifolds.
-/
import Canon.Lemmas.RozanskyWitten.Charts
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Existence of connections of type `(1, 0)`

The flat connections of finitely many charts are glued with a smooth partition of unity.
-/

open scoped Manifold ContDiff Topology
open Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- The Christoffel symbols, at `x` in the chart at `x`, of the flat connection of the chart at
`i`. -/
def flatSymbols (i x : X) : E →L[ℂ] E →L[ℂ] E :=
  (ContinuousLinearMap.compL ℂ E E E (tangentCoordChange 𝓘(ℂ, E) i x x)).comp
    (fderiv ℂ (fderiv ℂ (chartChange x i)) (extChartAt 𝓘(ℂ, E) x x))

theorem fderiv_fderiv_chartChange_self {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) : fderiv ℂ (fderiv ℂ (chartChange a a)) z = 0 := by
  have h0 : fderiv ℂ (chartChange a a) =ᶠ[𝓝 z] fun _ => ContinuousLinearMap.id ℂ E := by
    refine Filter.eventually_of_mem ((isOpen_chartOverlap a a).mem_nhds
      ⟨hz, (extChartAt 𝓘(ℂ, E) a).map_target hz⟩) fun y hy => ?_
    ext v
    rw [fderiv_chartChange hy]
    exact chartDeriv_self hy.1 v
  rw [h0.fderiv_eq]
  simp

theorem christoffelInChart_flatSymbols_self (i : X) {w : E}
    (hw : w ∈ (extChartAt 𝓘(ℂ, E) i).target) :
    christoffelInChart (flatSymbols i) i w = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, (extChartAt 𝓘(ℂ, E) i).symm w = x := ⟨_, rfl⟩
  have hix : w ∈ chartOverlap i x := hx ▸ mem_chartOverlap_self hw
  have hcenter : chartChange i x w = extChartAt 𝓘(ℂ, E) x x := by
    show extChartAt 𝓘(ℂ, E) x ((extChartAt 𝓘(ℂ, E) i).symm w) = _
    rw [hx]
  ext u v
  have h := fderiv_fderiv_chartChange_comp (c := i) hix
    ⟨hw, (extChartAt 𝓘(ℂ, E) i).map_target hw⟩ u v
  rw [fderiv_fderiv_chartChange_self hw] at h
  rw [hcenter] at h
  have h2 : ∀ e : E, chartChangeDeriv x i (extChartAt 𝓘(ℂ, E) x x) e =
      tangentCoordChange 𝓘(ℂ, E) x i x e := fun e => by rw [chartChangeDeriv, extChartAt_to_inv x]
  have hxi : x ∈ (extChartAt 𝓘(ℂ, E) i).source := hx ▸ (extChartAt 𝓘(ℂ, E) i).map_target hw
  have hinv : ∀ e : E, tangentCoordChange 𝓘(ℂ, E) x i x (tangentCoordChange 𝓘(ℂ, E) i x x e) = e :=
    fun e => by
      rw [tangentCoordChange_comp ⟨⟨hxi, mem_extChartAt_source x⟩, hxi⟩,
        tangentCoordChange_self hxi]
  rw [christoffelInChart_apply, hx, map_add]
  simp only [zero_apply] at h ⊢
  rw [h2] at h
  show _ + tangentCoordChange 𝓘(ℂ, E) x i x (tangentCoordChange 𝓘(ℂ, E) i x x
    (fderiv ℂ (fderiv ℂ (chartChange x i)) (extChartAt 𝓘(ℂ, E) x x) _ _)) = 0
  rw [hinv, add_comm]
  exact h.symm

theorem christoffelInChart_flatSymbols (i : X) {a : X} {z : E}
    (hz : z ∈ chartOverlap (E := E) a i) (u v : E) :
    christoffelInChart (flatSymbols i) a z u v =
      chartChangeDeriv i a (chartChange a i z) (fderiv ℂ (fderiv ℂ (chartChange a i)) z u v) := by
  rw [christoffelInChart_eq_chartChange _ hz,
    christoffelInChart_flatSymbols_self i (chartChange_mem_overlap hz).1]
  simp

theorem contDiffAt_christoffelInChart_flatSymbols (i : X) {a : X} {z : E}
    (hz : z ∈ chartOverlap (E := E) a i) :
    ContDiffAt ℝ ∞ (christoffelInChart (flatSymbols i) a) z := by
  have hb := chartChange_mem_overlap hz
  have hK : ContDiffAt ℂ ω (fun y => chartChangeDeriv i a (chartChange a i y)) z :=
    (contDiffAt_chartDeriv hb).comp z (contDiffAt_chartChange hz)
  have hg2 : ContDiffAt ℂ ω (fderiv ℂ (fderiv ℂ (chartChange a i))) z :=
    ((contDiffAt_chartChange hz).fderiv_right (m := ω) le_rfl).fderiv_right (m := ω) le_rfl
  have h : ContDiffAt ℂ ω (fun y => (ContinuousLinearMap.compL ℂ E E E
      (chartChangeDeriv i a (chartChange a i y))).comp (fderiv ℂ (fderiv ℂ (chartChange a i)) y)) z :=
    ((ContinuousLinearMap.compL ℂ E E E).contDiff.contDiffAt.comp z hK).clm_comp hg2
  refine ((h.restrict_scalars ℝ).of_le le_top).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_chartOverlap a i).mem_nhds hz) fun y hy => ?_)
  ext u v
  exact christoffelInChart_flatSymbols i hy u v

/-- A compact complex manifold has a connection of type `(1, 0)`. -/
theorem exists_isConnectionOneZero [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] :
    ∃ Γ : X → E →L[ℂ] E →L[ℂ] E, IsConnectionOneZero Γ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, E) X
  obtain ⟨t, ht⟩ : ∃ t : Finset X, ∀ i x, i ∉ t → ρ i x = 0 := by
    refine ⟨(ρ.locallyFinite.finite_nonempty_of_compact).toFinset, fun i x hi => ?_⟩
    by_contra h
    exact hi (Set.Finite.mem_toFinset _ |>.2 ⟨x, h⟩)
  have hsum : ∀ x, ∑ i ∈ t, (ρ i x : ℂ) = 1 := fun x => by
    rw [← Complex.ofReal_sum, ← finsum_eq_sum_of_support_subset _ fun i hi => ?_,
      ρ.sum_eq_one (mem_univ x), Complex.ofReal_one]
    by_contra h
    exact hi (ht i x h)
  refine ⟨fun x => ∑ i ∈ t, (ρ i x : ℂ) • flatSymbols i x, fun a => ?_⟩
  rw [extChartAt_real_eq]
  have he : ∀ z ∈ (extChartAt 𝓘(ℂ, E) a).target,
      christoffelInChart (fun x => ∑ i ∈ t, (ρ i x : ℂ) • flatSymbols i x) a z =
        ∑ i ∈ t, (ρ i ((extChartAt 𝓘(ℂ, E) a).symm z) : ℂ) •
          christoffelInChart (flatSymbols i) a z := fun z _ => by
    ext u v
    simp only [sum_apply, smul_apply, christoffelInChart_apply]
    simp only [map_add, map_sum, map_smul, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      hsum, one_smul]
  refine ContDiffOn.congr (fun z hz => ContDiffAt.contDiffWithinAt
    (ContDiffAt.sum fun i _ => ?_)) he
  have hnhds := (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) a).mem_nhds hz
  by_cases hi : (extChartAt 𝓘(ℂ, E) a).symm z ∈ tsupport (ρ i)
  · have hzi : z ∈ chartOverlap a i := ⟨hz, by
      rw [mem_preimage, extChartAt_source]; exact hρ i hi⟩
    have h1 : ContDiffWithinAt ℝ ∞ (ρ i ∘ (extChartAt 𝓘(ℝ, E) a).symm)
        (extChartAt 𝓘(ℝ, E) a).target z :=
      contMDiffWithinAt_iff_contDiffWithinAt.1
        (((ρ i).contMDiff).comp_contMDiffOn (contMDiffOn_extChartAt_symm a) z hz)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (h1.contDiffAt hnhds)).fun_smul
      (contDiffAt_christoffelInChart_flatSymbols i hzi)
  · refine contDiffAt_const (c := (0 : E →L[ℂ] E →L[ℂ] E)) |>.congr_of_eventuallyEq ?_
    filter_upwards [((continuousOn_extChartAt_symm a).continuousAt hnhds).eventually
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hi)] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy]
    simp

end Manifold

end
