/-
Pairs without zeros are homotopic to a constant off finitely many interior points.
-/
import Canon.Lemmas.Sutured.CountedSpinc.HomotopyOffBalls
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.UrysohnsLemma

/-!
# Homotopies to a constant

A continuous map without zeros of a compact three-manifold with boundary to `ℝ × ℝ³` that is
`(1, 0)` outside a compact set of the interior is homotopic to `(1, 0)` through maps that are
`(1, 0)` outside a larger such set and whose zeros lie in a finite set: it is near a smooth map
with the same property, which by Sard's theorem meets some line through the origin in finitely
many points.

## Main results

* `Sutured.exists_homotopy_one_off_finite`
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric MeasureTheory Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

/-- The inverse of a chart is smooth over the interior of the half space. -/
theorem contDiffAt_comp_extChartAt_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : M → F} (hP : ContMDiff (𝓡∂ 3) 𝓘(ℝ, F) ∞ P) {x₀ : M} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ (extChartAt (𝓡∂ 3) x₀).target ∩ interior (range (𝓡∂ 3))) :
    ContDiffAt ℝ 1 (fun y => P ((extChartAt (𝓡∂ 3) x₀).symm y)) y := by
  have hnhds : (extChartAt (𝓡∂ 3) x₀).target ∈ 𝓝 y := by
    have hm := extChartAt_target_mem_nhdsWithin_of_mem (I := 𝓡∂ 3) hy.1
    rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hy.2)] at hm
  exact (contMDiffAt_iff_contDiffAt.1 (hP.contMDiffAt.comp y
    ((contMDiffOn_extChartAt_symm x₀).contMDiffAt hnhds))).of_le (by simp)

/-- **Homotopy to a constant.**  A map without zeros to `ℝ × ℝ³` that is `(1, 0)` outside a
compact set of interior points is homotopic to `(1, 0)`, through maps with this property and with
zeros in a finite set only. -/
theorem exists_homotopy_one_off_finite {G : M → ℝ × EuclideanSpace ℝ (Fin 3)} (hG : Continuous G)
    (hG0 : ∀ x, G x ≠ 0) {C : Set M} (hC : IsCompact C) (hCi : C ⊆ (𝓡∂ 3).interior M)
    (hG1 : ∀ x ∉ C, G x = (1, 0)) :
    ∃ (F C' : Set M) (H : ℝ → M → ℝ × EuclideanSpace ℝ (Fin 3)), F.Finite ∧
      F ⊆ (𝓡∂ 3).interior M ∧ IsCompact C' ∧ C' ⊆ (𝓡∂ 3).interior M ∧
      Continuous (fun p : ℝ × M => H p.1 p.2) ∧
      (∀ x, H 0 x = G x ∧ H 1 x = (1, 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ F, H t x ≠ 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ C', H t x = (1, 0) := by
  classical
  obtain ⟨P₀, hP₀, hsupp⟩ := (hG.sub continuous_const).exists_contMDiff_approx (𝓡∂ 3) ⊤
    hG.norm fun x => norm_pos_iff.2 (hG0 x)
  set P : M → ℝ × EuclideanSpace ℝ (Fin 3) := fun x => P₀ x + (1, 0) with hPdef
  have hP : ∀ x, dist (P x) (G x) < ‖G x‖ := fun x => by
    have h := hP₀ x
    rw [dist_eq_norm] at h ⊢
    convert h using 2
    simp only [hPdef, Pi.sub_apply]
    abel
  have hPC : ∀ x ∉ C, P x = (1, 0) := fun x hx => by
    have h0 : P₀ x = 0 := by
      by_contra hne
      exact hsupp hne (by simp [hG1 x hx])
    simp [hPdef, h0]
  have hP1 : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ P :=
    P₀.contMDiff.add contMDiff_const
  have hGP : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (1 - t) • G x + t • P x ≠ 0 := fun t ht x h => by
    have h1 : G x = t • (G x - P x) := by
      rw [smul_sub, eq_sub_iff_add_eq, ← sub_eq_zero]
      refine Eq.trans ?_ h
      module
    have h2 := hP x
    rw [dist_eq_norm, norm_sub_rev] at h2
    have h3 : ‖G x‖ ≤ ‖G x - P x‖ := by
      conv_lhs => rw [h1, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    linarith
  have hP0 : ∀ x, P x ≠ 0 := fun x h => hGP 1 (by simp) x (by simp [h])
  -- a line through `(1, c)` which the smooth map meets in finitely many points of `C`
  set q : M → EuclideanSpace ℝ (Fin 3) := fun x => (P x).1⁻¹ • (P x).2
  have hqd : ∀ (x₀ : M), ∀ y ∈ (extChartAt (𝓡∂ 3) x₀).target ∩ interior (range (𝓡∂ 3)),
      (P ((extChartAt (𝓡∂ 3) x₀).symm y)).1 ≠ 0 →
        ContDiffAt ℝ 1 (fun y => q ((extChartAt (𝓡∂ 3) x₀).symm y)) y := by
    intro x₀ y hy hne
    have hc := contDiffAt_comp_extChartAt_symm hP1 hy
    exact (hc.fst.inv hne).smul hc.snd
  have hnull : ∀ x₀ : M, volume ((fun y => q ((extChartAt (𝓡∂ 3) x₀).symm y)) ''
      {y ∈ (extChartAt (𝓡∂ 3) x₀).target ∩ interior (range (𝓡∂ 3)) |
        (P ((extChartAt (𝓡∂ 3) x₀).symm y)).1 ≠ 0 ∧
          (fderiv ℝ (fun y => q ((extChartAt (𝓡∂ 3) x₀).symm y)) y).det = 0}) = 0 :=
    fun x₀ => addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun y hy => ((hqd x₀ y hy.1 hy.2.1).differentiableAt one_ne_zero).hasFDerivAt
        |>.hasFDerivWithinAt) fun y hy => hy.2.2
  obtain ⟨s, hs⟩ := (isCompact_univ (X := M)).elim_finite_subcover
    (fun x : M => (extChartAt (𝓡∂ 3) x).source) (fun x => isOpen_extChartAt_source x)
    fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩
  obtain ⟨c, hc⟩ := Filter.nonempty_of_mem ((compl_mem_ae_iff (μ := volume)).2
    ((measure_biUnion_null_iff s.countable_toSet).2 fun x₀ _ => hnull x₀))
  set F : Set M := {x | x ∈ C ∧ (P x).2 = (P x).1 • c} with hFdef
  have hval : ∀ x ∈ F, (P x).1 ≠ 0 ∧ q x = c := by
    rintro x ⟨-, hx⟩
    have hne : (P x).1 ≠ 0 := fun h0 => hP0 x (Prod.ext h0 (by simpa [h0] using hx))
    exact ⟨hne, by simp [q, hx, hne]⟩
  have hFc : IsClosed F := hC.isClosed.inter
    (isClosed_eq hP1.continuous.snd (hP1.continuous.fst.smul continuous_const))
  have hiso : ∀ x ∈ F, ∃ V ∈ 𝓝 x, V ∩ F ⊆ {x} := by
    intro x hx
    obtain ⟨x₀, hx₀s, hx₀⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    set e := extChartAt (𝓡∂ 3) x₀ with he
    have hxi : e x ∈ interior (range (𝓡∂ 3)) := by
      have hsrc : x ∈ (chartAt (EuclideanHalfSpace 3) x₀).source := by
        rwa [he, extChartAt_source] at hx₀
      exact interior_mono (extChartAt_target_subset_range x₀)
        ((ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
          (chart_mem_atlas _ x₀) hsrc).1 (hCi hx.1))
    have hxe := e.map_source hx₀
    have hne : (P (e.symm (e x))).1 ≠ 0 := by rw [e.left_inv hx₀]; exact (hval x hx).1
    have hd := hqd x₀ (e x) ⟨hxe, hxi⟩ hne
    have hdet : (fderiv ℝ (fun y => q (e.symm y)) (e x)).det ≠ 0 := fun h0 => hc <|
      mem_iUnion₂.2 ⟨x₀, hx₀s, e x, ⟨⟨hxe, hxi⟩, hne, h0⟩, by
        show q (e.symm (e x)) = c
        rw [e.left_inv hx₀]
        exact (hval x hx).2⟩
    set D := (fderiv ℝ (fun y => q (e.symm y)) (e x)).toContinuousLinearEquivOfDetNeZero hdet
    have hstrict : HasStrictFDerivAt (fun y => q (e.symm y))
        (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (e x) := by
      rw [show (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
        fderiv ℝ (fun y => q (e.symm y)) (e x) from
          ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _]
      exact hd.hasStrictFDerivAt one_ne_zero
    set Q := HasStrictFDerivAt.toOpenPartialHomeomorph (fun y => q (e.symm y)) hstrict
    refine ⟨e.source ∩ e ⁻¹' Q.source, ((continuousOn_extChartAt x₀).isOpen_inter_preimage
      (isOpen_extChartAt_source x₀) Q.open_source).mem_nhds
        ⟨hx₀, HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hstrict⟩,
      fun y ⟨⟨hys, hyQ⟩, hyF⟩ => ?_⟩
    refine e.injOn hys hx₀
      (Q.injOn hyQ (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hstrict) ?_)
    show q (e.symm (e y)) = q (e.symm (e x))
    rw [e.left_inv hys, e.left_inv hx₀, (hval y hyF).2, (hval x hx).2]
  have hFfin : F.Finite := by
    refine hFc.isCompact.finite ⟨discreteTopology_subtype_iff'.2 fun x hx => ?_⟩
    obtain ⟨V, hV, hVF⟩ := hiso x hx
    obtain ⟨O, hOV, hOo, hxO⟩ := mem_nhds_iff.1 hV
    exact ⟨O, hOo, subset_antisymm (fun y hy => hVF ⟨hOV hy.1, hy.2⟩)
      fun y hy => mem_singleton_iff.1 hy ▸ ⟨hxO, hx⟩⟩
  -- the line is turned to the constant away from `C`
  obtain ⟨C', hC', hCC', hC'i⟩ := exists_compact_between hC
    (Brouwer.isOpen_manifoldInterior (𝓡∂ 3)) hCi
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := C')).isClosed_compl hC.isClosed
    (disjoint_compl_left_iff_subset.2 hCC')
  let H : ℝ → M → ℝ × EuclideanSpace ℝ (Fin 3) := fun t x =>
    if t ≤ 1 / 3 then (1 - 3 * t) • G x + (3 * t) • P x
    else if t ≤ 2 / 3 then (2 - 3 * t) • P x + (3 * t - 1) • ((1 : ℝ), χ x • c)
    else ((1 : ℝ), (3 - 3 * t) • χ x • c)
  refine ⟨F, C', H, hFfin, fun x hx => hCi hx.1, hC', hC'i, ?_,
    fun x => ⟨by simp [H], by simp [H]; norm_num⟩, fun t ht x hx => ?_, fun t ht x hx => ?_⟩
  · have hPc := hP1.continuous
    refine Continuous.if_le (by fun_prop) (Continuous.if_le (by fun_prop) (by fun_prop)
      continuous_fst continuous_const fun p hp => ?_) continuous_fst continuous_const fun p hp => ?_
    · rw [hp]; norm_num
    · rw [hp, if_pos (by norm_num)]; norm_num
  · simp only [H]
    split_ifs with h1 h2
    · exact hGP _ ⟨by linarith [ht.1], by linarith⟩ x
    · intro h0
      by_cases hxC : x ∈ C
      · rw [hχ1 hxC, Pi.one_apply, one_smul] at h0
        have e1 := congrArg Prod.fst h0
        have e2 := congrArg Prod.snd h0
        simp at e1 e2
        rcases eq_or_ne (2 - 3 * t) 0 with h3 | h3
        · rw [h3, zero_mul, zero_add] at e1
          linarith
        · refine hx ⟨hxC, smul_right_injective _ h3 ?_⟩
          show (2 - 3 * t) • (P x).2 = (2 - 3 * t) • ((P x).1 • c)
          rw [eq_neg_of_add_eq_zero_left e2, smul_smul,
            show (2 - 3 * t) * (P x).1 = -(3 * t - 1) by linarith, neg_smul]
      · rw [hPC x hxC] at h0
        have e1 := congrArg Prod.fst h0
        simp at e1
        norm_num at e1
    · exact fun h0 => one_ne_zero (congrArg Prod.fst h0)
  · have hxC : x ∉ C := fun h => hx (interior_subset (hCC' h))
    have hxχ : χ x = 0 := hχ0 fun h => hx (interior_subset h)
    simp only [H, hG1 x hxC, hPC x hxC, hxχ, zero_smul, smul_zero]
    split_ifs <;> simp <;> ring

end Sutured
