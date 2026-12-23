/-
Contractions of pieces of charts of a manifold with boundary, keeping a part of the boundary.
-/
import Canon.Lemmas.Manifold.LocalCohomology.BoundaryPullback
import Canon.Lemmas.Manifold.LocalCohomology.Relative
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Contractions keeping a part of the boundary

`Manifold.LocalCohomology.exists_halfSpace_contraction`: near a compact convex piece of the image
of a chart of a manifold with boundary, the identity is smoothly homotopic to the constant map to
a point `p` of the piece, through maps into a given neighbourhood.  If `p` is on a part `R` of the
boundary which is closed and open in it, the points of `R` move in `R`, so the differential of the
homotopy carries the vectors tangent to `R` and the time direction to vectors tangent to `R`.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

variable {k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M] {R : Set M}

/-- **Contraction keeping a part of the boundary.** -/
theorem exists_halfSpace_contraction (hRc : IsClosed R) (hRb : R ⊆ (𝓡∂ (k + 1)).boundary M)
    (hRo : ∀ x ∈ R, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ (k + 1)).boundary M → y ∈ R)
    {c : M} {C : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hC : IsCompact C) (hCc : Convex ℝ C)
    {p : EuclideanSpace ℝ (Fin (k + 1))} (hp : p ∈ C)
    (hCt : C ⊆ (extChartAt (𝓡∂ (k + 1)) c).target) {U : Set M} (hU : IsOpen U)
    (hCU : (extChartAt (𝓡∂ (k + 1)) c).symm '' C ⊆ U) :
    ∃ (G : M × ℝ → M) (V : Set M),
      ContMDiff ((𝓡∂ (k + 1)).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) ∞ G ∧ IsOpen V ∧
      (extChartAt (𝓡∂ (k + 1)) c).symm '' C ⊆ V ∧ V ⊆ U ∧ (∀ z, G z ∈ U) ∧
      (∀ x ∈ V, G (x, 0) = x) ∧ (∀ x, G (x, 1) = (extChartAt (𝓡∂ (k + 1)) c).symm p) ∧
      ((extChartAt (𝓡∂ (k + 1)) c).symm p ∈ R → ∀ x ∈ V, x ∈ R → ∀ t : ℝ, G (x, t) ∈ R ∧
        ∀ (v : EuclideanSpace ℝ (Fin (k + 1))) (s : ℝ), v 0 = 0 →
          (show EuclideanSpace ℝ (Fin (k + 1)) from
            mfderiv ((𝓡∂ (k + 1)).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) G (x, t)
              ((v, s) : EuclideanSpace ℝ (Fin (k + 1)) × ℝ)) 0 = 0) := by
  classical
  set I := 𝓡∂ (k + 1)
  set e := extChartAt I c
  obtain ⟨A, hA, hAsub, hAsup⟩ := exists_isOpen_inter_range (n := k + 1) c hU
  obtain ⟨δ, hδ, hδA⟩ := hC.exists_thickening_subset_open hA fun z hz =>
    hAsup ⟨hCt hz, hCU (mem_image_of_mem _ hz)⟩
  set O := thickening δ C
  set S := O ∩ range I
  have hS : Convex ℝ S := (hCc.thickening δ).inter I.convex_range
  have hSt : S ⊆ e.target ∩ e.symm ⁻¹' U := fun z hz => hAsub ⟨hδA hz.1, hz.2⟩
  have hCS : C ⊆ S := fun z hz =>
    ⟨self_subset_thickening hδ C hz, extChartAt_target_subset_range c (hCt hz)⟩
  set W := e.source ∩ e ⁻¹' O
  have hW : IsOpen W := (continuousOn_extChartAt c).isOpen_inter_preimage
    (isOpen_extChartAt_source c) isOpen_thickening
  have hWS : ∀ x ∈ W, e x ∈ S := fun x hx =>
    ⟨hx.2, extChartAt_target_subset_range c (e.map_source hx.1)⟩
  have hLW : e.symm '' C ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨e.map_target (hCt hz), ?_⟩
    rw [mem_preimage, e.right_inv (hCt hz)]
    exact (hCS hz).1
  have hWU : W ⊆ U := fun x hx => by
    have h := (hSt (hWS x hx)).2
    rwa [mem_preimage, e.left_inv hx.1] at h
  have : LocallyCompactSpace (EuclideanHalfSpace (k + 1)) := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace (k + 1)) M
  have := Manifold.metrizableSpace I M
  obtain ⟨f, hf0, hf1, hfI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    hW.isClosed_compl (hC.image_of_continuousOn
      ((continuousOn_extChartAt_symm c).mono hCt)).isClosed
    (disjoint_compl_left_iff_subset.2 hLW)
  set a : M × ℝ → ℝ := fun z => (1 - Real.smoothTransition z.2) * f z.1
  set g : M × ℝ → EuclideanSpace ℝ (Fin (k + 1)) := fun z => p + a z • (e z.1 - p)
  have hgS : ∀ z : M × ℝ, z.1 ∈ W → g z ∈ S := fun z hz =>
    hS.add_smul_sub_mem (hCS hp) (hWS z.1 hz)
      ⟨mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _)) (hfI z.1).1,
        mul_le_one₀ (sub_le_self _ (Real.smoothTransition.nonneg _)) (hfI z.1).1 (hfI z.1).2⟩
  set G : M × ℝ → M := fun z => if z.1 ∈ W then e.symm (g z) else e.symm p
  have hGU : ∀ z, G z ∈ U := fun z => by
    show (if z.1 ∈ W then e.symm (g z) else e.symm p) ∈ U
    split_ifs with h
    · exact (hSt (hgS z h)).2
    · exact (hSt (hCS hp)).2
  have hG : ContMDiff (I.prod 𝓘(ℝ)) I ∞ G := fun z => by
    by_cases hz : z.1 ∈ W
    · have hgon : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞ g
          (Prod.fst ⁻¹' W) := fun w hw => by
        have hw' : w.1 ∈ (chartAt (EuclideanHalfSpace (k + 1)) c).source := by
          rw [← extChartAt_source I]
          exact hw.1
        exact (contMDiffAt_const.add (((contMDiffAt_const.sub
          (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd).contMDiffAt).mul
            (f.contMDiff.comp contMDiff_fst).contMDiffAt).smul
          (((contMDiffAt_extChartAt' hw').comp w contMDiffAt_fst).sub
            contMDiffAt_const))).contMDiffWithinAt
      refine (((contMDiffOn_extChartAt_symm c).comp hgon fun w hw =>
        (hSt (hgS w hw)).1).contMDiffAt ((hW.preimage continuous_fst).mem_nhds hz)
          ).congr_of_eventuallyEq ?_
      filter_upwards [(hW.preimage continuous_fst).mem_nhds hz] with w hw
      exact if_pos hw
    · refine (contMDiffAt_const (c := e.symm p)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_interior.preimage continuous_fst).mem_nhds
        (subset_interior_iff_mem_nhdsSet.2 hf0 hz : z.1 ∈ interior {x | f x = 0})] with w hw
      have h0 : f w.1 = 0 := interior_subset (s := {x | f x = 0}) hw
      show (if w.1 ∈ W then e.symm (g w) else e.symm p) = e.symm p
      rw [show g w = p by simp [g, a, h0], ite_self]
  refine ⟨G, W ∩ interior {x | f x = 1}, hG, hW.inter isOpen_interior,
    subset_inter hLW (subset_interior_iff_mem_nhdsSet.2 hf1), inter_subset_left.trans hWU, hGU,
    fun x hx => ?_, fun x => ?_, fun hpR => ?_⟩
  · have h1 : f x = 1 := interior_subset (s := {y | f y = 1}) hx.2
    show (if x ∈ W then e.symm (g (x, 0)) else e.symm p) = x
    rw [if_pos hx.1, show g (x, 0) = e x by simp [g, a, h1]]
    exact e.left_inv hx.1.1
  · show (if x ∈ W then e.symm (g (x, 1)) else e.symm p) = e.symm p
    rw [show g (x, 1) = p by simp [g, a], ite_self]
  have hp0 : p 0 = 0 := by
    have h := (isBoundaryPoint_iff_extChartAt_apply_zero (e.map_target (hCt hp))).1 (hRb hpR)
    rwa [e.right_inv (hCt hp)] at h
  have hbd : ∀ x ∈ W, x ∈ I.boundary M → ∀ t : ℝ, G (x, t) ∈ R := fun x hx hxb t => by
    have hx0 : (e x) 0 = 0 := (isBoundaryPoint_iff_extChartAt_apply_zero hx.1).1 hxb
    show (if x ∈ W then e.symm (g (x, t)) else e.symm p) ∈ R
    rw [if_pos hx]
    exact symm_mem_of_convex hRc hRo hS (fun z hz => (hSt hz).1) (hCS hp) hp0 (hgS (x, t) hx)
      (by simp [g, hx0, hp0]) hpR
  intro x hx hxR t
  refine ⟨hbd x hx.1 (hRb hxR) t, fun v s hv => ?_⟩
  have hd : MDifferentiableAt (I.prod 𝓘(ℝ)) I G (x, t) := (hG (x, t)).mdifferentiableAt (by simp)
  have hsplit := mfderiv_prod_eq_add_apply
    (v := (show TangentSpace (I.prod 𝓘(ℝ)) (x, t) from
      ((v, s) : EuclideanSpace ℝ (Fin (k + 1)) × ℝ))) hd
  refine (congrArg (fun u : EuclideanSpace ℝ (Fin (k + 1)) => u 0) hsplit).trans ?_
  have hs : ContMDiff I I ∞ fun y : M => G (y, t) := hG.comp (contMDiff_id.prodMk contMDiff_const)
  have hc : ContMDiff 𝓘(ℝ) I ∞ fun r : ℝ => G (x, r) :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 := mfderiv_apply_zero_of_eventually_boundary (f := fun y : M => G (y, t))
    ((hs x).mdifferentiableAt (by simp)) (hRb hxR)
    (eventually_of_mem (hW.mem_nhds hx.1) fun y hy hyb => hRb (hbd y hy hyb t)) hv
  have h2 := mfderiv_apply_zero_eq_zero (j := fun r : ℝ => G (x, r))
    ((hc t).mdifferentiableAt (by simp)) BoundarylessManifold.isInteriorPoint
    (hRb (hbd x hx.1 (hRb hxR) t)) s
  show (show EuclideanSpace ℝ (Fin (k + 1)) from mfderiv I I (fun y : M => G (y, t)) x v) 0 +
    (show EuclideanSpace ℝ (Fin (k + 1)) from mfderiv 𝓘(ℝ) I (fun r : ℝ => G (x, r)) t s) 0 = 0
  rw [h1, zero_add]
  exact h2

end Manifold.LocalCohomology
