import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# An open disc has one end

If the part of an open disc outside a compact set is covered by open pieces, none with compact
closure in the disc, then any label of the pieces that agrees on pieces which meet is constant.
For a region of a curve system the pieces are small one-sided neighbourhoods of its boundary
points, so a disc region has one boundary cycle.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.label_eq_of_isDisc`: the labels of the pieces agree.
-/

open Set Metric Function

namespace Canon.Floer.Heegaard.CurveSystem

/-- The part of the open unit disc outside a closed disc about the centre is preconnected. -/
theorem isPreconnected_ball_diff_closedBall (r : ℝ) :
    IsPreconnected (ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ closedBall 0 r) := by
  set E := EuclideanSpace ℝ (Fin 2)
  by_cases hr : r < 0
  · rw [closedBall_eq_empty.2 hr, sdiff_empty]
    exact (convex_ball _ _).isPreconnected
  push Not at hr
  have hsphere : IsPreconnected (sphere (0 : E) 1) :=
    isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _
  have h : ball (0 : E) 1 \ closedBall 0 r =
      (fun p : ℝ × E => p.1 • p.2) '' (Ioo r 1 ×ˢ sphere (0 : E) 1) := by
    ext x
    simp only [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, mem_image, mem_prod,
      mem_Ioo, mem_sphere_zero_iff_norm, Prod.exists]
    constructor
    · rintro ⟨h1, h2⟩
      have hx : ‖x‖ ≠ 0 := (hr.trans_lt h2).ne'
      exact ⟨‖x‖, ‖x‖⁻¹ • x, ⟨⟨h2, h1⟩, norm_smul_inv_norm (norm_ne_zero_iff.1 hx)⟩, by
        simp [smul_smul, hx]⟩
    · rintro ⟨t, u, ⟨⟨h1, h2⟩, hu⟩, rfl⟩
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (hr.trans_lt h1)]
      exact ⟨h2, h1⟩
  rw [h]
  exact (isPreconnected_Ioo.prod hsphere).image _ (by fun_prop)

variable {S : Type*} [TopologicalSpace S] [T2Space S] {ι L : Type*}

/-- Open pieces of an open disc which cover it outside a compact set and have no compact closure
in it carry only one label, if labels agree on pieces that meet. -/
theorem label_eq_of_isDisc {R K : Set S}
    (hR : Nonempty (R ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) (hK : IsCompact K) (hKR : K ⊆ R)
    (P : ι → Set S) (hPo : ∀ i, IsOpen (P i)) (hPR : ∀ i, P i ⊆ R)
    (hcover : R ⊆ K ∪ ⋃ i, P i) (hend : ∀ i, ¬ closure (P i) ⊆ R) (lab : ι → L)
    (hmeet : ∀ i j, (P i ∩ P j).Nonempty → lab i = lab j) (i j : ι) : lab i = lab j := by
  obtain ⟨e⟩ := hR
  set E := EuclideanSpace ℝ (Fin 2)
  set g : R → E := fun x => (e x : E) with hgdef
  have hg : Topology.IsOpenEmbedding g :=
    isOpen_ball.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  -- the compact set lies in a closed disc of radius less than one
  obtain ⟨r, hr, hKr⟩ : ∃ r < 1, ∀ x : R, (x : S) ∈ K → g x ∈ closedBall (0 : E) r := by
    have hK' : IsCompact (g '' (Subtype.val ⁻¹' K)) := by
      refine IsCompact.image ?_ hg.continuous
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_self_of_subset_right hKR]
      exact hK
    obtain ⟨r, hr, h⟩ := exists_lt_subset_ball hK'.isClosed
      (show g '' (Subtype.val ⁻¹' K) ⊆ ball 0 1 by rintro _ ⟨x, -, rfl⟩; exact (e x).2)
    exact ⟨r, hr, fun x hx => ball_subset_closedBall (h ⟨x, hx, rfl⟩)⟩
  set A := ball (0 : E) 1 \ closedBall 0 r with hAdef
  set W : L → Set E := fun l => ⋃ (i) (_ : lab i = l), g '' (Subtype.val ⁻¹' P i) with hWdef
  have hWo : ∀ l, IsOpen (W l) := fun l =>
    isOpen_iUnion fun i => isOpen_iUnion fun _ =>
      hg.isOpenMap _ ((hPo i).preimage continuous_subtype_val)
  have hWdisj : ∀ l l', l ≠ l' → Disjoint (W l) (W l') := by
    refine fun l l' hll => Set.disjoint_left.2 fun v hv hv' => ?_
    simp only [hWdef, mem_iUnion, mem_image, mem_preimage] at hv hv'
    obtain ⟨i, rfl, x, hx, rfl⟩ := hv
    obtain ⟨i', rfl, x', hx', he⟩ := hv'
    exact hll (hmeet i i' ⟨x, hx, hg.injective he ▸ hx'⟩)
  have hmeetA : ∀ i, ∃ v ∈ A, v ∈ W (lab i) := by
    intro i
    by_contra hcon
    push Not at hcon
    set C := Subtype.val '' (g ⁻¹' closedBall (0 : E) r) with hCdef
    have hC : IsCompact C := by
      refine IsCompact.image ?_ continuous_subtype_val
      refine hg.isInducing.isCompact_preimage' (isCompact_closedBall _ _) fun v hv => ?_
      have hv1 : v ∈ ball (0 : E) 1 := closedBall_subset_ball hr hv
      exact ⟨e.symm ⟨v, hv1⟩, by simp [hgdef]⟩
    have hsub : P i ⊆ C := fun x hx => by
      refine ⟨⟨x, hPR i hx⟩, by_contra fun h => hcon _ ⟨(e ⟨x, hPR i hx⟩).2, h⟩ ?_, rfl⟩
      exact mem_iUnion₂.2 ⟨i, rfl, ⟨x, hPR i hx⟩, hx, rfl⟩
    exact hend i ((closure_minimal hsub hC.isClosed).trans (Subtype.coe_image_subset _ _))
  by_contra hij
  obtain ⟨v, hvA, hv⟩ := hmeetA i
  obtain ⟨w, hwA, hw⟩ := hmeetA j
  have hcov : A ⊆ W (lab i) ∪ ⋃ (l) (_ : l ≠ lab i), W l := fun u hu => by
    set x := e.symm ⟨u, hu.1⟩
    have hxu : g x = u := by simp [hgdef, x]
    rcases hcover x.2 with hx | hx
    · exact absurd (hxu ▸ hKr x hx) hu.2
    obtain ⟨l, hl⟩ := mem_iUnion.1 hx
    have huW : u ∈ W (lab l) := mem_iUnion₂.2 ⟨l, rfl, x, hl, hxu⟩
    by_cases h : lab l = lab i
    · exact Or.inl (h ▸ huW)
    · exact Or.inr (mem_iUnion₂.2 ⟨_, h, huW⟩)
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_ball_diff_closedBall r _ _ (hWo _)
    (isOpen_iUnion fun l => isOpen_iUnion fun _ => hWo l) hcov ⟨v, hvA, hv⟩
    ⟨w, hwA, mem_iUnion₂.2 ⟨_, Ne.symm hij, hw⟩⟩
  obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.1 hz2
  exact Set.disjoint_left.1 (hWdisj _ _ (Ne.symm hl)) hz1 hzl

end Canon.Floer.Heegaard.CurveSystem
