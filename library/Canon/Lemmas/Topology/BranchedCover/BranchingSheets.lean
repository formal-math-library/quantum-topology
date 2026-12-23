import Canon.Lemmas.Topology.BranchedCover.BranchingIndex
import Canon.Lemmas.Topology.BranchedCover.PowerMap

/-!
# The branching index as a number of sheets over small neighbourhoods

* `HasBranchingIndex.exists_connectedComponentIn_ncard`: in a Hausdorff space, the component of `x`
  over arbitrarily small neighbourhoods of `p x` is a branched covering, and the index at `x` counts
  its sheets, as for the index of branching of a simplicial branched covering over an open star.
-/

open Set Metric

noncomputable section

namespace HasBranchingIndex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {M X : Type*} [TopologicalSpace M]
  [TopologicalSpace X] {p : M → X} {B : Set X} {x : M} {m : ℕ}

/-- Every neighbourhood of `p x` contains an open neighbourhood `V` of `p x` such that the component
of `x` in `p ⁻¹' V` is open, is a branched covering of `V` over `B`, and has exactly `m` points over
each point of `V` outside `B`. -/
theorem exists_connectedComponentIn_ncard [T2Space M] [ProperSpace F]
    (h : HasBranchingIndex F p B x m) {W : Set X} (hW : W ∈ nhds (p x)) :
    ∃ (V : Set X) (O : Set M) (h : MapsTo p O V),
      V ⊆ W ∧ IsOpen V ∧ p x ∈ V ∧ O = connectedComponentIn (p ⁻¹' V) x ∧ IsOpen O ∧
        IsBranchedCovering (h.restrict p O V) (Subtype.val ⁻¹' B) ∧
          ∀ v ∈ V, v ∉ B → (O ∩ p ⁻¹' {v}).ncard = m := by
  classical
  obtain ⟨hm, e, e', hmaps, -, hx, het, het', hex, hf, hB⟩ := h
  have hpx : e' (p x) = (0, 0) := by rw [hf x hx, hex, zero_pow hm.ne']
  have hnhds : e'.symm ⁻¹' W ∈ nhds ((0 : ℂ), (0 : F)) := by
    rw [← hpx]
    refine (e'.continuousAt_symm (e'.map_source (hmaps hx))).preimage_mem_nhds ?_
    rwa [e'.left_inv (hmaps hx)]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  obtain ⟨r, hr, hr1, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r < δ :=
    ⟨min δ 1 / 2, by positivity, by linarith [min_le_right δ 1], by linarith [min_le_left δ 1]⟩
  set S : Set (ℂ × F) := ball 0 r ×ˢ ball 0 r
  set S' : Set (ℂ × F) := ball 0 (r ^ m) ×ˢ ball 0 r
  have hrm : r ^ m ≤ r := pow_le_of_le_one hr.le hr1.le hm.ne'
  have hST : S ⊆ e.target := fun q ⟨h1, h2⟩ => by
    simp only [mem_ball, dist_zero_right] at h1 h2
    rw [het, mem_branchingCylinder_iff]
    exact ⟨by linarith, by linarith⟩
  have hST' : S' ⊆ e'.target := fun q ⟨h1, h2⟩ => by
    simp only [mem_ball, dist_zero_right] at h1 h2
    rw [het', mem_branchingCylinder_iff]
    exact ⟨by linarith, by linarith⟩
  have hS'W : S' ⊆ e'.symm ⁻¹' W := fun q ⟨h1, h2⟩ => hball (by
    simp only [mem_ball, dist_zero_right] at h1 h2
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right]
    exact ⟨by linarith, by linarith⟩)
  set O := e.source ∩ e ⁻¹' S
  set V := e'.source ∩ e' ⁻¹' S'
  have hxO : x ∈ O := ⟨hx, by simp [S, hex, hr]⟩
  have hOV : O = e.source ∩ p ⁻¹' V := by
    ext y
    refine and_congr_right fun hy => ?_
    simp only [mem_preimage, V, mem_inter_iff, hmaps hy, true_and, hf y hy, S, S', mem_prod,
      mem_ball, dist_zero_right, norm_pow]
    rw [pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hm.ne']
  have hOopen : IsOpen O := e.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball)
  have hVopen : IsOpen V := e'.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball)
  have hpxV : p x ∈ V := (hOV ▸ hxO : x ∈ e.source ∩ p ⁻¹' V).2
  have hOconn : IsPreconnected O := by
    rw [show O = e.symm '' S from (e.symm_image_eq_source_inter_preimage hST).symm]
    exact ((convex_ball (0 : ℂ) r).prod (convex_ball (0 : F) r)).isPreconnected.image _
      (e.continuousOn_symm.mono hST)
  -- the closure of `O` stays in the chart, so `O` is closed in `p ⁻¹' V`
  set K : Set (ℂ × F) := closedBall 0 r ×ˢ closedBall 0 r
  have hKT : K ⊆ e.target := fun q ⟨h1, h2⟩ => by
    simp only [mem_closedBall, dist_zero_right] at h1 h2
    rw [het, mem_branchingCylinder_iff]
    exact ⟨by linarith, by linarith⟩
  have hKcl : IsClosed (e.symm '' K) :=
    (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      (e.continuousOn_symm.mono hKT)).isClosed
  have hclO : closure O ∩ p ⁻¹' V ⊆ O := fun y ⟨hy, hyV⟩ => by
    have hsub : O ⊆ e.symm '' K := fun z hz =>
      ⟨e z, prod_mono ball_subset_closedBall ball_subset_closedBall hz.2, e.left_inv hz.1⟩
    obtain ⟨q, hq, rfl⟩ := closure_minimal hsub hKcl hy
    rw [hOV]
    exact ⟨e.map_target (hKT hq), hyV⟩
  have hcomp : connectedComponentIn (p ⁻¹' V) x = O := by
    have hOsub : O ⊆ p ⁻¹' V := hOV ▸ inter_subset_right
    refine Subset.antisymm ?_ (hOconn.subset_connectedComponentIn hxO hOsub)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hOopen
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) ?_
      ⟨x, mem_connectedComponentIn hpxV, hxO⟩
    intro y hy
    by_cases hcl : y ∈ closure O
    · exact Or.inl (hclO ⟨hcl, connectedComponentIn_subset _ _ hy⟩)
    · exact Or.inr hcl
  have hSo : IsOpen S := isOpen_ball.prod isOpen_ball
  have hSo' : IsOpen S' := isOpen_ball.prod isOpen_ball
  have hSS' : e.target ∩ S = (fun q : ℂ × F => (q.1 ^ m, q.2)) ⁻¹' S' := by
    rw [inter_eq_right.2 hST]
    ext q
    simp only [S, S', mem_preimage, mem_prod, mem_ball, dist_zero_right, norm_pow]
    rw [pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hm.ne']
  refine ⟨V, O, fun y hy => (hOV.subset hy).2, fun v hv => ?_, hVopen, hpxV, hcomp.symm, hOopen,
    (isBranchedCovering_restrictPreimage_pow hm hSo').of_homeomorph
      ((e.symm.restrOpen S hSo).symm.toHomeomorphSourceTarget.trans (Homeomorph.setCongr hSS'))
      ((e'.symm.restrOpen S' hSo').symm.toHomeomorphSourceTarget.trans
        (Homeomorph.setCongr (inter_eq_right.2 hST')))
      (fun y => Subtype.ext (hf y y.2.1)) fun y => hB y y.2.1, fun v hv hvB => ?_⟩
  · simpa [e'.left_inv hv.1] using hS'W hv.2
  set w := (e' v).1
  have hw0 : w ≠ 0 := fun h0 => hvB ((hB v hv.1).2 h0)
  have hv2 : ‖w‖ < r ^ m ∧ ‖(e' v).2‖ < r := by simpa [S'] using hv.2
  have hmem : ∀ z : ℂ, z ^ m = w → (z, (e' v).2) ∈ S := fun z hz => by
    simp only [S, mem_prod, mem_ball, dist_zero_right]
    refine ⟨?_, hv2.2⟩
    have h3 : ‖z‖ ^ m < r ^ m := by rw [← norm_pow, hz]; exact hv2.1
    exact (pow_lt_pow_iff_left₀ (norm_nonneg z) hr.le hm.ne').1 h3
  have heq : O ∩ p ⁻¹' {v} =
      (fun z => e.symm (z, (e' v).2)) '' ((Polynomial.nthRoots m w).toFinset : Set ℂ) := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_image, Finset.mem_coe,
      Multiset.mem_toFinset, Polynomial.mem_nthRoots hm]
    constructor
    · rintro ⟨hy, rfl⟩
      refine ⟨(e y).1, (congrArg Prod.fst (hf y hy.1)).symm, ?_⟩
      rw [show (e' (p y)).2 = (e y).2 by rw [hf y hy.1], Prod.mk.eta, e.left_inv hy.1]
    · rintro ⟨z, hz, rfl⟩
      have ht := hST (hmem z hz)
      refine ⟨⟨e.map_target ht, by simpa [e.right_inv ht] using hmem z hz⟩,
        e'.injOn (hmaps (e.map_target ht)) hv.1 ?_⟩
      rw [hf _ (e.map_target ht), e.right_inv ht, hz]
  have hinj : InjOn (fun z => e.symm (z, (e' v).2))
      ((Polynomial.nthRoots m w).toFinset : Set ℂ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hm] at ha hb
    exact congrArg Prod.fst (e.symm.injOn (hST (hmem a ha)) (hST (hmem b hb)) hab)
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [heq, hinj.ncard_image, ncard_coe_finset,
    Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup hw0), hζ.card_nthRoots,
    if_pos (IsAlgClosed.exists_pow_nat_eq w hm)]

end HasBranchingIndex
