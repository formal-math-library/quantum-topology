import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.BallSphere
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Seam

/-!
# The seam between the colours

Near each of its points the seam is an arc, and a straight rim changes colour where it crosses the
seam, as there are points of either colour next to the crossing.

## Main results

* `Canon.Carving.exists_seamArc`
* `Canon.Carving.IsTransverse.mem_closure_rim_sdiff`
-/

noncomputable section

open Set Metric Function Topology Filter

namespace Canon

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

namespace Carving

variable {W : Type} [TopologicalSpace W] (K : Carving W)

/-- Near a point of the seam the seam is an arc. -/
theorem exists_seamArc {x : W} (hx : x ∈ K.seam) :
    ∃ g : ℝ → W, ContinuousOn g (Icc (-1) 1) ∧ InjOn g (Icc (-1) 1) ∧ g 0 = x ∧
      g '' Icc (-1) 1 ⊆ K.seam ∧ ∀ᶠ y in 𝓝 x, y ∈ K.seam → y ∈ g '' Icc (-1) 1 := by
  obtain ⟨⟨g₀, t₀⟩, ⟨ht₀, hg₀⟩, rfl⟩ := hx
  have hbd := IsTopologicalManifoldWithBoundary.isClosedTopologicalManifold_boundary
    (m := 0) K.isSurface
  obtain ⟨c, hc⟩ : (⟨g₀, hg₀⟩ : manifoldBoundary 2 K.surface) ∈
      manifoldInterior 1 (manifoldBoundary 2 K.surface) := hbd.interior_eq_univ ▸ mem_univ _
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (c.open_target.mem_nhds (c.map_source hc))
  set p₀ := c ⟨g₀, hg₀⟩
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hmem : ∀ s ∈ Icc (-1 : ℝ) 1, p₀ + (δ * s) • e ∈ c.target := fun s hs => hball <| by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, norm_mul,
      Real.norm_of_nonneg hδ.le, Real.norm_eq_abs]
    exact mul_le_of_le_one_right hδ.le (abs_le.2 hs)
  let g : ℝ → W := fun s => K.band ((c.symm (p₀ + (δ * s) • e) : K.surface), t₀)
  refine ⟨g, ?_, fun s hs s' hs' h => ?_, ?_, ?_, ?_⟩
  · exact K.isEmbedding_band.continuous.comp_continuousOn
      ((continuous_subtype_val.comp_continuousOn
        (c.continuousOn_symm.comp (by fun_prop) hmem)).prodMk continuousOn_const)
  · have h1 := c.symm.injOn (hmem s hs) (hmem s' hs')
      (Subtype.ext (congrArg Prod.fst (K.isEmbedding_band.injective h)))
    have h2 : (δ * s) • e = (δ * s') • e := add_left_cancel h1
    exact mul_left_cancel₀ hδ.ne' (smul_left_injective ℝ (fun h0 => by simp [h0] at he) h2)
  · simp [g, p₀, c.left_inv hc]
  · rintro _ ⟨s, -, rfl⟩
    exact mem_image_of_mem K.band ⟨ht₀, (c.symm _).2⟩
  · obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 (c.symm.isOpen_image_of_subset_source
      (isOpen_ball (x := p₀) (ε := δ)) (ball_subset_closedBall.trans hball))
    have hg₀O : g₀ ∈ O := by
      refine (hOeq.symm ▸ ⟨p₀, mem_ball_self hδ, c.left_inv hc⟩ :
        (⟨g₀, hg₀⟩ : manifoldBoundary 2 K.surface) ∈ Subtype.val ⁻¹' O)
    set N : Set (K.surface × Icc (-1 : ℝ) 1) := {q | q.1 ∈ O ∧ dist (q.2 : ℝ) (t₀ : ℝ) < 1}
    have hN : IsOpen N := (hO.preimage continuous_fst).inter
      (isOpen_lt (f := fun q : K.surface × Icc (-1 : ℝ) 1 => dist (q.2 : ℝ) (t₀ : ℝ))
        (by fun_prop) continuous_const)
    obtain ⟨V, hV, hVN⟩ := K.isEmbedding_band.isInducing.isOpen_iff.1 hN
    filter_upwards [hV.mem_nhds (show (g₀, t₀) ∈ K.band ⁻¹' V from
      hVN ▸ ⟨hg₀O, by simp⟩)] with y hyV hy
    obtain ⟨⟨g', t'⟩, ⟨ht', hg'⟩, rfl⟩ := hy
    obtain ⟨hgO, hd⟩ : g' ∈ O ∧ dist (t' : ℝ) t₀ < 1 :=
      (hVN.le hyV : (g', t') ∈ N)
    obtain ⟨v, hv, hvg⟩ : (⟨g', hg'⟩ : manifoldBoundary 2 K.surface) ∈ c.symm '' ball p₀ δ :=
      hOeq ▸ hgO
    obtain rfl : t' = t₀ := Subtype.ext <| by
      rcases abs_eq (zero_le_one (α := ℝ)) |>.1 ht' with h | h <;>
        rcases abs_eq (zero_le_one (α := ℝ)) |>.1 ht₀ with h' | h' <;>
          rw [Real.dist_eq, h, h'] at hd <;> simp_all <;> norm_num at hd
    have hv0 : v = p₀ + ((v 0 - p₀ 0) : ℝ) • e := by
      ext i
      fin_cases i
      simp [e]
    refine ⟨(v 0 - p₀ 0) / δ, ?_, ?_⟩
    · rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hδ, div_le_one hδ]
      have h3 := mem_ball.1 hv
      rw [dist_eq_norm, hv0, add_sub_cancel_left, norm_smul, he, mul_one] at h3
      exact h3.le
    · simp only [g]
      rw [mul_div_cancel₀ _ hδ.ne', ← hv0, hvg]

variable [T2Space W]

variable {K}

/-- Where a straight rim crosses the seam both colours are next to the crossing on the rim. -/
theorem IsTransverse.mem_closure_rim_sdiff (hK : K.IsTransverse) {i : Fin K.numSlabs}
    {z : closedBall (0 : E2) 1} (hz : z ∈ K.crossings i) {t : Icc (-1 : ℝ) 1}
    (ht : |(t : ℝ)| < 1) :
    K.slab i (z, t) ∈ closure (K.rim i t \ K.bandSides) ∧
      K.slab i (z, t) ∈ closure (K.rim i t \ K.outer) := by
  have h := K.slabsInBody'
  have hzn : ‖(z : E2)‖ = 1 := hz.1
  have hx : K.slab i (z, t) ∈ K.seam := (hK.slab_mem_seam_iff i z t hzn).2 hz.2
  obtain ⟨V, hV, hVi⟩ := h.exists_isOpen_slabInterior i
  have hxV : K.slab i (z, t) ∈ V := (hVi.subset ⟨(z, t), ht, rfl⟩).1
  -- colour `A` next to the point moves along the rim
  have key : ∀ A B : Set W, IsClosed A → IsClosed B → A ∪ B = K.paint → A ∩ B = K.seam →
      K.slab i (z, t) ∈ closure (A \ K.seam) → K.slab i (z, t) ∈ closure (K.rim i t \ B) := by
    intro A B hA hB hcov hAB hcl
    rw [_root_.mem_closure_iff]
    intro N hN hxN
    obtain ⟨M, hM, hMeq⟩ : ∃ M, IsOpen M ∧ K.slab i ⁻¹' M =
        {w | K.slab i (w.1, t) ∈ N ∧ (w.1 ≠ z → w.1 ∉ K.crossings i)} := by
      have hc1 : IsOpen {v : closedBall (0 : E2) 1 | v ≠ z → v ∉ K.crossings i} := by
        convert (((hK.finite_crossings i).sdiff (t := {z})).isClosed).isOpen_compl using 1
        ext v
        simp only [Set.mem_sdiff, mem_singleton_iff, mem_compl_iff, mem_ofPred_eq]
        tauto
      exact (h.isEmbedding i).isInducing.isOpen_iff.1 (((hN.preimage
        ((h.isEmbedding i).continuous.comp
          (by fun_prop : Continuous fun w : Slab => (w.1, t)))).inter
          (hc1.preimage continuous_fst)))
    have hxM : K.slab i (z, t) ∈ M := (hMeq.ge ⟨hxN, fun h' => absurd rfl h'⟩ : _)
    obtain ⟨y, ⟨hyV, hyM⟩, hyA, hys⟩ := _root_.mem_closure_iff.1 hcl (V ∩ M) (hV.inter hM)
      ⟨hxV, hxM⟩
    have hyF : y ∈ K.paint := hcov ▸ .inl hyA
    obtain ⟨w, hw, rfl⟩ := hVi.superset ⟨hyV, h.subset hyF⟩
    obtain ⟨hwN, hwc⟩ : K.slab i (w.1, t) ∈ N ∧ (w.1 ≠ z → w.1 ∉ K.crossings i) :=
      (hMeq.le hyM :)
    have hwn : ‖(w.1 : E2)‖ = 1 := (h.mem_iff _ _).1 hyF
    have hwz : w.1 ∉ K.crossings i := by
      refine fun hc => hys ?_
      exact (hK.slab_mem_seam_iff i w.1 w.2 hwn).2 hc.2
    refine ⟨_, hwN, mem_image_of_mem _ ⟨hwn, rfl⟩, fun hB' => ?_⟩
    set S := (fun s => K.slab i (w.1, s)) '' {s | |(s : ℝ)| < 1}
    have hS : IsPreconnected S := by
      refine IsPreconnected.image ?_ _
        ((h.isEmbedding i).continuous.comp (by fun_prop)).continuousOn
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert isPreconnected_Ioo (a := (-1 : ℝ)) (b := 1) using 1
      ext s
      exact ⟨fun ⟨s', hs', e⟩ => e ▸ abs_lt.1 hs', fun hs =>
        ⟨⟨s, Ioo_subset_Icc_self hs⟩, abs_lt.2 hs, rfl⟩⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS A B hA hB
      (by
        rintro _ ⟨s, -, rfl⟩
        exact hcov ▸ (h.mem_iff i (w.1, s)).2 hwn)
      (eq_empty_of_forall_notMem fun u ⟨⟨s, _, hu⟩, huAB⟩ => hwz ⟨hwn,
        (hK.slab_mem_seam_iff i w.1 s hwn).1
          (by rw [show K.slab i (w.1, s) = u from hu, ← hAB]; exact huAB)⟩) with h' | h'
    · exact hys (hAB ▸ ⟨hyA, absurd (h' (mem_image_of_mem _ ht)) fun hA' => hwz ⟨hwn,
        (hK.slab_mem_seam_iff i w.1 t hwn).1 (hAB ▸ ⟨hA', hB'⟩)⟩⟩)
    · exact hys (hAB ▸ ⟨hyA, h' (mem_image_of_mem _ hw)⟩)
  refine ⟨key _ _ isClosed_outer isCompact_bandSides.isClosed rfl
      ((inter_comm _ _).trans bandSides_inter_outer)
      (closure_mono (sdiff_subset_sdiff_right seam_subset_bandSides) (mem_closure_outer_diff hx)),
    key _ _ isCompact_bandSides.isClosed isClosed_outer (union_comm _ _) bandSides_inter_outer
      (closure_mono (sdiff_subset_sdiff_right seam_subset_outer) (mem_closure_bandSides_diff hx))⟩

end Carving

end Canon

end
