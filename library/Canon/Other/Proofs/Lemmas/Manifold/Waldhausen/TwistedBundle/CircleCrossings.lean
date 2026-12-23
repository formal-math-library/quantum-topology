import Canon.Other.Proofs.Lemmas.Manifold.Surface.CappedDisc
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Replacement
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.SeamColours
import Canon.Other.Proofs.Lemmas.Topology.Plane.ColourCrossings

/-!
# A circle that parts the faces of a slab crosses the seam as often as its rim

A circle in the sphere of a ball, off the slabs, that changes colour where it meets the seam has a
band that the seam meets straight. So if it parts the two faces of a slab of a crossing minimal
carving, it meets the seam at least as often as the rim of the slab.

## Main results

* `Canon.Carving.IsCrossingMinimal.ncard_crossings_le_of_circle`
-/

noncomputable section

open Set Metric Function Topology Filter

namespace Canon

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

namespace Carving

variable {W : Type} [TopologicalSpace W] [T2Space W] {K : Carving W}

/-- A circle off the slabs in the sphere of a ball which parts the faces of a slab and changes
colour at the seam meets the seam at least as often as the rim of the slab, if the carving is
crossing minimal. -/
theorem IsCrossingMinimal.ncard_crossings_le_of_circle (hK : K.IsCrossingMinimal)
    {j : Fin K.numSlabs} {z₀ : closedBall (0 : E2) 1} {γ : sphere (0 : ℂ) 1 → W}
    (hγ : Continuous γ) (hi : Injective γ)
    (hS : ∀ u, γ u ∈ K.ballSphere (slabFace K.slab (j, true) z₀))
    (hoff : ∀ u l, γ u ∉ range (K.slab l))
    (hsep : slabFace K.slab (j, false) z₀ ∉ connectedComponentIn
      (K.ballSphere (slabFace K.slab (j, true) z₀) \ range γ) (slabFace K.slab (j, true) z₀))
    (hfin : (range γ ∩ K.seam).Finite)
    (hchange : ∀ y ∈ range γ ∩ K.seam,
      y ∈ closure (range γ \ K.outer) ∧ y ∈ closure (range γ \ K.bandSides)) :
    (K.crossings j).ncard ≤ (range γ ∩ K.seam).ncard := by
  classical
  set x₀ := slabFace K.slab (j, true) z₀
  have hx₀ : x₀ ∈ K.balls := slabFace_mem_balls (K := K) _ _
  set B := connectedComponentIn K.balls x₀
  set S := K.ballSphere x₀
  have hpS : x₀ ∈ S :=
    ⟨mem_connectedComponentIn hx₀, .inr (mem_iUnion.2 ⟨(j, true), mem_range_self z₀⟩)⟩
  have hpslab : ∀ {y : W}, (∀ l, y ∉ range (K.slab l)) → y ≠ x₀ := fun hy e =>
    hy j ⟨(z₀, faceLevel true), e.symm⟩
  -- the plane
  obtain ⟨χ⟩ := K.exists_homeomorph_ballSphere hx₀
  obtain ⟨ψ, Φ, hψ, hψΦ, hΦψ⟩ := exists_plane_of_homeomorph_sphere χ ⟨x₀, hpS⟩
  let P : ℂ → W := fun w => (Φ w : W)
  have hPe : IsEmbedding P := by
    let ψ' : {y : S // y ≠ ⟨x₀, hpS⟩} → ℂ := fun y => ψ y
    have hψ' : Continuous ψ' := hψ.comp_continuous continuous_subtype_val fun y => y.2
    exact IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp
      (IsEmbedding.of_comp (Φ.continuous.subtype_mk fun w => (hψΦ w).1) hψ'
        ((show ψ' ∘ (fun w => (⟨Φ w, (hψΦ w).1⟩ : {y : S // y ≠ ⟨x₀, hpS⟩})) = id from
          funext fun w => (hψΦ w).2) ▸ IsEmbedding.id)))
  have hPr : ∀ {y : W}, y ∈ S → y ≠ x₀ → y ∈ range P := fun {y} hy hne =>
    ⟨ψ ⟨y, hy⟩, congrArg Subtype.val (hΦψ ⟨y, hy⟩ fun e => hne (congrArg Subtype.val e))⟩
  let γ' : sphere (0 : ℂ) 1 → ℂ := fun u => ψ ⟨γ u, hS u⟩
  have hPγ : ∀ u, P (γ' u) = γ u := fun u => congrArg Subtype.val
    (hΦψ ⟨γ u, hS u⟩ fun e => hpslab (hoff u) (congrArg Subtype.val e))
  have hγ' : Continuous γ' := hψ.comp_continuous (hγ.subtype_mk hS) fun u e =>
    hpslab (hoff u) (congrArg Subtype.val e)
  have hγ'i : Injective γ' := fun u v h => hi ((hPγ u).symm.trans ((congrArg P h).trans (hPγ v)))
  have hrange : P '' range γ' = range γ := by
    rw [← range_comp]
    exact congrArg range (funext hPγ)
  -- off the slabs the sphere is painted
  have hslabs : IsClosed (⋃ l, range (K.slab l)) := isClosed_iUnion_of_finite fun l =>
    (isCompact_range (K.slabsInBody.isEmbedding l).continuous).isClosed
  set U := P ⁻¹' (⋃ l, range (K.slab l))ᶜ
  have hUpaint : ∀ w ∈ U, P w ∈ K.paint := fun w hw => (Φ w).2.2.resolve_right fun h => hw <| by
    obtain ⟨p, v, hv⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨p.1, (v, faceLevel p.2), hv⟩
  have hU : IsOpen U := hslabs.isOpen_compl.preimage hPe.continuous
  have hγU : range γ' ⊆ U := range_subset_iff.2 fun u => by
    show P (γ' u) ∈ (⋃ l, range (K.slab l))ᶜ
    rw [hPγ]
    exact fun h => let ⟨l, hl⟩ := mem_iUnion.1 h; hoff u l hl
  have hinter : P '' (P ⁻¹' K.seam ∩ range γ') = range γ ∩ K.seam := by
    rw [inter_comm, image_inter_preimage, hrange]
  have harc : ∀ x ∈ P ⁻¹' K.seam ∩ range γ', ∃ g : ℝ → ℂ, ContinuousOn g (Icc (-1) 1) ∧
      InjOn g (Icc (-1) 1) ∧ g 0 = x ∧ g '' Icc (-1) 1 ⊆ P ⁻¹' K.seam ∧
      ∀ᶠ z in 𝓝 x, z ∈ P ⁻¹' K.seam → z ∈ g '' Icc (-1) 1 := by
    -- near a point of the curve the seam is an arc in the sphere
    intro x hx
    obtain ⟨g, hg, hgi, hg0, hgC, hnear⟩ := K.exists_seamArc hx.1
    set O := (⋃ l, range (K.slab l))ᶜ ∩ (K.balls \ B)ᶜ
    have hO : IsOpen O := hslabs.isOpen_compl.inter (K.isClosed_balls_sdiff hx₀).isOpen_compl
    have hOS : ∀ y ∈ K.seam, y ∈ O → y ∈ range P := fun y hy hyO => by
      have hoff' : ∀ l, y ∉ range (K.slab l) := fun l hl => hyO.1 (mem_iUnion.2 ⟨l, hl⟩)
      have hyb : y ∈ K.balls := ⟨seam_subset_body hy, fun h =>
        let ⟨l, hl⟩ := mem_iUnion.1 h
        hoff' l (image_subset_range _ _ hl)⟩
      exact hPr ⟨by_contra fun hn => hyO.2 ⟨hyb, hn⟩, .inl (.inl (seam_subset_outer hy))⟩
        (hpslab hoff')
    have hxO : P x ∈ O := ⟨hγU hx.2, fun h => h.2 (Φ x).2.1⟩
    obtain ⟨δ, hδ, hδ1, hδO⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ s : ℝ, |s| ≤ δ → g s ∈ O := by
      have h0 : g ⁻¹' O ∈ 𝓝 (0 : ℝ) := (hg.continuousAt
        (Icc_mem_nhds (by norm_num) zero_lt_one)).preimage_mem_nhds
          (hO.mem_nhds (hg0.symm ▸ hxO))
      obtain ⟨ε, hε, hεO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h0
      exact ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun s hs =>
        hεO (mem_closedBall_zero_iff.2 (hs.trans (min_le_left _ _)))⟩
    have hI : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → |δ * s| ≤ δ := fun hs => by
      rw [abs_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (abs_le.2 hs)
    have hI' : ∀ {s : ℝ}, s ∈ Icc (-1 : ℝ) 1 → δ * s ∈ Icc (-1 : ℝ) 1 := fun hs =>
      abs_le.1 ((hI hs).trans hδ1)
    have hmemP : ∀ s ∈ Icc (-1 : ℝ) 1, g (δ * s) ∈ range P := fun s hs =>
      hOS _ (hgC (mem_image_of_mem g (hI' hs))) (hδO _ (hI hs))
    let g' : ℝ → ℂ := fun s => if h : g (δ * s) ∈ range P then h.choose else x
    have hg' : ∀ s ∈ Icc (-1 : ℝ) 1, P (g' s) = g (δ * s) := fun s hs => by
      simp only [g', dif_pos (hmemP s hs)]
      exact (hmemP s hs).choose_spec
    refine ⟨g', ?_, fun s hs t ht h => ?_, ?_, ?_, ?_⟩
    · exact hPe.isInducing.continuousOn_iff.2
        ((hg.comp (by fun_prop) fun s hs => hI' hs).congr hg')
    · exact mul_left_cancel₀ hδ.ne' (hgi (hI' hs) (hI' ht)
        ((hg' s hs).symm.trans ((congrArg P h).trans (hg' t ht))))
    · refine hPe.injective ?_
      rw [hg' 0 (by norm_num), mul_zero, hg0]
    · rintro _ ⟨s, hs, rfl⟩
      show P (g' s) ∈ K.seam
      rw [hg' s hs]
      exact hgC (mem_image_of_mem g (hI' hs))
    · have hK' : IsCompact (g '' (Icc (-1) 1 \ Ioo (-δ) δ)) :=
        (isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (hg.mono sdiff_subset)
      have hfar : P x ∉ g '' (Icc (-1) 1 \ Ioo (-δ) δ) := fun ⟨s, hs, e⟩ => hs.2 <| by
        rw [hgi hs.1 (by norm_num) (e.trans hg0.symm)]
        exact ⟨neg_lt_zero.2 hδ, hδ⟩
      filter_upwards [hPe.continuous.continuousAt.eventually hnear,
        (hK'.isClosed.isOpen_compl.preimage hPe.continuous).mem_nhds hfar] with y hy hy' hyC
      obtain ⟨s, hs, hsy⟩ := hy hyC
      have hsδ : s ∈ Ioo (-δ) δ := by_contra fun hn => hy' ⟨s, ⟨hs, hn⟩, hsy⟩
      have hs' : s / δ ∈ Icc (-1 : ℝ) 1 :=
        ⟨by rw [le_div_iff₀ hδ]; linarith [hsδ.1], by rw [div_le_iff₀ hδ]; linarith [hsδ.2]⟩
      refine ⟨s / δ, hs', hPe.injective ?_⟩
      rw [hg' _ hs', mul_div_cancel₀ _ hδ.ne', hsy]
  have hturn : ∀ x ∈ P ⁻¹' K.seam ∩ range γ', x ∈ closure (range γ' \ P ⁻¹' K.outer) ∧
      x ∈ closure (range γ' \ P ⁻¹' K.bandSides) := by
    intro x hx
    have hPx : P x ∈ range γ ∩ K.seam := hinter.le (mem_image_of_mem P hx)
    rw [hPe.isInducing.closure_eq_preimage_closure_image,
      hPe.isInducing.closure_eq_preimage_closure_image]
    refine ⟨?_, ?_⟩ <;> show P x ∈ closure _
    · rw [image_sdiff_preimage, hrange]
      exact (hchange _ hPx).1
    · rw [image_sdiff_preimage, hrange]
      exact (hchange _ hPx).2
  obtain ⟨a, ha, haU, hrow, hstraight⟩ := exists_crossedBand_of_colours hγ' hγ'i
    (A := P ⁻¹' K.outer) (B := P ⁻¹' K.bandSides) (C := P ⁻¹' K.seam)
    (isClosed_outer.preimage hPe.continuous) (isCompact_bandSides.isClosed.preimage hPe.continuous)
    (isClosed_seam.preimage hPe.continuous)
    (by rw [← preimage_inter, inter_comm, bandSides_inter_outer]) hU hγU
    (Finite.of_finite_image (hinter ▸ hfin) hPe.injective.injOn)
    (fun x hx => eventually_of_mem (hU.mem_nhds (hγU hx.2)) hUpaint) harc hturn
  -- the band in the sphere
  let r : E2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hmem : ∀ {u}, u ∈ sphere (0 : E2) 1 → r u ∈ sphere (0 : ℂ) 1 := fun {u} hu => by
    simpa using hu
  let b : E2 × ℝ → W := fun q =>
    if h : r q.1 ∈ sphere (0 : ℂ) 1 then P (a (⟨r q.1, h⟩, projIcc (-1) 1 (by norm_num) q.2))
    else x₀
  have hb : ∀ {u} (hu : u ∈ sphere (0 : E2) 1) t,
      b (u, t) = P (a (⟨r u, hmem hu⟩, projIcc (-1) 1 (by norm_num) t)) := fun hu t =>
    dif_pos (hmem hu)
  have hb₀ : ∀ {u} (hu : u ∈ sphere (0 : E2) 1),
      b (u, 0) = P (a (⟨r u, hmem hu⟩, ⟨0, by norm_num⟩)) := fun hu => by
    rw [hb hu, projIcc_of_mem _ (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)]
  have himage : (fun u => b (u, 0)) '' sphere 0 1 = range γ := by
    rw [← hrange, ← hrow, ← range_comp]
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, (hb₀ hu).symm⟩
    · rintro ⟨v, rfl⟩
      have hv : r.symm (v : ℂ) ∈ sphere (0 : E2) 1 := by simp
      exact ⟨_, hv, (hb₀ hv).trans (by simp)⟩
  have hcount : (fun u => b (u, 0)) '' {u ∈ sphere (0 : E2) 1 | b (u, 0) ∈ K.seam} =
      range γ ∩ K.seam := by
    rw [← himage]
    ext y
    exact ⟨fun ⟨u, hu, e⟩ => ⟨⟨u, hu.1, e⟩, e ▸ hu.2⟩,
      fun ⟨⟨u, hu, e⟩, hy⟩ => ⟨u, ⟨hu, by rw [show b (u, 0) = y from e]; exact hy⟩, e⟩⟩
  have hbi : InjOn b (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    rintro ⟨u, t⟩ ⟨hu, ht⟩ ⟨v, s⟩ ⟨hv, hs⟩ h
    rw [hb hu, hb hv] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (ha.injective (hPe.injective h))
    rw [projIcc_of_mem _ ht, projIcc_of_mem _ hs] at h2
    exact Prod.ext (r.injective (congrArg Subtype.val h1)) (congrArg Subtype.val h2)
  have hinj : InjOn (fun u => b (u, 0)) (sphere (0 : E2) 1) := fun u hu v hv h =>
    congrArg Prod.fst (hbi (show (u, (0 : ℝ)) ∈ _ from ⟨hu, by norm_num⟩)
      (show (v, (0 : ℝ)) ∈ _ from ⟨hv, by norm_num⟩) h)
  have hbU : ∀ q ∈ sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1,
      b q ∈ K.paint ∧ ∀ l, b q ∉ range (K.slab l) := by
    rintro ⟨u, t⟩ ⟨hu, -⟩
    rw [hb hu]
    refine ⟨hUpaint _ (haU (mem_range_self _)), fun l hl => haU (mem_range_self _)
      (mem_iUnion.2 ⟨l, hl⟩)⟩
  have hle := hK.ncard_crossings_le (j := j) (a := b) ?_ hbi (fun q hq => (hbU q hq).1)
    (fun q hq l w _ e => (hbU q hq).2 l ⟨w, e.symm⟩) ?_
    (Finite.of_finite_image (hcount ▸ hfin) (hinj.mono fun u hu => hu.1)) (z₀ := z₀) ?_ ?_
  · rwa [← hcount, (hinj.mono fun u hu => hu.1).ncard_image]
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (hPe.continuous.comp (ha.continuous.comp
      (((r.continuous.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
        fun q => hmem q.2.1).prodMk
          ((continuous_projIcc (h := (by norm_num : (-1 : ℝ) ≤ 1))).comp
            (continuous_snd.comp continuous_subtype_val))))).congr ?_
    exact fun q => (hb q.2.1 q.1.2).symm
  · intro u hu t _
    rw [hb hu, hb₀ hu]
    exact hstraight _ _
  · intro u hu
    obtain ⟨v, hv⟩ := himage.le ⟨u, hu, rfl⟩
    exact (congrArg (· ∈ B) (hv : γ v = b (u, 0))).mp (hS v).1
  · rwa [himage]

end Carving

end Canon

end
