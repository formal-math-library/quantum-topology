import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Real.Cardinality

/-!
# A square does not embed in finitely many segments

An injective continuous map from a square to a real normed space does not have its image inside a
finite union of segments: each vertical line would pass through one of countably many points of
the segments.
-/

open Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve in a finite union of segments that is not constant on any interval passes through a
point at rational distance ratio on one of the segments. -/
theorem exists_rat_lineMap_mem_range {ι : Type*} [Finite ι] (u v : ι → E) {c : ℝ → E}
    (hc : ContinuousOn c (Icc 0 1)) (hinj : InjOn c (Icc 0 1))
    (hsub : c '' Icc 0 1 ⊆ ⋃ i, segment ℝ (u i) (v i)) :
    ∃ i, ∃ q : ℚ, AffineMap.lineMap (u i) (v i) (q : ℝ) ∈ c '' Icc 0 1 := by
  have hclosed : ∀ i, IsClosed (segment ℝ (u i) (v i)) := fun i => by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  let K : ι → Set ↥(Icc (0 : ℝ) 1) := fun i => {t | c t ∈ segment ℝ (u i) (v i)}
  have hK : ∀ i, IsClosed (K i) := fun i => (hclosed i).preimage hc.domRestrict
  have hU : ⋃ i, K i = univ :=
    eq_univ_of_forall fun t => by simpa [K] using hsub ⟨t, t.2, rfl⟩
  have : CompactSpace ↥(Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  have : Nonempty ↥(Icc (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  obtain ⟨i, t, ht⟩ := nonempty_interior_of_iUnion_of_closed hK hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior t ht
  -- a nondegenerate interval around `t` on which the curve stays on the segment
  obtain ⟨a, b, hab, hIcc, hK'⟩ : ∃ a b : ℝ, a < b ∧ Icc a b ⊆ Icc 0 1 ∧
      ∀ x ∈ Icc a b, c x ∈ segment ℝ (u i) (v i) := by
    refine ⟨max 0 (t - ε / 2), min 1 (t + ε / 2), ?_, Icc_subset_Icc (le_max_left _ _)
      (min_le_left _ _), fun x hx => ?_⟩
    · have h0 := t.2.1
      have h1 := t.2.2
      simp only [max_lt_iff, lt_min_iff]
      refine ⟨⟨by norm_num, by linarith⟩, by linarith, by linarith⟩
    · have hx' : x ∈ Icc (0 : ℝ) 1 :=
        ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
      refine interior_subset (s := K i)
        (hball (show (⟨x, hx'⟩ : ↥(Icc (0 : ℝ) 1)) ∈ Metric.ball t ε from ?_))
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have := (le_max_right _ _).trans hx.1
      have := hx.2.trans (min_le_right _ _)
      constructor <;> linarith
  have hne : c a ≠ c b := fun h => hab.ne (hinj (hIcc (left_mem_Icc.2 hab.le))
    (hIcc (right_mem_Icc.2 hab.le)) h)
  have huv : u i ≠ v i := fun h => hne <| by
    have ha := hK' a (left_mem_Icc.2 hab.le)
    have hb := hK' b (right_mem_Icc.2 hab.le)
    rw [h, segment_same, mem_singleton_iff] at ha hb
    rw [ha, hb]
  -- the parameters on the segment of the points of the curve form an interval
  let L : ℝ → E := AffineMap.lineMap (u i) (v i)
  have hLcont : Continuous L := AffineMap.lineMap_continuous
  have hLinj : Function.Injective L := AffineMap.lineMap_injective ℝ huv
  let J : Set ℝ := Icc 0 1 ∩ L ⁻¹' (c '' Icc a b)
  have hJimage : L '' J = c '' Icc a b := by
    rw [image_inter_preimage, inter_eq_right]
    rintro _ ⟨x, hx, rfl⟩
    rw [← segment_eq_image_lineMap]
    exact hK' x hx
  have hJcompact : IsCompact J := isCompact_Icc.inter_right
    ((isCompact_Icc.image_of_continuousOn (hc.mono hIcc)).isClosed.preimage hLcont)
  have hconn : IsPreconnected J := by
    have : CompactSpace J := isCompact_iff_compactSpace.1 hJcompact
    have he : IsClosedEmbedding fun x : J => L x :=
      (hLcont.comp continuous_subtype_val).isClosedEmbedding (hLinj.comp Subtype.val_injective)
    rw [← Subtype.range_coe (s := J), ← image_univ]
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.2
      (he.isInducing.isPreconnected_image.1 ?_)
    rw [image_univ, show range (fun x : J => L x) = L '' J by rw [image_eq_range], hJimage]
    exact isPreconnected_Icc.image c (hc.mono hIcc)
  obtain ⟨ja, hja, hLa⟩ := hJimage.symm.subset ⟨a, left_mem_Icc.2 hab.le, rfl⟩
  obtain ⟨jb, hjb, hLb⟩ := hJimage.symm.subset ⟨b, right_mem_Icc.2 hab.le, rfl⟩
  have hjne : ja ≠ jb := fun h => hne (by rw [← hLa, ← hLb, h])
  rcases hjne.lt_or_gt with hlt | hlt
  · obtain ⟨q, hq⟩ := exists_rat_btwn hlt
    obtain ⟨x, hx, hxq⟩ := (hconn.Icc_subset hja hjb ⟨hq.1.le, hq.2.le⟩).2
    exact ⟨i, q, x, hIcc hx, hxq⟩
  · obtain ⟨q, hq⟩ := exists_rat_btwn hlt
    obtain ⟨x, hx, hxq⟩ := (hconn.Icc_subset hjb hja ⟨hq.1.le, hq.2.le⟩).2
    exact ⟨i, q, x, hIcc hx, hxq⟩

/-- No injective continuous map sends a square into finitely many segments. -/
theorem not_mapsTo_square_iUnion_segment {ι : Type*} [Finite ι] (u v : ι → E)
    {φ : ℝ × ℝ → E} (hc : ContinuousOn φ (Icc 0 1 ×ˢ Icc 0 1))
    (hinj : InjOn φ (Icc 0 1 ×ˢ Icc 0 1)) :
    ¬MapsTo φ (Icc 0 1 ×ˢ Icc 0 1) (⋃ i, segment ℝ (u i) (v i)) := by
  intro hmaps
  have hline : ∀ s : ↥(Icc (0 : ℝ) 1), ∃ p : ι × ℚ,
      AffineMap.lineMap (u p.1) (v p.1) (p.2 : ℝ) ∈ (fun t => φ (s, t)) '' Icc 0 1 := fun s => by
    obtain ⟨i, q, h⟩ := exists_rat_lineMap_mem_range u v (c := fun t => φ (s, t))
      (hc.comp (f := fun t : ℝ => ((s : ℝ), t)) (by fun_prop) fun t ht => ⟨s.2, ht⟩)
      (fun t ht t' ht' h => (Prod.ext_iff.1 (hinj ⟨s.2, ht⟩ ⟨s.2, ht'⟩ h)).2)
      (image_subset_iff.2 fun t ht => hmaps ⟨s.2, ht⟩)
    exact ⟨(i, q), h⟩
  choose p hp using hline
  have hp_inj : Function.Injective p := fun s s' h => by
    obtain ⟨t, ht, e⟩ := hp s
    obtain ⟨t', ht', e'⟩ := hp s'
    rw [h] at e
    exact Subtype.ext (Prod.ext_iff.1 (hinj ⟨s.2, ht⟩ ⟨s'.2, ht'⟩ (e.trans e'.symm))).1
  have : Countable ↥(Icc (0 : ℝ) 1) := hp_inj.countable
  exact not_le.2 zero_lt_one (Cardinal.Real.Icc_countable_iff.1 (to_countable _))
