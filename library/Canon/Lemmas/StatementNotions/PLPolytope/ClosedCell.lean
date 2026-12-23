import Canon.Lemmas.PiecewiseLinear.Cells
import Canon.Lemmas.StatementNotions.PLPolytope.Polyhedron
import Canon.StatementNotions.PLHomeo

/-!
# Closed cells of finite families of affine functions

Finitely many affine functions divide a space into closed cells.  A piecewise-linear map is affine
on the cells of sufficiently many functions.

## Main definitions

* `PLBlob.closedCell L y`: the smallest closed cell of the functions in `L` that contains `y`.

## Main results

* `PLBlob.closedCell_eq_of_finrank_eq`: a cell is determined by any smaller one of its dimension.
* `PLBlob.exists_forall_eq_affineMap`: piecewise-linear maps are affine on the cells of a family.
-/

open Set Topology

namespace PLBlob

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {L L' : Finset (V →ᵃ[ℝ] ℝ)} {y z : V}

/-- The smallest closed cell of the affine functions in `L` that contains the point `y`. -/
def closedCell (L : Finset (V →ᵃ[ℝ] ℝ)) (y : V) : Set V :=
  {z | ∀ l ∈ L, (0 ≤ l y → 0 ≤ l z) ∧ (l y ≤ 0 → l z ≤ 0)}

theorem self_mem_closedCell (L : Finset (V →ᵃ[ℝ] ℝ)) (y : V) : y ∈ closedCell L y :=
  fun _ _ => ⟨id, id⟩

theorem closedCell_subset (h : z ∈ closedCell L y) : closedCell L z ⊆ closedCell L y :=
  fun _ hx l hl => ⟨fun h0 => (hx l hl).1 ((h l hl).1 h0), fun h0 => (hx l hl).2 ((h l hl).2 h0)⟩

theorem isPolyhedron_closedCell (L : Finset (V →ᵃ[ℝ] ℝ)) (y : V) :
    IsPolyhedron (closedCell L y) := by
  classical
  have h : closedCell L y = (⋂ l ∈ L.filter (0 ≤ · y), {z | 0 ≤ l z}) ∩
      ⋂ l ∈ L.filter (· y ≤ 0), {z | 0 ≤ (-l) z} := by
    ext z
    simp only [closedCell, mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_filter, and_imp,
      AffineMap.coe_neg, Pi.neg_apply, Left.nonneg_neg_iff]
    exact ⟨fun h => ⟨fun l hl => (h l hl).1, fun l hl => (h l hl).2⟩,
      fun h l hl => ⟨h.1 l hl, h.2 l hl⟩⟩
  rw [h]
  exact (isPolyhedron_biInter _ fun l _ => isPolyhedron_halfSpace l).inter
    (isPolyhedron_biInter _ fun l _ => isPolyhedron_halfSpace _)

/-- An affine function that vanishes on a set vanishes on every set of the same dimension that
contains it. -/
theorem eq_zero_of_finrank_eq [FiniteDimensional ℝ V] {A B : Set V} (hAB : A ⊆ B)
    (h : Module.finrank ℝ (vectorSpan ℝ A) = Module.finrank ℝ (vectorSpan ℝ B)) {l : V →ᵃ[ℝ] ℝ}
    (hne : A.Nonempty) (hl : ∀ x ∈ A, l x = 0) {x : V} (hx : x ∈ B) : l x = 0 := by
  obtain ⟨a, ha⟩ := hne
  have hs : vectorSpan ℝ A = vectorSpan ℝ B :=
    Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hAB) h
  have hker : vectorSpan ℝ A ≤ LinearMap.ker l.linear := by
    rw [vectorSpan, Submodule.span_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact (l.linearMap_vsub p q).trans (by rw [hl p hp, hl q hq, vsub_self])
  have := hker (hs ▸ vsub_mem_vectorSpan ℝ hx (hAB ha))
  rw [LinearMap.mem_ker, AffineMap.linearMap_vsub, hl a ha, vsub_eq_sub, sub_zero] at this
  exact this

/-- A cell contains only one cell of its dimension. -/
theorem closedCell_eq_of_finrank_eq [FiniteDimensional ℝ V] (h : z ∈ closedCell L y)
    (hd : Module.finrank ℝ (vectorSpan ℝ (closedCell L z)) =
      Module.finrank ℝ (vectorSpan ℝ (closedCell L y))) : closedCell L z = closedCell L y := by
  refine (closedCell_subset h).antisymm (closedCell_subset fun l hl => ?_)
  have h0 (hz : l z = 0) : l y = 0 :=
    eq_zero_of_finrank_eq (closedCell_subset h) hd ⟨z, self_mem_closedCell L z⟩
      (fun x hx => le_antisymm ((hx l hl).2 hz.le) ((hx l hl).1 hz.ge)) (self_mem_closedCell L y)
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · by_contra! hy
    exact hy.ne (h0 (le_antisymm ((h l hl).2 hy.le) hz))
  · by_contra! hy
    exact hy.ne' (h0 (le_antisymm hz ((h l hl).1 hy.le)))

/-- One more function divides a cell into cells. -/
theorem exists_closedCell_insert {x : V} [DecidableEq (V →ᵃ[ℝ] ℝ)] (hx : x ∈ closedCell L y)
    {l : V →ᵃ[ℝ] ℝ} (h0 : l x = 0 → l y = 0) : ∃ z ∈ segment ℝ y x,
      closedCell (insert l L) z = closedCell L y ∩ closedCell {l} x := by
  suffices ∃ t ∈ Ico (0 : ℝ) 1, (0 ≤ l (AffineMap.lineMap y x t) ↔ 0 ≤ l x) ∧
      (l (AffineMap.lineMap y x t) ≤ 0 ↔ l x ≤ 0) by
    obtain ⟨t, ht, hl⟩ := this
    refine ⟨AffineMap.lineMap y x t, segment_eq_image_lineMap ℝ y x ▸
      mem_image_of_mem _ ⟨ht.1, ht.2.le⟩, ?_⟩
    have hL (m) (hm : m ∈ L) : (0 ≤ m (AffineMap.lineMap y x t) ↔ 0 ≤ m y) ∧
        (m (AffineMap.lineMap y x t) ≤ 0 ↔ m y ≤ 0) := by
      have h := hx m hm
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
      have ht' : 0 < 1 - t := sub_pos.2 ht.2
      rcases lt_trichotomy (m y) 0 with hy | hy | hy
      · have := mul_neg_of_pos_of_neg ht' hy
        have := mul_nonpos_of_nonneg_of_nonpos ht.1 (h.2 hy.le)
        exact ⟨iff_of_false (by linarith) hy.not_ge, iff_of_true (by linarith) hy.le⟩
      · simp [hy, le_antisymm (h.2 hy.le) (h.1 hy.ge)]
      · have := mul_pos ht' hy
        have := mul_nonneg ht.1 (h.1 hy.le)
        exact ⟨iff_of_true (by linarith) hy.le, iff_of_false (by linarith) hy.not_ge⟩
    ext z
    simp only [closedCell, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      mem_ofPred_eq, mem_inter_iff, hl.1, hl.2]
    exact and_comm.trans (and_congr_left' (forall₂_congr fun m hm => by
      rw [(hL m hm).1, (hL m hm).2]))
  by_cases hlx : l x = 0
  · exact ⟨0, by simp, by simp [hlx, h0 hlx]⟩
  have hc : Filter.Tendsto (fun t : ℝ => l x * AffineMap.lineMap (l y) (l x) t) (𝓝[<] 1)
      (𝓝 (l x * l x)) := by
    have : Continuous fun t : ℝ => l x * AffineMap.lineMap (l y) (l x) t := by fun_prop
    exact (this.tendsto' 1 _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, h, ht⟩ := ((hc.eventually (lt_mem_nhds (mul_self_pos.2 hlx))).and
    (Ico_mem_nhdsLT zero_lt_one)).exists
  refine ⟨t, ht, ?_⟩
  rw [AffineMap.apply_lineMap]
  rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨iff_of_true h2.le h1.le, iff_of_false h2.not_ge h1.not_ge⟩
  · exact ⟨iff_of_false h2.not_ge h1.not_ge, iff_of_true h2.le h1.le⟩

/-- A piecewise-linear map on a compact convex set is affine on the closed cells of finitely many
affine functions. -/
theorem exists_forall_eq_affineMap [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] {P : Set V}
    (hP : Convex ℝ P) (hc : IsCompact P) {Q : Set (ι → ℝ)} {f : P → Q} (hf : IsPL f) :
    ∃ L : Finset (V →ᵃ[ℝ] ℝ), ∀ y ∈ P, ∃ a : V →ᵃ[ℝ] ι → ℝ,
      ∀ x : P, x.1 ∈ closedCell L y → (f x : ι → ℝ) = a x := by
  classical
  have : CompactSpace P := isCompact_iff_compactSpace.1 hc
  obtain ⟨hfc, hf⟩ := isPL_iff.1 hf
  choose u hu A hA using hf
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover u hu
  have hsel (x : P) : ∃ a ∈ t.biUnion A, (f x : ι → ℝ) = a x := by
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.1 (ht.ge (mem_univ x))
    obtain ⟨a, ha, h⟩ := hA z x hx
    exact ⟨a, Finset.mem_biUnion.2 ⟨z, hz, ha⟩, h⟩
  let L := ((t.biUnion A) ×ˢ (t.biUnion A) ×ˢ (Finset.univ : Finset ι)).image
    fun p => PiecewiseLinear.coordDiff p.1 p.2.1 p.2.2
  have hL {a a'} (ha : a ∈ t.biUnion A) (ha' : a' ∈ t.biUnion A) (k : ι) :
      PiecewiseLinear.coordDiff a a' k ∈ L :=
    Finset.mem_image.2 ⟨(a, a', k), by simp only [Finset.mem_product, ha, ha', Finset.mem_univ,
      and_self], rfl⟩
  refine ⟨L, fun y hy => ?_⟩
  let O := P ∩ PiecewiseLinear.signCell L fun l => SignType.sign (l.1 y)
  have hO : Convex ℝ O := hP.inter (PiecewiseLinear.convex_signCell L _)
  have : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.1 hO.isPreconnected
  have : Nonempty O := ⟨y, hy, PiecewiseLinear.mem_signCell_self L y⟩
  have hac (a : V →ᵃ[ℝ] ι → ℝ) : Continuous a := a.continuous_of_finiteDimensional
  obtain ⟨a, -, ha⟩ := PiecewiseLinear.exists_eq_of_selection
    (f := fun x : O => (f ⟨x, x.2.1⟩ : ι → ℝ)) (by fun_prop) (t.biUnion A)
    (g := fun a x => a x) (fun a _ => (hac a).comp continuous_subtype_val) (fun x => hsel _)
    fun a ha a' ha' => (PiecewiseLinear.eq_or_ne_on_signCell (hL ha ha')
      fun l => SignType.sign (l.1 y)).imp (fun h x => h x x.2.2) fun h x => h x x.2.2
  refine ⟨a, fun x hx => ?_⟩
  have hcl : IsClosed {x : P | (f x : ι → ℝ) = a x} :=
    isClosed_eq (continuous_subtype_val.comp hfc) ((hac a).comp continuous_subtype_val)
  refine closure_minimal (s := Subtype.val ⁻¹' O) (fun z hz => ha ⟨z, hz⟩) hcl
    (closure_subtype.2 ?_)
  have hseg : openSegment ℝ x.1 y ⊆ Subtype.val '' (Subtype.val ⁻¹' O : Set P) := by
    rintro _ ⟨c, d, hc, hd, hcd, rfl⟩
    have hz := hP x.2 hy hc.le hd.le hcd
    refine ⟨⟨_, hz⟩, ⟨hz, fun l => ?_⟩, rfl⟩
    have h := hx l.1 l.2
    change SignType.sign _ = SignType.sign (l.1 y)
    rw [Convex.combo_affine_apply hcd, smul_eq_mul, smul_eq_mul]
    rcases lt_trichotomy (l.1 y) 0 with hl | hl | hl
    · rw [sign_neg hl, sign_neg (by nlinarith [h.2 hl.le])]
    · rw [hl, le_antisymm (h.2 hl.le) (h.1 hl.ge), mul_zero, mul_zero, add_zero]
    · rw [sign_pos hl, sign_pos (by nlinarith [h.1 hl.le])]
  exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ x.1 y))

end PLBlob
