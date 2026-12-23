/-
A collared piece of a manifold is a manifold.
-/
import Canon.Lemmas.SkeinStructure.Guts.CollaredPiece
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.TwoPieceChart

/-!
# Collared pieces of manifolds

A closed piece of a manifold with boundary whose frontier is the middle of a product neighbourhood
of a manifold `K` with boundary is a manifold: near the frontier it is `K × [0, ∞)`, straightened
at the corners.  Its boundary is made of the frontier and of the boundary of the manifold, and an
orientation of the manifold restricts to every part open and closed in the piece.

## Main results

* `SkeinStructure.Guts.IsCollaredPiece.isTopologicalManifold`.
* `SkeinStructure.Guts.IsCollaredPiece.boundary_eq`.
* `SkeinStructure.Guts.IsCollaredPiece.nonempty_rOrientation`.
-/

open Set Topology AlgebraicTopology TopManifold
open scoped NNReal

noncomputable section

namespace SkeinStructure.Guts.IsCollaredPiece

variable {X K : Type} [TopologicalSpace X] [TopologicalSpace K] {Y : Set X} {c : K × ℝ → X}
  {n : ℕ} [NeZero n]

/-- The collar of the frontier in the piece. -/
def collar (h : IsCollaredPiece Y c) (p : K × ℝ≥0) : ↥Y :=
  ⟨c (p.1, -(p.2 : ℝ)), (h.mem_iff _ _).2 (neg_nonpos.2 p.2.2)⟩

variable (h : IsCollaredPiece Y c)
include h

/-- The collar is open. -/
theorem isOpenEmbedding_collar : IsOpenEmbedding h.collar := by
  have hι : IsEmbedding fun p : K × ℝ≥0 => (p.1, -(p.2 : ℝ)) :=
    IsEmbedding.id.prodMap ((Homeomorph.neg ℝ).isEmbedding.comp IsEmbedding.subtypeVal)
  have hemb : IsEmbedding (Subtype.val ∘ h.collar) := h.isOpenEmbedding.isEmbedding.comp hι
  have hcont : Continuous h.collar :=
    (h.isOpenEmbedding.continuous.comp hι.continuous).subtype_mk _
  refine ⟨IsEmbedding.of_comp hcont continuous_subtype_val hemb, ?_⟩
  have hrange : range h.collar = Subtype.val ⁻¹' range c := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨(p.1, -(p.2 : ℝ)), congrArg Subtype.val hp⟩
    · rintro ⟨⟨k, t⟩, rfl : c (k, t) = y⟩
      exact ⟨(k, ⟨-t, neg_nonneg.2 ((h.mem_iff k t).1 hy)⟩),
        Subtype.ext (congrArg c (Prod.ext rfl (neg_neg t)))⟩
  rw [hrange]
  exact h.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val

/-- The frontier is the end of the collar. -/
theorem exists_collar_eq {y : ↥Y} (hy : (y : X) ∈ frontier Y) :
    ∃ k, h.collar (k, 0) = y := by
  rw [h.frontier_eq] at hy
  obtain ⟨k, hk⟩ := hy
  exact ⟨k, Subtype.ext (by simpa [collar] using hk)⟩

omit h in
/-- The inclusion of the interior of a set into it is open. -/
theorem isOpenEmbedding_interior (Y : Set X) :
    IsOpenEmbedding (Set.inclusion (interior_subset : interior Y ⊆ Y)) := by
  refine ⟨IsEmbedding.inclusion _, ?_⟩
  rw [range_inclusion]
  exact isOpen_interior.preimage continuous_subtype_val

/-- **A collared piece of a manifold is a manifold.** -/
theorem isTopologicalManifold (hX : IsTopologicalManifold (n + 1) X)
    (hK : IsTopologicalManifold n K) : IsTopologicalManifold (n + 1) ↥Y := by
  have := hX.secondCountableTopology
  have := hX.t2Space
  refine isTopologicalManifold_of_forall_exists_chart fun y => ?_
  by_cases hy : (y : X) ∈ interior Y
  · obtain ⟨Φ, hΦ⟩ := (hX.of_isOpen isOpen_interior).exists_halfSpace_chart ⟨_, hy⟩
    obtain ⟨Φ', hΦ', -⟩ := exists_chart_of_isOpenEmbedding (isOpenEmbedding_interior Y)
      (S := univ) (T := univ) Φ hΦ (by simp [Φ.image_source_eq_target])
    exact ⟨Φ', hΦ'⟩
  · obtain ⟨k, hk⟩ := h.exists_collar_eq ⟨subset_closure y.2, hy⟩
    obtain ⟨Φ, hΦ⟩ := (hK.prod_one isTopologicalManifold_nnreal).exists_halfSpace_chart (k, 0)
    obtain ⟨Φ', hΦ', -⟩ := exists_chart_of_isOpenEmbedding h.isOpenEmbedding_collar
      (S := univ) (T := univ) Φ hΦ (by simp [Φ.image_source_eq_target])
    exact ⟨Φ', hk ▸ hΦ'⟩

/-- The boundary of a collared piece is its part of the boundary with its frontier. -/
theorem boundary_eq (hK : IsTopologicalManifold n K) :
    boundary (n + 1) ↥Y = Subtype.val ⁻¹' (boundary (n + 1) X ∪ frontier Y) := by
  ext y
  by_cases hy : (y : X) ∈ interior Y
  · have h1 := mem_boundary_iff_of_isOpenEmbedding (n := n + 1) (isOpenEmbedding_interior Y)
      ⟨_, hy⟩
    have h2 := mem_boundary_iff_of_isOpenEmbedding (n := n + 1)
      isOpen_interior.isOpenEmbedding_subtypeVal ⟨_, hy⟩
    exact (h1.trans h2.symm).trans
      ⟨Or.inl, fun h => h.resolve_right fun hf => hf.2 hy⟩
  · refine iff_of_true ?_ (Or.inr ⟨subset_closure y.2, hy⟩)
    obtain ⟨k, rfl⟩ := h.exists_collar_eq ⟨subset_closure y.2, hy⟩
    rw [mem_boundary_iff_of_isOpenEmbedding h.isOpenEmbedding_collar,
      mem_boundary_prod_iff_of_halfSpace_charts (hK.exists_halfSpace_chart k)
        (isTopologicalManifold_nnreal.exists_halfSpace_chart 0)]
    exact Or.inr (by rw [boundary_nnreal]; rfl)

/-- An orientation restricts to every part open in a collared piece. -/
theorem nonempty_rOrientation [T2Space X] [CompactSpace X]
    (hK : IsTopologicalManifold n K) (μ : ROrientation ℤ (n + 1) ↥(boundary (n + 1) X)ᶜ)
    {W : Set ↥Y} (hW : IsOpen W) :
    Nonempty (ROrientation ℤ (n + 1) ↥(boundary (n + 1) ↥W)ᶜ) := by
  have hmem : ∀ w : ↥W, w ∈ (boundary (n + 1) ↥W)ᶜ ↔
      (w.1 : X) ∈ interior Y \ boundary (n + 1) X := fun w => by
    rw [boundary_subtype_of_isOpen hW, mem_compl_iff, mem_preimage, h.boundary_eq hK]
    refine ⟨fun hw => ⟨by_contra fun hi => hw (Or.inr ⟨subset_closure w.1.2, hi⟩),
      fun hb => hw (Or.inl hb)⟩, fun hw => ?_⟩
    rintro (hb | hf)
    exacts [hw.2 hb, hf.2 hw.1]
  let g : ↥(boundary (n + 1) ↥W)ᶜ → ↥(boundary (n + 1) X)ᶜ :=
    fun w => ⟨w.1.1.1, ((hmem w.1).1 w.2).2⟩
  have hval : IsEmbedding fun w : ↥(boundary (n + 1) ↥W)ᶜ => (w.1.1 : X) :=
    IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hg : IsOpenEmbedding g := by
    refine ⟨IsEmbedding.of_comp (hval.continuous.subtype_mk _) continuous_subtype_val hval, ?_⟩
    obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hW
    have : range g = Subtype.val ⁻¹' (interior Y ∩ O) := by
      ext ⟨x, hx⟩
      constructor
      · rintro ⟨w, hw⟩
        have hwx : (w.1.1 : X) = x := congrArg Subtype.val hw
        show x ∈ interior Y ∩ O
        rw [← hwx]
        exact ⟨((hmem w.1).1 w.2).1, w.1.2⟩
      · rintro ⟨hi, hxO⟩
        exact ⟨⟨⟨⟨x, interior_subset hi⟩, hxO⟩, (hmem _).2 ⟨hi, hx⟩⟩, rfl⟩
    rw [this]
    exact (isOpen_interior.inter hO).preimage continuous_subtype_val
  obtain ⟨ν, -⟩ := ROrientation.exists_map_eq g hg μ
  exact ⟨ν⟩

end SkeinStructure.Guts.IsCollaredPiece
