/-
The level ten: a mapping class of the standard surface acting with infinite order.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BlockTen
import Canon.Lemmas.QuantumRep.InfiniteImage.BlockBrackets
import Canon.Lemmas.QuantumRep.InfiniteImage.HandleMeridian
import Canon.Lemmas.QuantumRep.InfiniteImage.ThickeningOrientation
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeOneStrand
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeThreeStrands
import Canon.Lemmas.QuantumRep.InfiniteImage.NeckIdentity
import Canon.Lemmas.Skein.Bracket.Functional

/-!
# The level ten

At the level `10` the two twists of the standard handlebody generate a finite group on the span
of the links `u` and `v₁ ∪ v₂`, so the block of the other levels does not serve.  This file
puts together the three-dimensional block spanned by the classes of the links `u ∪ v₁`,
`v₁ ∪ v₁' ∪ v₂` and `v₂` in the skein module of a neighbourhood of the standard handlebody: the
neck twist and the bridge twist act on it by the matrices of the full twists of two and of three
strands, and the brackets with the empty link, the outer link and the meridian of the handle
form an invertible matrix.  Hence, when `A⁴` is a primitive tenth root of unity, some
diffeomorphism of the standard surface has no positive power acting trivially on the skeins
modulo the radical.

## Main statement

* `QuantumRep.exists_actsWithInfiniteOrder_standard_ten`.
-/

open scoped Manifold ContDiff
open Surface.StandardModel Skein Matrix Set

noncomputable section

namespace QuantumRep

variable {g : ℕ}

/-- **The level ten.**  Let `g ≥ 2` and let `A⁴` be a primitive tenth root of unity.  Then some
diffeomorphism of the standard surface of genus `g` has no positive power acting trivially on
the skeins of the thickened surface modulo the radical: a product of the neck twist and the
bridge twist of the standard handlebody, read on the three-dimensional block spanned by the
classes of the links `u ∪ v₁`, `v₁ ∪ v₁' ∪ v₂` and `v₂`. -/
theorem exists_actsWithInfiniteOrder_standard_ten (hg : 2 ≤ g) {A : ℂˣ}
    (hA : IsPrimitiveRoot ((A : ℂ) ^ 4) 10) :
    ∃ f : Surface.diffeoGroup (Surface.standardOrientation g) (∅ : Set (Surface.standard g)),
      ActsWithInfiniteOrder (Surface.standardOrientation g) A f := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  obtain ⟨ε₀, hε₀, hmer⟩ := exists_forall_disjoint_handleSet_handleMeridian hg
  obtain ⟨ε, hε, hε', hε''⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / (3 * g) ∧ ε ≤ ε₀ :=
    ⟨min (1 / (3 * g)) ε₀, lt_min (by positivity) hε₀, min_le_left _ _, min_le_right _ _⟩
  -- the two units
  have hu : IsUnit ((A : ℂ) ^ 4 - 1) :=
    (sub_ne_zero.2 (hA.ne_one (by norm_num))).isUnit
  have hu' : IsUnit ((A : ℂ) ^ 4 + 1) := by
    refine Ne.isUnit fun h => ?_
    have h2 : ((A : ℂ) ^ 4) ^ 2 = 1 := by
      rw [eq_neg_of_add_eq_zero_left h]
      norm_num
    have := hA.dvd_of_pow_eq_one 2 h2
    omega
  -- the thickening and the links
  obtain ⟨δ, -, hinj, ho, hrange⟩ := exists_standardThickening_preserves g
    (isOpen_handleSet hg ε) (standard_subset_handleSet hg hε)
  obtain ⟨K, N, hK, hN, h0, h1, h2⟩ := exists_block_links hg (U := handleNbhd hg ε)
    (standard_subset_handleSet hg hε) (standardThickening_apply_zero g δ)
  obtain ⟨s, hs⟩ := exists_map_bridgeTwist_mk_blockOne hg hε hε' A hu hu' h0 h1 h2
  set oU := (Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε) with hoU
  -- the outer links
  set L' : Fin 3 → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    ![∅, outerLink g ε, handleMeridian g] with hL'def
  have hL' : ∀ k, Disjoint (handleNbhd hg ε : Set (EuclideanSpace ℝ (Fin 3)))
      (L' k : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro k
    fin_cases k
    · simp [hL'def, FramedLink.coe_empty]
    · exact disjoint_handleSet_outerLink hg hε hε'
    · exact hmer ε hε''
  have hv : ContMDiff (𝓡 3) (𝓡 3) ∞
      (Subtype.val : handleNbhd hg ε → EuclideanSpace ℝ (Fin 3)) := contMDiff_subtype_val
  have hvinj : Function.Injective (Subtype.val : handleNbhd hg ε → EuclideanSpace ℝ (Fin 3)) :=
    Subtype.val_injective
  have hvo : oU.Preserves (Manifold.Orientation.euclidean 3)
      (Subtype.val : handleNbhd hg ε → EuclideanSpace ℝ (Fin 3)) :=
    (Manifold.Orientation.euclidean 3).restrictOpens_preserves (handleNbhd hg ε)
  have hvdisj : ∀ k, Disjoint (range (Subtype.val : handleNbhd hg ε → EuclideanSpace ℝ (Fin 3)))
      (L' k : Set (EuclideanSpace ℝ (Fin 3))) := fun k => by
    rw [Subtype.range_coe]
    exact hL' k
  have hbr : ∀ k i, SkeinModule.bracket A
      (SkeinModule.unionRight oU (Manifold.Orientation.euclidean 3) ℂ A Subtype.val (L' k)
        (SkeinModule.mk oU ℂ A (N i))) = (((N i).map Subtype.val).union (L' k)).bracket A :=
    fun k i => by
      rw [SkeinModule.unionRight_mk hv hvinj hvo (hvdisj k), SkeinModule.bracket_mk]
  have hcoe : ∀ k i, ((((N i).map Subtype.val).union (L' k) :
      FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) =
      Subtype.val '' (N i : Set (handleNbhd hg ε)) ∪ (L' k : Set (EuclideanSpace ℝ (Fin 3))) :=
    fun k i => FramedLink.coe_map_union hv hvinj hvo (N i) (hvdisj k)
  have hdet : (Matrix.of fun k i => SkeinModule.bracket A
      (SkeinModule.unionRight oU (Manifold.Orientation.euclidean 3) ℂ A Subtype.val (L' k)
        (SkeinModule.mk oU ℂ A (N i)))).det ≠ 0 := by
    have hM : (Matrix.of fun k i => SkeinModule.bracket A
        (SkeinModule.unionRight oU (Manifold.Orientation.euclidean 3) ℂ A Subtype.val (L' k)
          (SkeinModule.mk oU ℂ A (N i)))) =
        !![(-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 2, (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 3,
            -(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2;
          (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 2 * (-(A : ℂ) ^ 4 - (A : ℂ)⁻¹ ^ 4),
            (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * (-(A : ℂ) ^ 4 - (A : ℂ)⁻¹ ^ 4) ^ 3,
            (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * (-(A : ℂ) ^ 4 - (A : ℂ)⁻¹ ^ 4);
          (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * (-(A : ℂ) ^ 4 - (A : ℂ)⁻¹ ^ 4) ^ 2,
            (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 2 * (-(A : ℂ) ^ 4 - (A : ℂ)⁻¹ ^ 4) ^ 2,
            (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) ^ 2] := by
      have e0 : (L' 0 : Set (EuclideanSpace ℝ (Fin 3))) = ∅ := FramedLink.coe_empty
      have h00 := bracket_blockZero hg A (hcoe 0 0 |>.trans (by rw [h0, e0, union_empty]))
      have h01 := bracket_blockOne hg A (hcoe 0 1 |>.trans (by rw [h1, e0, union_empty]))
      have h02 := bracket_blockTwo hg A (hcoe 0 2 |>.trans (by rw [h2, e0, union_empty]))
      have h10 := bracket_blockZero_union_outerLink hg hε hε' A
        (hcoe 1 0 |>.trans (by rw [h0]; rfl))
      have h11 := bracket_blockOne_union_outerLink hg hε hε' A
        (hcoe 1 1 |>.trans (by rw [h1]; rfl))
      have h12 := bracket_blockTwo_union_outerLink hg hε hε' A
        (hcoe 1 2 |>.trans (by rw [h2]; rfl))
      have h20 := bracket_blockZero_union_handleMeridian hg A
        (hcoe 2 0 |>.trans (by rw [h0]; rfl))
      have h21 := bracket_blockOne_union_handleMeridian hg A
        (hcoe 2 1 |>.trans (by rw [h1]; rfl))
      have h22 := bracket_blockTwo_union_handleMeridian hg A
        (hcoe 2 2 |>.trans (by rw [h2]; rfl))
      ext k i
      rw [Matrix.of_apply, hbr k i]
      fin_cases k <;> fin_cases i
      · exact h00
      · exact h01
      · exact h02
      · exact h10
      · exact h11
      · exact h12
      · exact h20
      · exact h21
      · exact h22
    rw [hM]
    exact det_gramThree_ne_zero_of_isPrimitiveRoot hA
  refine exists_actsWithInfiniteOrder_of_blockIdentities hg hε hε' hA
    (contMDiff_standardThickening g δ) hinj ho hrange (standardThickening_apply_zero g δ) K hK N hN
    (Or.inl rfl) (Or.inl ⟨s, rfl⟩) ?_ ?_ L' hL' hdet
  · exact map_neckTwist_mk_block_of_isUnit hg hε A hu hu' h0 h1 h2
  · have hsum : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3),
        ∑ k, M k i • SkeinModule.mk oU ℂ A (N k) =
          M 0 i • SkeinModule.mk oU ℂ A (N 0) + M 1 i • SkeinModule.mk oU ℂ A (N 1) +
            M 2 i • SkeinModule.mk oU ℂ A (N 2) := fun M i => Fin.sum_univ_three _
    intro i
    rw [hsum]
    fin_cases i
    · show _ = (-(A : ℂ) ^ 3) • _ + (0 : ℂ) • _ + (0 : ℂ) • _
      rw [zero_smul, zero_smul, add_zero, add_zero]
      exact map_bridgeTwist_mk_neck_hole hg hε hε' A h0
    · show _ = ((A : ℂ) ^ 5 - (A : ℂ) ^ 13) • _ + (-(A : ℂ) ^ 15) • _ + s • _
      exact hs.trans (by rw [add_comm ((-(A : ℂ) ^ 15) • _)])
    · show _ = (0 : ℂ) • _ + (0 : ℂ) • _ + (-(A : ℂ) ^ 3) • _
      rw [zero_smul, zero_smul, zero_add, zero_add]
      exact map_bridgeTwist_mk_holeAnnulus_one hg hε hε' A h2

end QuantumRep
