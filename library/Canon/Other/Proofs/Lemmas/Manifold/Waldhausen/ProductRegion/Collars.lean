import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.RimCollar
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CrossingMove
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ProductRegion.Basic

/-!
# The collared rims of the parts of a region

The two parts of a region between crossing sets have collared rims, the collars being the bands of
the crossing squeezed into the width of the rim, and the sets are orientable surfaces where the
space is orientable.

## Main results

* `Canon.Crossing.PieceRegion.rimCollar_left`, `Canon.Crossing.PieceRegion.rimCollar_right`
* `Canon.Crossing.isOrientableManifold_inter`
-/

noncomputable section

open Set Function Topology Filter

namespace Canon

namespace Crossing

variable {X : Type*} [TopologicalSpace X] {S T O : Set X}

/-- A point of a part beyond which an open set lies on the positive side of a band, and which is
off the closed rest of the frontier, is inner in the part. -/
private theorem mem_interior_of_side {A U B : Set X} (hU : IsOpen U) (hB : IsClosed B) {K : Set A}
    {f : A × Ioo (-1 : ℝ) 1 → X} (hf : Continuous f) (h0 : ∀ x, f (x, ⟨0, by simp⟩) = x)
    (hfr : frontier U = Subtype.val '' K ∪ B) {y : A} (hyB : (y : X) ∉ B)
    (hside : ∀ᶠ q in 𝓝 (y, (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1)), f q ∈ U ↔ 0 < (q.2 : ℝ)) :
    y ∈ interior K := by
  rw [mem_interior_iff_mem_nhds]
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hside
  filter_upwards [hu, (hB.isOpen_compl.preimage continuous_subtype_val).mem_nhds hyB] with z hz hzB
  have hzU : (z : X) ∉ U := fun h =>
    lt_irrefl (0 : ℝ) ((@huv (z, ⟨0, by simp⟩) ⟨hz, mem_of_mem_nhds hv⟩).1 (by rwa [h0]))
  have hcl : (z : X) ∈ closure U := by
    have ht : Tendsto (fun t : Ioo (-1 : ℝ) 1 => f (z, t))
        (𝓝[{t | 0 < (t : ℝ)}] ⟨0, by simp⟩) (𝓝 (z : X)) :=
      ((hf.comp (continuous_const.prodMk continuous_id)).tendsto' _ _ (h0 z)).mono_left nhdsWithin_le_nhds
    have : (𝓝[{t : Ioo (-1 : ℝ) 1 | 0 < (t : ℝ)}] ⟨0, by simp⟩).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_subtype]
      have hs : Subtype.val '' {t : Ioo (-1 : ℝ) 1 | 0 < (t : ℝ)} = Ioo 0 1 := by
        ext s
        exact ⟨fun ⟨t, ht, e⟩ => e ▸ ⟨ht, t.2.2⟩, fun hs =>
          ⟨⟨s, by linarith [hs.1], hs.2⟩, hs.1, rfl⟩⟩
      rw [hs, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      norm_num
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hv] with t ht hvt
    exact (@huv (z, t) ⟨hz, hvt⟩).2 ht
  obtain ⟨w, hw, hwz⟩ := ((hfr ▸ (hU.frontier_eq ▸ ⟨hcl, hzU⟩ : (z : X) ∈ frontier U)) :
    (z : X) ∈ Subtype.val '' K ∪ B).resolve_right hzB
  exact Subtype.ext hwz ▸ hw

/-- The tube over the middle of its second coordinate is open in the second set. -/
theorem isOpenEmbedding_crossRight (C : Crossing S T O) : IsOpenEmbedding C.crossRight :=
  C.swap.isOpenEmbedding_crossLeft.comp ((Homeomorph.setCongr (by rw [inter_comm T S])).prodCongr
    (Homeomorph.refl _)).isOpenEmbedding

/-- A band of a crossing makes its set an orientable surface in an orientable space. -/
theorem isOrientableManifold_inter [T2Space X] [SecondCountableTopology X] (C : Crossing S T O)
    (hX : IsOrientableManifold 3 X) (hS : HasPlaneCharts (S ∩ O : Set X))
    [Nonempty (S ∩ O : Set X)] : IsOrientableManifold 2 (S ∩ O : Set X) := by
  refine isOrientableManifold_two_of_prod_real
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ (eq_univ_of_forall fun x => ?_))
    (hX.of_isOpenEmbedding (C.isOpenEmbedding_left.comp ((Homeomorph.refl _).prodCongr
      (orderIsoIooNegOneOne ℝ).toHomeomorph).isOpenEmbedding))
  obtain ⟨c, hc⟩ := hS x
  exact ⟨c.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph,
    by simpa using hc⟩

namespace PieceRegion

variable {C : Crossing S T O} (R : C.PieceRegion)

/-- The line squeezed into the width of the rim. -/
def squash (t : ℝ) : Ioo (-1 : ℝ) 1 :=
  shrinkIoo R.width_pos (R.width_le.trans (by norm_num)) (orderIsoIooNegOneOne ℝ t)

theorem isOpenEmbedding_squash : IsOpenEmbedding R.squash :=
  (isOpenEmbedding_shrinkIoo _ _).comp (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding

theorem abs_squash_lt (t : ℝ) : |(R.squash t : ℝ)| < R.width := by
  obtain ⟨h1, h2⟩ := (orderIsoIooNegOneOne ℝ t).2
  rw [squash, coe_shrinkIoo, abs_mul, abs_of_pos R.width_pos]
  exact mul_lt_of_lt_one_right R.width_pos (abs_lt.2 ⟨h1, h2⟩)

theorem squash_zero : R.squash 0 = ⟨0, by simp⟩ := by
  refine Subtype.ext ?_
  rw [squash, coe_shrinkIoo]
  simp [orderIsoIooNegOneOne, Set.codRestrict]

theorem squash_nonneg_iff (t : ℝ) : 0 ≤ (R.squash t : ℝ) ↔ 0 ≤ t := by
  have h : StrictMono fun s => ((R.squash s : Ioo (-1 : ℝ) 1) : ℝ) := fun a b hab => by
    simp only [squash, coe_shrinkIoo]
    exact mul_lt_mul_of_pos_left ((orderIsoIooNegOneOne ℝ).strictMono hab) R.width_pos
  rw [← h.le_iff_le (a := 0) (b := t), R.squash_zero]

/-- The collar of the rim in the first set. -/
def leftCollar (q : R.rim × ℝ) : (S ∩ O : Set X) := C.crossLeft (q.1.1, R.squash q.2)

/-- The collar of the rim in the second set. -/
def rightCollar (q : R.rim × ℝ) : (T ∩ O : Set X) := C.crossRight (q.1.1, R.squash q.2)

theorem isOpenEmbedding_collarCoords :
    IsOpenEmbedding fun q : R.rim × ℝ => ((q.1 : (S ∩ T ∩ O : Set X)), R.squash q.2) :=
  R.isClopen_rim.isOpen.isOpenEmbedding_subtypeVal.prodMap R.isOpenEmbedding_squash

theorem rimCollar_left [T2Space X] : RimCollar R.leftCollar R.leftPart where
  isOpenEmbedding := C.isOpenEmbedding_crossLeft.comp R.isOpenEmbedding_collarCoords
  mem_iff q := (R.crossLeft_mem_iff _ q.1.2 _ (R.abs_squash_lt _)).trans (R.squash_nonneg_iff _)
  mem_or y hy := by
    by_cases h : (y : X) ∈ Subtype.val '' R.rim
    · obtain ⟨p, hp, e⟩ := h
      refine .inr ⟨⟨p, hp⟩, Subtype.ext ?_⟩
      show (C.crossLeft (p, R.squash 0) : X) = y
      rw [R.squash_zero, C.crossLeft_zero, e]
    · exact .inl (mem_interior_of_side R.isOpen_inner
        (R.isCompact_rightPart.image continuous_subtype_val).isClosed
        C.isOpenEmbedding_left.continuous C.left_zero R.frontier_inner
        (fun h' => h (R.inter_parts ▸ ⟨mem_image_of_mem _ hy, h'⟩)) (R.left_mem_iff y hy h))

theorem rimCollar_right [T2Space X] : RimCollar R.rightCollar R.rightPart where
  isOpenEmbedding := C.isOpenEmbedding_crossRight.comp R.isOpenEmbedding_collarCoords
  mem_iff q := (R.crossRight_mem_iff _ q.1.2 _ (R.abs_squash_lt _)).trans (R.squash_nonneg_iff _)
  mem_or y hy := by
    by_cases h : (y : X) ∈ Subtype.val '' R.rim
    · obtain ⟨p, hp, e⟩ := h
      refine .inr ⟨⟨p, hp⟩, Subtype.ext ?_⟩
      show (C.crossRight (p, R.squash 0) : X) = y
      rw [R.squash_zero, ← e]
      exact C.tube_zero p
    · exact .inl (mem_interior_of_side R.isOpen_inner
        (R.isCompact_leftPart.image continuous_subtype_val).isClosed
        C.isOpenEmbedding_right.continuous C.right_zero (R.frontier_inner.trans (union_comm _ _))
        (fun h' => h (R.inter_parts ▸ ⟨h', mem_image_of_mem _ hy⟩)) (R.right_mem_iff y hy h))

end PieceRegion

end Crossing

end Canon

end
