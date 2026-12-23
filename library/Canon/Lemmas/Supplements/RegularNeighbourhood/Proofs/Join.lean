/-
The join structure around a finite full subcomplex of a triangulated space.
-/
import Canon.Lemmas.Supplements.RegularNeighbourhood.Proofs.Weights

/-!
# The join structure around a full subcomplex

Let a space have barycentric weights and let `A` be a finite set of vertices.  The total weight of a
point at the vertices in `A`, its height, is one on the simplices spanned by these vertices and zero
on the opposite ones.  Between the two each point lies on one join line, which runs from height zero
to height one.  So the points of height between zero and one form the product of those of height
one half with an open interval.

## Main definition

* `Supplements.RegularNeighbourhood.height W A p`: the total weight at the vertices in `A`.

## Main results

* `Supplements.RegularNeighbourhood.isCompact_le_height`
* `Supplements.RegularNeighbourhood.exists_join`
-/

open Filter Manifold3 Set Topology

noncomputable section

namespace Supplements.RegularNeighbourhood

variable {M : Type*} [TopologicalSpace M] {V : Type*}

/-- The **height** of a point over a finite set of vertices: its total weight at these vertices. -/
def height (W : Weights M V) (A : Finset V) (p : M) : ℝ := ∑ v ∈ A, W.weight v p

variable {W : Weights M V} {A : Finset V} {p : M}

/-- The height is continuous. -/
theorem continuous_height : Continuous (height W A) :=
  continuous_finsetSum _ fun v _ => W.continuous_weight v

open Classical in
/-- The height is the sum of the weights at the vertices in the carrier. -/
theorem height_eq_sum_filter : height W A p = ∑ v ∈ (W.carrier p).filter (· ∈ A), W.weight v p := by
  rw [height, Finset.filter_mem_eq_inter, Finset.inter_comm, ← Finset.sum_subset
    (Finset.inter_subset_left : A ∩ W.carrier p ⊆ A) fun v hv hv' => Weights.weight_eq_zero fun h =>
      hv' (Finset.mem_inter.2 ⟨hv, h⟩)]

open Classical in
/-- The weights at the other vertices add up to the rest. -/
theorem one_sub_height : 1 - height W A p = ∑ v ∈ (W.carrier p).filter (· ∉ A), W.weight v p := by
  rw [height_eq_sum_filter, ← W.sum_carrier p, ← Finset.sum_filter_add_sum_filter_not _ (· ∈ A),
    add_sub_cancel_left]

/-- The height is at most one. -/
theorem height_le_one : height W A p ≤ 1 := by
  classical
  rw [← sub_nonneg, one_sub_height]
  exact Finset.sum_nonneg fun v _ => W.weight_nonneg v p

/-- The points above a positive height form a compact set. -/
theorem isCompact_le_height {a : ℝ} (ha : 0 < a) : IsCompact {p | a ≤ height W A p} := by
  refine IsCompact.of_isClosed_subset (s := ⋃ v ∈ A, ⋃ s ∈ {s ∈ W.faces | v ∈ s}, W.closedFace s)
    (A.isCompact_biUnion fun v _ => (W.finite_star v).isCompact_biUnion fun s hs =>
      W.isCompact_face s hs.1) (isClosed_le continuous_const continuous_height) fun p hp => ?_
  obtain ⟨v, hv, hpv⟩ := Finset.exists_lt_of_sum_lt (s := A) (f := fun _ => 0)
    (g := fun v => W.weight v p) (Finset.sum_const_zero.trans_lt (ha.trans_le hp))
  exact mem_iUnion₂.2 ⟨v, hv, mem_iUnion₂.2 ⟨_, ⟨W.carrier_mem p, W.mem_carrier.2 hpv⟩,
    (subset_rfl : W.carrier p ⊆ _)⟩⟩

open Classical in
/-- The weights of a point at the vertices in `A` can be multiplied by one factor and those at the
other vertices by a second one, when the sum stays one. -/
theorem exists_rescale {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : α * height W A p + β * (1 - height W A p) = 1) :
    ∃ q, ∀ v, W.weight v q = (if v ∈ A then α else β) * W.weight v p := by
  obtain ⟨q, hq⟩ := W.exists_point _ (W.carrier_mem p)
    (fun v => (if v ∈ A then α else β) * W.weight v p)
    (fun v _ => mul_nonneg (by split_ifs <;> assumption) (W.weight_nonneg v p)) (by
      rw [← Finset.sum_filter_add_sum_filter_not _ (· ∈ A), ← h, height_eq_sum_filter,
        Finset.mul_sum, ← height_eq_sum_filter, one_sub_height, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun v hv => ?_
      · rw [if_pos (Finset.mem_filter.1 hv).2]
      · rw [if_neg (Finset.mem_filter.1 hv).2])
  refine ⟨q, fun v => (hq v).trans ?_⟩
  by_cases hv : v ∈ W.carrier p
  · exact indicator_of_mem (Finset.mem_coe.2 hv) _
  · rw [indicator_of_notMem (by simpa using hv), Weights.weight_eq_zero hv, mul_zero]

open Classical in
/-- The height after such a rescaling. -/
theorem height_of_rescale {α β : ℝ} {q : M}
    (h : ∀ v, W.weight v q = (if v ∈ A then α else β) * W.weight v p) :
    height W A q = α * height W A p := by
  rw [height, height, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v hv => by rw [h, if_pos hv]

/-- **The join structure.**  The points of height between zero and one form the product of the
points of height one half with an open interval, the height being the second coordinate. -/
theorem exists_join : ∃ J : {p // height W A p = 1 / 2} × Ioo (0 : ℝ) 1 → M, IsOpenEmbedding J ∧
    range J = {p | height W A p ∈ Ioo (0 : ℝ) 1} ∧ (∀ q, height W A (J q) = q.2) ∧
    ∀ s, J (s, ⟨1 / 2, by norm_num⟩) = s := by
  classical
  -- from the middle to the given height, and back
  choose J hJ using fun q : {p // height W A p = 1 / 2} × Ioo (0 : ℝ) 1 =>
    exists_rescale (W := W) (A := A) (p := q.1) (α := 2 * q.2) (β := 2 * (1 - q.2))
      (by linarith [q.2.2.1]) (by linarith [q.2.2.2]) (by rw [q.1.2]; ring)
  choose R hR using fun p : {p | height W A p ∈ Ioo (0 : ℝ) 1} =>
    exists_rescale (W := W) (A := A) (p := p) (α := (2 * height W A p)⁻¹)
      (β := (2 * (1 - height W A p))⁻¹) (inv_nonneg.2 (by linarith [p.2.1]))
      (inv_nonneg.2 (by linarith [p.2.2])) (by
        have h0 := p.2.1.ne'
        have h1 := (sub_pos.2 p.2.2).ne'
        field_simp
        norm_num)
  have hJh : ∀ q, height W A (J q) = q.2 := fun q => by
    rw [height_of_rescale (hJ q), q.1.2]
    ring
  have hRh : ∀ p, height W A (R p) = 1 / 2 := fun p => by
    have h0 := p.2.1.ne'
    rw [height_of_rescale (hR p)]
    field_simp
  have hJc : Continuous J := continuous_of_weight (W := W) fun v => by
    simp only [hJ]
    split_ifs
    · exact (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul
        ((W.continuous_weight v).comp (continuous_subtype_val.comp continuous_fst))
    · exact (continuous_const.mul (continuous_const.sub
        (continuous_subtype_val.comp continuous_snd))).mul
          ((W.continuous_weight v).comp (continuous_subtype_val.comp continuous_fst))
  have hRc : Continuous R := continuous_of_weight (W := W) fun v => by
    have hc : Continuous fun p : {p | height W A p ∈ Ioo (0 : ℝ) 1} => height W A p :=
      continuous_height.comp continuous_subtype_val
    simp only [hR]
    refine Continuous.mul ?_ ((W.continuous_weight v).comp continuous_subtype_val)
    split_ifs
    · exact (continuous_const.mul hc).inv₀ fun p => (mul_pos two_pos p.2.1).ne'
    · exact (continuous_const.mul (continuous_const.sub hc)).inv₀ fun p =>
        (mul_pos two_pos (sub_pos.2 p.2.2)).ne'
  have hmem : ∀ q, J q ∈ {p | height W A p ∈ Ioo (0 : ℝ) 1} := fun q => by
    rw [mem_ofPred_eq, hJh]
    exact q.2.2
  let e : {p // height W A p = 1 / 2} × Ioo (0 : ℝ) 1 ≃ₜ {p | height W A p ∈ Ioo (0 : ℝ) 1} :=
    { toFun := fun q => ⟨J q, hmem q⟩
      invFun := fun p => (⟨R p, hRh p⟩, ⟨height W A p, p.2⟩)
      left_inv := fun q => by
        refine Prod.ext (Subtype.ext (W.eq_of_weight _ _ fun v => ?_)) (Subtype.ext (hJh q))
        have h0 := q.2.2.1.ne'
        have h1 := (sub_pos.2 q.2.2.2).ne'
        rw [hR, hJ, hJh]
        split_ifs <;> field_simp
      right_inv := fun p => by
        refine Subtype.ext (W.eq_of_weight _ _ fun v => ?_)
        have h0 := p.2.1.ne'
        have h1 := (sub_pos.2 p.2.2).ne'
        rw [hJ, hR]
        split_ifs <;> field_simp
      continuous_toFun := hJc.subtype_mk hmem
      continuous_invFun := (hRc.subtype_mk hRh).prodMk
        ((continuous_height.comp continuous_subtype_val).subtype_mk _) }
  have hJe : J = Subtype.val ∘ e := rfl
  refine ⟨J, ?_, ?_, hJh, fun s => W.eq_of_weight _ _ fun v => ?_⟩
  · exact (isOpen_Ioo.preimage continuous_height).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  · rw [hJe, range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
  · rw [hJ]
    split_ifs <;> norm_num

end Supplements.RegularNeighbourhood
