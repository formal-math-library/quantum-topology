import Canon.Manifold3.TorusDecomposition.Proofs.NestedStages.Corners

/-!
# Gaps of nested stages on the edges of the mesh

A gap of the stage `j` is a gap of one function, minus the product of the stages `j` and `j + 1`.

## Main results

* `Canon.Chartwise.IsNestedStages.isStageGap_iff`: gaps of a stage as gaps of one function.
* `Canon.Chartwise.IsNestedStages.existsUnique_gap`: each point is an end of one gap.
-/

open Set Geometry
open scoped Manifold ContDiff

namespace Canon.Chartwise.IsNestedStages

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {O : Set N}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {φ : E → N} {h : ℕ → N → ℝ} {n j : ℕ} {a b p q : E}

/-- Where a later value forces an earlier one to be positive, minus their product is nonnegative
only from the earlier to the later. -/
private lemma mem_of_neg_mul_nonneg {s t : ℝ} (hst : 0 ≤ t → 0 < s) (h0 : 0 ≤ -(s * t)) :
    0 ≤ s ∧ t ≤ 0 := by
  rcases le_or_gt 0 t with ht | ht
  · have hs := hst ht
    exact ⟨hs.le, by nlinarith⟩
  · exact ⟨by nlinarith, ht.le⟩

/-- The gaps of a stage are the gaps of minus the product of it and the next. -/
theorem isStageGap_iff (hc : IsNestedStages O h n) (hj : j < n) :
    IsStageGap K (fun m => h m ∘ φ) j a b ↔
      KneserMilnor.IsGap K (fun x => -(h j (φ x) * h (j + 1) (φ x))) a b := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [neg_eq_zero, mul_eq_zero, Function.comp_apply, neg_pos]
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ => ?_
  refine ⟨fun hx => mul_neg_of_pos_of_neg hx.1 hx.2, fun hx => ?_⟩
  rcases mul_neg_iff.1 hx with h' | h'
  · exact h'
  · exact absurd h'.1 (hc.nested j hj (show 0 ≤ h (j + 1) (φ x) from h'.2.le)).not_gt

/-- Each point of the edges `j`, `j + 1` on an edge of the mesh is an end of exactly one gap. -/
theorem existsUnique_gap (hc : IsNestedStages O h n) (hm : IsMeshed K φ h n) (hj₀ : 1 ≤ j)
    (hj : j < n) (hvert : ∀ v, {v} ∈ K.faces → ¬ (0 ≤ h j (φ v) ∧ h (j + 1) (φ v) ≤ 0))
    (hpq : {p, q} ∈ K.faces) (hne : p ≠ q) (ha : a ∈ segment ℝ p q)
    (hz : h j (φ a) = 0 ∨ h (j + 1) (φ a) = 0) :
    ∃! b, IsStageGap K (fun m => h m ∘ φ) j a b := by
  have hf := hc.isTransverseTo_neg_mul hm (i := j) (k := j + 1) (by omega)
    (Finset.mem_Icc.2 ⟨hj₀, hj.le⟩) (Finset.mem_Icc.2 ⟨by omega, hj⟩)
  have hd := hc.isSmoothNear_neg_mul hm hj.le (Nat.succ_le_of_lt hj)
  have ha' : KneserMilnor.IsCrossing K (fun x => -(h j (φ x) * h (j + 1) (φ x))) a :=
    ⟨by simpa using hz, {p, q}, hpq, Finset.card_pair hne,
      by rwa [Finset.coe_pair, convexHull_pair]⟩
  obtain ⟨b, hb⟩ := (KneserMilnor.exists_gap_or_nonneg hf hd ha').resolve_right
    fun ⟨v, hv, _, hnn⟩ => hvert v hv (mem_of_neg_mul_nonneg (fun hv' => hc.nested j hj hv')
      (hnn v (right_mem_segment ℝ a v)))
  exact ⟨b, (hc.isStageGap_iff hj).2 hb,
    fun b' hb' => ((hc.isStageGap_iff hj).1 hb').eq_of_left hf hd hb⟩

end Canon.Chartwise.IsNestedStages
