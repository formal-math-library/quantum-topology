import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homotopy.Equiv

/-!
# The complement of a full subcomplex

For a set `Q` of vertices of a triangulation, the points off the subcomplex spanned by `Q` have
positive weight on the other vertices. Rescaling these weights retracts them, along segments in
their simplices, onto the subcomplex spanned by the other vertices.
-/

noncomputable section

open Set
open scoped unitInterval

namespace Canon

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A point of the simplices whose weights outside `Q` have sum zero lies in the simplex on `Q`. -/
theorem mem_closedSimplex_iff_sum_compl {Q : Finset V} {x : V → ℝ} (hx : x ∈ stdSimplex ℝ V) :
    x ∈ closedSimplex Q ↔ ∑ v ∈ Qᶜ, x v = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun v _ => hx.1 v]
  exact ⟨fun h v hv => h.2 v (Finset.mem_compl.1 hv),
    fun h => ⟨hx, fun v hv => h v (Finset.mem_compl.2 hv)⟩⟩

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- The coordinates of a point of the triangulated space. -/
def weights (p : M) : Fin T.numVertices → ℝ := T.homeo.symm p

theorem continuous_weights : Continuous T.weights :=
  continuous_subtype_val.comp T.homeo.symm.continuous

theorem mem_simplex_iff_weights {s : Finset (Fin T.numVertices)} {p : M} :
    p ∈ T.simplex s ↔ T.weights p ∈ closedSimplex s := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [weights] using hx
  · exact fun h => ⟨T.homeo.symm p, h, T.homeo.apply_symm_apply p⟩

theorem weights_mem (p : M) : T.weights p ∈ geometricRealization T.complex :=
  (T.homeo.symm p).2

theorem weights_mem_stdSimplex (p : M) : T.weights p ∈ stdSimplex ℝ (Fin T.numVertices) := by
  obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 (T.weights_mem p)
  exact hs.1

/-- The complement of the full subcomplex spanned by `Q` deformation retracts onto the one
spanned by the other vertices. -/
theorem exists_retraction_compl_simplex (Q : Finset (Fin T.numVertices)) :
    ∃ (hsub : T.simplex Qᶜ ⊆ (T.simplex Q)ᶜ) (r : C(↥(T.simplex Q)ᶜ, T.simplex Qᶜ)),
      (∀ y, r (inclusion hsub y) = y) ∧
        ((⟨inclusion hsub, continuous_inclusion hsub⟩ : C(T.simplex Qᶜ, ↥(T.simplex Q)ᶜ)).comp
          r).Homotopic (ContinuousMap.id _) := by
  classical
  let w : M → ℝ := fun p => ∑ v ∈ Qᶜ, T.weights p v
  have hwc : Continuous w :=
    continuous_finsetSum _ fun v _ => (continuous_apply v).comp T.continuous_weights
  have hw : ∀ p ∈ (T.simplex Q)ᶜ, 0 < w p := fun p hp =>
    lt_of_le_of_ne (Finset.sum_nonneg fun v _ => (T.weights_mem_stdSimplex p).1 v) fun h =>
      hp (T.mem_simplex_iff_weights.2
        ((mem_closedSimplex_iff_sum_compl (T.weights_mem_stdSimplex p)).2 h.symm))
  let off : M → Fin T.numVertices → ℝ := fun p v =>
    if v ∈ Qᶜ then (w p)⁻¹ * T.weights p v else 0
  -- the segment from a point to its rescaled image stays in each simplex through the point
  have hseg : ∀ p ∈ (T.simplex Q)ᶜ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • T.weights p + b • off p ∈ geometricRealization T.complex ∧
        (a • T.weights p + b • off p) ∈ stdSimplex ℝ (Fin T.numVertices) := by
    intro p hp a b ha hb hab
    obtain ⟨s, hs, hps⟩ := mem_iUnion₂.1 (T.weights_mem p)
    have hoff : off p ∈ closedSimplex s := by
      refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
      · by_cases h : v ∈ Qᶜ
        · simp only [off, if_pos h]
          exact mul_nonneg (inv_nonneg.2 (hw p hp).le) (hps.1.1 v)
        · exact (if_neg h).ge
      · simp only [off, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          ← Finset.mul_sum]
        exact inv_mul_cancel₀ (hw p hp).ne'
      · simp [off, hps.2 v hv]
    have hmem : a • T.weights p + b • off p ∈ closedSimplex s :=
      ⟨convex_stdSimplex ℝ _ hps.1 hoff.1 ha hb hab, fun v hv => by simp [hps.2 v hv, hoff.2 v hv]⟩
    exact ⟨mem_iUnion₂.2 ⟨s, hs, hmem⟩, hmem.1⟩
  have hoffc : ContinuousOn off (T.simplex Q)ᶜ := continuousOn_pi.2 fun v => by
    by_cases h : v ∈ Qᶜ
    · simp only [off, if_pos h]
      exact (hwc.continuousOn.inv₀ fun p hp => (hw p hp).ne').mul
        ((continuous_apply v).comp T.continuous_weights).continuousOn
    · simp only [off, if_neg h]
      exact continuousOn_const
  -- the homotopy
  let H : I × ↥(T.simplex Q)ᶜ → M := fun q =>
    T.homeo ⟨(q.1 : ℝ) • T.weights q.2 + (1 - (q.1 : ℝ)) • off q.2,
      (hseg q.2 q.2.2 _ _ q.1.2.1 (sub_nonneg.2 q.1.2.2) (add_sub_cancel _ _)).1⟩
  have hHc : Continuous H := T.homeo.continuous.comp (Continuous.subtype_mk (by
    have h₂ : Continuous fun q : I × ↥(T.simplex Q)ᶜ => off q.2 :=
      hoffc.comp_continuous (continuous_subtype_val.comp continuous_snd) fun q => q.2.2
    exact ((continuous_subtype_val.comp continuous_fst).smul
      (T.continuous_weights.comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul h₂)) _)
  have hHw : ∀ q, T.weights (H q) = (q.1 : ℝ) • T.weights q.2 + (1 - (q.1 : ℝ)) • off q.2 :=
    fun q => by simp [H, weights]
  have hHmem : ∀ q, H q ∈ (T.simplex Q)ᶜ := fun q hq => by
    have h := (mem_closedSimplex_iff_sum_compl (T.weights_mem_stdSimplex _)).1
      (T.mem_simplex_iff_weights.1 hq)
    have hoffsum : ∑ v ∈ Qᶜ, off q.2 v = 1 :=
      calc ∑ v ∈ Qᶜ, off q.2 v = ∑ v ∈ Qᶜ, (w q.2)⁻¹ * T.weights q.2 v :=
            Finset.sum_congr rfl fun v hv => by simp only [off, if_pos hv]
        _ = 1 := by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ (hw q.2 q.2.2).ne'
    rw [hHw] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hoffsum, mul_one] at h
    have hpos : 0 < w q.2 := hw q.2 q.2.2
    rcases eq_or_lt_of_le q.1.2.1 with h0 | h0
    · simp [← h0] at h
    · nlinarith [q.1.2.2, mul_pos h0 hpos]
  have hH0 : ∀ p : ↥(T.simplex Q)ᶜ, H (0, p) ∈ T.simplex Qᶜ := fun p =>
    T.mem_simplex_iff_weights.2 ⟨T.weights_mem_stdSimplex _, fun v hv => by
      simp [hHw, off, Finset.mem_compl.not.1 hv]⟩
  have hsub : T.simplex Qᶜ ⊆ (T.simplex Q)ᶜ := fun p hp hp' => by
    have h := T.mem_simplex_iff_weights.1 hp
    have hsum : ∑ v, T.weights p v = 0 := Finset.sum_eq_zero fun v _ => by
      by_cases hv : v ∈ Q
      · exact h.2 v (by simp [hv])
      · exact (T.mem_simplex_iff_weights.1 hp').2 v hv
    rw [h.1.2] at hsum
    exact one_ne_zero hsum
  refine ⟨hsub, ⟨fun p => ⟨H (0, p), hH0 p⟩,
    (hHc.comp (Continuous.prodMk_right 0)).subtype_mk _⟩, fun y => ?_, ⟨?_⟩⟩
  · refine Subtype.ext ?_
    have hy := T.mem_simplex_iff_weights.1 y.2
    have hone : w y.1 = 1 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_).trans hy.1.2
      exact hy.2 v hv
    have hoffy : off y.1 = T.weights y.1 := funext fun v => by
      by_cases hv : v ∈ Qᶜ
      · simp only [off, if_pos hv, hone, inv_one, one_mul]
      · simp only [off, if_neg hv, hy.2 v hv]
    show H (0, inclusion hsub y) = y.1
    exact T.homeo.symm.injective (Subtype.ext (by simp [H, hoffy, weights]))
  · exact
      { toContinuousMap := ⟨fun q => ⟨H q, hHmem q⟩, hHc.subtype_mk _⟩
        map_zero_left := fun p => Subtype.ext rfl
        map_one_left := fun p => Subtype.ext (by simp [H, weights]) }

end Triangulation

end Canon

end
