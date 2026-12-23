/-
Subdivisions of smooth triangulations.
-/
import Canon.Lemmas.Triangulation.Amalgam
import Canon.Lemmas.Triangulation.Linearisation
import Canon.Lemmas.Triangulation.RealizationSupport

/-!
# Linear subdivisions

A triangulation that is linear in the coordinates of another one is a subdivision of it: its
simplices lie in simplices, and it is of class `C^r` if the other one is.

## Main results

* `TriangulationB.IsOfClass.ofHomeomorph_of_linear`.
-/

open AbstractSimplicialComplex Finset Set
open scoped Manifold Topology

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {m : ℕ}
  {K : AbstractSimplicialComplex (Fin m)} {ψ : K.stdRealization ≃ₜ X}
  {Φ : (Fin m → ℝ) →L[ℝ] (Fin T.numVertices → ℝ)}

/-- A face has a point with positive coordinates. -/
theorem exists_mem_closedFace_pos {s : Finset (Fin m)} (hs : s.Nonempty) :
    ∃ z ∈ closedFace s, ∀ i ∈ s, 0 < z i := by
  have hc : 0 < (s.card : ℝ) := Nat.cast_pos.2 hs.card_pos
  refine ⟨fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0, ⟨⟨fun i => ?_, ?_⟩, fun i hi => if_neg hi⟩,
    fun i hi => ?_⟩
  · dsimp only
    split_ifs
    exacts [(inv_pos.2 hc).le, le_rfl]
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hc.ne']
  · dsimp only
    rw [if_pos hi]
    exact inv_pos.2 hc

/-- Every direction of a face is that of a segment in it. -/
theorem exists_add_smul_mem_closedFace {s : Finset (Fin m)} (hs : s.Nonempty) {w : Fin m → ℝ}
    (hw : ∀ i ∉ s, w i = 0) (hsum : ∑ i, w i = 0) :
    ∃ z ∈ closedFace s, ∃ t : ℝ, t ≠ 0 ∧ z + t • w ∈ closedFace s := by
  obtain ⟨z, hz, hpos⟩ := exists_mem_closedFace_pos hs
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ s, 0 < z i + t * w i := (Finset.eventually_all s).2 fun i hi =>
    continuousAt_const.eventually_lt (by fun_prop) (by simpa using hpos i hi)
  obtain ⟨t, ht, ht0⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  exact ⟨z, hz, t, ht0, add_mem_closedFace hz (fun i hi => by simp [hw i hi])
    (by simp [← Finset.mul_sum, hsum]) fun i hi => (ht i hi).le⟩

variable (hΦ : ∀ z, (T.toHomeomorph.symm (ψ z)).1 = Φ z.1)
include hΦ

/-- A simplex that goes linearly to a triangulated space lies in a simplex. -/
theorem exists_mapsTo_closedFace {s : Finset (Fin m)} (hs : s ∈ K.faces) :
    ∃ σ ∈ T.faces, MapsTo Φ (closedFace s) (closedFace σ) := by
  have hpt : ∀ z ∈ closedFace s, Φ z ∈ T.complex.stdRealization := fun z hz =>
    hΦ ⟨z, closedFace_subset_realization K hs hz⟩ ▸ Subtype.prop _
  have hsum : ∀ z k, Φ z k = ∑ i, z i * Φ (Pi.single i 1) k := fun z k => by
    conv_lhs => rw [← Finset.univ_sum_single z]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_eq_mul, ← Pi.smul_apply, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  obtain ⟨z₀, hz₀, hpos⟩ := exists_mem_closedFace_pos (K.isRelLowerSet_faces hs).1
  refine ⟨_, support_mem_faces ⟨Φ z₀, hpt z₀ hz₀⟩, fun z hz =>
    ⟨realization_subset_stdSimplex _ (hpt z hz), fun k hk => ?_⟩⟩
  have hk : Φ z₀ k = 0 := by simpa using hk
  rw [hsum, Finset.sum_eq_zero_iff_of_nonneg] at hk
  · rw [hsum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ s
    · rw [(mul_eq_zero.1 (hk i (Finset.mem_univ i))).resolve_left (hpos i hi).ne', mul_zero]
    · rw [hz.2 i hi, zero_mul]
  · intro i _
    by_cases hi : i ∈ s
    · exact mul_nonneg (hpos i hi).le
        ((realization_subset_stdSimplex _ (hpt _ (single_mem_closedFace hi))).1 k)
    · rw [hz₀.2 i hi, zero_mul]

/-- A linear map of triangulated spaces is injective on the directions of a simplex. -/
theorem eq_zero_of_linear {s : Finset (Fin m)} (hs : s ∈ K.faces) {w : Fin m → ℝ}
    (hw : ∀ i ∉ s, w i = 0) (hsum : ∑ i, w i = 0) (h0 : Φ w = 0) : w = 0 := by
  obtain ⟨z, hz, t, ht, hz'⟩ := exists_add_smul_mem_closedFace (K.isRelLowerSet_faces hs).1 hw hsum
  have h := congrArg Subtype.val <| ψ.injective <| T.toHomeomorph.symm.injective <| Subtype.ext <|
    (hΦ ⟨_, closedFace_subset_realization K hs hz'⟩).trans <|
      (by simp [h0] : Φ (z + t • w) = Φ z).trans
        (hΦ ⟨_, closedFace_subset_realization K hs hz⟩).symm
  simpa [ht] using h

omit hΦ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H X] {r : WithTop ℕ∞} [IsManifold I r X]

/-- **Linear subdivisions of `C^r` triangulations** are of class `C^r`. -/
theorem IsOfClass.ofHomeomorph_of_linear (hT : T.IsOfClass I r)
    (hΦ : ∀ z, (T.toHomeomorph.symm (ψ z)).1 = Φ z.1) :
    (TriangulationB.ofHomeomorph K ψ).IsOfClass I r := by
  refine ⟨hT.1, fun s hs => ?_⟩
  obtain ⟨σ, hσ, hsσ⟩ := exists_mapsTo_closedFace hΦ hs
  obtain ⟨f, hf, hfc, hfi⟩ := hT.2 σ hσ
  refine ⟨f ∘ Φ, fun z hz => ?_, hfc.comp Φ.contMDiff.contMDiffOn hsσ,
    fun z hz L hL w hw hsum hLw => ?_⟩
  · have h := hf (T.toHomeomorph.symm (ψ z)) (hΦ z ▸ hsσ hz)
    rw [hΦ, T.toHomeomorph.apply_symm_apply] at h
    exact h
  · have hf' := ((hfc (Φ z) (hsσ hz)).mdifferentiableWithinAt
      (one_pos.trans_le hT.1).ne').hasMFDerivWithinAt
    have heq := mfderivWithin_eq_on_directions hz hw hsum hL
      (hf'.comp z Φ.hasMFDerivAt.hasMFDerivWithinAt hsσ)
    obtain ⟨y, hy, t, ht, hy'⟩ :=
      exists_add_smul_mem_closedFace (K.isRelLowerSet_faces hs).1 hw hsum
    have hΦw : t • Φ w = Φ (y + t • w) - Φ y := by simp
    refine eq_zero_of_linear hΦ hs hw hsum (hfi _ (hsσ hz) _ hf' (Φ w) (fun k hk => ?_) ?_
      (heq.symm.trans hLw))
    · have h := congrFun hΦw k
      rw [Pi.sub_apply, (hsσ hy').2 k hk, (hsσ hy).2 k hk, sub_zero] at h
      exact (mul_eq_zero.1 h).resolve_left ht
    · have h := congrArg (fun u : Fin T.numVertices → ℝ => ∑ k, u k) hΦw
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, (hsσ hy').1.2, (hsσ hy).1.2, sub_self,
        Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
      exact (mul_eq_zero.1 h).resolve_left ht

end TriangulationB
