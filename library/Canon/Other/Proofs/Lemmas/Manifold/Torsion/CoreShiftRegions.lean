import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreShiftHomotopy
import Canon.Other.Proofs.Lemmas.Topology.PuncturedSegmentRegion

/-!
# The singular field and its collar shift off thin regions round segments

Segments hold the zeros of the singular field of a triangulation and the points of the subcomplex
where it is no positive multiple of the field next to the subcomplex. Then, in arbitrarily thin
disjoint regions round them, compact parts cover them, off which the singular field is homotopic
without zeros to its collar shift.

## Main results

* `Canon.SmoothTriangulation.exists_regions_coreShift`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [IsManifold (𝓡 n) ∞ M] [Nonempty M] [T2Space M] [CompactSpace M]
  {T T' : SmoothTriangulation n M} {F : Fin T'.numVertices → Finset (Fin T.numVertices)}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] in
/-- The singular field is pushed from a subdivision along flags by the rates along the flags. -/
theorem IsFlagSubdivision.stiefelField_eq_pushField (h : T.IsFlagSubdivision T' F) :
    T.stiefelField = T'.pushField (flagField F) := funext fun q => by
  have h0 := (T.mixField_spec T' _ h.exists_linear 1).2.1 q
  rw [h.mixField_eq, one_smul] at h0
  rw [← h0]
  simp

/-- Next to the subcomplex spanned by `C`, for all small widths `e`: if segments in charts hold
the zeros of the singular field and the points of the subcomplex where it is no positive multiple
of `b`, and off them near the subcomplex neighbouring collar fields have no zero on their segments
and, arbitrarily near it away from them, no convex combination of the collar fields vanishes,
then in any neighbourhood of them there are disjoint regions, each with a compact part over its
segment, off which the singular field is homotopic without zeros to its collar shift. -/
theorem exists_regions_coreShift (h : T.IsFlagSubdivision T' F)
    (C : Finset (Fin T.numVertices)) :
    ∃ ε > 0, ∀ e : ℝ, 0 < e → 4 * e ≤ ε → ∀ b R : ∀ q : M, TangentSpace (𝓡 n) q,
      ∀ {ι : Type} [Finite ι] {φ : ι → EuclideanSpace ℝ (Fin n) → M}
        (_ : ∀ j, IsOpenEmbedding (φ j)) (a c : ι → EuclideanSpace ℝ (Fin n)),
      Pairwise (fun i j => Disjoint (φ i '' segment ℝ (a i) (c i))
        (φ j '' segment ℝ (a j) (c j))) →
      let D := Finset.univ.filter fun v => ¬F v ⊆ C
      let H := ⋃ j, φ j '' segment ℝ (a j) (c j)
      (∀ q, T.stiefelField q = 0 → q ∈ H) →
      (∀ q ∉ H, T'.offWeight D q = 0 → ∃ κ : ℝ, 0 < κ ∧ b q = κ • T.stiefelField q) →
      Continuous (fun q : ↥Hᶜ => (⟨q, b q⟩ : TangentBundle (𝓡 n) M)) →
      Continuous (fun q : ↥(Hᶜ ∩ {q | 0 < T'.offWeight D q}) =>
        (⟨q, R q⟩ : TangentBundle (𝓡 n) M)) →
      (∀ q ∉ H, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • b q + s • R q ≠ 0 ∧ (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0) →
      (∀ A : Set M, IsClosed A → A ⊆ Hᶜ → ∃ δ > 0, ∀ q ∈ A, 0 < T'.offWeight D q →
        T'.offWeight D q < δ → ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
          (1 - s) • ((1 - r) • b q + r • R q) + s • T'.pushField (scaleOff D) q ≠ 0) →
      ∀ C' : Set M, IsClosed C' → Disjoint C' H →
        ∃ U K : ι → Set M, (∀ j, IsPuncturedRegion (U j) (K j) ∧ Disjoint (U j) C') ∧
          Pairwise (fun i j => Disjoint (U i) (U j)) ∧
          (∀ j, φ j '' segment ℝ (a j) (c j) ⊆ K j) ∧
          AreHomotopicOn (⋃ j, K j)ᶜ T.stiefelField
            (T'.coreShift D e b R T.stiefelField) := by
  obtain ⟨ε, hε, hseg⟩ := h.exists_segment_scale_mixField_ne_zero C
  refine ⟨ε, hε, fun e he he4 b R {ι} _ {φ} hφ a c hdis => ?_⟩
  intro D H hzero hcore hb hR hpair hbRS C' hC' hC'H
  obtain ⟨U, K, hUK, hU⟩ := exists_isPuncturedRegion_segment_images hφ a c hdis hC'
    fun j => hC'H.mono_right (subset_iUnion (fun j => φ j '' segment ℝ (a j) (c j)) j)
  have hHK : H ⊆ ⋃ j, interior (K j) :=
    iUnion_subset fun j => (hUK j).2.2.trans (subset_iUnion (fun j => interior (K j)) j)
  refine ⟨U, K, fun j => ⟨(hUK j).1, (hUK j).2.1⟩, hU,
    fun j => (hUK j).2.2.trans interior_subset, AreHomotopicOn.mono ?_
      (compl_subset_compl.2 (iUnion_mono fun j => interior_subset (s := K j)))⟩
  set A := (⋃ j, interior (K j))ᶜ
  have hA : IsClosed A := (isOpen_iUnion fun j => isOpen_interior).isClosed_compl
  have hAH : A ⊆ Hᶜ := compl_subset_compl.2 hHK
  rw [h.stiefelField_eq_pushField] at hzero hcore ⊢
  refine areHomotopicOn_coreShift h.isParallel_flagField (continuous_flagField F) he hA
    (hb.comp (continuous_inclusion hAH))
    (hR.comp (continuous_inclusion (inter_subset_inter_left _ hAH)))
    (fun q hq h0 => hAH hq (hzero q h0)) (fun q hq => hcore q (hAH hq))
    (fun q _ h0 h4 s hs => ?_) (fun q hq h0 h4 s hs => (hpair q (hAH hq) h0 h4 s hs).1)
    (fun q hq h0 h4 s hs => (hpair q (hAH hq) h0 h4 s hs).2) (hbRS A hA hAH)
  have := hseg q h0 (h4.trans_le he4) 0 (left_mem_Icc.2 zero_le_one) s hs
  rwa [(T.mixField_spec T' _ h.exists_linear 1).2.1, one_smul,
    h.stiefelField_eq_pushField] at this

end Canon.SmoothTriangulation

end
