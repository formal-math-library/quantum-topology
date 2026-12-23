/-
Subsets of a vector space that are manifolds with boundary.
-/
import Canon.Lemmas.TopManifold.MonotoneSublevel
import Canon.TopManifold.Basic
import Canon.TopManifold.RelativeFundamentalClass

/-!
# Subsets that are manifolds with boundary

A subset of a vector space of dimension `n` in which every point is interior or has a half-space
chart sending it to the bounding hyperplane is a manifold, whose boundary consists of the points
that are not interior.  The local form passes along homeomorphisms and between subsets that
agree near the point.

## Main definitions

* `TopManifold.HasLocalForm n S q`: the local form at a point.

## Main results

* `TopManifold.HasLocalForm.of_eq_near`: the transfer.
* `TopManifold.isTopologicalManifold_of_hasLocalForm`,
  `TopManifold.manifoldBoundary_of_hasLocalForm`: the manifold and its boundary.
-/

open Set Filter Topology Module

namespace TopManifold

variable {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The point is interior to the set or has a half-space chart sending it to the hyperplane. -/
def HasLocalForm (n : ℕ) [NeZero n] (S : Set E) (q : E) : Prop :=
  S ∈ 𝓝 q ∨ ∃ (h : q ∈ S) (Φ : OpenPartialHomeomorph S (EuclideanHalfSpace n)),
    (⟨q, h⟩ : S) ∈ Φ.source ∧ (Φ ⟨q, h⟩).1 0 = 0

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The local form passes to a set which near the point is the image under a homeomorphism. -/
theorem HasLocalForm.of_eq_near {S T : Set E} {q : E} (e : E ≃ₜ E) {U : Set E} (hU : IsOpen U)
    (hqU : e q ∈ U) (hST : ∀ x ∈ U, x ∈ S ↔ e.symm x ∈ T) (hT : HasLocalForm n T q) :
    HasLocalForm n S (e q) := by
  rcases hT with hT | ⟨hqT, Φ, hΦ, h0⟩
  · refine Or.inl (mem_of_superset (inter_mem (hU.mem_nhds hqU)
      (e.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [e.symm_apply_apply]))) ?_)
    rintro x ⟨hxU, hxT⟩
    exact (hST x hxU).2 hxT
  · have hqS : e q ∈ S := (hST _ hqU).2 (by rwa [e.symm_apply_apply])
    let W := {x : T | e x ∈ U}
    have hW : IsOpen W := hU.preimage (e.continuous.comp continuous_subtype_val)
    let j : W → S := fun x => ⟨e x.1, (hST _ x.2).2 (by rw [e.symm_apply_apply]; exact x.1.2)⟩
    have hj : IsOpenEmbedding j := by
      refine ⟨(IsEmbedding.of_comp (by fun_prop) continuous_subtype_val ?_), ?_⟩
      · exact e.isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
      · have : range j = Subtype.val ⁻¹' U := by
          ext x
          refine ⟨?_, fun hx => ?_⟩
          · rintro ⟨y, rfl⟩
            exact y.2
          · exact ⟨⟨⟨e.symm x, (hST _ hx).1 x.2⟩, by simpa [W] using hx⟩, Subtype.ext (by simp [j])⟩
        rw [this]
        exact hU.preimage continuous_subtype_val
    have : Nonempty W := ⟨⟨⟨q, hqT⟩, hqU⟩⟩
    refine Or.inr ⟨hqS, (hj.toOpenPartialHomeomorph _).symm.trans
      ((hW.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans Φ), ?_, ?_⟩
    · have e1 : (hj.toOpenPartialHomeomorph _).symm ⟨e q, hqS⟩ = (⟨⟨q, hqT⟩, hqU⟩ : W) :=
        hj.toOpenPartialHomeomorph_left_inv (x := (⟨⟨q, hqT⟩, hqU⟩ : W))
      simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, e1]
      exact ⟨⟨⟨⟨q, hqT⟩, hqU⟩, mem_univ _, rfl⟩, mem_univ _, hΦ⟩
    · have e1 : (hj.toOpenPartialHomeomorph _).symm ⟨e q, hqS⟩ = (⟨⟨q, hqT⟩, hqU⟩ : W) :=
        hj.toOpenPartialHomeomorph_left_inv (x := (⟨⟨q, hqT⟩, hqU⟩ : W))
      simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply, e1]
      exact h0

/-- A set with the local form at each of its points is a manifold. -/
theorem isTopologicalManifold_of_hasLocalForm (hn : finrank ℝ E = n) {S : Set E}
    (h : ∀ q ∈ S, HasLocalForm n S q) : IsTopologicalManifold n S := by
  have : SecondCountableTopology E := inferInstance
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  rcases h x x.2 with hi | ⟨hx, Φ, hΦ, h0⟩
  · exact Or.inl (exists_chart_of_mem_nhds hn hi)
  · exact Or.inr ⟨inferInstance, Φ, hΦ, h0⟩

/-- The boundary of a set with the local form consists of the points that are not interior. -/
theorem manifoldBoundary_of_hasLocalForm (hn : finrank ℝ E = n) {S : Set E}
    (h : ∀ q ∈ S, HasLocalForm n S q) :
    manifoldBoundary n S = {x : S | S ∉ 𝓝 (x : E)} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  ext x
  refine ⟨fun hx hi => ?_, fun hx => ?_⟩
  · obtain ⟨Ψ, hΨ⟩ := exists_chart_of_mem_nhds hn hi
    exact notMem_boundary_of_mem_source Ψ hΨ hx
  · obtain ⟨hxS, Φ, hΦ, h0⟩ := (h x x.2).resolve_left hx
    exact ⟨Φ, hΦ, h0⟩

end TopManifold
