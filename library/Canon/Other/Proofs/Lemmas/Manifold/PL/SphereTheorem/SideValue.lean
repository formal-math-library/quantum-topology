import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Outside

/-!
# Vertices on both sides of a set of lifted tetrahedra

A cut has finitely many lifted vertices with tetrahedra on both sides, none of them over the
outside. Values at the lifted vertices which are near one or zero at the others take a middle value
only where those vertices have at least a quarter of the weight.
-/

open Set Topology Geometry
open scoped Manifold Classical

noncomputable section

namespace Canon.SphereTheorem

variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {p : X → M} {K K₂ : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}
  {A : Set (Finset X)} {f : X → ℝ}

/-- The points which are vertices both of lifted tetrahedra in a set and of others. -/
def mixedVertices (p : X → M) (K : SimplicialComplex ℝ E) (ρ : E → M) (A : Set (Finset X)) :
    Set X :=
  {v | (∃ q ∈ tetrahedra p K ρ, v ∈ q ∧ q ∈ A) ∧ ∃ q ∈ tetrahedra p K ρ, v ∈ q ∧ q ∉ A}

omit [TopologicalSpace M] in
/-- A set and the remaining tetrahedra have the same vertices on both sides. -/
theorem mixedVertices_sdiff :
    mixedVertices p K ρ (tetrahedra p K ρ \ A) = mixedVertices p K ρ A := by
  ext v
  simp only [mixedVertices, mem_ofPred_eq, mem_sdiff]
  constructor <;> rintro ⟨⟨q, hq, hvq, hqA⟩, q', hq', hvq', hq'A⟩
  · exact ⟨⟨q', hq', hvq', by_contra fun h ↦ hq'A ⟨hq', h⟩⟩, q, hq, hvq, hqA.2⟩
  · exact ⟨⟨q', hq', hvq', hq', hq'A⟩, q, hq, hvq, fun h ↦ h.2 hqA⟩

omit [TopologicalSpace M] in
/-- Off the vertices on both sides the tetrahedra at a vertex are on one side. -/
theorem mem_iff_of_notMem_mixedVertices {v : X} (hv : v ∉ mixedVertices p K ρ A) {q q' : Finset X}
    (hq : q ∈ tetrahedra p K ρ) (hq' : q' ∈ tetrahedra p K ρ) (hvq : v ∈ q) (hvq' : v ∈ q') :
    q ∈ A ↔ q' ∈ A :=
  ⟨fun h ↦ by_contra fun h' ↦ hv ⟨⟨q, hq, hvq, h⟩, q', hq', hvq', h'⟩,
    fun h ↦ by_contra fun h' ↦ hv ⟨⟨q', hq', hvq', h⟩, q, hq, hvq, h'⟩⟩

omit [TopologicalSpace M] in
/-- A cut has no vertex on both sides over the outside. -/
theorem IsCut.notMem_mixedVertices (hA : IsCut p K ρ A) {v : X} (hv : p v ∈ outside K ρ) :
    v ∉ mixedVertices p K ρ A :=
  fun ⟨⟨q, hq, hvq, hqA⟩, q', hq', hvq', hq'A⟩ ↦
    hq'A ((hA.mem_iff q hq q' hq' v hvq v hvq' hv (mem_connectedComponentIn hv)).1 hqA)

/-- Values at the lifted vertices telling a set of tetrahedra from the rest: near one at a vertex
with all tetrahedra in the set, near zero at one with none there, exact over the outside. -/
structure IsSideValue (p : X → M) (K : SimplicialComplex ℝ E) (ρ : E → M) (A : Set (Finset X))
    (f : X → ℝ) : Prop where
  mem_Icc : ∀ v, f v ∈ Icc (0 : ℝ) 1
  le_of_mem : ∀ q ∈ tetrahedra p K ρ, q ∈ A → ∀ v ∈ q, v ∉ mixedVertices p K ρ A → 7 / 8 ≤ f v
  le_of_notMem : ∀ q ∈ tetrahedra p K ρ, q ∉ A → ∀ v ∈ q, v ∉ mixedVertices p K ρ A → f v ≤ 1 / 8
  eq_one : ∀ q ∈ tetrahedra p K ρ, q ∈ A → ∀ v ∈ q, p v ∈ outside K ρ → f v = 1
  eq_zero : ∀ q ∈ tetrahedra p K ρ, q ∉ A → ∀ v ∈ q, p v ∈ outside K ρ → f v = 0

omit [TopologicalSpace M] in
/-- The complementary values tell the remaining tetrahedra from the set. -/
theorem IsSideValue.sdiff (hf : IsSideValue p K ρ A f) :
    IsSideValue p K ρ (tetrahedra p K ρ \ A) fun v ↦ 1 - f v := by
  refine ⟨fun v ↦ ?_, fun q hq hqA v hv hvm ↦ ?_, fun q hq hqA v hv hvm ↦ ?_,
    fun q hq hqA v hv hvo ↦ ?_, fun q hq hqA v hv hvo ↦ ?_⟩
  · obtain ⟨h₀, h₁⟩ := hf.mem_Icc v
    constructor <;> linarith
  · rw [mixedVertices_sdiff] at hvm
    linarith [hf.le_of_notMem q hq hqA.2 v hv hvm]
  · rw [mixedVertices_sdiff] at hvm
    linarith [hf.le_of_mem q hq (by_contra fun h ↦ hqA ⟨hq, h⟩) v hv hvm]
  · rw [hf.eq_zero q hq hqA.2 v hv hvo, sub_zero]
  · rw [hf.eq_one q hq (by_contra fun h ↦ hqA ⟨hq, h⟩) v hv hvo, sub_self]

variable [ChartedSpace (EuclideanHalfSpace 3) M]

namespace IsCoveredPolyhedron

variable (h : IsCoveredPolyhedron p K K₂ ρ coord)

include h

/-- A point is in finitely many lifted faces. -/
theorem finite_liftedFaces_mem (v : X) : {a ∈ liftedFaces p K ρ | v ∈ a}.Finite := by
  refine Set.Finite.of_finite_image (f := fun a : Finset X ↦ a.image (coord ∘ p))
    (h.finite_K.subset ?_) fun a ⟨ha, hva⟩ b ⟨hb, hvb⟩ e ↦ ?_
  · rintro _ ⟨a, ⟨ha, -⟩, rfl⟩
    exact h.image_coord_mem ha
  · have hv : {v} ∈ liftedFaces p K ρ :=
      down_closed ha (Finset.singleton_subset_iff.2 hva) (Finset.singleton_nonempty v)
    exact (h.exists_unique_above hv (h.image_coord_mem ha)
      (Finset.image_subset_image (Finset.singleton_subset_iff.2 hva))).unique
      ⟨ha, Finset.singleton_subset_iff.2 hva, rfl⟩ ⟨hb, Finset.singleton_subset_iff.2 hvb, e.symm⟩

variable [FiniteDimensional ℝ E]

/-- A cut has finitely many vertices on both sides: they are on its triangles. -/
theorem finite_mixedVertices (hA : IsCut p K ρ A) : (mixedVertices p K ρ A).Finite := by
  refine (hA.finite.biUnion fun t _ ↦ t.finite_toSet).subset ?_
  rintro v ⟨⟨q, hq, hvq, hqA⟩, q', hq', hvq', hq'A⟩
  by_contra hv
  refine hq'A (h.mem_of_superset_face (a := {v}) (fun r _ r' hr' hvr hvr' hc hrA ↦ ?_)
    (down_closed hq.1 (Finset.singleton_subset_iff.2 hvq) (Finset.singleton_nonempty v)) hq hq'
    (Finset.singleton_subset_iff.2 hvq) (Finset.singleton_subset_iff.2 hvq') hqA)
  by_contra hr'A
  exact hv (mem_iUnion₂.2 ⟨r ∩ r', ⟨hc, r, hrA, r', ⟨hr', hr'A⟩, Finset.inter_subset_left,
    Finset.inter_subset_right⟩, Finset.mem_inter.2 ⟨Finset.singleton_subset_iff.1 hvr,
    Finset.singleton_subset_iff.1 hvr'⟩⟩)

/-- A middle mean value needs a quarter of the weight at vertices on both sides. -/
theorem one_fourth_le_sum_mixedVertices (hf : IsSideValue p K ρ A f) {s : Finset E}
    (hs : s ∈ K.faces) {σ : E → X} (hσ : IsSimplexLift p ρ s σ) {w : E → ℝ}
    (hw : ∀ u ∈ s, 0 ≤ w u) (hw₁ : ∑ u ∈ s, w u = 1)
    (hG : ∑ u ∈ s, w u * f (σ u) ∈ Icc (3 / 8 : ℝ) (5 / 8)) :
    1 / 4 ≤ ∑ u ∈ s with σ u ∈ mixedVertices p K ρ A, w u := by
  obtain ⟨q, hq, hsq⟩ := h.exists_mem_tetrahedra ⟨s, hs, σ, hσ, rfl⟩
  have hsum := Finset.sum_filter_add_sum_filter_not s (fun u ↦ σ u ∈ mixedVertices p K ρ A) w
  have hsum' := Finset.sum_filter_add_sum_filter_not s (fun u ↦ σ u ∈ mixedVertices p K ρ A)
    fun u ↦ w u * f (σ u)
  by_contra! hlt
  have hm₀ : 0 ≤ ∑ u ∈ s with σ u ∈ mixedVertices p K ρ A, w u * f (σ u) :=
    Finset.sum_nonneg fun u hu ↦
      mul_nonneg (hw u (Finset.mem_filter.1 hu).1) (hf.mem_Icc _).1
  have hm₁ : ∑ u ∈ s with σ u ∈ mixedVertices p K ρ A, w u * f (σ u) ≤
      ∑ u ∈ s with σ u ∈ mixedVertices p K ρ A, w u :=
    Finset.sum_le_sum fun u hu ↦
      mul_le_of_le_one_right (hw u (Finset.mem_filter.1 hu).1) (hf.mem_Icc _).2
  obtain ⟨hlo, hhi⟩ := hG
  by_cases hqA : q ∈ A
  · have : 7 / 8 * ∑ u ∈ s with σ u ∉ mixedVertices p K ρ A, w u ≤
        ∑ u ∈ s with σ u ∉ mixedVertices p K ρ A, w u * f (σ u) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      obtain ⟨hu, hum⟩ := Finset.mem_filter.1 hu
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (hf.le_of_mem q hq hqA _ (hsq (Finset.mem_image_of_mem σ hu)) hum) (hw u hu)
    linarith
  · have : ∑ u ∈ s with σ u ∉ mixedVertices p K ρ A, w u * f (σ u) ≤
        1 / 8 * ∑ u ∈ s with σ u ∉ mixedVertices p K ρ A, w u := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      obtain ⟨hu, hum⟩ := Finset.mem_filter.1 hu
      rw [mul_comm (1 / 8 : ℝ)]
      exact mul_le_mul_of_nonneg_left
        (hf.le_of_notMem q hq hqA _ (hsq (Finset.mem_image_of_mem σ hu)) hum) (hw u hu)
    linarith

end IsCoveredPolyhedron

end Canon.SphereTheorem
