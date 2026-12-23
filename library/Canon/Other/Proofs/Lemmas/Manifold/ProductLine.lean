import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# The product of a manifold with a line

The product of a manifold with boundary and the line is a manifold with boundary, with boundary
the product of the boundary and the line.
-/

noncomputable section

namespace Canon

open Set Topology WithLp

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- Appending a coordinate identifies the half-space times the line with the half-space of the
next dimension. -/
def halfSpaceProdLine : EuclideanHalfSpace n × ℝ ≃ₜ EuclideanHalfSpace (n + 1) where
  toFun p := ⟨toLp 2 (Fin.snoc (ofLp p.1.val) p.2), by
    change 0 ≤ Fin.snoc (α := fun _ ↦ ℝ) (ofLp p.1.val) p.2 (Fin.castSucc 0)
    rw [Fin.snoc_castSucc]
    exact p.1.2⟩
  invFun q := (⟨toLp 2 fun i ↦ q.val (Fin.castSucc i), q.2⟩, q.val (Fin.last n))
  left_inv p := by
    refine Prod.ext (Subtype.ext (PiLp.ext fun i ↦ ?_)) ?_ <;> simp
  right_inv q := by
    refine Subtype.ext (PiLp.ext fun i ↦ ?_)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    refine continuous_pi fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using continuous_snd
    · simp only [Fin.snoc_castSucc]
      exact (PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp continuous_fst)
  continuous_invFun := by
    refine ((((PiLp.continuous_toLp 2 _).comp ?_)).subtype_mk _).prodMk ?_
    · exact continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val
    · exact (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val

theorem halfSpaceProdLine_apply_zero (p : EuclideanHalfSpace n × ℝ) :
    (halfSpaceProdLine p).val 0 = p.1.val 0 := by
  change Fin.snoc (α := fun _ ↦ ℝ) (ofLp p.1.val) p.2 (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc]

/-- The chart of the product with the line given by a chart of the factor. -/
def prodLineChart (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) :
    OpenPartialHomeomorph (M × ℝ) (EuclideanHalfSpace (n + 1)) :=
  (e.prod (OpenPartialHomeomorph.refl ℝ)).trans halfSpaceProdLine.toOpenPartialHomeomorph

@[simp]
theorem prodLineChart_source (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) :
    (prodLineChart e).source = e.source ×ˢ univ := by
  simp [prodLineChart]

theorem prodLineChart_apply_zero (e : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    (p : M × ℝ) : (prodLineChart e p).val 0 = (e p.1).val 0 :=
  halfSpaceProdLine_apply_zero (e p.1, p.2)

theorem IsTopologicalManifoldWithBoundary.prod_real
    (h : IsTopologicalManifoldWithBoundary n M) :
    IsTopologicalManifoldWithBoundary (n + 1) (M × ℝ) := by
  have := h.t2Space
  have := h.secondCountable
  refine ⟨inferInstance, inferInstance, fun p ↦ ?_⟩
  obtain ⟨e, he⟩ := h.exists_chart p.1
  exact ⟨prodLineChart e, by simp [he]⟩

/-- The boundary of the product with the line lies over the boundary of the factor. -/
theorem IsTopologicalManifoldWithBoundary.mem_manifoldBoundary_prod_real_iff
    (h : IsTopologicalManifoldWithBoundary n M) {p : M × ℝ} :
    p ∈ manifoldBoundary (n + 1) (M × ℝ) ↔ p.1 ∈ manifoldBoundary n M := by
  obtain ⟨e, he⟩ := h.exists_chart p.1
  rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff (prodLineChart e) (x := p) (by simp [he]),
    mem_manifoldBoundary_halfSpace_iff, prodLineChart_apply_zero,
    OpenPartialHomeomorph.mem_manifoldBoundary_iff e he, mem_manifoldBoundary_halfSpace_iff]

end Canon
