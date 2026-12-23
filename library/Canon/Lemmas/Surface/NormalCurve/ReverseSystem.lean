/-
Renumbered and reversed normal curve systems.
-/
import Canon.Lemmas.Surface.NormalCurve.Reverse

/-!
# Reversed normal curve systems

Running a closed curve backwards changes neither the points at which it crosses the edges of an
ideal triangulation nor the pieces into which the edges cut it.  So the curves of a normal curve
system (`Surface.IdealTriangulation.IsNormalSystem`), listed in another order and some of them
run backwards, form a normal curve system.

## Main results

* `Surface.IdealTriangulation.IsEdgeTransverse.comp_mul`: a curve which crosses the edges
  transversally does so when run backwards.
* `Surface.IdealTriangulation.HasNoReturn.comp_mul`: a curve without returning pieces has none
  when run backwards.
* `Surface.IdealTriangulation.IsNormalSystem.comp_equiv_mul`: renumbering the curves of a normal
  curve system and reversing some of them gives a normal curve system.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F E : Type*}
  {lam : IdealTriangulation S F E}

/-- A curve which crosses the edges of an ideal triangulation transversally does so when it is
run forwards or backwards: the derivative of a local equation of the edge along the curve
changes its sign with the direction. -/
theorem IsEdgeTransverse.comp_mul {γ : ℝ → S} (h : lam.IsEdgeTransverse γ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) : lam.IsEdgeTransverse fun s => γ (ε * s) := by
  intro t e ht
  obtain ⟨W, hW, φ, hφ, hc, d, hd, hderiv⟩ := h (ε * t) e ht
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have h1 : HasDerivAt (fun s : ℝ => ε * s) ε t := by
    simpa using (hasDerivAt_id t).const_mul ε
  exact ⟨W, hW, φ, hφ, hc, d * ε, mul_ne_zero hd hε0, hderiv.comp t h1⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- A curve without returning pieces has none when it is run forwards or backwards: a piece of
the reversed curve which returns to its side is a piece of the curve, run backwards, which
returns to its side. -/
theorem HasNoReturn.comp_mul {γ : ℝ → S} (h : lam.HasNoReturn γ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) : lam.HasNoReturn fun s => γ (ε * s) := by
  rcases hε with rfl | rfl
  · simpa only [one_mul] using h
  · intro f k y t₁ t₂ ht hy hlift hpos h1 h2
    refine h f k (fun s => y (-s)) (-t₂) (-t₁) (by linarith) ?_ (fun s hs => ?_)
      (fun s hs => ?_) (by simpa using h2) (by simpa using h1)
    · exact hy.comp continuous_neg.continuousOn fun s hs =>
        ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · obtain ⟨hmem, heq⟩ := hlift (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      refine ⟨hmem, heq.trans ?_⟩
      change γ (-1 * -s) = γ s
      rw [neg_one_mul, neg_neg]
    · exact hpos (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- Renumbering the curves of a normal curve system and reversing some of them gives a normal
curve system. -/
theorem IsNormalSystem.comp_equiv_mul {n n' : ℕ} {γ' : Fin n' → ℝ → S}
    (hγ' : lam.IsNormalSystem γ') (σ : Fin n ≃ Fin n') {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) : lam.IsNormalSystem fun i s => γ' (σ i) (ε i * s) where
  toIsCurveSystem := (hγ'.toIsCurveSystem.comp_equiv_mul σ hε).1
  exists_mem_edgeSet i := by
    obtain ⟨t, e, ht⟩ := hγ'.exists_mem_edgeSet (σ i)
    refine ⟨ε i * t, e, ?_⟩
    have h1 : ε i * (ε i * t) = t := by
      rcases hε i with h | h <;> rw [h] <;> ring
    change γ' (σ i) (ε i * (ε i * t)) ∈ lam.edgeSet e
    rwa [h1]
  isEdgeTransverse i := (hγ'.isEdgeTransverse (σ i)).comp_mul (hε i)
  hasNoReturn i := (hγ'.hasNoReturn (σ i)).comp_mul (hε i)

end IdealTriangulation

end Surface
