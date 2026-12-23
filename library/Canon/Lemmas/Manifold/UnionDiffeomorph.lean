/-
Two orientation-preserving maps with complementary images give a diffeomorphism of the disjoint
union.
-/
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SumElimDiffeomorph

/-!
# Decompositions of oriented manifolds into two parts

Two injective smooth orientation-preserving maps with complementary images give an
orientation-preserving diffeomorphism from the disjoint union of their sources: on a manifold
without boundary by the inverse function theorem, and on a manifold with boundary once the maps
send boundary points to boundary points.

## Main results

* `Manifold.Orientation.exists_diffeomorph_sum`
* `Manifold.Orientation.exists_diffeomorph_sum_halfSpace`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.Orientation

section Boundaryless

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- Two injective orientation-preserving smooth maps into a manifold without boundary, with
complementary images, give an orientation-preserving diffeomorphism of the disjoint union. -/
theorem exists_diffeomorph_sum {o : Orientation I M} {o' : Orientation I M'}
    {oN : Orientation I N} {f : M → N} {g : M' → N} (hf : ContMDiff I I ∞ f)
    (hg : ContMDiff I I ∞ g) (hfi : Injective f) (hgi : Injective g)
    (hfo : o.Preserves oN f) (hgo : o'.Preserves oN g) (h : IsCompl (range f) (range g)) :
    ∃ Φ : (M ⊕ M') ≃ₘ^∞⟮I, I⟯ N, ⇑Φ = Sum.elim f g ∧ (o.sum o').Preserves oN Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_eq_sumElim_iff.2
    ⟨fun x => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        (BoundarylessManifold.isInteriorPoint (I := I)) (.of_forall fun y => hf.contMDiffAt)
        (hfo x).bijective_mfderiv,
      fun x => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        (BoundarylessManifold.isInteriorPoint (I := I)) (.of_forall fun y => hg.contMDiffAt)
        (hgo x).bijective_mfderiv,
      hfi, hgi, h⟩
  exact ⟨Φ, hΦ, (preserves_sum_iff _ _ _ _).2 ⟨by rw [hΦ]; exact hfo, by rw [hΦ]; exact hgo⟩⟩

end Boundaryless

section HalfSpace

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace n) M']
  [IsManifold (𝓡∂ n) ∞ M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]

/-- An orientation-preserving smooth map between manifolds with boundary of one dimension that
sends boundary points to boundary points is a local diffeomorphism. -/
theorem Preserves.isLocalDiffeomorph_halfSpace {o : Orientation (𝓡∂ n) M}
    {oN : Orientation (𝓡∂ n) N} {f : M → N} (hfo : o.Preserves oN f)
    (hf : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ f)
    (hb : ∀ x ∈ (𝓡∂ n).boundary M, f x ∈ (𝓡∂ n).boundary N) :
    IsLocalDiffeomorph (𝓡∂ n) (𝓡∂ n) ∞ f := by
  intro x
  rcases (𝓡∂ n).isInteriorPoint_or_isBoundaryPoint x with hx | -
  · exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx
      (.of_forall fun y => hf.contMDiffAt) (hfo x).bijective_mfderiv
  · exact isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hf (hfo x).bijective_mfderiv
      (.of_forall hb)

/-- Two injective orientation-preserving smooth maps of manifolds with boundary, which send
boundary points to boundary points and have complementary images, give an orientation-preserving
diffeomorphism of the disjoint union. -/
theorem exists_diffeomorph_sum_halfSpace {o : Orientation (𝓡∂ n) M}
    {o' : Orientation (𝓡∂ n) M'} {oN : Orientation (𝓡∂ n) N} {f : M → N} {g : M' → N}
    (hf : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ f) (hg : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ g)
    (hfi : Injective f) (hgi : Injective g) (hfo : o.Preserves oN f) (hgo : o'.Preserves oN g)
    (hfb : ∀ x ∈ (𝓡∂ n).boundary M, f x ∈ (𝓡∂ n).boundary N)
    (hgb : ∀ x ∈ (𝓡∂ n).boundary M', g x ∈ (𝓡∂ n).boundary N)
    (h : IsCompl (range f) (range g)) :
    ∃ Φ : (M ⊕ M') ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ N, ⇑Φ = Sum.elim f g ∧ (o.sum o').Preserves oN Φ := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_eq_sumElim_iff.2
    ⟨hfo.isLocalDiffeomorph_halfSpace hf hfb, hgo.isLocalDiffeomorph_halfSpace hg hgb, hfi, hgi, h⟩
  exact ⟨Φ, hΦ, (preserves_sum_iff _ _ _ _).2 ⟨by rw [hΦ]; exact hfo, by rw [hΦ]; exact hgo⟩⟩

end HalfSpace

end Manifold.Orientation
