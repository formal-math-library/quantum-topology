/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CharacterVariety.QuadraticWord.GluedReduced
import Canon.Lemmas.Surface.BoundaryGluing.Presentation

/-!
# The skein algebra of the group of a surface with glued boundary circles is reduced

Let `P` be a compact orientable surface with boundary and `q` a map of `P` into a Hausdorff space
which folds some of the boundary circles, glues others in pairs and is injective elsewhere
(`Surface.IsCircleGluing`).  The fundamental group of the image of `q` is presented by the word
`Surface.gluingWord` of the handles, the folded circles, the tubes and the free circles
(`Surface.IsCircleGluing.exists_mulEquiv_presentedGroup`), and the skein algebra over `ℂ` of
such a group is reduced (`Surface.isReduced_groupSkeinAlgebra_gluingWord`).

## Main results

* `Surface.IsCircleGluing.isReduced_groupSkeinAlgebra`: the skein algebra over `ℂ` of the
  fundamental group of the image of a gluing of boundary circles is reduced.
-/

open Set Function

namespace Surface

/-- A map which glues boundary circles glues the same circles when it is taken as a map onto its
image. -/
theorem IsCircleGluing.rangeFactorization {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] {a b d : ℕ} {γfold : Fin a → Circle → P}
    {γtube : Fin b → Bool → Circle → P} {γfree : Fin d → Circle → P} {q : P → X}
    (h : IsCircleGluing γfold γtube γfree q) :
    IsCircleGluing γfold γtube γfree (rangeFactorization q) where
  continuous_circle := h.continuous_circle
  injective_circle := h.injective_circle
  not_isPlanarAt := h.not_isPlanarAt
  pairwise_disjoint := h.pairwise_disjoint
  continuous := h.continuous.subtype_mk _
  eq_iff y y' := by
    rw [← h.eq_iff y y']
    exact Subtype.ext_iff

/-- **The skein algebra of the group of a surface with glued boundary circles is reduced.**  Let
`P` be a compact orientable surface of genus `g` with `a + 2 b + d` boundary circles and `q` a
map of `P` into a Hausdorff space which folds `a` of the circles, glues `2 b` of them in pairs
and is injective elsewhere.  The skein algebra over `ℂ` of the fundamental group of the image of
`q` is reduced. -/
theorem IsCircleGluing.isReduced_groupSkeinAlgebra {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [T2Space X] {g a b d : ℕ} (hP : IsOfType P g (a + 2 * b + d) 0)
    {γfold : Fin a → Circle → P} {γtube : Fin b → Bool → Circle → P}
    {γfree : Fin d → Circle → P} {q : P → X} (h : IsCircleGluing γfold γtube γfree q)
    (x : ↥(range q)) :
    IsReduced (CharacterVariety.GroupSkeinAlgebra ℂ (FundamentalGroup ↥(range q) x)) := by
  classical
  obtain ⟨sg, ⟨e⟩⟩ :=
    h.rangeFactorization.exists_mulEquiv_presentedGroup hP rangeFactorization_surjective x
  exact CharacterVariety.GroupSkeinAlgebra.isReduced_of_retract e.toMonoidHom
    e.symm.toMonoidHom (fun y => e.symm_apply_apply y)
    (isReduced_groupSkeinAlgebra_gluingWord _ (isGluingSystem_gluingBlocks g a sg d))

end Surface
