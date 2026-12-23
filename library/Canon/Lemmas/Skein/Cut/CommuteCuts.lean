/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Commute
import Canon.Lemmas.Skein.Cut.Pieces
import Canon.Lemmas.Skein.Wall.CutFamily
import Canon.Lemmas.Skein.Wall.WallPresentation
import Canon.Lemmas.Surface.EdgeGluingLifts

/-!
# Cuts of a surface along two disjoint arcs commute

Let `S₁` and `S₂` be obtained from the surface `S` by gluing two pairs of boundary edges, and
`S₁₂` from each of them by gluing the other pair, the two composite projections from `S` to
`S₁₂` being equal.  The surface `S₁₂` then carries two disjoint seams, and it is cut back to `S`
along them in either order.  A stated tangle of `S₁₂` which is vertically transverse to the two
seams at once is cut along the first seam into tangles which are vertically transverse to the
second one, so both composites of splitting homomorphisms send its class to the sum of the
classes of its lifts to `S`.  The union of the two seams is a wall curve of `S₁₂`, and every
class of stated tangles of `S₁₂` has a representative transverse to it
(`Skein.KRel.exists_isWallTransverse_class`); so the two composites of splitting homomorphisms
are equal.

## Main results

* `Skein.IsSplittingHom.lifts_nonempty_and_isVerticallyTransverse`: a tangle transverse to both
  seams has a lift along the second gluing, and its lifts are transverse to the first seam.
* `Skein.IsSplittingHom.comp_eq_comp_of_forall_exists_isWallTransverse`: two cuts commute, if
  the classes of stated tangles have representatives transverse to every wall curve.
* `Skein.IsSplittingHom.comp_eq_comp`: two cuts commute.
-/

open scoped Manifold ContDiff
open Set

universe u

namespace Skein.IsSplittingHom

variable {S S₁ S₁₂ : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₁₂] [ChartedSpace (EuclideanHalfSpace 2) S₁₂]
  [IsManifold (𝓡∂ 2) ∞ S₁₂] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o₁₂ : Manifold.Orientation (𝓡∂ 2) S₁₂}

/-- **The lifts of a tangle transverse to both seams are transverse to the first seam.**  Let
`S₁` be glued from `S` along the edges `a` and `b`, and `S₁₂` from `S₁` along the boundary edges
`A` and `B`.  A stated tangle of `S₁₂` which is vertically transverse to the second seam and to
the image of the first seam at once has a lift to `S₁`, and all its lifts are vertically
transverse to the first seam. -/
theorem lifts_nonempty_and_isVerticallyTransverse {a b : Set S} {p : S → S₁} {A B : Set S₁}
    {q : S₁ → S₁₂} (h : Surface.IsEdgeGluing o o₁ a b p)
    (h' : Surface.IsEdgeGluing o₁ o₁₂ A B q) {T : StatedSurfaceTangle (𝓡∂ 2) S₁₂}
    (hT : T.IsJointlyVerticallyTransverse ![q '' A, q '' (p '' a)]) :
    T.IsVerticallyTransverse (q '' A) ∧ (lifts q T).Nonempty ∧
      ∀ T₁ ∈ lifts q T, T₁.IsVerticallyTransverse (p '' a) := by
  have hT0 : T.IsVerticallyTransverse (q '' A) := hT.isVerticallyTransverse 0
  have := h'.t2Space_source
  refine ⟨hT0, h'.lifts_nonempty hT0, fun T₁ hT₁ => ?_⟩
  have key := (h'.isCutMap.isJointlyVerticallyTransverse_of_eq_preimage (k₀ := 0) rfl hT
    (hT₁.1 ())).isVerticallyTransverse
      ⟨1, h.disjoint_image_image h', h.disjoint_image_image_boundary h'⟩
  rwa [Matrix.cons_val_one, Matrix.cons_val_zero, h.preimage_image_image h'] at key

/-- **Two cuts of a surface commute**, if the classes of stated tangles have transverse
representatives.  Let `S₁` and `S₂` be obtained from `S` by gluing two pairs of boundary edges,
and `S₁₂` from each of them by gluing the other pair, the two composite projections from `S` to
`S₁₂` being equal.  Suppose that every isotopy class of stated tangles of `S₁₂` has a
representative transverse to any given wall curve.  Then the two composites of splitting
homomorphisms from the stated skein algebra of `S₁₂` to that of `S`, through `S₁` and through
`S₂`, are equal. -/
theorem comp_eq_comp_of_forall_exists_isWallTransverse {S₂ : Type u} [TopologicalSpace S₂]
    [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂]
    {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} {R : Type*} [CommRing R] {r : Rˣ}
    {a₁ b₁ a₂ b₂ : Set S} {p₁ : S → S₁} {p₂ : S → S₂} {q₁ : S₁ → S₁₂} {q₂ : S₂ → S₁₂}
    {θ₁ : StatedSkein o₁ R r →ₐ[R] StatedSkein o R r}
    {θ₂ : StatedSkein o₂ R r →ₐ[R] StatedSkein o R r}
    {η₁ : StatedSkein o₁₂ R r →ₐ[R] StatedSkein o₁ R r}
    {η₂ : StatedSkein o₁₂ R r →ₐ[R] StatedSkein o₂ R r}
    (hθ₁ : IsSplittingHom a₁ b₁ p₁ θ₁) (hθ₂ : IsSplittingHom a₂ b₂ p₂ θ₂)
    (hη₁ : IsSplittingHom (p₁ '' a₂) (p₁ '' b₂) q₁ η₁)
    (hη₂ : IsSplittingHom (p₂ '' a₁) (p₂ '' b₁) q₂ η₂) (hq : q₁ ∘ p₁ = q₂ ∘ p₂)
    (hrep : ∀ W : Set S₁₂, IsWallCurve (𝓡∂ 2) W →
      ∀ x : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S₁₂) ℤˣ,
        ∃ T : StatedSurfaceTangle (𝓡∂ 2) S₁₂, T.IsWallTransverse W ∧
          (Quot.mk _ T : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S₁₂) ℤˣ) = x) :
    θ₁.comp η₁ = θ₂.comp η₂ := by
  have h₁ := hθ₁.1
  have h₂ := hθ₂.1
  have h₁₂ := hη₁.1
  have h₂₁ := hη₂.1
  -- the two seams in `S₁₂`
  have e₁ : q₂ '' (p₂ '' a₁) = q₁ '' (p₁ '' a₁) := by rw [← image_comp, ← image_comp, hq]
  have e₂ : q₂ '' (p₂ '' a₂) = q₁ '' (p₁ '' a₂) := by rw [← image_comp, ← image_comp, hq]
  have hcl₁ : IsClosed (q₁ '' (p₁ '' a₁)) := e₁ ▸ h₂₁.isClosed_image
  have hconn₁ : IsPreconnected (q₁ '' (p₁ '' a₁)) := e₁ ▸ h₂₁.isPreconnected_image
  have hwall₁ : IsWallCurve (𝓡∂ 2) (q₁ '' (p₁ '' a₁)) := e₁ ▸ h₂₁.isWallCurve
  set c : Fin 2 → Set S₁₂ := ![q₁ '' (p₁ '' a₂), q₁ '' (p₁ '' a₁)] with hc
  have hcl : ∀ k, IsClosed (c k) := Fin.forall_fin_two.2 ⟨h₁₂.isClosed_image, hcl₁⟩
  have hconn : ∀ k, IsPreconnected (c k) :=
    Fin.forall_fin_two.2 ⟨h₁₂.isPreconnected_image, hconn₁⟩
  have hwall : ∀ k, IsWallCurve (𝓡∂ 2) (c k) := Fin.forall_fin_two.2 ⟨h₁₂.isWallCurve, hwall₁⟩
  have hdis : Pairwise (Function.onFun Disjoint c) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact (h₁.disjoint_image_image h₁₂).symm
    · exact h₁.disjoint_image_image h₁₂
    · exact absurd rfl hij
  refine hθ₁.comp_eq_comp_of_forall hθ₂ hη₁ hη₂ hq
    (fun T => T.IsJointlyVerticallyTransverse c) (fun T => ?_) (fun T hT => ?_) fun T hT => ?_
  · obtain ⟨T', hT', e⟩ := hrep _ (IsWallCurve.iUnion hwall hdis) (Quot.mk _ T)
    exact ⟨T', (StatedTangle.isWallTransverse_iUnion_iff hcl hdis hconn T').1 hT',
      congrArg (fun x => Submodule.Quotient.mk (Finsupp.single x 1)) e⟩
  · exact lifts_nonempty_and_isVerticallyTransverse h₁ h₁₂ hT
  · have hT' : T.IsJointlyVerticallyTransverse ![q₂ '' (p₂ '' a₁), q₂ '' (p₂ '' a₂)] := by
      rw [e₁, e₂]
      refine (StatedTangle.isJointlyVerticallyTransverse_congr ?_).1 hT
      rw [hc]
      ext s
      simp only [mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      tauto
    exact lifts_nonempty_and_isVerticallyTransverse h₂ h₂₁ hT'

/-- **Two cuts of a surface commute.**  Let `S₁` and `S₂` be obtained from `S` by gluing two
pairs of boundary edges, and `S₁₂` from each of them by gluing the other pair, the two composite
projections from `S` to `S₁₂` being equal.  Then the two composites of splitting homomorphisms
from the stated skein algebra of `S₁₂` to that of `S`, through `S₁` and through `S₂`, are
equal. -/
theorem comp_eq_comp {S₂ : Type u} [TopologicalSpace S₂]
    [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂]
    {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} {R : Type*} [CommRing R] {r : Rˣ}
    {a₁ b₁ a₂ b₂ : Set S} {p₁ : S → S₁} {p₂ : S → S₂} {q₁ : S₁ → S₁₂} {q₂ : S₂ → S₁₂}
    {θ₁ : StatedSkein o₁ R r →ₐ[R] StatedSkein o R r}
    {θ₂ : StatedSkein o₂ R r →ₐ[R] StatedSkein o R r}
    {η₁ : StatedSkein o₁₂ R r →ₐ[R] StatedSkein o₁ R r}
    {η₂ : StatedSkein o₁₂ R r →ₐ[R] StatedSkein o₂ R r}
    (hθ₁ : IsSplittingHom a₁ b₁ p₁ θ₁) (hθ₂ : IsSplittingHom a₂ b₂ p₂ θ₂)
    (hη₁ : IsSplittingHom (p₁ '' a₂) (p₁ '' b₂) q₁ η₁)
    (hη₂ : IsSplittingHom (p₂ '' a₁) (p₂ '' b₁) q₂ η₂) (hq : q₁ ∘ p₁ = q₂ ∘ p₂) :
    θ₁.comp η₁ = θ₂.comp η₂ := by
  have := hη₁.1.t2Space
  exact hθ₁.comp_eq_comp_of_forall_exists_isWallTransverse hθ₂ hη₁ hη₂ hq fun W hW x =>
    KRel.exists_isWallTransverse_class (by simp) o₁₂ hW x

end Skein.IsSplittingHom
