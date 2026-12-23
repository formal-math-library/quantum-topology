/-
A disjoint union of bordisms, bent, as the union of the bent bordisms.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Monoidal
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumSurface

/-!
# Bending a disjoint union

With its incoming end bent to the outgoing side, a disjoint union of bordisms `S` from `M` to `N`
and `S'` from `M'` to `N'` is the disjoint union of `S` and `S'` bent: the surface is the same
and only the components of its boundary are grouped differently.

## Main results

* `ShortProofs.TuraevViro.exists_sum_surface_bendIn`: triangulations of the two bent bordisms
  give one of the bent union, their disjoint union.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

open Function BordismB
open _root_.TuraevViro

variable {M N M' N' : ClosedOrientedManifold 1} (S : BordismB M N) (S' : BordismB M' N')

/-- The collar of the bent union on the components of the first bordism. -/
theorem outCollar_bendIn_sum_left (t : EuclideanHalfSpace 1) (y : N.carrier ⊕ M.carrier) :
    (S.sum S').bendIn.outCollar (t, Sum.map Sum.inl Sum.inl y) =
      Sum.inl (S.bendIn.outCollar (t, y)) := by
  rcases y with y | y <;> rfl

/-- The collar of the bent union on the components of the second bordism. -/
theorem outCollar_bendIn_sum_right (t : EuclideanHalfSpace 1) (y : N'.carrier ⊕ M'.carrier) :
    (S.sum S').bendIn.outCollar (t, Sum.map Sum.inr Sum.inr y) =
      Sum.inr (S'.bendIn.outCollar (t, y)) := by
  rcases y with y | y <;> rfl

/-- The components of the boundary of a bent union are those of the two bent bordisms. -/
theorem surjective_regroup (A B A' B' : Type*) :
    Surjective (Sum.elim (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inr Sum.inr) :
      (A ⊕ B) ⊕ (A' ⊕ B') → (A ⊕ A') ⊕ (B ⊕ B')) := by
  rintro ((y | y) | (y | y))
  exacts [⟨Sum.inl (Sum.inl y), rfl⟩, ⟨Sum.inr (Sum.inl y), rfl⟩, ⟨Sum.inl (Sum.inr y), rfl⟩,
    ⟨Sum.inr (Sum.inr y), rfl⟩]

variable {S S'} {reversed : Bool} {ι ι₁ ι₂ : Type}
  {p : ι → ((N.sum N').sum (M.sum M').reverse).carrier} {p₁ : ι₁ → (N.sum M.reverse).carrier}
  {p₂ : ι₂ → (N'.sum M'.reverse).carrier}

/-- **Triangulations of two bent bordisms give one of their bent disjoint union**, with the
closure by discs the disjoint union of theirs and the vertices merged by given keys. -/
theorem exists_sum_surface_bendIn (T₁ : SurfaceTriangulation reversed S.bendIn p₁)
    (T₂ : SurfaceTriangulation reversed S'.bendIn p₂) {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}
    (hj : Bijective (Sum.elim j₁ j₂)) (hp₁ : ∀ a, p (j₁ a) = Sum.map Sum.inl Sum.inl (p₁ a))
    (hp₂ : ∀ b, p (j₂ b) = Sum.map Sum.inr Sum.inr (p₂ b))
    {κ₁ : Fin T₁.triangulation.numVertices → ℕ} {κ₂ : Fin T₂.triangulation.numVertices → ℕ}
    (hκ₁ : Monotone κ₁) (hκ₂ : Monotone κ₂) :
    ∃ (T : SurfaceTriangulation reversed (S.sum S').bendIn p)
      (i₁ : Fin T₁.triangulation.numVertices → Fin T.triangulation.numVertices)
      (i₂ : Fin T₂.triangulation.numVertices → Fin T.triangulation.numVertices),
      IsSumSurface T T₁ T₂ (Diffeomorph.refl (𝓡∂ 2) (S.carrier ⊕ S'.carrier) ∞) i₁ i₂ j₁ j₂ ∧
        ∀ x y, i₁ x < i₂ y ↔ κ₁ x ≤ κ₂ y :=
  exists_sum_surface (S := (S.sum S').bendIn) T₁ T₂ _
    (fun x => Manifold.Orientation.preservesAt_id _ x) hj
    (fun a => ((congrArg (fun y => (S.sum S').bendIn.outCollar (⟨0, le_rfl⟩, y)) (hp₁ a)).trans
      (outCollar_bendIn_sum_left S S' _ (p₁ a))).symm)
    (fun b => ((congrArg (fun y => (S.sum S').bendIn.outCollar (⟨0, le_rfl⟩, y)) (hp₂ b)).trans
      (outCollar_bendIn_sum_right S S' _ (p₂ b))).symm)
    hκ₁ hκ₂

end ShortProofs.TuraevViro
