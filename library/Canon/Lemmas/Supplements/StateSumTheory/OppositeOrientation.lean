/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.StateSumTheory
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Surfaces
import Canon.Lemmas.FurtherTheory.DefectTQFT.GradedColours
import Canon.Lemmas.Manifold.SignatureNeg

/-!
# The state sum theory and the opposite orientation

The state sum of a triangulated cobordism `W` with the orientation of Turaev and Virelizier is that
of `-W` with the orientation of Balsam and Kirillov.  So a state sum theory in the sense of
`DefectTQFT.IsStateSumTheory` gives `-W` the state sum of `W` in the sense of Turaev and Virelizier.

## Main definitions

* `Supplements.StateSumTheory.opposite`: the cobordism `-W` from `-M` to `-N`.
* `Supplements.StateSumTheory.oppositeTriangulation`: a triangulation of `W` as one of `-W`.
* `Supplements.StateSumTheory.positiveStateSum`: the state sum with the orientation of Turaev and
  Virelizier, between the colourings of the bases.

## Main results

* `Supplements.StateSumTheory.τ_opposite`: the map of `-W` is the state sum of `W` with the
  orientation of Turaev and Virelizier, in the coordinates of the definition of the theory.
* `Supplements.StateSumTheory.value_opposite`: the value of `-W` for a closed manifold `W`.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT
open scoped Manifold

universe u w w' v' v₁ u₁

noncomputable section

namespace Supplements.StateSumTheory

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The cobordism `-W` from `-M` to `-N`, for a cobordism `W` from `M` to `N`: all orientations are
reversed, the map to the target and the base points stay. -/
abbrev opposite {n : ℕ} (W : XCobordism.{u} X x n) : XCobordism.{u} X x n where
  W := W.W
  orientation := W.orientation.reverse
  base₀ := { W.base₀ with orientation := W.base₀.orientation.reverse }
  base₁ := { W.base₁ with orientation := W.base₁.orientation.reverse }
  incl₀ := W.incl₀
  incl₁ := W.incl₁
  isClosedEmbedding₀ := W.isClosedEmbedding₀
  isClosedEmbedding₁ := W.isClosedEmbedding₁
  contMDiff₀ := W.contMDiff₀
  contMDiff₁ := W.contMDiff₁
  disjoint_range := W.disjoint_range
  range_union := W.range_union
  orientation₀ m := by
    simpa only [ManifoldOrientation.reverse, neg_mul_neg] using W.orientation₀ m
  orientation₁ m := by
    simpa only [ManifoldOrientation.reverse, neg_mul_neg] using W.orientation₁ m
  charMap := W.charMap
  charMap_basepoint₀ := W.charMap_basepoint₀
  charMap_basepoint₁ := W.charMap_basepoint₁

variable {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M}
  {T₁ : TriangulationB W.xBase₁.M}

/-- A triangulation of `W`, as a triangulation of `-W`: the signs of the tetrahedra change. -/
abbrev oppositeTriangulation (F : CobordismTriangulation W T₀ T₁) :
    CobordismTriangulation (opposite W) T₀ T₁ where
  T := F.T
  sign t := -F.sign t
  isFundamentalCycle := by
    have h : (F.T.signedChain fun t => -F.sign t) = -F.T.signedChain F.sign := by
      simp only [TriangulationB.signedChain, Units.val_neg, Finsupp.single_neg,
        Finset.sum_neg_distrib]
    rw [h, ManifoldOrientation.toOrientation_reverse]
    exact F.isFundamentalCycle.neg_orientation
  ι₀ := F.ι₀
  ι₁ := F.ι₁
  isSubtriangulation₀ := F.isSubtriangulation₀
  isSubtriangulation₁ := F.isSubtriangulation₁

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {G : Type w'} [Group G]

variable {n : G → ℕ} {S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}} {γ : Grading G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {H : HQFT.{u} X x 2 k}

variable (S φ) in
/-- The state sum of a triangulated cobordism `W` in which the tetrahedra that are positive in `W`
are the positive ones of the model, which is the orientation of Turaev and Virelizier; `α₀` and `α₁`
are the labels of the bases. -/
abbrev positiveStateSum (F : CobordismTriangulation W T₀ T₁)
    (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x)
    (α₀ : T₀.complex.toPreAbstractSimplicialComplex.OrdEdge → G)
    (α₁ : T₁.complex.toPreAbstractSimplicialComplex.OrdEdge → G) :
    Matrix (GradedColouring S T₁ α₁) (GradedColouring S T₀ α₀) k :=
  orientedGradedStateSum S F.T (fun t => -F.sign t)
    (edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap ε)
    T₀.complex.toPreAbstractSimplicialComplex α₀ F.ι₀
    T₁.complex.toPreAbstractSimplicialComplex α₁ F.ι₁

/-- **The map of `-W`.** Let `e` be coordinates of the theory `H` in which the map of a cobordism is
its state sum, as in the definition of a state sum theory.  Then the map of `-W` is the state sum of
`W` with the orientation of Turaev and Virelizier. -/
theorem τ_opposite (e : ∀ (M : XManifold.{u} X x 2) (T : TriangulationB M.M),
      T.IsOfClass (𝓡 2) 1 → ∀ δ : ∀ v, Path (M.charMap (T.vertex v)) x,
        H.space M ≃ₗ[k] stateSpace S φ M T δ)
    (he : ∀ (W : XCobordism.{u} X x 2) (T₀ : TriangulationB W.xBase₀.M)
      (T₁ : TriangulationB W.xBase₁.M) (h₀ : T₀.IsOfClass (𝓡 2) 1) (h₁ : T₁.IsOfClass (𝓡 2) 1)
      (δ₀ : ∀ v, Path (W.xBase₀.charMap (T₀.vertex v)) x)
      (δ₁ : ∀ v, Path (W.xBase₁.charMap (T₁.vertex v)) x)
      (F : CobordismTriangulation W T₀ T₁) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x),
      F.T.IsOfClass (𝓡∂ 3) 1 → PathsExtend F.ι₀ δ₀ ε → PathsExtend F.ι₁ δ₁ ε →
      ∀ y : H.space W.xBase₀,
        (e _ T₁ h₁ δ₁ (H.τ W y)).1 =
          (F.gradedStateSum S φ ε _ _).mulVec (e _ T₀ h₀ δ₀ y).1)
    (h₀ : T₀.IsOfClass (𝓡 2) 1) (h₁ : T₁.IsOfClass (𝓡 2) 1)
    (δ₀ : ∀ v, Path (W.xBase₀.charMap (T₀.vertex v)) x)
    (δ₁ : ∀ v, Path (W.xBase₁.charMap (T₁.vertex v)) x)
    (F : CobordismTriangulation W T₀ T₁) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x)
    (hF : F.T.IsOfClass (𝓡∂ 3) 1) (hδ₀ : PathsExtend F.ι₀ δ₀ ε) (hδ₁ : PathsExtend F.ι₁ δ₁ ε)
    (y : H.space (opposite W).xBase₀) :
    (e (opposite W).xBase₁ T₁ h₁ δ₁ (H.τ (opposite W) y)).1 =
      (positiveStateSum S φ F ε _ _).mulVec (e (opposite W).xBase₀ T₀ h₀ δ₀ y).1 :=
  (he (opposite W) T₀ T₁ h₀ h₁ δ₀ δ₁ (oppositeTriangulation F) ε hF hδ₀ hδ₁ y).trans
    (congrArg (Matrix.mulVec · _) (FurtherTheory.gradedStateSum_eq_orientedGradedStateSum
      (oppositeTriangulation F) S φ ε _ _))

/-- Between empty surfaces the state sum is one number, whatever the labels and colourings. -/
theorem positiveStateSum_apply_of_isEmpty (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M)
    (F : CobordismTriangulation W T₀ T₁) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x)
    {α₀ β₀ : T₀.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    {α₁ β₁ : T₁.complex.toPreAbstractSimplicialComplex.OrdEdge → G} (c₁ c₀ d₁ d₀) :
    positiveStateSum S φ F ε α₀ α₁ c₁ c₀ = positiveStateSum S φ F ε β₀ β₁ d₁ d₀ := by
  have e₀ : IsEmpty (Fin T₀.numVertices) := ⟨fun v => h₀.false (T₀.vertex v)⟩
  have e₁ : IsEmpty (Fin T₁.numVertices) := ⟨fun v => h₁.false (T₁.vertex v)⟩
  obtain rfl : α₀ = β₀ := funext fun e => e₀.elim e.1.1
  obtain rfl : α₁ = β₁ := funext fun e => e₁.elim e.1.1
  refine congrArg₂ (positiveStateSum S φ F ε α₀ α₁) ?_ ?_
  · exact Sigma.ext (funext fun e => e₁.elim e.1.1) (Function.hfunext rfl fun t => e₁.elim t.1.1)
  · exact Sigma.ext (funext fun e => e₀.elim e.1.1) (Function.hfunext rfl fun t => e₀.elim t.1.1)

/-- **Closed manifolds.** A state sum theory gives `-W` the state sum of `W` with the orientation of
Turaev and Virelizier, for every triangulation of class `C¹` and all paths at its vertices. -/
theorem value_opposite (h : IsStateSumTheory S γ φ H) (h₀ : IsEmpty W.xBase₀.M)
    (h₁ : IsEmpty W.xBase₁.M) (F : CobordismTriangulation W T₀ T₁)
    (hF : F.T.IsOfClass (𝓡∂ 3) 1) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x) (α₀ α₁) (d₁ d₀) :
    H.unitIso (opposite W).xBase₁ h₁
        (H.τ (opposite W) ((H.unitIso (opposite W).xBase₀ h₀).symm 1)) =
      positiveStateSum S φ F ε α₀ α₁ d₁ d₀ := by
  obtain ⟨-, -, -, -, e, -, -, hE, hτ⟩ := h
  have e₀ : IsEmpty (Fin T₀.numVertices) := ⟨fun v => h₀.false (T₀.vertex v)⟩
  have e₁ : IsEmpty (Fin T₁.numVertices) := ⟨fun v => h₁.false (T₁.vertex v)⟩
  have hC : ∀ {M : XManifold.{u} X x 2} (_ : IsEmpty M.M) (T : TriangulationB M.M),
      T.IsOfClass (𝓡 2) 1 := fun hM T =>
    ⟨le_rfl, fun _ hs => (hM.false (T.vertex (T.nonempty_of_mem _ hs).choose)).elim⟩
  let δ₀ : ∀ v, Path (W.xBase₀.charMap (T₀.vertex v)) x := isEmptyElim
  let δ₁ : ∀ v, Path (W.xBase₁.charMap (T₁.vertex v)) x := isEmptyElim
  let c₀ : GradedColouring S T₀ (edgeLabel (φ : FundamentalGroup.Concat X x →* G) T₀ _ δ₀) :=
    ⟨fun e => e₀.elim e.1.1, fun t => e₀.elim t.1.1⟩
  have : Subsingleton (GradedColouring S T₀
      (edgeLabel (φ : FundamentalGroup.Concat X x →* G) T₀ _ δ₀)) := ⟨fun _ _ =>
    Sigma.ext (funext fun e => e₀.elim e.1.1) (Function.hfunext rfl fun t => e₀.elim t.1.1)⟩
  let c₁ : GradedColouring S T₁ (edgeLabel (φ : FundamentalGroup.Concat X x →* G) T₁ _ δ₁) :=
    ⟨fun e => e₁.elim e.1.1, fun t => e₁.elim t.1.1⟩
  have key := congrFun (τ_opposite e hτ (hC h₀ T₀) (hC h₁ T₁) δ₀ δ₁ F ε hF e₀.elim e₁.elim
    ((H.unitIso (opposite W).xBase₀ h₀).symm 1)) c₁
  refine (hE (opposite W).xBase₁ T₁ (hC h₁ T₁) δ₁ h₁ _ c₁).symm.trans (key.trans ?_)
  refine (Fintype.sum_subsingleton _ c₀).trans ?_
  rw [hE (opposite W).xBase₀ T₀ (hC h₀ T₀) δ₀ h₀ _ c₀, LinearEquiv.apply_symm_apply, mul_one]
  exact positiveStateSum_apply_of_isEmpty h₀ h₁ F ε c₁ c₀ d₁ d₀

end Supplements.StateSumTheory

end
