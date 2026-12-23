/-
The signatures of glued filled cobordisms compose by Wall's formula.
-/
import Canon.Lemmas.Bordism.P1.ExchangeSignature
import Canon.Lemmas.Bordism.P1.Proofs.ExchangeInvariant
import Canon.Lemmas.FurtherTheory.GraphTheory.Restriction
import Canon.Lemmas.Supplements.FilledBordism.FilledGluing
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.SplitWeight
import Canon.FurtherNotions.AnomalousTheory

/-!
# Composition of the decorated cobordisms of filled cobordisms

If two filled cobordisms are glued, the signature of the result is, by Wall's formula, the weight of
the composite of the two decorated cobordisms.

## Main results

* `Supplements.signature_glued_bounding`: Wall's formula for the gluing.
* `Supplements.IsFilledGluing.isGluing_decorated`: the decorated cobordism of a gluing is the
  composite of those of the pieces.
* `Supplements.exists_isGluing_decorated`: the composite of two of these decorated cobordisms is
  again one.
-/

open BordismB BordismPresentation.Signature FurtherNotions AlgebraicTopology CategoryTheory
  MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

universe w u

namespace Supplements

/-- The surface with the Lagrangian subspace that its filling gives. -/
def FilledSurface.decorated (C : Type w) (N : FilledSurface) : DGGPR.DecoratedSurface C :=
  .ofExtended
    { surface := N.surface
      lagrangian := N.filling.pushLagrangian ⊥
      isLagrangian := isLagrangianB_pushLagrangian_bot N.filling }

/-- The bordism with the signature of the bounding 4-manifold. -/
def FilledCobordism.decorated (C : Type w) [Category.{u} C] [MonoidalCategory C]
    [RightRigidCategory C] {N₀ N₁ : FilledSurface} (W : FilledCobordism N₀ N₁) :
    DGGPR.DecoratedCobordism (N₀.decorated C) (N₁.decorated C) :=
  .plain rfl rfl W.bordism W.existsUnique_isSignature.choose

variable {N₀ N₁ N₂ : FilledSurface}

/-- **Wall's formula** for bounding manifolds of `X ∪ -Y` and `Y ∪ X'` glued along `Y`. -/
theorem signature_glued_bounding {L M N Q : BordismB.ClosedOrientedManifold 2} [IsEmpty L.carrier]
    [IsEmpty N.carrier] [IsEmpty Q.carrier] {X : BordismB L M} {Y : BordismB N M}
    {X' : BordismB M Q} {K : BordismB L N} {K' : BordismB N Q} {a : X.carrier → K.carrier}
    {b : Y.carrier → K.carrier} {b' : Y.carrier → K'.carrier} {a' : X'.carrier → K'.carrier}
    (h : IsGluing X Y.reverse K a b) (h' : IsGluing Y X' K' b' a') {P : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) P] [IsManifold (𝓡∂ (2 + 1)) ∞ P]
    {o : Manifold.Orientation (𝓡∂ (2 + 1)) P} {A : Bounding (𝓡∂ (2 + 1)) K.carrier K.orientation}
    {B : Bounding (𝓡∂ (2 + 1)) K'.carrier K'.orientation} {Z : Bounding (𝓡∂ (2 + 1)) P o}
    {k : A.carrier → Z.carrier} {k' : B.carrier → Z.carrier}
    (hk : IsPieceGluing ((𝓡∂ 1).prod (𝓡∂ (2 + 1))) (𝓡∂ (2 + 1)) (A.collar ∘ Prod.map id b)
      (B.collar ∘ Prod.map id b') A.orientation B.orientation Z.orientation k k')
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.carrier ℝ 1)}
    (hβ : M.IsCupPairing (p := 1) (q := 1) ℝ β)
    (L₁ : Submodule ℝ (singularCohomologyB ℝ L.carrier ℝ 1))
    (L₂ : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1))
    (L₃ : Submodule ℝ (singularCohomologyB ℝ Q.carrier ℝ 1)) {s t r : ℤ}
    (hs : Manifold.IsSignature 1 A.orientation s) (ht : Manifold.IsSignature 1 B.orientation t)
    (hr : Manifold.IsSignature 1 Z.orientation r) :
    r = s + t - β.maslovIndexB (X.pushLagrangian L₁) (Y.pushLagrangian L₂)
      (X'.pullLagrangian L₃) := by
  have key : ∀ (o' : Manifold.Orientation (𝓡∂ (2 + 1)) K'.carrier), -K'.reverse.orientation = o' →
      ∀ {B : Bounding (𝓡∂ (2 + 1)) K'.carrier o'} {k' : B.carrier → Z.carrier},
      IsPieceGluing ((𝓡∂ 1).prod (𝓡∂ (2 + 1))) (𝓡∂ (2 + 1)) (A.collar ∘ Prod.map id b)
        (B.collar ∘ Prod.map id b') A.orientation B.orientation Z.orientation k k' →
      Manifold.IsSignature 1 B.orientation t →
      r = s + t + β.maslovIndexB (X.pushLagrangian L₁) (X'.reverse.pushLagrangian L₃)
        (Y.reverse.pullLagrangian L₂) := by
    rintro _ rfl B k' hk ht
    exact h.signature_eq_add_maslovIndexB h'.reverse hk hβ L₁ L₃ L₂ hs ht hr
  have hpush : ∀ {E : BordismB.ClosedOrientedManifold 2} [IsEmpty E.carrier] (W : BordismB E M)
      (L : Submodule ℝ (singularCohomologyB ℝ E.carrier ℝ 1)),
      β.IsLagrangianB (W.pushLagrangian L) := fun {E} _ W L =>
    have ⟨_, hE, hL⟩ := E.isLagrangian_of_isEmpty L
    W.isLagrangianB_pushLagrangian hE hβ hL
  have : FiniteDimensional ℝ (singularCohomologyB ℝ M.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  rw [sub_eq_add_neg]
  exact (key _ (Manifold.Orientation.neg_neg _) hk ht).trans (congrArg (s + t + ·)
    (FieldTheoryResults.RTDefect.maslovIndexB_swap_right hβ.isAlt (hpush X L₁) (hpush Y L₂)
      (hpush X'.reverse L₃)))

/-- **The decorated cobordism of a gluing** is the composite of those of the pieces. -/
theorem IsFilledGluing.isGluing_decorated (C : Type w) [Category.{u} C] [MonoidalCategory C]
    [RightRigidCategory C] {W : FilledCobordism N₀ N₁} {W' : FilledCobordism N₁ N₂}
    {V : FilledCobordism N₀ N₂} {j : W.bordism.carrier → V.bordism.carrier}
    {j' : W'.bordism.carrier → V.bordism.carrier} {k : W.bounding.carrier → V.bounding.carrier}
    {k' : W'.bounding.carrier → V.bounding.carrier} (h : IsFilledGluing W W' V j j' k k') :
    (W.decorated C).IsGluing (W'.decorated C) (V.decorated C) := by
  obtain ⟨β, hβ⟩ := FieldTheoryResults.RTDefect.exists_isCupPairing N₁.surface
  have g := isGluing_glue W'.bordism N₂.filling.reverse
  have hr := signature_glued_bounding
    (isGluing_glue (glue N₀.filling W.bordism) N₁.filling.reverse)
    ((isGluing_glue N₁.filling W'.bordism).assoc g (isGluing_glue _ _)) h.isPieceGluing hβ ⊥ ⊥ ⊥
    W.existsUnique_isSignature.choose_spec.1 W'.existsUnique_isSignature.choose_spec.1
    V.existsUnique_isSignature.choose_spec.1
  rw [(isGluing_glue N₀.filling W.bordism).pushLagrangian_eq, g.pullLagrangian_eq] at hr
  let e : ∀ {N N' : FilledSurface} (U : FilledCobordism N N'), ExtendedBordismB
      (N.decorated C).toExtendedSurface (N'.decorated C).toExtendedSurface := fun U =>
    ⟨U.bordism, U.existsUnique_isSignature.choose⟩
  have hg : (e W).IsGluing (e W') (e V) j j' := ⟨h.isGluing, β, hβ, hr⟩
  exact FurtherTheory.GraphTheory.isGluing_plain rfl rfl rfl hg

/-- **Decorated cobordisms of filled cobordisms compose**: the composite of two of them is again
one. -/
theorem exists_isGluing_decorated (C : Type w) [Category.{u} C] [MonoidalCategory C]
    [RightRigidCategory C] (W : FilledCobordism N₀ N₁) (W' : FilledCobordism N₁ N₂) :
    ∃ V : FilledCobordism N₀ N₂, (W.decorated C).IsGluing (W'.decorated C) (V.decorated C) :=
  have ⟨_, _, _, h⟩ := exists_isFilledGluing W W' (isGluing_glue W.bordism W'.bordism)
  ⟨_, h.isGluing_decorated C⟩

end Supplements
