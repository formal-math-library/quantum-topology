import Canon.Models.OppositeSimplices.Facts

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet.EnrichedOpposite

/-- `N(revᵒᵖ)` is an involution of `N(Δᵒᵖ)`. -/
def DeltaOpRevInvolutive : Prop :=
  deltaOpRev.{u} ≫ deltaOpRev.{u} = 𝟙 deltaOpNerve.{u}

/-- The reversal `([n], σ) ↦ ([n], σ ∘ rev)` of `Δᵒᵖ_S` is an involution. -/
def RevFunctorInvolutive (S : Type u) : Prop :=
  deltaOpOver.revFunctor S ⋙ deltaOpOver.revFunctor S = 𝟭 _

/-- The reversal of `Δᵒᵖ_S` lies over the reversal of `N(Δᵒᵖ)`. -/
def RevFunctorOverRev (S : Type u) : Prop :=
  nerveMap (deltaOpOver.revFunctor S) ≫ deltaOpOver.proj S = deltaOpOver.proj S ≫ deltaOpRev

/-- Reversal carries inert edges of `N(Δᵒᵖ)` to inert edges, and only those. -/
def InertRev : Prop :=
  ∀ e : deltaOpNerve.{u} _⦋1⦌, IsInertDeltaOpEdge (deltaOpRev.app _ e) ↔ IsInertDeltaOpEdge e

/-- An edge of `V⊗` is coCartesian for `p ≫ N(revᵒᵖ)` exactly when it is for `p`. -/
def CocartesianRev {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) : Prop :=
  ∀ e : V _⦋1⦌, IsCocartesianEdge (monoidalRev p) e ↔ IsCocartesianEdge p e

/-- `F` is the involution `(−)○` on all simplices: read in `Fun(Δᵒᵖ_S, V)`, it is precomposition
with the reversal of `Δᵒᵖ_S`. -/
def IsOpMap {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u)
    (F : (categoricalAlgebras p S : SSet.{u}) ⟶
      (categoricalAlgebras (monoidalRev p) S : SSet.{u})) : Prop :=
  F ≫ (categoricalAlgebras (monoidalRev p) S).ι ≫ pullback.fst _ _ =
    (categoricalAlgebras p S).ι ≫ pullback.fst _ _ ≫
      (MonoidalClosed.pre (nerveMap (deltaOpOver.revFunctor S))).app V

/-- The involution exists on all simplices, and only one map answers to it. -/
def OpMapExistsUnique {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) : Prop :=
  ∃! F : (categoricalAlgebras p S : SSet.{u}) ⟶ (categoricalAlgebras (monoidalRev p) S : SSet.{u}),
    IsOpMap p S F

/-- On vertices the involution gives the opposite functor already in the tree. -/
def OpMapOnVertices {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) : Prop :=
  ∀ F, IsOpMap p S F → ∀ C : CategoricalAlgebra p S,
    CategoricalAlgebra.functor (F.app _ C) = C.opFunctor

/-- Applied twice, the involution is the identity, read in `Fun(Δᵒᵖ_S, V)`. -/
def OpMapInvolutive {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) : Prop :=
  ∀ F G, IsOpMap p S F → IsOpMap (monoidalRev p) S G →
    F ≫ G ≫ (categoricalAlgebras (monoidalRev (monoidalRev p)) S).ι ≫ pullback.fst _ _ =
      (categoricalAlgebras p S).ι ≫ pullback.fst _ _

/-- The printed clause `Mor_{C○}(X, Y) ≃ Mor_C(Y, X)`, through the map on all simplices. -/
def OpMapMor {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) : Prop :=
  ∀ F, IsOpMap p S F → ∀ (C : CategoricalAlgebra p S) (x y : S),
    CategoricalAlgebra.mor (F.app _ C) x y = C.mor y x

open SSet.OppositeSimplices

/-- `N(revᵒᵖ)` is an involution of `N(Δᵒᵖ)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §3.1.4, unnumbered.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem deltaOpRevInvolutive : DeltaOpRevInvolutive.{u} := deltaOpRev_comp_self

/-- The reversal of `Δᵒᵖ_S` is an involution.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem revFunctorInvolutive (S : Type u) : RevFunctorInvolutive S :=
  revFunctor_comp_revFunctor S

/-- The reversal of `Δᵒᵖ_S` lies over the reversal of `N(Δᵒᵖ)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem revFunctorOverRev (S : Type u) : RevFunctorOverRev S := deltaOpOver.revFunctor_proj S

/-- Reversal carries inert edges of `N(Δᵒᵖ)` to inert edges, and only those.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem inertRev : InertRev.{u} := isInertDeltaOpEdge_deltaOpRev_iff

/-- An edge is coCartesian for `p ≫ N(revᵒᵖ)` exactly when it is for `p`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem cocartesianRev {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) : CocartesianRev p :=
  isCocartesianEdge_monoidalRev_iff p

/-- The involution reads as precomposition with the reversal of `Δᵒᵖ_S`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem isOpMap_opMap {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) :
    IsOpMap p S (categoricalAlgebras.opMap p S) :=
  opMap_fst p S

/-- The involution exists on all simplices, and only one map answers to it.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem opMapExistsUnique {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) :
    OpMapExistsUnique p S :=
  ⟨categoricalAlgebras.opMap p S, opMap_fst p S, fun F hF => opMap_unique p S F hF⟩

/-- On vertices the involution gives `CategoricalAlgebra.opFunctor`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem opMapOnVertices {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) :
    OpMapOnVertices p S :=
  fun F hF C => by
    rw [opMap_unique p S F hF]
    exact functor_opMap p S C

/-- Applied twice, the involution is the identity, read in `Fun(Δᵒᵖ_S, V)`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem opMapInvolutive {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) :
    OpMapInvolutive p S :=
  fun F G hF hG => by
    rw [opMap_unique p S F hF, opMap_unique (monoidalRev p) S G hG]
    exact opMap_opMap p S

/-- `Mor_{C○}(x, y) = Mor_C(y, x)`, through the map on all simplices.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Notation 2.1.3.
Catalogue: none; auxiliary to ht-con-opposite-enriched-category. -/
theorem opMapMor {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) : OpMapMor p S :=
  fun F hF C x y => by
    rw [opMap_unique p S F hF]
    exact mor_opMap p S C x y

end SSet.EnrichedOpposite
