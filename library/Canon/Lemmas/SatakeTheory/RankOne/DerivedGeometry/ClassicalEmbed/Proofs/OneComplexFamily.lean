import Canon.Lemmas.InfinityCat.BaseChangeAdjoints
import Canon.Lemmas.InfinityCat.Stable.StableIso
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Proofs.DerivedColimits
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Proofs.StableDerived

/-!
# The family of derived categories over schemes, at one point

The base change of a family of derived categories of quasi-coherent sheaves along the inclusion of
schemes as the members with one point is a family over schemes whose fibres are the derived
categories; they are stable and cocomplete, and every transport is a left adjoint.

## Main definitions and results

* `AlgebraicGeometry.Scheme.operatorBase.atOne`: the inclusion of schemes at one point.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.isStableCategory_fibre_atOne`,
  `hasColimitsOfShape_fibre_atOne`, `exists_adjunction_fibre_atOne`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open SatakeTheory.RankOne _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- Schemes as the members of the base with one point. -/
def operatorBase.atOne (P : ObjectProperty (Over S)) :
    nerve P.FullSubcategoryᵒᵖ ⟶ operatorBase P :=
  nerveMap (Functor.prod' (𝟭 _) ((Functor.const _).obj (FinPtd.of 1)))

/-- A scheme goes to its vertex with one point. -/
theorem operatorBase.atOne_app_vertex {P : ObjectProperty (Over S)} (X : P.FullSubcategory) :
    (operatorBase.atOne P).app (op ⦋0⦌) (nerveEquiv.symm (op X)) = operatorBase.pt X 1 :=
  ComposableArrows.ext₀ rfl

/-- A morphism of schemes goes to its edge with the identity of one point. -/
theorem operatorBase.atOne_app_edge {P : ObjectProperty (Over S)} {X Y : P.FullSubcategory}
    (f : Y ⟶ X) :
    (operatorBase.atOne P).app _ (nerve.edgeMk (C := P.FullSubcategoryᵒᵖ) f.op).edge =
      (operatorBase.edge f (𝟙 (FinPtd.of 1))).edge :=
  ComposableArrows.ext₁ rfl rfl (by simp [operatorBase.atOne, operatorBase.edge]; rfl)

variable [S.IsSeparated] [CompactSpace S]
  {E M : SSet.{u + 1}} {L : nerve (KFlatTuple (quasicompactSeparated S)) ⟶ E}
  {q : E ⟶ operatorBase (quasicompactSeparated S)}
  {θ : M ⟶ E} {p : M ⟶ nerve (quasicompactSeparated S).FullSubcategoryᵒᵖ}

omit [CompactSpace S] in
/-- A quasi-compact separated scheme over a separated base is separated. -/
private theorem isSeparated_qcs (X : (quasicompactSeparated S).FullSubcategory) :
    X.obj.left.IsSeparated :=
  have := X.property.2
  isSeparated_left X.obj

omit [S.IsSeparated] in
/-- A quasi-compact separated scheme over a quasi-compact base is quasi-compact. -/
private theorem compactSpace_qcs (X : (quasicompactSeparated S).FullSubcategory) :
    CompactSpace X.obj.left :=
  have := X.property.1
  QuasiCompact.compactSpace_of_compactSpace X.obj.hom

namespace IsDerivedQCohFamily

variable (h : IsDerivedQCohFamily (quasicompactSeparated S) L q)
  (sq : IsPullback θ p q (operatorBase.atOne (quasicompactSeparated S)))

include h sq

/-- The fibres at one point are stable. -/
theorem isStableCategory_fibre_atOne
    (s : (nerve (quasicompactSeparated S).FullSubcategoryᵒᵖ) _⦋0⦌) :
    IsStableCategory (fibre p s : SSet.{u + 1}) := by
  obtain ⟨X, rfl⟩ : ∃ X, nerveEquiv.symm (op X) = s :=
    ⟨(nerveEquiv s).unop, nerveEquiv.symm_apply_apply s⟩
  have := isSeparated_qcs X
  have := compactSpace_qcs X
  refine isStableCategory_of_iso (fibreIsoOfIsPullback sq _).symm ?_
  rw [operatorBase.atOne_app_vertex]
  exact isStableCategory_derivedQCoh h X

/-- The fibres at one point have all small colimits. -/
theorem hasColimitsOfShape_fibre_atOne
    (s : (nerve (quasicompactSeparated S).FullSubcategoryᵒᵖ) _⦋0⦌) {K : SSet.{u + 1}}
    (hK : ∀ n, Small.{u} (K.obj n)) :
    HasColimitsOfShape K (fibre p s : SSet.{u + 1}) := by
  obtain ⟨X, rfl⟩ : ∃ X, nerveEquiv.symm (op X) = s :=
    ⟨(nerveEquiv s).unop, nerveEquiv.symm_apply_apply s⟩
  have := isSeparated_qcs X
  have := compactSpace_qcs X
  refine HasColimitsOfShape.of_iso (fibreIsoOfIsPullback sq _).symm ?_
  rw [operatorBase.atOne_app_vertex]
  exact h.hasColimitsOfShape_derivedQCoh X hK

/-- **The transports at one point are left adjoints.** -/
theorem exists_adjunction_fibre_atOne [InnerFibration q] [InnerFibration p]
    (hq : IsCoCartesianFibration q)
    {s t : (nerve (quasicompactSeparated S).FullSubcategoryᵒᵖ) _⦋0⦌} (f : SSet.Edge s t) :
    ∃ (T : (⟨(fibre p s : SSet.{u + 1}), quasicategory_fibre p _⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨(fibre p t : SSet.{u + 1}), quasicategory_fibre p _⟩)
      (R : (⟨(fibre p t : SSet.{u + 1}), quasicategory_fibre p _⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨(fibre p s : SSet.{u + 1}), quasicategory_fibre p _⟩),
      IsAssociatedFunctor p f T.hom ∧ Nonempty (InfinityCat.Adjunction T R) := by
  obtain ⟨a, rfl⟩ : ∃ a, nerveEquiv.symm a = s := ⟨_, nerveEquiv.symm_apply_apply s⟩
  obtain ⟨b, rfl⟩ : ∃ b, nerveEquiv.symm b = t := ⟨_, nerveEquiv.symm_apply_apply t⟩
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective f
  obtain ⟨F, R, hF, ⟨adj⟩⟩ := h.exists_derivedPullback_adjunction hq g.unop
  obtain ⟨T', R', adj', hT', -, -⟩ := exists_adjunction_of_isPullback sq (nerve.edgeMk g)
    (T := F) (R := R) adj (by
      have e : (nerve.edgeMk g).map (operatorBase.atOne (quasicompactSeparated S)) =
          operatorBase.edge g.unop (𝟙 (FinPtd.of 1)) :=
        SSet.Edge.ext (operatorBase.atOne_app_edge g.unop)
      exact e ▸ hF)
  exact ⟨T', R', hT', ⟨adj'⟩⟩

end IsDerivedQCohFamily

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
