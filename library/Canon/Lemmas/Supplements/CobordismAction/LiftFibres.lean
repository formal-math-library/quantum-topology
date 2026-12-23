import Canon.Lemmas.Checks.FunctorSpace.Directions
import Canon.Lemmas.Checks.FunctorSpace.SourceGluing
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.Supplements.CobordismAction.LiftComposition
import Canon.Lemmas.Supplements.CobordismAction.LiftRestriction

/-!
# Spaces of lifts as homotopy fibres

The lifts of a transformation along `p : E ⟶ D` relative to `i : S ⟶ A` are the homotopy fibre of
the map that restricts transformations from `A` to `E` to `S` and composes them with `p`.  This is
natural in `S`, `A` and the transformation.  So the lifts form a Segal space in a direction where
the transformations do.

## Main definitions

* `Supplements.liftsData`, `Supplements.toLiftsData`: what transformations restrict to.
* `Supplements.liftsIso`: the lifts as homotopy fibres.
* `Supplements.liftsData.postcomp`: these data are functorial in `p`.

## Main results

* `Supplements.isSegalSpace_comp_lifts`, `Supplements.isCompleteSegalSpace_comp_lifts`.
* `Supplements.isWeakEquivalence_toUnit_liftSpace`: where `i` is an isomorphism there is one lift.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  Checks.FunctorSpace

noncomputable section

namespace Supplements

section Directions

variable {C : Type*} [Category* C] {F G H : C ⥤ SSet.{u}} (W : SimplexCategoryᵒᵖ ⥤ C) (f : F ⟶ H)
  (g : G ⟶ H)

/-- A homotopy pullback is a Segal space in a direction where the diagrams of the cospan are. -/
theorem isSegalSpace_comp_hoPullbackFunctor (hF : IsSegalSpace (W ⋙ F))
    (hH : IsSegalSpace (W ⋙ H)) (hG : IsSegalSpace (W ⋙ G)) :
    IsSegalSpace (W ⋙ hoPullbackFunctor f g) :=
  isSegalSpace_hoPullbackFunctor (Functor.whiskerLeft W f) (Functor.whiskerLeft W g) hF hH hG

/-- A homotopy pullback is a complete Segal space in a direction where the diagrams of the cospan
are. -/
theorem isCompleteSegalSpace_comp_hoPullbackFunctor (hF : IsCompleteSegalSpace (W ⋙ F))
    (hH : IsCompleteSegalSpace (W ⋙ H)) (hG : IsCompleteSegalSpace (W ⋙ G)) :
    IsCompleteSegalSpace (W ⋙ hoPullbackFunctor f g) :=
  isCompleteSegalSpace_hoPullbackFunctor (Functor.whiskerLeft W f) (Functor.whiskerLeft W g) hF hH
    hG

end Directions

section Space

variable {K : Type} [SmallCategory K] {E D : K ⥤ SSet.{u}} (p : E ⟶ D)
  {S A B S' A' B' : K ⥤ SSet.{u}} {i : S ⟶ A} {i' : S' ⟶ A'} {r : A ⟶ B} {r' : A' ⟶ B'}

/-- The data of a transformation that comes from `z` restrict to those of its restriction. -/
theorem const_liftData_restrict (s : S' ⟶ S) (a : A' ⟶ A) (b : B' ⟶ B) (h : i' ≫ a = s ≫ i)
    (h' : r' ≫ b = a ≫ r) {z : (coherentNat B E) _⦋0⦌} {z' : (coherentNat B' E) _⦋0⦌}
    (hz : (coherentNat.precomp b E).app _ z = z') :
    SSet.const ((coherentNat.precomp r E ≫ liftData p i).app _ z) ≫ liftData.restrict p s a h =
      𝟙 Δ[0] ≫ SSet.const ((coherentNat.precomp r' E ≫ liftData p i').app _ z') := by
  rw [SSet.const_comp, Category.id_comp, ← hz, ← NatTrans.comp_app_apply,
    ← NatTrans.comp_app_apply, Category.assoc, liftData_restrict, ← Category.assoc,
    ← Category.assoc, ← coherentNat.precomp_comp, ← coherentNat.precomp_comp, h']

/-- Relative to all of `A` there is one lift, up to contractible choice. -/
theorem isWeakEquivalence_toUnit_liftSpace [IsIso i] (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) (z : (coherentNat B E) _⦋0⦌) :
    IsWeakEquivalence (toUnit (liftSpace p i r z)) := by
  have kE (F) : SSet.KanComplex (coherentNat F E) := coherentNat.kanComplex_of_kanComplex hE
  have kD (F) : SSet.KanComplex (coherentNat F D) := coherentNat.kanComplex_of_kanComplex hD
  have := kanComplex_stdSimplex_zero.{u}
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  have := kanComplex_hoPullback (coherentNat.postcomp S p) (coherentNat.precomp i D)
  have h₁ : IsWeakEquivalence (liftData p i) := by
    refine (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _
      (isWeakEquivalence_of_isIso (coherentNat.precomp i D))).of_comp_right ?_
    unfold liftData
    rw [hoPullback.lift_fst]
    exact isWeakEquivalence_of_isIso (coherentNat.precomp i E)
  have h₂ := (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence h₁ (SSet.const
    ((coherentNat.precomp r E ≫ liftData p i).app _ z) : Δ[0] ⟶ _)).comp
      (isWeakEquivalence_of_isIso (toUnit (Δ[0] : SSet.{u})))
  rwa [toUnit_unique (_ ≫ toUnit _) (toUnit _)] at h₂

/-- Composition of transformations with a map of their targets. -/
def transformationsMap : transformations E ⟶ transformations D where
  app F := coherentNat.postcomp F.unop p
  naturality _ _ α := coherentNat.precomp_postcomp α.unop p

end Space

section Functors

variable {J K : Type} [SmallCategory J] [SmallCategory K] {E D : K ⥤ SSet.{u}} (p : E ⟶ D)
  {S A B : J ⥤ K ⥤ SSet.{u}} (i : S ⟶ A) (r : A ⟶ B)

/-- What transformations from the values of `A` to `E` restrict to: their restrictions to the values
of `S` and their composites with `p`, with a homotopy where both are defined. -/
def liftsData : Jᵒᵖ ⥤ SSet.{u} :=
  hoPullbackFunctor (Functor.whiskerLeft S.op (transformationsMap p))
    (Functor.whiskerRight (NatTrans.op i) (transformations D))

/-- The restriction of transformations. -/
def toLiftsData : A.op ⋙ transformations E ⟶ liftsData p i where
  app j := liftData p (i.app j.unop)
  naturality _ _ f :=
    (liftData_restrict p (S.map f.unop) (A.map f.unop) (i.naturality f.unop).symm).symm

/-- The restrictions of the transformations that come from `B`. -/
def liftsPoint : (Functor.const _).obj Δ[0] ⟶
    CategoryOfElements.π (transformationVertices E B) ⋙ liftsData p i where
  app x := SSet.const ((coherentNat.precomp (r.app x.1.unop) E ≫
    liftData p (i.app x.1.unop)).app _ x.2)
  naturality _ _ f := (const_liftData_restrict p (S.map f.1.unop) (A.map f.1.unop)
    (B.map f.1.unop) (i.naturality _).symm (r.naturality _).symm f.2).symm

/-- The lifts are the homotopy fibres of the restriction. -/
def liftsIso : hoPullbackFunctor (Functor.whiskerLeft (CategoryOfElements.π _) (toLiftsData p i))
    (liftsPoint p i r) ≅ lifts p i r :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

variable (Z : SimplexCategoryᵒᵖ ⥤ (transformationVertices E B).Elements)

/-- The lifts form a Segal space in a direction where the transformations and their data do. -/
theorem isSegalSpace_comp_lifts
    (hE : IsSegalSpace ((Z ⋙ CategoryOfElements.π _) ⋙ A.op ⋙ transformations E))
    (h : IsSegalSpace ((Z ⋙ CategoryOfElements.π _) ⋙ liftsData p i)) :
    IsSegalSpace (Z ⋙ lifts p i r) :=
  have := kanComplex_stdSimplex_zero.{u}
  .of_iso (Functor.isoWhiskerLeft Z (liftsIso p i r))
    (isSegalSpace_comp_hoPullbackFunctor Z _ _ hE h (isSegalSpace_const Δ[0]))

/-- The lifts form a complete Segal space in a direction where the transformations and their data
do. -/
theorem isCompleteSegalSpace_comp_lifts
    (hE : IsCompleteSegalSpace ((Z ⋙ CategoryOfElements.π _) ⋙ A.op ⋙ transformations E))
    (h : IsCompleteSegalSpace ((Z ⋙ CategoryOfElements.π _) ⋙ liftsData p i)) :
    IsCompleteSegalSpace (Z ⋙ lifts p i r) :=
  .of_iso (Functor.isoWhiskerLeft Z (liftsIso p i r))
    (isCompleteSegalSpace_comp_hoPullbackFunctor Z _ _ hE h
      ((isCompleteSegalSpace_const_iff Δ[0]).2 kanComplex_stdSimplex_zero))

end Functors

section Composition

variable {J K : Type} [SmallCategory J] [SmallCategory K] {E D E' D' : K ⥤ SSet.{u}} {p : E ⟶ D}
  {p' : E' ⟶ D'} (e : E ⟶ E') (d : D ⟶ D') (h : p ≫ d = e ≫ p') {S A : J ⥤ K ⥤ SSet.{u}} (i : S ⟶ A)

/-- The data of transformations, composed with a commutative square. -/
def liftsData.postcomp : liftsData p i ⟶ liftsData p' i where
  app j := liftData.postcomp e d h (i.app j.unop)
  naturality _ _ f := liftData.restrict_postcomp e d h (S.map f.unop) (A.map f.unop)
    (i.naturality f.unop).symm

/-- Taking the data commutes with composition. -/
theorem toLiftsData_postcomp {I : Type*} [Category* I] (U : I ⥤ Jᵒᵖ) :
    Functor.whiskerLeft U (toLiftsData p i) ≫ Functor.whiskerLeft U (liftsData.postcomp e d h i) =
      Functor.whiskerLeft U (Functor.whiskerLeft A.op (transformationsMap e)) ≫
        Functor.whiskerLeft U (toLiftsData p' i) :=
  NatTrans.ext (funext fun j => liftData_postcomp e d h (i.app (U.obj j).unop))

end Composition

end Supplements

end
