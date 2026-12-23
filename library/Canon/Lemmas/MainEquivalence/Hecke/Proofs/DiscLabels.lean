import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourModifications
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.DiscColour
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledDisc
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LocalHecke

/-!
# The labels of the disc of a chain

A chain on a curve by which a Hecke colour acts has a disc at its labels.  The labels of the disc
are those of the chain.

## Main definitions

* `SatakeTheory.MainEquivalence.labelsChainDisc`: the disc of a chain at the labels of its colour.

## Main results

* `SatakeTheory.MainEquivalence.labelPoint_labelsChainDisc`: the labels of the disc.
* `SatakeTheory.MainEquivalence.HasModification.of_hom`: images of two bundles that come from a
  modification come from it, too.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral SSet
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.LocalHecke
open LanglandsStatement.FactorisationOperation (labelMap)

namespace SatakeTheory.MainEquivalence

section Labels

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {n s : ℕ} {e : Fin (n + 1) → Fin s}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- **A chain on the curve maps to the disc of its colour.** -/
theorem exists_crossChain_labelsDiscPoint (c : (labelsActionFibre L e).obj) :
    ∃ f : CrossChain c.1.chain
        ((labelsDiscPoint hG n s).obj ((labelsChainColour hG e).obj c)).colourChain,
      HEq f.operation (toColourPart.{u} e) ∧ ∃ h, f.map = eqToHom h := by
  obtain ⟨B, hB, -, f, hf⟩ := exists_crossChain_of_isMapOver (isMapOver_transportHom
    (exists_isHomLift_of_leftFibrations hG) (toColourPart.{u} e)
      ((chainInclusion hG (mapOperation (colourAction.{u + 1} n e))).obj c)) (A := c.1) rfl
  obtain rfl : B = (labelsDiscPoint hG n s).obj ((labelsChainColour hG e).obj c) :=
    Sum.inl.inj (Collage.right.inj (hB.trans
      (colourChainInclusion_obj_labelsDiscPoint hG ((labelsChainColour hG e).obj c)).symm))
  exact ⟨f, hf⟩

/-- The points of a disc to which a chain maps. -/
theorem points_labelMap_eqToHom {B : RootedColourChain.{u, u + 1} k H X}
    (hB : B.operation = labelsColour.{u} n s)
    (a : (curveFibre X (hopfGroup k H) (mapOperation (colourAction.{u + 1} n e))).obj)
    (f : CrossChain a.1 B.colourChain) (hf : HEq f.operation (toColourPart.{u} e))
    (h : B.point.chain.operation = LocalHecke.colourIdentity
      (FactorisationOperad.single.{u + 1} (heckeColour n)) (0 : Fin 1)) (i : Fin (n + 1)) :
    B.point.chain.points (labelMap (eqToHom h) i) =
      testHom f.map ≫ a.1.points (labelAt a (e i)) := by
  obtain ⟨τ, ⟨⟨op, R, p, hp, tor, r, r₁, r₂⟩, ro⟩, e'⟩ := B
  dsimp only at e' hB h f ⊢
  subst e' hB
  have h₁ : ∀ j, labelMap (eqToHom h) j = j := fun j =>
    (congrArg (fun f => labelMap f j) (eqToHom_refl _ h)).trans
      (FactorisationOperation.labelMap_id j)
  refine (congrArg p (h₁ i)).trans
    ((f.points_eq i).trans (congrArg (testHom f.map ≫ a.1.points ·) ?_))
  obtain ⟨o, φ, hpts, res, hnat⟩ := f
  obtain ⟨⟨ρ, R', p', tor', r', r₁', r₂'⟩, hA⟩ := a
  dsimp only at hf hpts ⊢
  clear res hnat hpts
  change ρ = _ at hA
  subst hA
  obtain rfl := eq_of_heq hf
  have key : ∀ {ρ : ModuleOperation.{u + 1}} (i : Fin ρ.tgt.size) (h : ρ = ρ),
      ModuleOperation.labelMap (eqToHom h) i = i := fun i h =>
    congrArg (fun f => ModuleOperation.labelMap f i) (eqToHom_refl _ h)
  exact (congrFun labelMap_toColourPart i).trans
    (key (ρ := mapOperation (colourAction.{u + 1} n e)) (e i) rfl).symm

/-- The disc of a chain at the labels of its colour. -/
abbrev labelsChainDisc (e : Fin (n + 1) → Fin s) : (labelsActionFibre L e).toBasedCategory ⥤ᵇ
    (localFibre hL (FactorisationOperation.identity (heckeColour.{u} n))).toBasedCategory :=
  (labelsChainColour hG e).comp (labelsDiscChain hL hG n s)

/-- **The labels of the disc of a chain** are those at which its colour acts. -/
theorem labelPoint_labelsChainDisc (c : (labelsActionFibre L e).obj) (i : Fin (n + 1)) :
    ∃ h, labelPoint hL i ((labelsChainDisc hL hG e).obj c) =
      testHom (eqToHom h) ≫ ((labelsModification L e).obj c).points ⟨i⟩ := by
  obtain ⟨f, hf, h, hf'⟩ := exists_crossChain_labelsDiscPoint hG c
  refine ⟨h, (points_labelMap_eqToHom (labelsDiscPoint_obj_operation hG _)
    ((forgetCurveRoots L _).obj c) f hf _ i).trans ?_⟩
  rw [hf']
  rfl

end Labels

section Modifications

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsProper X.hom]
  {I I' : Type u} [Fintype I] [Fintype I']

/-- Images of two bundles that come from a modification come from it, too. -/
theorem HasModification.of_hom {C C' : HeckePoint X G I} (m : C ⟶ C') {P : BunPoint X G}
    {A : CommAlgCat.{u} k} {y : I' → (testScheme P.algebra ⟶ X)} {M : Modification A y P.torsor}
    {φ : A ⟶ C.algebra} (h : HasModification C M φ) :
    HasModification C' M (φ ≫ HeckePoint.Hom.map m) := by
  obtain ⟨p, t, w, hp, ht⟩ := h
  have e {B B' B'' : CommAlgCat.{u} k} (f : B ⟶ B') (g : B' ⟶ B'') :
      (X ◁ testHom g) ≫ (X ◁ testHom f) = X ◁ testHom (f ≫ g) := by
    rw [PuncturedDiscData.testHom_comp, MonoidalCategory.whiskerLeft_comp]
  refine ⟨(HeckePoint.Hom.source m).compOver p (e _ _),
    (HeckePoint.Hom.target m).compOver t (e _ _),
    ((HeckePoint.Hom.source m).restrict (graphsComplementMap _ C.points C'.points
      (HeckePoint.Hom.points_eq m)) (graphsComplementMap_ι _ C.points C'.points
        (HeckePoint.Hom.points_eq m))).hom ≫ w, ?_, ?_⟩
  · rw [Category.assoc, hp, MapOver.restrict_hom_fst_assoc]
    rfl
  · have h := HeckePoint.Hom.modification_comm m
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ht).trans ((reassoc_of% h) t.hom).symm)

end Modifications

end SatakeTheory.MainEquivalence

end
