import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.MainEquivalence.Families.Proofs.ColourPoints
import Canon.Lemmas.MainEquivalence.Families.PulledReadings
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.LevelSelections

/-!
# Colours of sheaves on automorphic spaces, read on bundles with points

A sheaf on the automorphic spaces of an operator with labels is read as sheaves on bundles with a
root and points of the curve.  The colours of the operator are base colours, so the readings at
their positions are pullbacks of sheaves on the tuples of points: the restrictions of the colours to
trivial modifications.

## Main definitions and results

* `SatakeTheory.MainEquivalence.atLevel_one`: the readings at the second level are components.
* `SatakeTheory.MainEquivalence.coloursOnTuples`: the colours as sheaves on tuples.
* `SatakeTheory.MainEquivalence.atLevel_one_bundleLevels`: they are read as the pullbacks.
-/

universe u w

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat ClassicalLanglands DerivedGeometry LanglandsStatement LanglandsTheory
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre LanglandsSpectral
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (algebraEmbedding algebraPart)

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {B E Z : SSet.{w}} {b : Z ⟶ B} (p : E ⟶ B ⊗ NFin.{w})

/-- Pullback of tuples of sections along an identity. -/
theorem constantPullback_id {g : Z ⟶ Z} (hg : g = 𝟙 Z) (h : g ≫ b = b) :
    constantFamily.pullback b p g h = 𝟙 _ := by
  subst hg
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CorrespondenceSimplex.mk_congr ((congrArg (· ≫ x.2.1) ?_).trans (Category.id_comp _)) _ _
  exact pullback.hom_ext ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
    ((pullback.lift_snd _ _ _).trans ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

end

section

variable {O O' D : Type w} [Category.{0} O] [Category.{0} O'] [Category.{0} D] {C : O ⥤ O'}
  {π : O ⥤ FinPtd.{w}} {π' : O' ⥤ FinPtd.{w}} (κ : PositionEmbedding C π π') {Ψ : D ⥤ O}
  {B E W Z : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {b : Z ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)
  {O₂ : Type w} [Category.{0} O₂] {G : D ⥤ O₂} {π₂ : O₂ ⥤ FinPtd.{w}}
  (ι : PositionEmbedding G (Ψ ⋙ π) π₂)

/-- The readings at the second level are components. -/
theorem atLevel_one (hG : G ⋙ π₂ = (Ψ ⋙ C) ⋙ π')
    (hι : ∀ X, HEq (ι.toFun X) (κ.toFun (Ψ.obj X))) :
    atLevel Ψ ω β p 1 ≫ levelReading ι p a hω hβ =
      pullback.lift (pullback.fst (nerveMap Ψ) (correspondenceFamily.proj ω β p) ≫
          nerveMap (PartTuple.ofEmbedding (κ.comap Ψ))) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans pullback.condition) ≫ componentReading p a hω hβ := by
  have e₁ := positionReading_square (p := p) (Ψ := CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ)
    ι.atLevels (bothPoints_operation _ hω) (bothPoints_base _ hβ) (Prod.sectR 1 D) (a' := a) hω hβ
    (𝟙 Z) (Category.id_comp b) ((Category.id_comp _).symm.trans
      (congrArg (· ≫ a) (MonoidalCategory.whiskerLeft_id _ _).symm))
  have e₂ := selectedReading_square (p := p) (Ψ := wholeOperator Ψ π) (π := π) (partPositions Ψ π)
    (componentPoints_operation a hω) (componentPoints_base a hβ)
    (PartTuple.ofEmbedding (κ.comap Ψ)) (a' := a) hω hβ (𝟙 Z) (Category.id_comp b)
      ((Category.id_comp _).symm.trans
        (congrArg (· ≫ a) (MonoidalCategory.whiskerLeft_id _ _).symm))
  rw [levelReading_eq_positionReading]
  refine e₁.trans (Eq.trans (congrArg (· ≫ _) ?_) e₂.symm)
  have h : Prod.sectR 1 D ⋙ ι.levels = G ⋙ π₂ :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.id_comp _)
  exact positionReading_congr (p := p) (Ψ := Prod.sectR 1 D ⋙ CategoryTheory.Prod.snd (Fin 2) D ⋙ Ψ)
    (π := π) (ι.atLevels.along (Prod.sectR 1 D)) hω hβ
    ((partPositions Ψ π).along (PartTuple.ofEmbedding (κ.comap Ψ))) (h.trans hG) hι

end

section

variable {O D : Type w} [Category.{0} O] [Category.{0} D] {Ψ : D ⥤ O} {π : O ⥤ FinPtd.{w}}
  {B E W Z K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {b : Z ⟶ B} {b' : K ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {a : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W}
  (hω : a ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ : a ≫ β = snd _ _ ≫ b)
  {a' : nerve (Operation (Ψ ⋙ π)) ⊗ K ⟶ W}
  (hω' : a' ≫ ω = fst _ _ ≫ nerveMap (Operation.along Ψ π)) (hβ' : a' ≫ β = snd _ _ ≫ b')
  (f : K ⟶ Z) (hf : f ≫ b = b')

/-- Readings at the points of another space are pullbacks. -/
theorem familyReading_whiskerLeft (h : a' = _ ◁ f ≫ a) :
    familyReading p a' hω' hβ' = familyReading p a hω hβ ≫ constantFamily.pullback b p f hf := by
  refine Eq.trans ?_ (familyReading_square (p := p) hω' hβ' (𝟭 D) (a' := a) hω hβ f hf
    ((congrArg (· ≫ a') (id_whiskerRight _ _)).trans ((Category.id_comp _).trans h)))
  refine (Category.id_comp _).symm.trans (congrArg (· ≫ familyReading p a' hω' hβ') ?_)
  exact pullback.hom_ext (Eq.trans (Category.id_comp _) (pullback.lift_fst _ _ _).symm)
    (Eq.trans (Category.id_comp _) (pullback.lift_snd _ _ _).symm)

omit f hf in
theorem familyReading_congr {a' : nerve (Operation (Ψ ⋙ π)) ⊗ Z ⟶ W} (h : a = a') :
    familyReading p a hω hβ = familyReading p a' (h ▸ hω) (h ▸ hβ) := by
  subst h
  rfl

end

open BaseSlots

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : HopfAlgebra.IsReductive k H) (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (n : ℕ)

/-- Sheaves on automorphic spaces, read on bundles with points, at all positions or at the colours
alone. -/
def bundleLevels : pullback (nerveMap (CategoryTheory.Prod.snd (Fin 2) _ ⋙
      BaseSlots.forget.{u} (Fin n))) (globalProjection χ hχ) ⟶
    constantFamily (Prestack.dgPoints.algebra (rootedTuples L n).deRham) (moduleFamilyProj k) :=
  levelReading (BaseSlots.positions (Fin n)) (moduleFamilyProj k) (BaseSlots.points hH χ hχ n)
    (chainPoints_operation _ (BaseSlots.chains_comp hH χ hχ n))
      (chainPoints_algebra _ (BaseSlots.chains_comp hH χ hχ n))

/-- The colours, restricted to trivial modifications. -/
def coloursOnTuples : pullback (nerveMap (BaseSlots.forget.{u} (Fin (n + 1))))
      (globalProjection χ hχ) ⟶
    pullback (nerveMap (CommonLabels.forget.{u + 1} (Fin (n + 1)))) (tupleFamily.proj X) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (colours (Fin (n + 1))))
    (pullback.snd _ _ ≫ globalHeckeSheaves.keepColours χ hχ ≫ atTrivialModifications X hH) (by
      have h : nerveMap (colours.{u} (Fin (n + 1))) ≫ nerveMap (CommonLabels.forget (Fin (n + 1))) =
        nerveMap (forget.{u} (Fin (n + 1))) ≫ nerveMap algebraPart := rfl
      have h' : globalHeckeSheaves.keepColours χ hχ ≫ atTrivialModifications X hH ≫
          tupleFamily.proj X = globalProjection χ hχ ≫ nerveMap algebraPart :=
        (congrArg (_ ≫ ·) (atTrivialModifications_proj X hH)).trans
          (correspondenceFamily.keep_proj _ _ _ _ _)
      rw [Category.assoc, h, Category.assoc, Category.assoc, h', ← Category.assoc,
        pullback.condition, Category.assoc])

/-- **The colours are read as the pullbacks** of their restrictions to trivial modifications. -/
theorem atLevel_one_bundleLevels :
    atLevel (BaseSlots.forget.{u} (Fin (n + 1))) (globalOperations χ hχ) (pullback.snd _ _)
        (moduleFamilyProj k) 1 ≫ bundleLevels hH χ hχ (n + 1) =
      coloursOnTuples hH χ hχ n ≫ readCrystals X n ≫ constantFamily.pullback
        (Prestack.dgPoints.algebra (tuplesDeRham X (Labels.{u} n))) (moduleFamilyProj k)
          (Prestack.dgPointsMap (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n)))
            (Prestack.dgPointsMap_algebra _) := by
  have h₁ := atLevel_one (p := moduleFamilyProj k) algebraEmbedding.{u + 1}
    (chainPoints_operation (isPullback_globalChains χ hχ) (BaseSlots.chains_comp hH χ hχ (n + 1)))
    (chainPoints_algebra (isPullback_globalChains χ hχ) (BaseSlots.chains_comp hH χ hχ (n + 1)))
    (BaseSlots.positions (Fin (n + 1))) rfl fun _ => HEq.rfl
  have h₂ := keepColours_reading χ hχ
    (chainPoints_operation (isPullback_globalChains χ hχ) (BaseSlots.chains_comp hH χ hχ (n + 1)))
    (chainPoints_algebra (isPullback_globalChains χ hχ) (BaseSlots.chains_comp hH χ hχ (n + 1)))
    (BaseSlots.isKeptPoints_points hH n χ hχ)
  have sqB := familyReading_square (p := moduleFamilyProj k) (tuplePoints_toOperation L hH n)
    (tuplePoints_algebra L hH n) (colours.{u} (Fin (n + 1))) (colourPoints_toOperation L hH n)
    (colourPoints_algebra L hH n) (𝟙 _) (Category.id_comp _)
    ((Category.id_comp _).symm.trans (congrArg (· ≫ BaseSlots.colourPoints L hH n)
      (MonoidalCategory.whiskerLeft_id _ _).symm))
  rw [constantPullback_id (moduleFamilyProj k) rfl, Category.comp_id] at sqB
  have hT := trivialModifications_toAlgebras X hH
  let t := _ ◁ Prestack.dgPointsMap (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n)) ≫
    crystalPoints X n
  have ht : t ≫ pullback.fst _ _ ≫ operationTuples.toOperation X = fst _ _ ≫
      nerveMap (InfinityCat.Operation.along _ FactorisationOperad.toFinPtd) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (crystalPoints_toOperation X n)).trans
      (whiskerLeft_fst_assoc _ _ _))
  have ht' : t ≫ pullback.snd _ _ =
      snd _ _ ≫ Prestack.dgPoints.algebra (rootedTuples L (n + 1)).deRham :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (crystalPoints_algebra X n)).trans
      ((whiskerLeft_snd_assoc _ _ _).trans (congrArg (snd _ _ ≫ ·)
        (Prestack.dgPointsMap_algebra _))))
  have h₃ := familyReading_whiskerLeft (p := moduleFamilyProj k) (crystalPoints_toOperation X n)
    (crystalPoints_algebra X n) ht ht' (Prestack.dgPointsMap (Tori.tuplePart (squareRootGerbe L)
      (Labels.{u} n))) (Prestack.dgPointsMap_algebra _) rfl
  have e : t ≫ dgPointsOverMap (trivialModifications X hH) hT = tuplePoints L hH n :=
    Category.assoc _ _ _
  have h₄ := pullback_familyReading (moduleFamilyProj k) ht ht'
    (dgPointsOverMap (trivialModifications X hH) hT) (by
      rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc,
        trivialModifications_toOperation]) (pullback.lift_snd _ _ _)
      (e ▸ tuplePoints_toOperation L hH n) (e ▸ tuplePoints_algebra L hH n)
  refine h₁.trans (h₂.trans ?_)
  have h₅ := (familyReading_congr (p := moduleFamilyProj k) (e ▸ tuplePoints_toOperation L hH n)
    (e ▸ tuplePoints_algebra L hH n) e).symm.trans (h₄.symm.trans (congrArg (_ ≫ ·) h₃))
  refine (congrArg (_ ≫ ·) (sqB.symm.trans (congrArg (_ ≫ ·) h₅))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ readCrystals X n ≫ constantFamily.pullback _ _ _ _) ?_))
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)))
    exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd_assoc _ _ _ _)).trans ?_)))
    exact (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (pullback.lift_snd _ _ _).symm)

end SatakeTheory.MainEquivalence
