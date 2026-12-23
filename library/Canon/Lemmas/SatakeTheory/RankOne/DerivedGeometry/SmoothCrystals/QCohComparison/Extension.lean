import Canon.Lemmas.InfinityCat.MappingSimplexDescent
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.CocartesianEdges
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.LiftedFamily
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.LiftedRestriction

/-!
# The family of modules of K-flat tuples at dg points of the stacks

Restriction of quasi-coherent sheaves to lifted points being an equivalence, the family of modules
at lifted points descends to a family on the pairs with dg points of the stacks, coCartesian on the
maps of points under a fixed chain, and so restricts on each scheme to a functor to quasi-coherent
sheaves over pointed finite sets.

## Main results

* `DerivedGeometry.exists_qcohFamily`: the family;
* `DerivedGeometry.exists_restriction_to_qcohTensor`: its functors.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- The dg algebras of dg points, naturally in the prestack. -/
def dgPointsAlgebras {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C]
    (G : C ⥤ Prestack k) :
    G ⋙ Prestack.dgPointsFunctor k ⟶ (CategoryTheory.Functor.const C).obj (DGAlgebra k) where
  app c := Prestack.dgPoints.algebra (G.obj c)
  naturality _ _ f := (Prestack.dgPointsMap_algebra (G.map f)).trans (Category.comp_id _).symm

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]
  {T : Type (u + 1)} [Category.{u} T] (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (G : C ⥤ Prestack k)

/-- The families of modules on the pairs: over the algebras and positions, coCartesian on the maps
of points under a fixed chain. -/
abbrev IsPairsFamily (Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k) : Prop :=
  diagramMappingSimplex.IsFamily (operatorToNFin pr) (dgPointsAlgebras G) (𝟙 _)
    (moduleFamilyProj k) (𝟙 (familyPairs pr G : SSet.{u + 1})) Φ

variable {pr G} {Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k}

/-- Such a family lies over the algebras and the positions. -/
theorem IsPairsFamily.comp_proj (hΦ : IsPairsFamily pr G Φ) :
    Φ ≫ moduleFamilyProj k =
      lift ((familyPairs pr G).ι ≫ snd _ _ ≫ Prestack.pointsFamily.algebra G)
        ((familyPairs pr G).ι ≫ fst _ _ ≫ operatorToNFin pr) :=
  hΦ.comp.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- **Such a family restricts to functors to quasi-coherent sheaves**, over pointed finite
sets. -/
theorem exists_restriction_to_qcohTensor (hΦ : IsPairsFamily pr G Φ) (c : C) :
    ∃ Λ : (operatorFibre pr c : SSet.{u + 1}) ⟶ Prestack.QCohTensor (G.obj c),
      MonoidalClosed.uncurry (Λ ≫ (Prestack.QCohTensor (G.obj c)).ι ≫ fst _ _) =
        pairsOver pr G c ≫ Φ ∧
      Λ ≫ Prestack.qcohProj (G.obj c) = (operatorFibre pr c).ι ≫ operatorToNFin pr := by
  refine exists_hom_coCartesianSections (q := moduleFamilyProj k)
    (g := Prestack.dgPoints.algebra (G.obj c) ▷ NFin.{u + 1}) (pairsOver pr G c ≫ Φ)
    ((operatorFibre pr c).ι ≫ operatorToNFin pr) ?_ fun e y => hΦ.edge _ ⟨y.1, rfl⟩
  rw [Category.assoc, hΦ.comp_proj]
  rfl

end

/-- Degenerate edges of a nerve are strongly coCartesian. -/
theorem isStronglyCocartesian_of_degenerate {S T : Type*} [Category* S] [Category* T] (p : T ⥤ S)
    (σ : (nerve T) _⦋1⦌) (h : ∃ s, σ = (nerve T).σ 0 s) :
    p.IsStronglyCocartesian (p.map (show ComposableArrows T 1 from σ).hom)
      (show ComposableArrows T 1 from σ).hom := by
  obtain ⟨s, rfl⟩ := h
  have : IsIso (show ComposableArrows T 1 from (nerve T).σ 0 s).hom :=
    (inferInstance : IsIso ((show ComposableArrows T 0 from s).map (𝟙 (0 : Fin 1))))
  infer_instance

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  (hP : P ≤ qcsSchemes k) (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))
  (D : DiscreteHomotopy k) (F : P.FullSubcategory ⥤ Prestack k)
  (η : P.ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)

/-- The family at lifted points is coCartesian on the maps of points under a fixed chain. -/
theorem liftedPairs.isFamily_family :
    diagramMappingSimplex.IsFamily (operatorToNFin (Scheme.KFlatTuple.proj.{u} (P := P)))
      (liftedPoints.toDgPoints D F η ≫ dgPointsAlgebras F) (𝟙 _) (moduleFamilyProj k)
      (𝟙 (liftedPairs D F η : SSet.{u + 1})) (family hP c D F η) where
  comp := by
    rw [Category.id_comp, ← diagramMappingSimplex.pairsMap_pairsBase]
    refine (family_proj hP c D F η).trans ?_
    exact congrArg (_ ≫ ·) (Category.comp_id _).symm
  edge e he := by
    rw [family, NatTrans.comp_app_apply]
    exact pointPairs.isCoCartesianEdge_family P hP c ((toPointPairs D F η).app _ e)
      (isStronglyCocartesian_of_degenerate _ _ he)

variable {XM : SSet.{u + 1}} {qM : XM ⟶ (animatedAlgebras k : SSet.{u + 1}) ⊗ NFin.{u + 1}}
  {j : moduleFamily k ⟶ XM}

/-- **The family of modules at dg points of the stacks**, extending the one at lifted points. -/
theorem exists_qcohFamily (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hM : IsCoCartesianFibration (moduleFamilyProj k)) (hqM : IsCoCartesianFibration qM)
    (hj : InfinityCat.IsEquivalence j)
    (hw : j ≫ qM = moduleFamilyProj k ≫ toAnimated k ▷ NFin.{u + 1})
    (hdesc : ∀ c : DescentCone k, InfinityCat.IsEquivalence
      (coCartesianSectionsRestrict qM (c.cone.hom ▷ NFin.{u + 1}) c.inclusion.left))
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) :
    ∃ Φ : qcohPairs F ⟶ moduleFamily k, IsPairsFamily Scheme.KFlatTuple.proj F Φ ∧
      AreNaturallyEquivalentOver (moduleFamilyProj k) (liftedPairs.toQCohPairs D F η ≫ Φ)
        (liftedPairs.family hP c D F η) := by
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  obtain ⟨hDG, -, -⟩ := id hT
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have := hM.1
  have h : ∀ X, InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      ((dgPointsAlgebras F).app X ▷ NFin.{u + 1} ≫ 𝟙 _)
      ((liftedPoints.toDgPoints D F η).app X)) := fun X =>
    isEquivalence_restrict_congr (Category.comp_id _).symm rfl
      (liftedPoints.isEquivalence_restrict_toDgPointsAt D F η X hT hM hqM hj hw hdesc (hη X))
  have hfam := liftedPairs.isFamily_family hP c D F η
  exact diagramMappingSimplex.exists_family_descent
    (b := operatorToBase (Scheme.KFlatTuple.proj.{u} (P := P)))
    (ν := operatorToNFin (Scheme.KFlatTuple.proj.{u} (P := P))) (α := dgPointsAlgebras F)
    (χ := 𝟙 _) (liftedPoints.toDgPoints D F η) hM h (liftedPairs.family hP c D F η) hfam

end SatakeTheory.RankOne.DerivedGeometry

end
