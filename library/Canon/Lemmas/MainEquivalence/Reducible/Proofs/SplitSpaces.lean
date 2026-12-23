import Canon.Lemmas.MainEquivalence.Families.Proofs.BundleSpaces
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SeenValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordModules
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemSpaces

/-!
# Values of words on bundles and on local systems

The points of a prestack with points of a curve are the products with the tuples of points, and so
are the local systems with points.  So modules with labels that are read on them give values of
words.  The values on half-twisted crystals vanish where the modules vanish.

## Main definitions and results

* `SatakeTheory.MainEquivalence.splitProd`: points of a prestack with points of a curve.
* `SatakeTheory.MainEquivalence.splitSystems`: local systems with points of a curve.
* `SatakeTheory.MainEquivalence.BundleRead.WordModules.vanishingValues_value`: where values vanish.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  MonoidalCategory InfinityCat
open MainEquivalence (LabelWord)
open SatakeTheory.Tori (bundlePart bundleRelabel_bundlePart isIso_lift_bundlePart)

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- **The points of `B` with points of a curve** are products. -/
def splitProd (B : ClassicalPrestack k) : (prodSpaces X B).Splitting B.deRham where
  base _ := bundlePart X B _
  relabel_base _ := bundleRelabel_bundlePart B _
  isIso_lift _ := isIso_lift_bundlePart X B _

/-- **Local systems with points of a curve** are products. -/
def splitSystems (W : Prestack k) : (systemSpaces X W).Splitting (localSystems X W) where
  base _ := prod.fst _ _
  relabel_base q := by
    refine (congrArg (· ≫ prod.fst _ _) (Tori.tupleChange_eq_map X W _)).trans ?_
    exact (prod.map_fst _ _).trans (Category.comp_id _)
  isIso_lift n := by
    have h : prod.lift (prod.fst (localSystems X W) (tuplesDeRham X (ULift.{u} (Fin n))))
        (prod.snd _ _) = 𝟙 _ :=
      prod.hom_ext ((prod.lift_fst _ _).trans (Category.id_comp _).symm)
        ((prod.lift_snd _ _).trans (Category.id_comp _).symm)
    exact h ▸ inferInstanceAs (IsIso (𝟙 _))

end

namespace PointedSpaces.Splitting

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {S : PointedSpaces X}
  {G : Prestack k} (s : S.Splitting G) (x : point k ⟶ schemeDeRham X) (n : ℕ)

theorem atPoint_base : s.atPoint x n ≫ s.base (n + 1) = prod.fst _ _ := by
  have := s.isIso_lift (n + 1)
  rw [atPoint, ofProd, Category.assoc, (IsIso.inv_comp_eq _).2 (prod.lift_fst _ _).symm,
    prod.map_fst, Category.comp_id]

theorem atPoint_tuple : s.atPoint x n ≫ S.tuple (n + 1) = prod.snd _ _ ≫ prependPoint x n := by
  have := s.isIso_lift (n + 1)
  rw [atPoint, ofProd, Category.assoc, (IsIso.inv_comp_eq _).2 (prod.lift_snd _ _).symm,
    prod.map_snd]

end PointedSpaces.Splitting

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {B : ClassicalPrestack k} {L : StackLine B} {𝒴 : Type*} [Category* 𝒴]
  {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}}
  {I : ∀ n, HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) ⥤
    sheafColours ((prodSpaces X (squareRootGerbe L)).space n)}
  {T : BundleRead (prodSpaces X (squareRootGerbe L)) P Z I}
  {𝒱 𝒞 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒞]
  {x : Prestack.point k ⟶ schemeDeRham X} {V : 𝒱} {W' : 𝒞 ⥤ 𝒞}

variable (X) in
/-- The tuples of points have perfect covers. -/
theorem exists_isPerfectCover_pointTuples [Smooth X.hom] [IsProper X.hom] (n : ℕ) :
    ∃ (Y : Prestack k) (c : Y ⟶ pointTuples X n), IsPerfectCover c := by
  have := quasicategory_dgAlgebra k
  obtain ⟨Y, q, h, -⟩ := exists_dualityCover_tuplesDeRham X
    (isCoCartesianFamily_moduleFamilyProj k) (ULift.{u} (Fin n))
  exact ⟨Y, q, h⟩

section

variable (i : ∀ n, I n ≅ halfTwistedProdSheaf L (pointsStack X (ULift.{u} (Fin n))))
  (D : T.WordModules x V W')

include i

/-- **Values vanish** where the modules do. -/
theorem BundleRead.WordModules.vanishingValues_value {U : ObjectProperty B.obj}
    {a : LabelWord x 𝒱} {A : 𝒞} (h : vanishingHalfTwistedProd L U _ ((D.obj a).obj A)) :
    vanishingValues X L U _ (((D.values (splitProd X (squareRootGerbe L))).value a).obj A) :=
  ⟨_, _, prependPoint x a.length, (splitProd X (squareRootGerbe L)).atPoint x a.length, h,
    (splitProd X (squareRootGerbe L)).atPoint_base x _,
      (splitProd X (squareRootGerbe L)).atPoint_tuple x _,
        ⟨(colourPullback ((splitProd X (squareRootGerbe L)).atPoint x a.length)).mapIso
          ((i (a.length + 1)).app ((D.obj a).obj A))⟩⟩

theorem BundleRead.WordModules.vanishingValues_bot (a : LabelWord x 𝒱) (A : 𝒞) :
    vanishingValues X L ⊥ _ (((D.values (splitProd X (squareRootGerbe L))).value a).obj A) :=
  D.vanishingValues_value i fun _ h => h.elim

end

end SatakeTheory.MainEquivalence

end
