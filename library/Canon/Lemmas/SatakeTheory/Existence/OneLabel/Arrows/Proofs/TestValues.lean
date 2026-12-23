import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.EvaluatedMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.InertValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.PlacedValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.TestPoints

/-!
# Values on test chains

Evaluations of sheaves on the local Hecke spaces over placed steps on test chains commute with
faces.

## Main definition

* `SatakeTheory.testValues`: the values.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open InfinityCat.Operators (ofSymMon)
open LanglandsTheory.UnitAssociative (spaceOperations spaceAlgebras)
open SatakeTheory.OneLabel
open SatakeTheory.PlacedSteps (toOperad along)

namespace SatakeTheory

/-- Composites of arrows to values of functors do not change with equal functors. -/
theorem exists_comp_eqToHom {𝒞 𝒞' 𝒞'' : Type*} [Category 𝒞] [Category 𝒞'] [Category 𝒞'']
    {S S' : 𝒞' ⥤ 𝒞} (hS : S = S') {T T' : 𝒞'' ⥤ 𝒞'} (hT : T = T') {R R' : 𝒞'' ⥤ 𝒞} (hR : R = R')
    {X : 𝒞} {Y : 𝒞'} {Z : 𝒞''} {f : X ⟶ S.obj Y} {g : Y ⟶ T.obj Z} {h : X ⟶ R.obj Z}
    (e : ∃ p, h = f ≫ S.map g ≫ eqToHom p) :
    ∃ p, h ≫ (eqToHom hR).app Z = (f ≫ (eqToHom hS).app Y) ≫ S'.map (g ≫ (eqToHom hT).app Z) ≫
      eqToHom p := by
  subst hS hT hR
  obtain ⟨p, rfl⟩ := e
  exact ⟨p, by simp⟩

namespace PlacedPoints.Evaluation

open MonoidalCategory in
/-- Restrictions to a face of a face. -/
theorem IsRestriction.exists_hom_app_comp {J J' J'' O : Type w} [Category.{0} J] [Category.{0} J']
    [Category.{0} J''] [Category.{0} O] {D : J ⥤ O} {q : J' ⥤ J} {q' : J'' ⥤ J'}
    {π : O ⥤ FinPtd.{w}} {B E W K K' K'' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
    {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {a' : K' ⟶ B} {a'' : K'' ⟶ B} {H : PlacedPoints D ω β a}
    {H' : PlacedPoints (q ⋙ D) ω β a'} {H'' : PlacedPoints (q' ⋙ q ⋙ D) ω β a''} {f : K ⟶ K'}
    {f' : K' ⟶ K''} {f'' : K ⟶ K''} [SSet.Quasicategory B] {hq : IsCoCartesianFamily p}
    {h : IsFace q H H' f} {h' : IsFace q' H' H'' f'} {h'' : IsFace (q' ⋙ q) H H'' f''}
    {V : H.Evaluation hq} {V' : H'.Evaluation hq} {V'' : H''.Evaluation hq} {θ θ' θ''}
    (hθ : IsRestriction q h V V' θ) (hθ' : IsRestriction q' h' V' V'' θ')
    (hθ'' : IsRestriction (q' ⋙ q) h'' V V'' θ'') (e : f ≫ f' = f'')
    (x : PlacedSections (q' ⋙ q ⋙ D) ω β p) : ∃ p', θ''.hom.app x =
      θ.hom.app ((Placed.along q' (q ⋙ D) _).obj x) ≫ (sectionsFunctor p f h.base).map
        (θ'.hom.app x) ≫ eqToHom p' := by
  subst e
  exact ⟨_, hθ.hom_app_comp hθ' hθ'' x⟩

end PlacedPoints.Evaluation

variable {k H : Type u} [Field k] [CharZero k]

/-- Pullbacks of tuples of sheaves are pullbacks of sections. -/
theorem sectionsFunctor_dgPointsMap {Y Z : Prestack k} (f : Y ⟶ Z) :
    sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap f) (Prestack.dgPointsMap_algebra f) =
      (ofSymMon (isSymmetricMonoidalFunctor_pullback f)).functor :=
  congrArg (fun g => SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map g))
    (LanglandsTheory.sectionsPullback_dgPointsMap f)

variable [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  [SSet.Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  [SSet.Quasicategory (correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k))]

/-- **The values on test chains** commute with faces. -/
def testValues (V : ∀ n, (testChainPoints hH 𝒜 F n).Evaluation hq) :
    PlacedValues (T := LanglandsSpectral.sheafTensor) (F := Prestack.pullback)
      isSymmetricMonoidalFunctor_pullback (Q := fun n => (testChains hH 𝒜 F n).deRham)
      (fun c => ClassicalPrestack.deRhamMap (testFace hH 𝒜 F c))
      (indexFunctor (correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
        (moduleFamilyProj k))) where
  functor n := (V n).functor
  isHomLift f := (V _).isHomLift_map f
  isUniversalArrow hf hone := (V _).isUniversalArrow_map hH hf hone
  restrict {n m} c := (PlacedPoints.Evaluation.existsUnique_isRestriction _
      (isFace_testChainPoints hH 𝒜 F c) (V n) (V m)).choose ≪≫
    eqToIso (congrArg ((V m).functor ⋙ ·) (sectionsFunctor_dgPointsMap _))
  restrict_comp {n m l} c d x := by
    have h {n m : ℕ} (c : Fin (m + 2) ↪o Fin (n + 2)) :=
      (PlacedPoints.Evaluation.existsUnique_isRestriction _ (isFace_testChainPoints hH 𝒜 F c)
        (V n) (V m)).choose_spec.1
    refine exists_comp_eqToHom (sectionsFunctor_dgPointsMap _) (sectionsFunctor_dgPointsMap _)
      (sectionsFunctor_dgPointsMap _) ((h c).exists_hom_app_comp (h d) (h (d.trans c)) ?_ x)
    rw [← testFace_comp, Hecke.deRhamMap_comp, Prestack.dgPointsMap_comp]

end SatakeTheory

end
