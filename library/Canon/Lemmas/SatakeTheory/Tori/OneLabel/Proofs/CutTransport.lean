import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.SectorFixed
import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassicalFibration
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ActionArrow
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ChainExistence
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.StartCentre

/-!
# The chains on the curve over the action of a colour

The chains with roots on the curve are those of all outputs over the same operation.  For the action
of one colour the transports of a chain to the start and to the end are its bundles at the start and
at the end, with the tuple of points.  So an arrow universal to pullback along transport to the end
is one universal to pullback from the last bundle.

## Main results

* `SatakeTheory.Tori.nonempty_start_hom`, `SatakeTheory.Tori.nonempty_finish_hom`: the two bundles.
* `SatakeTheory.Tori.chainInclusion_map_startCentre`: the sign of the root at the start.
* `SatakeTheory.Tori.exists_isUniversalArrowTo_between`: universal arrows between equivalent
  prestacks.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberInclusion_comp_eq)
open DerivedGeometry.Prestack (sheafPullback pullbackClass qcohHo)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

noncomputable section

namespace SatakeTheory.Tori

section Transformations

variable {k : Type u} [Field k] [CharZero k] {W V : ClassicalPrestack k}
  {F G : W.toBasedCategory ⥤ᵇ V.toBasedCategory}

/-- Morphisms related by a transformation have isomorphic pullbacks of D-modules. -/
theorem nonempty_sheafPullback_iso (α : F ⟶ G) :
    Nonempty (sheafPullback (deRhamMap F) ≅ sheafPullback (deRhamMap G)) := by
  have := Prestack.quasicategory_qcoh W.deRham
  have := Prestack.quasicategory_qcoh V.deRham
  exact (areNaturallyEquivalent_underlyingPullback_deRhamMap α).nonempty_iso_hoFunctor

/-- They pull classes of D-modules back alike. -/
theorem pullbackClass_eq_of_natTrans (α : F ⟶ G) :
    pullbackClass (deRhamMap F) = pullbackClass (deRhamMap G) := by
  obtain ⟨i⟩ := nonempty_sheafPullback_iso α
  refine MonoidHom.ext fun c => ?_
  obtain ⟨T, rfl⟩ := Prestack.exists_sheafClass_eq c
  rw [Prestack.pullbackClass_sheafClass, Prestack.pullbackClass_sheafClass]
  exact Prestack.sheafClass_eq_iff.2 ⟨i.app (hoObj T)⟩

/-- The class of a D-module pulled back in three steps. -/
theorem pullbackClass_between {A B : ClassicalPrestack k}
    {I : W.toBasedCategory ⥤ᵇ A.toBasedCategory}
    {T : A.toBasedCategory ⥤ᵇ B.toBasedCategory} {J : B.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (α : F ⟶ I.comp (T.comp J)) (M : (Prestack.QCoh V.deRham : SSet.{u + 1}) _⦋0⦌) :
    pullbackClass (deRhamMap I) (pullbackClass (deRhamMap T) (Prestack.sheafClass
      ((Prestack.underlyingPullback (deRhamMap J)).app _ M))) =
        pullbackClass (deRhamMap F) (Prestack.sheafClass M) := by
  rw [pullbackClass_eq_of_natTrans α, Hecke.deRhamMap_comp, Hecke.deRhamMap_comp,
    ← Prestack.pullbackClass_pullbackClass, ← Prestack.pullbackClass_pullbackClass,
    Prestack.pullbackClass_sheafClass (deRhamMap J)]

/-- An arrow universal to a functor between two equivalences gives one universal to all three. -/
theorem exists_isUniversalArrowTo_of_iso {C D E E' : Type*} [Category* C] [Category* D]
    [Category* E] [Category* E'] {F F' : E' ⥤ C} (i : F ≅ F') {I : D ⥤ C} {T : E ⥤ D} {J : E' ⥤ E}
    (h : F' = (J ⋙ T) ⋙ I) [I.IsEquivalence] [J.IsEquivalence] {M : D} {N : E'}
    {η : M ⟶ T.obj (J.obj N)} (hη : T.IsUniversalArrowTo η) :
    ∃ η' : I.obj M ⟶ F.obj N, F.IsUniversalArrowTo η' := by
  let E : (J ⋙ T) ⋙ I ≅ 𝟭 _ ⋙ F := (eqToIso h).symm ≪≫ i.symm ≪≫ (Functor.leftUnitor _).symm
  exact ⟨I.map η ≫ E.hom.app N, (Functor.IsUniversalArrowTo.map_equivalence_iff E η).2 fun M =>
    (hη _).comp ((Functor.FullyFaithful.ofFullyFaithful J).map_bijective _ _)⟩

/-- **Universal arrows between equivalent prestacks**: an arrow universal to pullback along `T`
gives one universal to pullback along `F`, when `F` is `T` between two morphisms that are
equivalences over reduced algebras. -/
theorem exists_isUniversalArrowTo_between {A B : ClassicalPrestack k}
    {I : W.toBasedCategory ⥤ᵇ A.toBasedCategory} {T : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {J : B.toBasedCategory ⥤ᵇ V.toBasedCategory} (α : F ⟶ I.comp (T.comp J))
    (hI : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq I R)).IsEquivalence)
    (hJ : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq J R)).IsEquivalence)
    {M : qcohHo.obj (op A.deRham)} {N : qcohHo.obj (op V.deRham)}
    {η : M ⟶ (sheafPullback (deRhamMap T)).obj ((sheafPullback (deRhamMap J)).obj N)}
    (hη : (sheafPullback (deRhamMap T)).IsUniversalArrowTo η) :
    ∃ η' : (sheafPullback (deRhamMap I)).obj M ⟶ (sheafPullback (deRhamMap F)).obj N,
      (sheafPullback (deRhamMap F)).IsUniversalArrowTo η' := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : (sheafPullback (deRhamMap I)).IsEquivalence :=
    isEquivalence_hoFunctor_map (ClassicalPrestack.isEquivalence_pullback_deRhamMap I hI)
  have : (sheafPullback (deRhamMap J)).IsEquivalence :=
    isEquivalence_hoFunctor_map (ClassicalPrestack.isEquivalence_pullback_deRhamMap J hJ)
  obtain ⟨i⟩ := nonempty_sheafPullback_iso α
  exact exists_isUniversalArrowTo_of_iso (I := sheafPullback (deRhamMap I))
    (J := sheafPullback (deRhamMap J)) (T := sheafPullback (deRhamMap T)) i (by
      rw [Hecke.deRhamMap_comp, Hecke.deRhamMap_comp, Prestack.sheafPullback_comp,
        Prestack.sheafPullback_comp]) hη

end Transformations

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- A change of labels that keeps them is the identity. -/
theorem relabel_id (L : StackLine (bunStack X (hopfGroup k H))) (ι : Type u) :
    relabel L (id : ι → ι) = BasedFunctor.id _ :=
  (DerivedFoundations.existsUnique_prodLift (ClassicalPrestack.fiberProductFst _ _)
    (ClassicalPrestack.fiberProductSnd _ _)).unique ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

variable [Algebra.FiniteType k H] [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- The bundle at the lift of a cut and the tuple are those of the transport. -/
def cutTransport {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ) (c : GlobalCut σ) :
    (cutTuple L (c.lift o)).comp (relabel L (labels o)) ⟶ (chainInclusion hG ρ).comp
      ((chainTransport hG o).comp ((chainProjection hG σ).comp (cutTuple L c))) :=
  cutTupleTransport L o c ≫
    BasedCategory.whiskerRight (inclusionTransport hG o)
      ((chainProjection hG σ).comp (cutTuple L c))

/-- The sign of the root at the start is that of the chains of all outputs. -/
theorem chainInclusion_map_startCentre (ρ : ModuleOperation.{u + 1})
    (a : (rootedCurveFibre L ρ).obj) :
    (chainInclusion hG ρ).map ((startCentre L ρ).1.app a) =
      (startHom χ hχ (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) _ ⟨-1⟩).1.app ((chainInclusion hG ρ).obj a) := by
  rw [LanglandsTheory.startHom, Hecke.signHom, involutionHom_neg_one]
  rfl

variable {s : ℕ} (e : Fin 1 → Fin s)

/-- **The bundle at the end of an action** and the tuple are those of the transport to the end. -/
theorem nonempty_finish_hom :
    Nonempty (cutTuple L (finish (mapOperation (colourAction.{u + 1} 0 e))) ⟶
      (chainInclusion hG _).comp ((chainTransport hG (toEnd (colourAction.{u + 1} 0 e))).comp
        ((chainProjection hG (identityOperation (moduleObject s))).comp (startFunctor L _)))) := by
  have h := cutTransport hG (toEnd (colourAction.{u + 1} 0 e)) (GlobalCut.start _)
  rw [start_lift_toEnd, show relabel L (labels (toEnd (colourAction.{u + 1} 0 e))) =
    BasedFunctor.id _ from relabel_id L _] at h
  exact ⟨h⟩

/-- **The bundle at the start of an action** and the tuple are those of the transport to the
start. -/
theorem nonempty_start_hom :
    Nonempty (cutTuple L (GlobalCut.start (mapOperation (colourAction.{u + 1} 0 e))) ⟶
      (chainInclusion hG _).comp ((chainTransport hG (toStart (colourAction.{u + 1} 0 e))).comp
        ((chainProjection hG (identityOperation (besideColour s))).comp (startFunctor L _)))) := by
  have h := cutTransport hG (toStart (colourAction.{u + 1} 0 e)) (GlobalCut.start _)
  rw [start_lift_toStart, show relabel L (labels (toStart (colourAction.{u + 1} 0 e))) =
    BasedFunctor.id _ from relabel_id L _] at h
  exact ⟨h⟩

end SatakeTheory.Tori

end
