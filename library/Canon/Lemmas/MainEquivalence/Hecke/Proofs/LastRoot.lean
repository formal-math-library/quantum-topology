import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.SectionBijective
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.GerbeMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.LastTuple

/-!
# Values of colours on chains with a root of the last bundle alone

The value of a Hecke colour on a half-twisted crystal is given by an arrow on the chains with roots
of all their bundles, universal to pullback from the last bundle.  When one colour acts and the sign
of the root of the first bundle fixes its source, the arrow is pulled back from one on the chains
with a root of the last bundle alone, and maps between such sources are pulled back uniquely.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main definitions and results

* `SatakeTheory.MainEquivalence.lastPair`: the last bundle with its root and the points.
* `SatakeTheory.MainEquivalence.exists_lastRoot`: the universal arrow.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack LanglandsStatement LanglandsStatement.ModuleOperation
open ClassicalLanglands LanglandsTheory LanglandsTheory.Hecke AlgebraicGeometry SatakeTheory.OneLabel
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp qcohHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- An arrow followed by a transformation and an identification of functors. -/
theorem comp_app_trans_eqToIso {C D : Type*} [Category* C] [Category* D] {F G G' : C ⥤ D}
    (i : F ≅ G) (e : G = G') {N : C} {P : D} (η : P ⟶ F.obj N) {t : P ⟶ G'.obj N}
    (h : η ≫ i.hom.app N = t ≫ eqToHom (CategoryTheory.Functor.congr_obj e N).symm) :
    η ≫ (i ≪≫ eqToIso e).hom.app N = t := by
  subst e
  simpa using h

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) {Y Z : HeckeActionOperad.{u + 1}} (h : Y ⟶ Z)

/-- Chains with a root of the last bundle alone, with the chain of the last bundle. -/
abbrev lastChain : (rootedTarget (toEnd h) L).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L (identityOperation Z)).toBasedCategory :=
  fiberProductSnd (curveTransport X (hopfGroup k H) (toEnd h))
    ((forgetCurveRoots L (identityOperation Z)).comp (BasedFunctor.id _))

/-- **The last bundle with its root and the tuple of points**. -/
abbrev lastPair : (rootedTarget (toEnd h) L).toBasedCategory ⥤ᵇ
    (rootedTuples L Z.size).toBasedCategory :=
  (lastChain L h).comp (cutTuple L (GlobalCut.start (identityOperation Z)))

end SatakeTheory.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {Y Z : HeckeActionOperad.{u + 1}} {h : Y ⟶ Z}
  {a : Fin Y.points.index.card} (ha : actingInputs (mapOperation h) = {a})

omit [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
include ha in
/-- The chains with all roots have the D-modules of a gerbe of roots of the first bundle. -/
theorem isEquivalence_startRoots : (sheafPullback (deRhamMap
    (startRoots (L := L) (toEnd h) (GlobalCut.start (mapOperation h))))).IsEquivalence := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := (isIdle_identityOperation Z).subsingleton_globalCut
  let c₀ := GlobalCut.start (identityOperation Z)
  exact isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_startRoots c₀
    (eq_start_or_eq_lift_toEnd ha c₀) fun h' => inputs_lift_toEnd_ne ha c₀ (h' ▸ rfl))

include hH ha in
/-- **Maps of D-modules on the chains with a root of the last bundle alone** are those of the
D-modules on the chains with all roots. -/
theorem bijective_map_toRootedTarget (A B : qcohHo.obj (op (deRham (rootedTarget (toEnd h) L)))) :
    Function.Bijective
      ((sheafPullback (deRhamMap (toRootedTarget (L := L) (toEnd h)))).map : (A ⟶ B) → _) := by
  have := (isIdle_identityOperation Z).subsingleton_globalCut
  have := isEquivalence_startRoots (L := L) ha
  let Ψ := startRoots (L := L) (toEnd h) (GlobalCut.start (mapOperation h))
  refine bijective_map_of_eq (sheafPullback_comp (deRhamMap Ψ) (deRhamMap (squareRootGerbeProj _)))
    ((?_ : Function.Bijective (sheafPullback (deRhamMap Ψ)).map).comp
      (bijective_map_squareRootGerbeProj (exists_descended_rootedTarget
        (GlobalCut.start (identityOperation Z)) (toEnd h)
        (descended_and_adjointable_toEnd (X := X) hH).1) A B))
  exact ⟨(sheafPullback (deRhamMap Ψ)).map_injective, (sheafPullback (deRhamMap Ψ)).map_surjective⟩

include hH ha in
/-- **The universal arrow on the chains with a root of the last bundle alone.** -/
theorem exists_lastRoot
    [Quasicategory (Prestack.QCoh (rootedCurveFibre L (mapOperation h)).deRham : SSet.{u + 1})] :
    ∃ i : sheafPullback (deRhamMap (endTuple L h)) ≅ sheafPullback (deRhamMap (lastPair L h)) ⋙
        sheafPullback (deRhamMap (toRootedTarget (L := L) (toEnd h))),
      ∀ {P : qcohHo.obj (op (deRham (rootedCurveFibre L (mapOperation h))))}
        {N : qcohHo.obj (op (deRham (rootedTuples L Z.size)))}
        {η : P ⟶ (sheafPullback (deRhamMap (endTuple L h))).obj N},
        (sheafPullback (deRhamMap (endTuple L h))).IsUniversalArrowTo η →
        ((rootedCurveFibre L (mapOperation h)).hoCentre (startCentre L (mapOperation h))).app P =
          𝟙 P →
        ∃ (M : qcohHo.obj (op (deRham (rootedTarget (toEnd h) L))))
          (j : P ≅ (sheafPullback (deRhamMap (toRootedTarget (toEnd h)))).obj M)
          (θ : M ⟶ (sheafPullback (deRhamMap (lastPair L h))).obj N),
          (sheafPullback (deRhamMap (lastPair L h))).IsUniversalArrowTo θ ∧
            η ≫ i.hom.app N = j.hom ≫ (sheafPullback _).map θ := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := quasicategory_dgAlgebra k
  have hidle := isIdle_identityOperation Z
  have := hidle.subsingleton_globalCut
  have := Prestack.quasicategory_qcoh (rootedTuples L Z.size).deRham
  let c₀ := GlobalCut.start (identityOperation Z)
  let Φ := toRootedTarget (L := L) (toEnd h)
  let α : endTuple L h ⟶ Φ.comp (lastPair L h) :=
    eqToHom (congrArg (cutTuple L) (start_lift_toEnd h).symm) ≫ cutTupleTransport L (toEnd h) c₀
  obtain ⟨i⟩ : Nonempty (sheafPullback (deRhamMap (endTuple L h)) ≅
      sheafPullback (deRhamMap (Φ.comp (lastPair L h)))) :=
    (areNaturallyEquivalent_underlyingPullback_deRhamMap α).nonempty_iso_hoFunctor
  have e : sheafPullback (deRhamMap (Φ.comp (lastPair L h))) =
      sheafPullback (deRhamMap (lastPair L h)) ⋙ sheafPullback (deRhamMap Φ) :=
    (congrArg sheafPullback (deRhamMap_comp _ _)).trans (sheafPullback_comp _ _)
  have := isEquivalence_startRoots (L := L) ha
  refine ⟨i ≪≫ eqToIso e, fun {P N η} hη hP => ?_⟩
  obtain ⟨M, j, θ, hθ, he⟩ := exists_descended_of_gerbeEquivalence
    (startRoots (L := L) (toEnd h) (GlobalCut.start _))
    (exists_descended_rootedTarget c₀ (toEnd h) (descended_and_adjointable_toEnd (X := X) hH).1)
    (startCentre L _) (startRoots_map_startCentre (toEnd h) c₀ (inputs_lift_toEnd_ne ha c₀))
    (φ := deRhamMap Φ) rfl (π₀ := deRhamMap (lastPair L h)) (deRhamMap_comp _ _) hP
    ((Functor.IsUniversalArrowTo.comp_iso_iff i η).2 hη)
  exact ⟨M, j, θ, hθ, comp_app_trans_eqToIso i e η (he.trans (Category.assoc _ _ _).symm)⟩

end SatakeTheory.MainEquivalence

end
