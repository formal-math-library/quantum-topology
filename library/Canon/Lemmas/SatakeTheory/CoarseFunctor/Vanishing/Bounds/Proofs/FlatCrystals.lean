import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.ChartModels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.FlatPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.CrystalConnective
import Canon.Lemmas.SatakeTheory.Values.Proofs.StandardPoints

/-!
# Crystals of flat D-modules at field points

On a smooth scheme the crystal of a D-module in degree zero is connective.  If the D-module is flat
over the functions, the values of the crystal at field points have no positive homology.

## Main results

* `SatakeTheory.CoarseFunctor.fieldBound_of_pullbacks`: crystals on schemes are bounded at field
  points if their pullbacks to smooth schemes are bounded at the open charts.
* `SatakeTheory.CoarseFunctor.connectiveHo_singleCrystal`,
  `SatakeTheory.CoarseFunctor.fieldBound_flatCrystal`: crystals of D-modules.
-/

universe w u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint LanglandsSpectral
open DerivedCategory (singleFunctor)
open DerivedGeometry.SmoothCrystals (fromKFlat)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- **Crystals on a scheme are bounded at field points** if their pullbacks to smooth schemes are
bounded at the open charts. -/
theorem fieldBound_of_pullbacks [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [IsSeparated X.hom] [LocallyOfFinitePresentation X.hom]
    {F : (QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌} {m : ℤ}
    (hF : ∀ (Y : (smoothSeparatedFiniteType k).FullSubcategory) (f : Y.obj ⟶ X) (n : ℤ), m < n →
      ChartsVanish ((underlyingPullback ((schemeDeRham k).map f)).app _ F) n) :
    fieldBound _ m (hoObj F) := by
  refine fieldBound_schemePoints_of_charts X F fun d y hy n hn => ?_
  obtain ⟨z, -, hs, -, -, -, hv⟩ := exists_point_of_chart hy
  refine hv F n ?_
  obtain ⟨⟨R, p⟩, rfl⟩ := exists_ofReductionPoint_eq z inferInstance
  have hs : Algebra.Smooth k R.obj := hs
  have : IsReduced R.obj := Algebra.Smooth.isReduced_of_field (S := R.obj) k
  let φ : CommRingCat.of k ⟶ CommRingCat.of R.obj := CommRingCat.ofHom (algebraMap k R.obj)
  let Y : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨(algSpec (CommRingCat.of k)).obj (op R.obj),
      HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹_›),
      inferInstanceAs (IsSeparated (Spec.map φ)), inferInstanceAs (QuasiCompact (Spec.map φ))⟩
  let Y' := (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj R.obj))
  let q : Y' ⟶ Y.obj :=
    (algSpec (CommRingCat.of k)).map ((CommAlgCat.toReduction k).app R.obj).op
  have : IsIso ((CommAlgCat.toReduction k).app R.obj) := by
    have hb : Function.Bijective (Ideal.Quotient.mkₐ k (nilradical R.obj)) :=
      ⟨fun a b h => sub_eq_zero.1 (IsReduced.eq_zero _
        (mem_nilradical.1 (Ideal.Quotient.eq.1 h))), Ideal.Quotient.mkₐ_surjective _ _⟩
    exact (CommAlgCat.isoMk (AlgEquiv.ofBijective _ hb)).isIso_hom
  have : IsIso q := inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map _))
  have : IsIso q.left := inferInstanceAs (IsIso ((Over.forget _).map q))
  let p' : Y' ⟶ X := p
  let f : Y.obj ⟶ X := inv q ≫ p'
  let c : ReductionPoint Y.obj := ⟨R, q⟩
  have hp : (ReductionPoint.map f).obj c = ⟨R, p⟩ :=
    congrArg (Sigma.mk R) (show q ≫ f = p' from IsIso.hom_inv_id_assoc q p')
  have h := hF Y f n hn c hs (inferInstanceAs (IsOpenImmersion q.left))
  rw [← hp]
  exact (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n)
    (valueTuple_pullback_deRhamMap (ClassicalPrestack.ofFunctorMap
      ((Scheme.schemePoints (CommRingCat.of k)).map f)) F ((ofReductionPoint Y.obj).obj c))).mp h

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- Crystals of D-modules are connective. -/
theorem connectiveHo_singleCrystal {X : (smoothSeparatedFiniteType k).FullSubcategory}
    [HasDerivedCategory.{w} (DModule X.obj)] {E : DerivedCategory (DModule X.obj) ⥤
      hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (hE : IsCrystalComparison X E) (M : DModule X.obj) :
    connectiveHo _ (E.obj ((singleFunctor _ 0).obj M)) :=
  isConnectiveSheaf_of_chartsVanish X (F := (E.obj ((singleFunctor _ 0).obj M)).as.as)
    fun _ hn => hE.chartsVanish_single (Iso.refl _) (by omega)

/-- **Crystals of flat D-modules** are bounded at field points. -/
theorem fieldBound_flatCrystal [IsAlgClosed k]
    [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
    {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
      hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (hE : ∀ X, IsCrystalComparison X (E X))
    (hT : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
      Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
        ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
          (hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
    {X : (smoothSeparatedFiniteType k).FullSubcategory} {M : DModule X.obj}
    (hM : flatDModules X.obj M) :
    fieldBound (schemePrestack X.obj).deRham 0 ((E X).obj ((singleFunctor _ 0).obj M)) := by
  have := X.property.2.1
  refine fieldBound_of_pullbacks (F := ((E X).obj ((singleFunctor _ 0).obj M)).as.as)
    fun Y f n hn => ?_
  obtain ⟨i⟩ := hT (X := X) (Y := Y) (ObjectProperty.homMk f)
  obtain ⟨j⟩ := nonempty_flatCrystal_pullback_iso _ i
  exact (hE Y).chartsVanish_single (d := 0) (j.app ⟨M, hM⟩) (by omega)

end SatakeTheory.CoarseFunctor

end
