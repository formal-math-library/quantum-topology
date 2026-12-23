import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LastRoot
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.NaturalArrow
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SignlessArrows
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.BaseChange
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwisted
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ValuesAtPoints

/-!
# Universal arrows of Hecke colours on points with canonical roots

The product of a half-twisted crystal on the first bundles of chains with a Hecke colour does not
see the roots of these bundles.  So on bundles that points of the affine Grassmannian change into
given ones the universal arrow to pullbacks from the latter stays universal on the points with their
canonical roots.

## Main results

* `SatakeTheory.MainEquivalence.exists_signlessSource`: the products do not see the first root.
* `SatakeTheory.MainEquivalence.exists_canonicalArrow`: natural universal arrows.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra Simplicial
  LanglandsStatement LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
  Opposite InfinityCat SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel
  SatakeTheory.OpenWindow SatakeTheory.Tori
open LanglandsStatement.HeckeActionOperad LanglandsStatement.ModuleOperation
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap deRham dmodPullback fiberProductFst)
open DerivedGeometry.Prestack (QCoh sheafPullback qcohHo)

namespace SatakeTheory.MainEquivalence

/-- Half-twisted crystals on bundles with a tuple of points as those on the bundles. -/
theorem nonempty_halfTwistedFst_iso {k H : Type u} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))}
    (L : StackLine (bunStack X (hopfGroup k H))) (s : ℕ) :
    Nonempty ((hoFunctor.map (halfTwistedFst L (pointsStack X (ULift.{u} (Fin s))))).toFunctor ⋙
        tupleColours L s ≅
      ofHalfTwisted L ⋙ toSheafColours _ ⋙ colourPullback (deRhamMap (fiberProductFst _ _))) := by
  have e : hoFunctor.map (halfTwistedFst L (pointsStack X (ULift.{u} (Fin s)))) ≫
      hoFunctor.map (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s)))).ι =
        hoFunctor.map (LanglandsStatement.halfTwisted L).ι ≫
          hoFunctor.map (dmodPullback (fiberProductFst _ _)) := by
    rw [← hoFunctor.map_comp, ← hoFunctor.map_comp]
    rfl
  exact ⟨Functor.isoWhiskerRight (eqToIso (congrArg Cat.Hom.toFunctor e)) (toSheafColours _) ≪≫
    Functor.isoWhiskerLeft (ofHalfTwisted L)
      (Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)).symm⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : IsColourValue hS hG b)
  (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)
  {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)
  (h₀ : ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O)).1.1 = ⟨_, v₀, hv₀⟩)

variable (L) in
/-- The first bundle of the chains of one step. -/
abbrev startRoot : (actionFibre L (id : Fin (0 + 1) → Fin (0 + 1))).toBasedCategory ⥤ᵇ
    (squareRootGerbe L).toBasedCategory :=
  rootFunctor L (GlobalCut.start _)

include hH hb h₀

/-- **The product of a half-twisted crystal with a colour** does not see the root of the first
bundle. -/
theorem exists_signlessSource {Z : ClassicalPrestack k}
    (c : Z.toBasedCategory ⥤ᵇ (actionFibre L (id : Fin (0 + 1) → Fin (0 + 1))).toBasedCategory)
    (A : StableHomotopy (isStableCategory_halfTwisted L)) :
    ∃ M : qcohHo.obj (op (deRham (rootedTarget (toEnd (colourAction.{u + 1} 0
      (id : Fin (0 + 1) → Fin (0 + 1)))) L))),
      Nonempty ((colourPullback (deRhamMap (c.comp (startRoot L)))).obj
          ((ofHalfTwisted L ⋙ toSheafColours _).obj A) ⊗ (colourPullback (deRhamMap c)).obj
            ((toSheafColours _).obj (hoObj (chainSheaf hG hv₀ (e := id)))) ≅
        (colourPullback (deRhamMap c)).obj ((toSheafColours _).obj
          ((sheafPullback (deRhamMap (toRootedTarget (toEnd _)))).obj M))) := by
  obtain ⟨P, η, hη, hP, hc⟩ := hb.hasProductArrow O hH hv₀ h₀ A.as.as
  have := Prestack.quasicategory_qcoh (rootedCurveFibre L (mapOperation (colourAction.{u + 1} 0
    (id : Fin (0 + 1) → Fin (0 + 1))))).deRham
  obtain ⟨i, h⟩ := exists_lastRoot (L := L) (h := colourAction.{u + 1} 0
    (id : Fin (0 + 1) → Fin (0 + 1))) hH
    (acting_colourAction.{u + 1} (id : Fin (0 + 1) → Fin (0 + 1))).1
  obtain ⟨M, j, -⟩ := h hη hP
  have e : toSkeleton ((colourPullback (deRhamMap (firstTuple L id))).obj
      ((tupleColours L (0 + 1)).obj (hoObj ((halfTwistedFst L _).app _ A.as.as))) ⊗
        (toSheafColours _).obj (hoObj (chainSheaf hG hv₀ (e := id)))) =
          toSkeleton ((toSheafColours _).obj (hoObj P)) := by
    rw [Skeleton.toSkeleton_tensorObj, Tori.toSkeleton_colourPullback, mul_comm]
    exact hc.symm
  obtain ⟨r⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 e
  obtain ⟨s⟩ := nonempty_halfTwistedFst_iso L (0 + 1)
  let B := (ofHalfTwisted L ⋙ toSheafColours _).obj A
  have e' : (colourPullback (deRhamMap (c.comp (startRoot L)))).obj B =
      (colourPullback (deRhamMap c)).obj ((colourPullback (deRhamMap (firstTuple L id))).obj
        ((colourPullback (deRhamMap (fiberProductFst _ _))).obj B)) :=
    (colourPullback_deRhamMap_comp_obj (c.comp (firstTuple L id)) (fiberProductFst _ _) B).trans
      (colourPullback_deRhamMap_comp_obj c (firstTuple L id) _)
  exact ⟨M, ⟨(eqToIso e' ≪≫ (colourPullback _).mapIso ((colourPullback _).mapIso (s.app A).symm)
    ⊗ᵢ Iso.refl _) ≪≫ Functor.Monoidal.μIso (colourPullback (deRhamMap c)) _ _ ≪≫
      (colourPullback (deRhamMap c)).mapIso (r ≪≫ (toSheafColours _).mapIso j)⟩⟩

/-- **Natural universal arrows of a colour** on bundles that points of the affine Grassmannian with
canonical roots change into given ones. -/
theorem exists_canonicalArrow (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
    {x : testScheme (CommAlgCat.of k k) ⟶ X} {Z : ClassicalPrestack k}
    {c : ((grassmannianGerbeAt (H := H) x).prod Z).toBasedCategory ⥤ᵇ
      (actionFibre L (id : Fin (0 + 1) → Fin (0 + 1))).toBasedCategory}
    {y : Z.toBasedCategory ⥤ᵇ (rootedTuples L (0 + 1)).toBasedCategory}
    (β : c.comp (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1))) ⟶
      (prodSnd (grassmannianGerbeAt (H := H) x) Z).comp y)
    {N : StableHomotopy (isStableCategory_halfTwisted L) ⥤ sheafColours (deRham Z)}
    {η : (ofHalfTwisted L ⋙ toSheafColours _) ⋙ colourPullback (deRhamMap (c.comp (startRoot L))) ⋙
        tensorRight ((colourPullback (deRhamMap c)).obj
          ((toSheafColours _).obj (hoObj (chainSheaf hG hv₀ (e := id))))) ⟶
      N ⋙ colourPullback (deRhamMap (prodSnd (grassmannianGerbeAt (H := H) x) Z))}
    (hη : ∀ A, (colourPullback _).IsUniversalArrowTo (η.app A))
    {r : ((canonicalFibre hH 𝒜 F x).prod Z).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
    (ω : ((timesMap (canonicalFibreι hH 𝒜 F x) Z).comp c).comp (startRoot L) ⟶ r)
    {K : sheafColours (deRham ((canonicalFibre hH 𝒜 F x).prod Z))}
    (e : (colourPullback (deRhamMap ((timesMap (canonicalFibreι hH 𝒜 F x) Z).comp c))).obj
      ((toSheafColours _).obj (hoObj (chainSheaf hG hv₀ (e := id)))) ≅ K) :
    ∃ η' : (ofHalfTwisted L ⋙ toSheafColours _) ⋙ colourPullback (deRhamMap r) ⋙ tensorRight K ⟶
      N ⋙ colourPullback (deRhamMap (prodSnd (canonicalFibre hH 𝒜 F x) Z)),
      ∀ A, (colourPullback _).IsUniversalArrowTo (η'.app A) := by
  let R := ofHalfTwisted L ⋙ toSheafColours _
  let ι := timesMap (canonicalFibreι hH 𝒜 F x) Z
  let h := colourPullback (deRhamMap ι)
  let K₀ := (colourPullback (deRhamMap c)).obj
    ((toSheafColours _).obj (hoObj (chainSheaf hG hv₀ (e := id))))
  obtain ⟨i⟩ := nonempty_colourPullback_iso ω
  let s : R ⋙ colourPullback (deRhamMap r) ⋙ tensorRight K ≅
      (R ⋙ colourPullback (deRhamMap (c.comp (startRoot L))) ⋙ tensorRight K₀) ⋙ h :=
    Functor.isoWhiskerLeft R (Functor.isoWhiskerRight (i.symm ≪≫ eqToIso
      (colourPullback_deRhamMap_comp ι (c.comp (startRoot L)))) (tensorRight K) ≪≫
      Functor.isoWhiskerLeft (colourPullback (deRhamMap (c.comp (startRoot L))))
        (Functor.isoWhiskerLeft h ((tensoringRight _).mapIso (e.symm ≪≫
          eqToIso (colourPullback_deRhamMap_comp_obj ι c _))) ≪≫
        Functor.Monoidal.commTensorRight h K₀))
  let t : colourPullback (deRhamMap (prodSnd (grassmannianGerbeAt (H := H) x) Z)) ⋙ h ≅
      colourPullback (deRhamMap (prodSnd (canonicalFibre hH 𝒜 F x) Z)) :=
    eqToIso (colourPullback_deRhamMap_comp ι (prodSnd (grassmannianGerbeAt (H := H) x) Z)).symm
  refine ⟨s.hom ≫ Functor.whiskerRight η h ≫ Functor.whiskerLeft N t.hom, fun A => ?_⟩
  obtain ⟨M, ⟨j⟩⟩ := exists_signlessSource hH hb O hv₀ h₀ c A
  exact (Functor.IsUniversalArrowTo.precomp_iff (s.hom.app A) _).2
    ((Functor.IsUniversalArrowTo.comp_iso_iff t _).2
      (isUniversalArrowTo_canonicalFibreι hH 𝒜 F β j (hη A)))

end SatakeTheory.MainEquivalence

end
