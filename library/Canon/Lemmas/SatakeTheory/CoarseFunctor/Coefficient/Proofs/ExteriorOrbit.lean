import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.BundleCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.OrbitValues
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HalfTwistedProducts

/-!
# Values of crystals on the tuples of points

Crystals on the tuples of points are colours over the powers of the curve.  If the structure sheaf
acts trivially, they act on a half-twisted crystal on the stack of bundles by exterior products.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.exists_orbit_exterior`: the values.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre SatakeTheory.Tori
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
  (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))

include hI hL hA hi in
/-- **Values of crystals on the tuples** on a half-twisted crystal are exterior products. -/
theorem exists_orbit_exterior {s m : ℕ} {l : Fin s → Fin (m + 1)}
    {V : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (hV : V ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {M : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (plainProj (satakeFamily.proj hχ S)) (nerveMap LabelledOperator.relabel))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      crystalsToFibre hG (m + 1) ≫ (fibre _ _).ι)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
    (hu : ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject (m + 1))) : SSet.{u + 1}),
      IsAction χ hχ id (SSet.const O ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _) N N)
    (F : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌) :
    ∃ G : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌,
      sheafClass G.1 = pullbackClass (Tori.tuplePart (squareRootGerbe L) _) (sheafClass F) *
        pullbackClass (bundlePart X (squareRootGerbe L) _) (sheafClass A.1) ∧
      Nonempty (hoObj ((underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫ V ≫
        fibreMap Y.orbit Y.orbit_comp _).app _ F) ≅ hoObj (M.app _ G)) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (spreadPrestack X BG (Labels.{u} m)))
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (rootedTuples L (m + 1)).deRham)
  let T₀ := pointsStack X (Labels.{u} m)
  let N := (halfTwistedFst L T₀).app _ A
  have hcN : sheafClass N.1 = pullbackClass (bundlePart X (squareRootGerbe L) _) (sheafClass A.1) :=
    ((congrArg (fun f : (halfTwisted L : SSet.{u + 1}) ⟶ _ => sheafClass (f.app _ A))
      (halfTwistedFst_ι L T₀)).trans (pullbackClass_sheafClass _ _).symm)
  -- the object acted on
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke.{u + 1}))
    (s := nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0))
    (v := nerveEquiv.symm (HeckeActionOperad.moduleObject 0)) (ComposableArrows.ext₀ rfl)
  have hy : (e.hom.app _ (i.app _ A)).1 =
      (pullback.fst _ (nerveMap PlainOperator.toHecke.{u + 1})).app _ (i.app _ A).1 :=
    congrArg (fun f : (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) ⟶ _ =>
        f.app _ (i.app _ A)) he
  have hf : (i ≫ e.hom) ≫ forgetSource hχ S _ = globalAutomorphicFamily.fromBunSheaves χ hχ :=
    (cancel_mono (fibre _ _).ι).1 (by
      rw [Category.assoc, Category.assoc, forgetSource_ι, reassoc_of% he]
      exact hi)
  have hm₁ : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0)
      ((SSet.const (e.hom.app _ (i.app _ A)) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ forgetSource hχ S _)
        (SSet.const N ≫ crystalsToFibre hG (m + 1)) := by
    refine (congrArg₂ (Carries _ _) ?_ ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ crystalsToFibre hG (m + 1)) (SSet.const_comp A _)))).mp
        ((carries_halfTwistedFst hG hA (m := 0) (relabelModule _ Fin.elim0)).precomp
          (SSet.const A : (Δ[0] : SSet.{u + 1}) ⟶ _))
    exact (congrArg (SSet.const A ≫ ·) ((halfTwistedFst_crystalsToFibre hG).trans hf.symm)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ forgetSource hχ S _)
        (SSet.const_comp A (i ≫ e.hom))))
  -- exterior products
  obtain ⟨E, hE⟩ := exists_exteriorProducts A m hT'
  have h := areNaturallyEquivalent_orbit_twisted hS hI hG hL hA hy Y hV hM hT hm₁ (hu _) hT' hE
  refine ⟨E.app _ F, ?_, ?_⟩
  · refine (congrArg (fun f : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) ⟶ _ =>
      sheafClass (f.app _ F)) hE).trans ((sheafClass_twistedPullback _ hT' _ _).trans ?_)
    rw [hcN, actingTuple_eq_tuplePart]
  · let p := pullback.snd (plainProj (satakeFamily.proj hχ S))
      (nerveMap LabelledOperator.relabel.{u + 1})
    have hp : IsCoCartesianFibration p := .of_isPullback (.of_hasPullback _ _)
      (.of_isPullback (.of_hasPullback _ _) (isCoCartesianFibration_satakeFamily hχ hS hG hL hA))
    have := hp.1
    have := quasicategory_fibre p (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)
    obtain ⟨j⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent h F
    have hF : sheafClass ((underlyingPullback (spreadProj X BG (Labels.{u} m))).app _ F) =
        sheafClass ((twistedPullback hq (spreadProj X BG (Labels.{u} m)) T O).hom.app _ F) := by
      rw [sheafClass_twistedPullback _ hT, hO, mul_one, pullbackClass_sheafClass]
    obtain ⟨a⟩ := ZeroOnPoint.map_iso (V ≫ fibreMap Y.orbit Y.orbit_comp _) (sheafClass_eq_iff.1 hF)
    exact ⟨a ≪≫ j⟩

end SatakeTheory.CoarseFunctor

end
