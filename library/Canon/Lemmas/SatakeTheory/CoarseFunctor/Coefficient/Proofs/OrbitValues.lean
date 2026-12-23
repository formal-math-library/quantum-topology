import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TwistedPullback
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BaseTensorAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.OrbitAction

/-!
# Values of twisted crystals on a half-twisted crystal

Let a colour over powers of the curve act on a half-twisted crystal `y` on the stack of bundles with
value `N`, a half-twisted crystal on bundles with a tuple of points.  Then the tensor products of
this colour with crystals on the tuples act on `y` with the tensor products of `N` with these
crystals as values, naturally in the crystal.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.areNaturallyEquivalent_orbit_twisted`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory DerivedGeometry.Prestack SatakeTheory.ModuleFibre SatakeTheory.Tori
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
  {y : (fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}) _⦋0⦌}
  {y₀ : (fibre (satakeFamily.proj hχ S)
    (nerveEquiv.symm (HeckeActionOperad.moduleObject 0)) : SSet.{u + 1}) _⦋0⦌}
  (hy : y₀.1 = (pullback.fst _ (nerveMap PlainOperator.toHecke.{u + 1})).app _ y.1)
  (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
    (pullback.fst _ _ ≫ pullback.snd _ S) y)

include hI hL hA hy in
/-- **Values of twisted crystals**: if the colour `O` acts on `y` with value `N`, its tensor
products with crystals on the tuples act with the tensor products of `N` with these crystals as
values. -/
theorem areNaturallyEquivalent_orbit_twisted {s m : ℕ} {l : Fin s → Fin (m + 1)}
    {V : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap LabelledOperator.colours))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (hV : V ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    {M : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (plainProj (satakeFamily.proj hχ S)) (nerveMap LabelledOperator.relabel))
        (nerveEquiv.symm ⟨PlainOperator.moduleObject s, m, l⟩)}
    (hM : M ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      crystalsToFibre hG (m + 1) ≫ (fibre _ _).ι)
    {T} (hT : (qcohMonoidal hq (spreadPrestack X BG (Labels.{u} m))).IsTensorProduct T)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {m₁ : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject (m + 1))) : SSet.{u + 1})}
    (hm₁ : Carries (globalAutomorphicFamily.proj χ hχ) (relabelModule _ Fin.elim0)
      (SSet.const y₀ ≫ forgetSource hχ S _) m₁)
    {N : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hN : IsAction χ hχ id (SSet.const O ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _) m₁
      (SSet.const N ≫ crystalsToFibre hG (m + 1)))
    {T'} (hT' : (qcohMonoidal hq (rootedTuples L (m + 1)).deRham).IsTensorProduct T')
    {E : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1})}
    (hE : E ≫ (halfTwistedProd L _).ι = (twistedPullback hq (actingTuple L id) T' N.1).hom) :
    AreNaturallyEquivalent
      ((twistedPullback hq (spreadProj X BG (Labels.{u} m)) T O).hom ≫ V ≫
        fibreMap Y.orbit Y.orbit_comp _) (E ≫ M) := by
  let P := (twistedPullback hq (spreadProj X BG (Labels.{u} m)) T O).hom
  let τ := stdSimplex.isTerminalObj₀.from (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1})
  -- the tensor products act
  have hc {A B : SSet.{u + 1}} (a : A _⦋0⦌) (g : A ⟶ B) :
      τ ≫ SSet.const a ≫ g = SSet.const a ≫ g := rfl
  have h₁ := (congrArg₂ (IsAction χ hχ id · (τ ≫ m₁) ·) (hc _ _) (hc _ _)).mp (hN.precomp τ)
  have hP {A B : Prestack k} (f : B ⟶ A) {T} (O : (QCoh B : SSet.{u + 1}) _⦋0⦌) :
      lift (𝟙 _ ≫ underlyingPullback f) (SSet.const O) ≫ T = (twistedPullback hq f T O).hom := by
    refine (congrArg (· ≫ T) ?_).trans (Category.assoc _ _ _)
    rw [comp_lift, Category.comp_id, Category.id_comp, SSet.comp_const]
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_pair hT
    (P := 𝟙 _ ≫ underlyingPullback (spreadProj X BG (Labels.{u} m))) (Q := SSet.const O) (b := P)
    (by rw [hP]; exact areNaturallyEquivalent_refl _)
  obtain ⟨_, _, _, hu⟩ := exists_isPointwiseTensorOf_pair hT'
    (P := 𝟙 _ ≫ underlyingPullback (actingTuple L id)) (Q := SSet.const N ≫ (halfTwistedProd L _).ι)
    (b := E ≫ (halfTwistedProd L _).ι)
    (by rw [hE, SSet.const_comp]; exact (hP _ _) ▸ areNaturallyEquivalent_refl _)
  have h₂ := h₁.tensor_base hS hI hG hL hA ht.isTensorOfSheaves (hm₁.precomp τ) hu
  -- the orbit is an action
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    ((IsPullback.of_hasPullback _ (nerveMap LabelledOperator.relabel)).paste_horiz
      (IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke)))
    (s := nerveEquiv.symm (⟨PlainOperator.moduleObject s, m, l⟩ : LabelledOperator.{u + 1}))
    (v := nerveEquiv.symm (HeckeActionOperad.moduleObject (m + 1))) (ComposableArrows.ext₀ rfl)
  have h₃ := isAction_orbit hS hG hL hA Y hy (v := P ≫ V) (c := P ≫ fromSpreadSheaves X BG m)
    ((Category.assoc _ _ _).trans ((congrArg (P ≫ ·) hV).trans (Category.assoc _ _ _).symm))
    (a := (P ≫ V ≫ fibreMap Y.orbit Y.orbit_comp _) ≫ e.hom)
    (by simp only [Category.assoc, he, InfinityCat.fibreMap, Subcomplex.lift_ι_assoc])
    (M := τ ≫ m₁) ((congrArg (Carries _ _ · _) (hc _ _)).mp (hm₁.precomp τ))
  refine areNaturallyEquivalent_of_comp_isIso e.isIso_hom (areNaturallyEquivalent_of_comp_isIso
    (isIso_fibreMap_of_card_eq_zero hS.choose rfl) ?_)
  have h₄ : M ≫ e.hom ≫ forgetSource hχ S _ = crystalsToFibre hG (m + 1) :=
    (cancel_mono (fibre _ _).ι).1 (((Category.assoc _ _ _).trans (congrArg (M ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) (forgetSource_ι _)).trans
        ((reassoc_of% he) _))))).trans hM)
  have h := h₃.unique hG hL hA
    ((congrArg (IsAction χ hχ id · _ _) (Category.assoc _ _ _)).mpr h₂)
  refine (congrArg (AreNaturallyEquivalent _) ?_).mp h
  simp only [Category.assoc]
  exact congrArg (E ≫ ·) h₄.symm

end SatakeTheory.CoarseFunctor

end
