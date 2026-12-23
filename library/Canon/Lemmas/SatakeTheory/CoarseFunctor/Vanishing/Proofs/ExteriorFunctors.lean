import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.BunGeneration
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ExteriorValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.GeneratingObjects
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HalfTwistedIntegral

/-!
# Exterior products of half-twisted crystals

Half-twisted crystals on a prestack with a tuple of points of a curve include the exterior products
of half-twisted crystals on the prestack and crystals on the tuples.  For fixed first factor they
form a functor of the second, and the actions of colours over the tuples commute with these
functors.  On the bundles for a reductive group they detect isomorphisms.

## Main definitions

* `SatakeTheory.CoarseFunctor.exteriorProducts`: the exterior products.

## Main results

* `SatakeTheory.ModuleFibre.exists_exteriorCrystals`: the functors.
* `SatakeTheory.ModuleFibre.areNaturallyEquivalent_comp_exteriorCrystals`: they commute with colours.
* `SatakeTheory.CoarseFunctor.isIso_of_bijective_exteriorProducts`: they detect isomorphisms.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack InfinityCat.Operators
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.ModuleFibre

section Products

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Exterior products** with one half-twisted crystal, as a functor. -/
theorem exists_exteriorCrystals {X : Over (Spec (CommRingCat.of k))} {B : ClassicalPrestack k}
    {L : StackLine B} {ι : Type u} {T} (hT : (qcohMonoidal hq
      ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct T)
    (x : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) _⦋0⦌) {Z : Prestack k}
    (g : tuplesDeRham X ι ⟶ Z) :
    ∃ E : (QCoh Z : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X ι),
      E ≫ (halfTwistedProd L _).ι = lift (underlyingPullback
        (Tori.tuplePart (squareRootGerbe L) ι ≫ g)) (SSet.const x.1) ≫ T := by
  obtain ⟨E, hE⟩ := exists_exteriorFamily hT (underlyingPullback g) (SSet.const x)
  exact ⟨E, hE.trans (congrArg₂ (fun v w => lift v w ≫ T)
    (Prestack.underlyingPullback_comp _ _).symm (SSet.const_comp x _))⟩

/-- **Tensor products of complexes of vector spaces** with one half-twisted crystal, as a
functor. -/
theorem exists_constantCrystals {B : ClassicalPrestack k} {L : StackLine B} {T}
    (hT : (qcohMonoidal hq (squareRootGerbe L).deRham).IsTensorProduct T)
    (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    ∃ y : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwisted L, y ≫ (halfTwisted L).ι =
      lift (underlyingPullback (toPoint _)) (SSet.const F.1) ≫ T := by
  obtain ⟨y, hy⟩ := exists_constantFamily hT (𝟙 _) (SSet.const F)
  exact ⟨y, hy.trans (congrArg₂ (fun v w => lift v w ≫ T) (Category.id_comp _)
    (SSet.const_comp F _))⟩

end Products

variable {r t n : ℕ} {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  (hI : IsIdentityOnTuples S) {Hd : Type u} [CommRing Hd]
    [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}
    (hU : IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
    [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    {C : (QCoh (spreadPrestack X BG (Labels.{u} r)) : SSet.{u + 1}) _⦋0⦌}
    {b : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} r))}
    (hb : IsAction χ hχ id (SSet.const C ≫ fromSpreadSheaves X BG r ≫ fibreMap S hS.choose _)
      (halfTwistedFst L _ ≫ crystalsToFibre hG (r + 1)) (b ≫ crystalsToFibre hG (r + 1)))
    {F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}

include hS hG hL hA hI hU hb

/-- **Values of a colour at exterior products** with one module, as functors. -/
theorem areNaturallyEquivalent_comp_exteriorCrystals
    {φ : Fin (n + 1) → Fin (t + 1)} {ψ : Fin (r + 1) → Fin (t + 1)}
    {a : (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} t))}
    (ha : IsAction χ hχ ψ (SSet.const C ≫ fromSpreadSheaves X BG r ≫ fibreMap S hS.choose _)
      (labelPullback L φ ≫ crystalsToFibre hG (t + 1)) (a ≫ crystalsToFibre hG (t + 1)))
    {T} (hT : (qcohMonoidal hq (rootedTuples L (n + 1)).deRham).IsTensorProduct T)
    {T'} (hT' : (qcohMonoidal hq (rootedTuples L (t + 1)).deRham).IsTensorProduct T')
    {E : (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} n))}
    (hE : E ≫ (halfTwistedProd L _).ι =
      lift (underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n)))
        (SSet.const ((halfTwistedFst L _).app _ F).1) ≫ T)
    {E' : (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} t))}
    (hE' : E' ≫ (halfTwistedProd L _).ι =
      lift (underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} t) ≫
        tuplesDiagonal X fun i : Labels.{u} n => (ULift.up (φ i.down) : Labels.{u} t)))
        (SSet.const ((labelPullback L ψ).app _ (b.app _ F)).1) ≫ T') :
    AreNaturallyEquivalent (E ≫ a) E' := by
  refine areNaturallyEquivalent_comp_exterior hS hG hL hA hI hU ha hb (y := SSet.const F) (V := 𝟙 _)
    hT hT' (hE.trans (congrArg₂ (fun v w => lift v w ≫ T) (Category.id_comp _).symm ?_))
    (hE'.trans (congrArg₂ (fun v w => lift v w ≫ T') ?_ ?_))
  · exact (congrArg (· ≫ (halfTwistedProd L _).ι) (SSet.const_comp F _)).symm
  · exact (Prestack.underlyingPullback_comp _ _).trans (congrArg (· ≫ _) (Category.id_comp _).symm)
  · exact (congrArg (· ≫ (halfTwistedProd L _).ι) ((congrArg (· ≫ _) (SSet.const_comp F _)).trans
        (SSet.const_comp _ _))).symm

/-- **Values of a colour are linear over the complexes of vector spaces**, as functors. -/
theorem areNaturallyEquivalent_comp_constantCrystals
    {T} (hT : (qcohMonoidal hq (squareRootGerbe L).deRham).IsTensorProduct T)
    {y : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwisted L}
    (hy : y ≫ (halfTwisted L).ι = lift (underlyingPullback (toPoint _)) (SSet.const F.1) ≫ T)
    {T'} (hT' : (qcohMonoidal hq (rootedTuples L (r + 1)).deRham).IsTensorProduct T')
    {y' : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} r))}
    (hy' : y' ≫ (halfTwistedProd L _).ι =
      lift (underlyingPullback (toPoint _)) (SSet.const (b.app _ F).1) ≫ T') :
    AreNaturallyEquivalent (y ≫ b) y' := by
  refine areNaturallyEquivalent_comp_constant hS hG hL hA hI hU hb (y := SSet.const F) (V := 𝟙 _)
    hT (hy.trans (congrArg₂ (fun v w => lift v w ≫ T) (Category.id_comp _).symm ?_))
    hT' (hy'.trans (congrArg₂ (fun v w => lift v w ≫ T') (Category.id_comp _).symm ?_))
  · exact (SSet.const_comp F (halfTwisted L).ι).symm
  · exact (congrArg (· ≫ (halfTwistedProd L _).ι) (SSet.const_comp F _)).symm

end SatakeTheory.ModuleFibre

namespace SatakeTheory.CoarseFunctor

open SatakeTheory.ModuleFibre

/-- Half-twisted crystals with the same class are isomorphic. -/
theorem nonempty_iso_of_sheafClass_eq {k : Type u} [Field k] [CharZero k]
    {B T : ClassicalPrestack k} {L : StackLine B} {M N : HoHalfTwistedProd L T}
    (h : sheafClass M.as.as.1 = sheafClass N.as.as.1) : Nonempty (M ≅ N) := by
  have := quasicategory_qcoh ((squareRootGerbe L).prod T).deRham
  have := (isStableCategory_halfTwistedProd L T).quasicategory
  obtain ⟨E⟩ := nonempty_fullyFaithful_hoFunctor (F := (halfTwistedProd L T).ι)
    (isFullyFaithful_fullSubcomplex_ι _).toQuasicategory
  obtain ⟨i⟩ := sheafClass_eq_iff.1 h
  exact ⟨E.preimageIso i⟩

/-- **Exterior products** of half-twisted crystals and crystals on the tuples of points. -/
def exteriorProducts {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
    {B : ClassicalPrestack k} (L : StackLine B) (ι : Type u) :
    Set (HoHalfTwistedProd L (pointsStack X ι)) :=
  {W | ∃ (F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌)
    (V : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌), sheafClass W.as.as.1 =
      pullbackClass (Tori.bundlePart X (squareRootGerbe L) ι) (sheafClass F.1) *
        pullbackClass (Tori.tuplePart (squareRootGerbe L) ι) (sheafClass V)}

/-- Exterior products are determined by their classes. -/
theorem nonempty_iso_exteriorCrystals {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {B : ClassicalPrestack k} [Quasicategory (DGAlgebra k)]
    {hq : IsCoCartesianFamily (moduleFamilyProj k)} {L : StackLine B} {ι : Type u} {T}
    (hT : (qcohMonoidal hq
      ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct T)
    {F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    {E : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X ι)}
    (hE : E ≫ (halfTwistedProd L _).ι = lift (underlyingPullback
      (Tori.tuplePart (squareRootGerbe L) ι)) (SSet.const ((halfTwistedFst L _).app _ F).1) ≫ T)
    (V : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌) {W : HoHalfTwistedProd L (pointsStack X ι)}
    (hW : sheafClass W.as.as.1 =
      pullbackClass (Tori.bundlePart X (squareRootGerbe L) _) (sheafClass F.1) *
        pullbackClass (Tori.tuplePart (squareRootGerbe L) _) (sheafClass V)) :
    Nonempty (W ≅ hoObj (E.app _ V)) := by
  have h₁ : (E.app _ V).1 = (lift (underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι))
      (SSet.const ((halfTwistedFst L _).app _ F).1) ≫ T).app _ V :=
    congrArg (fun f : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ⟶
      QCoh ((squareRootGerbe L).prod (pointsStack X ι)).deRham => f.app _ V) hE
  have h₂ : ((halfTwistedFst L (pointsStack X ι)).app _ F).1 =
      (underlyingPullback (Tori.bundlePart X (squareRootGerbe L) ι)).app _ F.1 :=
    congrArg (fun f : (halfTwisted L : SSet.{u + 1}) ⟶
      QCoh ((squareRootGerbe L).prod (pointsStack X ι)).deRham => f.app _ F) (halfTwistedFst_ι L _)
  have h₃ := Tori.sheafClass_lift_tensor hT (underlyingPullback
    (Tori.tuplePart (squareRootGerbe L) ι)) (SSet.const ((halfTwistedFst L _).app _ F).1) V
  rw [← h₁, SSet.const_app_vertex, h₂] at h₃
  refine nonempty_iso_of_sheafClass_eq (hW.trans (Eq.trans ?_ h₃.symm))
  rw [mul_comm, pullbackClass_sheafClass, pullbackClass_sheafClass]

/-- **Exterior products detect isomorphisms** of half-twisted crystals on bundles with a tuple of
points. -/
theorem isIso_of_bijective_exteriorProducts {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (L : StackLine (bunStack X (hopfGroup k H))) (ι : Type u) [Finite ι] [Nonempty ι]
    {M N : HoHalfTwistedProd L (pointsStack X ι)} (f : M ⟶ N)
    (hf : ∀ W : exteriorProducts L ι, Function.Bijective fun g : W.1 ⟶ M => g ≫ f) :
    IsIso f := by
  have := isIso_stackTuples X ι
  choose e he hc using exists_exteriorFunctor L (T := pointsStack X ι)
  let hL := isStableCategory_halfTwisted L
  let hT := isStableCategory_halfTwistedProd L (pointsStack X ι)
  refine isIso_of_generatesUnderColimits
    (fun p : (QCoh (pointsStack X ι).deRham : SSet.{u + 1}) _⦋0⦌ × StableHomotopy hL =>
      (StableHomotopy.map hL hT (e p.1)).obj p.2)
    ((generatesUnderColimits_twistedExteriorCrystals hH L ι).mono ?_) (fun p n => ?_) f fun p => ?_
  · rintro s ⟨F, K, hs⟩
    exact ⟨(K, hoObj F), nonempty_iso_of_sheafClass_eq ((hc K F).trans hs.symm)⟩
  · obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map (hC := hL) (hD := hT) (he p.1)
    exact ⟨(p.1, p.2⟦n⟧), ⟨((StableHomotopy.map hL hT (e p.1)).commShiftIso n).app p.2⟩⟩
  · obtain ⟨K, F⟩ := p
    refine hf ⟨_, F.as.as, (underlyingPullback (inv (stackTuples X ι))).app _ K, (hc K _).trans ?_⟩
    refine congrArg (_ * ·) ?_
    rw [← pullbackClass_sheafClass, pullbackClass_pullbackClass, Tori.tuplePart, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]

end SatakeTheory.CoarseFunctor

end
