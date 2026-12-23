import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.RanColimits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.VacuumSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.CompactPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.OrbitSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.BoundedLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourTuples
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.PoleNilpotence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.RightAdjoints

/-!
# Lifts of internal homomorphisms for coordinates of framed sheaves

Let `x` be a point of a complete curve.  Half-twisted crystals on the stack of torsors have sheaves
on the bundles with a frame at `x`.  Given is a finite family of coordinates there, whose members
are pushforwards over one further point, and whose largest member is the framed sheaf of a product
of a bundle with a compact crystal.  Then internal homomorphisms from its tensor powers lift to
half-twisted crystals.

## Main results

* `SatakeTheory.CoarseFunctor.exists_homLift`
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Simplicial SSet
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement Limits
  ClassicalLanglands LanglandsTheory LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory.ModuleFibre SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open BraidRep (tensorPow)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type u} [CommRing G]
  [HopfAlgebra k G] [Algebra.FiniteType k G] [ConnectedSpace (PrimeSpectrum G)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (x : (Prestack.algebraPoints X).sections) {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k G Λ}
  {Pd : HopfAlgebra.BorelTorus k H (Module.Dual ℤ Λ)} {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj}
  {S : representationFamily X B ⟶ (automorphicFamily k G X : SSet.{u + 1})}
  {L : StackLine (bunStack X (hopfGroup k G))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {t : newColours (representationFamily.proj X B) ⟶ representationFamily X B}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} (hG : HopfAlgebra.IsReductive k G)
  (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η) (hLd : IsDetLine L)
  (hS : IsSatakeMap P Pd η S)
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0 A)
  (ht : t ≫ representationFamily.proj X B =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X B) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)
  (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X B)
    (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
  {μ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (ranSpread X B)} (hμ : Y.HasColourSections ht i μ)

include hG hH hη hLd hS hi hA ht' hμ

/-- **Internal homomorphisms from the tensor powers of the largest member lift** along the sheaves
of half-twisted crystals on framed bundles, for functors whose left adjoints keep bounds. -/
theorem exists_homLift
    [MonoidalClosed (StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (.all x))))]
    {ι : Type*} [DecidableEq ι] [Fintype ι] (C : CoordinateFamily
      (StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (.all x)))) ι)
    (hC : ∀ I, ∃ c : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
      ((framedBundles x η).obj (.tuples x (Labels.{u} 0))),
        Nonempty (C.obj I ≅ FramedConvolution.tuplePush c))
    {Z : Prestack k} {r : tuplesDeRham X (Labels.{u} 0) ⟶ Z} [IsIso r] {c : SheafClasses B}
    (hc : c ∈ dualisableClasses B) {M : StableHomotopy (isStableCategory_qcoh Z)}
    (hM : factorsFiniteSums.{u} _ M)
    (e : C.obj Finset.univ ≅ (framedProducts x _ (pointSlice.leftFibrations_points B
      (η.left.app _ (trivialTorsor k H))) r c).obj M) :
    ∃ (κ : Type u)
      (E : κ → StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (.all x))))
      (R : ∀ n, HomLift (fun j : (κ × ℤ) × ℕ × Finset ι =>
        (E j.1.1)⟦j.1.2⟧ ⊗ tensorPow (C.obj j.2.2) j.2.1)
          (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
            hoPull (framedToRan x η)) (tensorPow (C.obj Finset.univ) n)),
      (∀ i, factorsFiniteSums.{u} _ (E i)) ∧
      (∀ Y, (∀ i (n : ℤ) (f : (E i)⟦n⟧ ⟶ Y), f = 0) → IsZero Y) ∧
      (∀ n, (R n).LiftsPerm) ∧
      (∀ n j σ, (R n).NaturalAlong j
        ((E j.1.1)⟦j.1.2⟧ ◁ (permPow (C.obj j.2.2) j.2.1 σ).hom)) ∧
      ∀ n a F, IsZero ((C.ihomPow a).obj
        ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
          hoPull (framedToRan x η)).obj F)) → IsZero ((C.ihomPow a).obj
        ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
          hoPull (framedToRan x η)).obj ((R n).left.obj F))) := by
  -- the largest member
  obtain ⟨O, hO, ⟨e'⟩⟩ : ∃ O : (QCoh (spreadPrestack X B (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌,
      sheafClass O ∈ crystalClasses X B (Labels.{u} 0) ∧
        Nonempty (C.obj Finset.univ ≅ (framedColours _ (pointSlice.leftFibrations_points B
          (η.left.app _ (trivialTorsor k H))) (Labels.{u} 0)).obj (hoObj O)) :=
    ⟨((spreadFunctor X fun _ : Labels.{u} 0 => c).obj ((hoPull r).obj M)).as.as, ⟨_, fun _ => c,
      (StableHomotopy.isCardinalCompact_iff (hC := isStableCategory_qcoh _) (isCocomplete_qcoh _)
        ((hoPull r).obj M).as.as).2 (factorsFiniteSums_hoPull_of_isIso r hM), fun _ => hc,
          sheafClass_spreadFunctor X _ ((hoPull r).obj M)⟩, ⟨e⟩⟩
  choose d eC using hC
  -- the actions of colours
  obtain ⟨hL, hC⟩ := leftFibrations_chains (X := X) hG
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hB := isPerfectArtinStack_localSystems (X := X) hH hη
  have hone {s : ℕ} (e : Fin (0 + 1) → Fin s)
      {O : (QCoh (spreadPrestack X B (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
      (N) := isAction_of_sheafClass_eq_one (hC L χ hχ) hL hG hS hF e N hO
  have hμ' := preservesSmallColimits_of_colourSections hG hH hη hB hS.1 hS.2.1 hi hA Y
    (fun e _ hO N => hone e hO N) ht ht' hμ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ (hC L χ hχ) hL hF hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ (hC L χ hχ) hL hF)
  obtain ⟨κ, n, a, ha, ha'⟩ := FramedConvolution.exists_tuplePush_generators (x := x) hH hη hB
    (he := pointSlice.leftFibrations_points B _) (isAffineMorphism_trivialTorsor hη).1
      (isCoCartesianFamily_moduleFamilyProj k)
  have h (m : ℕ) : ∃ R : HomLift (fun j : (κ × ℤ) × ℕ × Finset ι =>
        (FramedConvolution.tuplePush (a j.1.1))⟦j.1.2⟧ ⊗ tensorPow (C.obj j.2.2) j.2.1)
      (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
        hoPull (framedToRan x η)) (tensorPow (C.obj Finset.univ) (m + 1)), R.LiftsPerm ∧
      (∀ j σ, R.NaturalAlong j
        ((FramedConvolution.tuplePush (a j.1.1))⟦j.1.2⟧ ◁ (permPow (C.obj j.2.2) j.2.1 σ).hom)) ∧
      ∀ b F, IsZero ((C.ihomPow b).obj
        ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
          hoPull (framedToRan x η)).obj F)) → IsZero ((C.ihomPow b).obj
        ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
          hoPull (framedToRan x η)).obj (R.left.obj F))) := by
    obtain ⟨b, hb⟩ := exists_isColourValue hS.1 (hC L χ hχ) (L := L) hL hF m
    obtain ⟨T, τ, hT, hτ⟩ := exists_colourIntegral hG hb
    choose R adj using fun C => exists_rightAdjoint_map₂_obj hG hLd (isStableCategory_qcoh _) hT C
    obtain ⟨θ, hθ, hθ', -⟩ := exists_tupleArrows (isCoCartesianFamily_moduleFamilyProj k) ht ht'
      hS.2.1 hU hi Y hμ hb hτ (fun C => (adj C).some) hG
        (fun n : ℕ => Option (ULift.{u} (Fin (n + 1))))
    exact exists_coordinateLift (fun C => (adj C).some) hθ hH hη hB ha' (fun I => (eC I).some) hμ'
      hG hS.2.1 hone hb hT hτ (fun C => hθ') hO e'
  choose R hR hR' hleft using h
  refine ⟨κ, _, fun n => n.casesOn (.zero _ _ _) R, ha, ha', fun n => ?_, fun n => ?_, fun n => ?_⟩
  · exact n.casesOn HomLift.liftsPerm_zero hR
  · exact n.casesOn (fun _ _ => HomLift.naturalAlong_zero _ _) hR'
  · exact n.casesOn (fun _ _ h => h) hleft

end SatakeTheory.CoarseFunctor

end
