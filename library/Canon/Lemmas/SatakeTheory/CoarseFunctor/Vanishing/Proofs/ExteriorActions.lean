import Canon.Lemmas.InfinityCat.Operators.TensorComm
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.TwistedSection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.BundleCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.CrystalActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.MergedActions
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.BaseTensorAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ConstantTensors
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HalfTwistedProducts
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.LabelChange
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TrivialAction

/-!
# Actions of exterior products

A colour `B` at some labels acts on half-twisted crystals.  At more labels the tensor product of its
pullback with a crystal `V` on the tuples of points acts by the tensor product of `V` with the
pullback of its value.

## Main results

* `SatakeTheory.ModuleFibre.isTensorOfSheaves_unit`: the tensor product with a structure sheaf.
* `SatakeTheory.ModuleFibre.IsAction.pullback_labels`: pullbacks of colours.
* `SatakeTheory.ModuleFibre.IsAction.exterior`: the tensor product with a crystal.
* `SatakeTheory.ModuleFibre.IsAction.exteriorProduct`: the values of colours at exterior products.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory DerivedGeometry.Prestack InfinityCat.Operators
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.ModuleFibre

/-- The tensor product with a structure sheaf. -/
theorem isTensorOfSheaves_unit {k : Type u} [Field k] [CharZero k] {K : SSet.{u + 1}}
    {Y : Prestack k} {O : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = 1) (B : K ⟶ (QCoh Y : SSet.{u + 1})) :
    IsTensorOfSheaves ![SSet.const O, B] B := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := quasicategory_qcoh Y
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcohMonoidal hq Y)
  have h := (LanglandsSpectral.RK1.areNaturallyEquivalent_tensor_of_eq_one hq hO hT).comp_left B
  rw [comp_lift_assoc, SSet.comp_const, Category.comp_id] at h
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_pair hT
    ((areNaturallyEquivalent_tensor_comm (C := qcohMonoidal hq Y) hT _ _).trans h)
  exact ht.isTensorOfSheaves

variable {n m : ℕ} {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {K : SSet.{u + 1}}

include hG hL hA in
/-- **The pullback of a colour along labels** acts as the colour at these labels, if the structure
sheaf acts trivially. -/
theorem IsAction.pullback_labels {φ : Fin (m + 1) → Fin (n + 1)}
    {B : K ⟶ (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1})}
    {O : (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
    {z a : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject (n + 1))) : SSet.{u + 1})}
    (h₀ : IsAction χ hχ id (SSet.const O ≫ fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _) z z)
    (h : IsAction χ hχ φ (B ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _) z a) :
    IsAction χ hχ id ((B ≫ underlyingPullback (spreadDiagonal X BG fun i : Labels.{u} m =>
      (ULift.up (φ i.down) : Labels.{u} n))) ≫ fromSpreadSheaves X BG n ≫
        fibreMap S hS.choose _) z a := by
  refine IsAction.merge hG hL hA hS (φ := id) (ψ := φ)
    (fun i => ⟨LanglandsStatement.HeckeActionOperad.leftLabel n m i, congrFun
      (elimLabels_comp_leftLabel id _) i⟩) ?_ h₀ h
  have e : SSet.const O ≫ underlyingPullback (spreadDiagonal X BG fun i : Labels.{u} n =>
      (ULift.up (id i.down) : Labels.{u} n)) = (SSet.const O : K ⟶ _) :=
    (congrArg (SSet.const O ≫ ·) ((congrArg _ (spreadDiagonal_id X BG)).trans
      (Prestack.underlyingPullback_id _))).trans (Category.comp_id _)
  rw [e]
  exact isTensorOfSheaves_unit hO _

include hL hA in
/-- **A crystal on the tuples and a colour at some labels** act by the exterior product of the
crystal with the value of the colour. -/
theorem IsAction.exterior (hI : IsIdentityOnTuples S) {Hd : Type u} [CommRing Hd]
    [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}
    (hU : IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
    [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    (φ : Fin (m + 1) → Fin (n + 1))
    {B : K ⟶ (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1})}
    {y : K ⟶ (halfTwisted L : SSet.{u + 1})}
    {x : K ⟶ (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1})}
    (h : IsAction χ hχ id (B ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
      (y ≫ halfTwistedFst L _ ≫ crystalsToFibre hG (m + 1)) (x ≫ crystalsToFibre hG (m + 1)))
    {V : K ⟶ (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1})}
    {c : K ⟶ (QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1})}
    (hc : IsTensorOfSheaves ![V ≫ underlyingPullback (spreadProj X BG (Labels.{u} n)),
      B ≫ underlyingPullback (spreadDiagonal X BG fun i : Labels.{u} m =>
        (ULift.up (φ i.down) : Labels.{u} n))] c)
    {T} (hT : (qcohMonoidal hq (rootedTuples L (n + 1)).deRham).IsTensorProduct T)
    {x' : K ⟶ (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1})}
    (hx : x' ≫ (halfTwistedProd L _).ι =
      lift (V ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n)))
        ((x ≫ labelPullback L φ) ≫ (halfTwistedProd L _).ι) ≫ T) :
    IsAction χ hχ id (c ≫ fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _)
      (y ≫ halfTwistedFst L _ ≫ crystalsToFibre hG (n + 1)) (x' ≫ crystalsToFibre hG (n + 1)) := by
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (spreadPrestack X BG (Labels.{u} n)))
  have hm := (CoarseFunctor.carries_halfTwistedFst (L := L) hG hA (m := 0) (n := n + 1)
    (relabelModule _ Fin.elim0)).precomp y
  have h₁ := h.relabel hG hL hA (l := φ)
    ((CoarseFunctor.carries_halfTwistedFst (L := L) hG hA (relabelModule _ _)).precomp y)
    (carries_comp_labelPullback hG hA (relabelModule _ _) x)
  have h₂ := IsAction.pullback_labels hS hG hL hA hO
    (Tori.isAction_structureSheaf hS hU hG hL hA hm hO) h₁
  rw [← Tori.actingTuple_eq_tuplePart] at hx
  obtain ⟨_, _, _, hu⟩ := exists_isPointwiseTensorOf_pair hT
    ((congrArg (AreNaturallyEquivalent _) hx).mpr (areNaturallyEquivalent_refl _))
  exact h₂.tensor_base hS hI hG hL hA hc hm hu

include hL hA in
/-- **Colours act on exterior products** through their values at the crystals on bundles. -/
theorem IsAction.exteriorProduct (hI : IsIdentityOnTuples S) {Hd : Type u} [CommRing Hd]
    [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}
    (hU : IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
    [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    (ψ : Fin (m + 1) → Fin (n + 1))
    {B : K ⟶ (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1})}
    {y : K ⟶ (halfTwisted L : SSet.{u + 1})}
    {x : K ⟶ (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1})}
    (h : IsAction χ hχ id (B ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
      (y ≫ halfTwistedFst L _ ≫ crystalsToFibre hG (m + 1)) (x ≫ crystalsToFibre hG (m + 1)))
    {V : K ⟶ (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1})}
    {T} (hT : (qcohMonoidal hq (rootedTuples L (n + 1)).deRham).IsTensorProduct T)
    {z z' : K ⟶ (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1})}
    (hz : z ≫ (halfTwistedProd L _).ι =
      lift (V ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n)))
        ((y ≫ halfTwistedFst L _) ≫ (halfTwistedProd L _).ι) ≫ T)
    (hz' : z' ≫ (halfTwistedProd L _).ι =
      lift (V ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n)))
        ((x ≫ labelPullback L ψ) ≫ (halfTwistedProd L _).ι) ≫ T) :
    IsAction χ hχ ψ (B ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
      (z ≫ crystalsToFibre hG (n + 1)) (z' ≫ crystalsToFibre hG (n + 1)) := by
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  obtain ⟨T', hT'⟩ := Operators.exists_tensorProduct
    (qcohMonoidal hq (spreadPrestack X BG (Labels.{u} n)))
  let V' := V ≫ underlyingPullback (spreadProj X BG (Labels.{u} n))
  let B' := B ≫ underlyingPullback (spreadDiagonal X BG fun i : Labels.{u} m =>
    (ULift.up (ψ i.down) : Labels.{u} n))
  obtain ⟨_, _, _, hc⟩ := exists_isPointwiseTensorOf_pair hT'
    (areNaturallyEquivalent_refl (lift V' B' ≫ T'))
  have hc := hc.isTensorOfSheaves
  have h₁ := h.exterior hS hG hL hA hI hU ψ hc hT hz'
  have hm := (CoarseFunctor.carries_halfTwistedFst (L := L) hG hA (m := 0) (n := n + 1)
    (relabelModule _ Fin.elim0)).precomp y
  have hm := (congrArg (Carries _ _ _) (Category.assoc y (halfTwistedFst L _) _).symm).mp hm
  have h₂ := CoarseFunctor.isAction_exteriorCrystals hS hI hU hG hL hA
    (N := y ≫ halfTwistedFst L _) (N' := z) hm hT hz
  obtain ⟨a, ha⟩ := exists_isAction hG hL hA ψ
    (B ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _) (z ≫ crystalsToFibre hG (n + 1))
  have h₃ := IsAction.merge hG hL hA hS (φ := id) (ψ := ψ) (e := id)
    (fun i => ⟨LanglandsStatement.HeckeActionOperad.leftLabel n m i, congrFun
      (elimLabels_comp_leftLabel id _) i⟩) (N := lift V' B' ≫ T') ?_ h₂ ha
  · exact ha.of_areNaturallyEquivalent hA hR.1 (areNaturallyEquivalent_refl _)
      (areNaturallyEquivalent_refl _) (h₃.unique hG hL hA h₁)
  · have e : V' ≫ underlyingPullback (spreadDiagonal X BG fun i : Labels.{u} n =>
        (ULift.up (id i.down) : Labels.{u} n)) = V' :=
      (congrArg (V' ≫ ·) ((congrArg _ (spreadDiagonal_id X BG)).trans
        (Prestack.underlyingPullback_id _))).trans (Category.comp_id _)
    rw [e]
    exact hc

end SatakeTheory.ModuleFibre

end
