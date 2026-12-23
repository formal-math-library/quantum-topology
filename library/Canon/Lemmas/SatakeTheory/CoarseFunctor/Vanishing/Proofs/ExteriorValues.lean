import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Operators.TensorFunctorial
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.StableProduct
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ExteriorActions
import Canon.Lemmas.SatakeTheory.DeRhamLine.ConstantSheaves
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HalfTwistedTensors
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.TupleLabels

/-!
# Values of colours at exterior products

One colour over the tuples of points with some labels acts on half-twisted crystals on the bundles.
At more labels it acts on exterior products of such crystals with crystals on the tuples with the
other labels: the values are the exterior products with its values.  All statements are for families
of crystals.

## Main results

* `SatakeTheory.ModuleFibre.exists_exteriorFamily`: exterior products with crystals on the tuples.
* `SatakeTheory.ModuleFibre.exists_constantFamily`: tensor products with complexes of vector spaces.
* `SatakeTheory.ModuleFibre.areNaturallyEquivalent_comp_exterior`
* `SatakeTheory.ModuleFibre.areNaturallyEquivalent_comp_constant`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory DerivedGeometry.Prestack InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.ModuleFibre

section Products

variable {k : Type u} [Field k] [CharZero k] {K : SSet.{u + 1}}

/-- Half-twisted crystals on the bundles, with a tuple at other labels. -/
theorem halfTwistedFst_comp_labelPullback {H : Type u} [CommRing H] [HopfAlgebra k H]
    {X : Over (Spec (CommRingCat.of k))} (L : StackLine (bunStack X (hopfGroup k H))) {n t : ℕ}
    (φ : Fin n → Fin t) : halfTwistedFst L _ ≫ labelPullback L φ = halfTwistedFst L _ := by
  rw [← cancel_mono (halfTwistedProd L _).ι, Category.assoc, labelPullback_ι, ← Category.assoc,
    CoarseFunctor.halfTwistedFst_ι, CoarseFunctor.halfTwistedFst_ι, Category.assoc]
  exact congrArg ((halfTwisted L).ι ≫ ·) ((Prestack.underlyingPullback_comp _ _).symm.trans
    (congrArg _ (Tori.bundleRelabel_bundlePart _ _)))

/-- Pullback along the identity of the labels. -/
theorem labelPullback_id {H : Type u} [CommRing H] [HopfAlgebra k H]
    {X : Over (Spec (CommRingCat.of k))} (L : StackLine (bunStack X (hopfGroup k H))) (n : ℕ) :
    labelPullback L (id : Fin n → Fin n) = 𝟙 _ := by
  let ι := ULift.{u} (Fin n)
  let f := ClassicalPrestack.deRhamMap
    (Tori.bundleRelabel (X := X) (squareRootGerbe L) (id : ι → ι))
  have := Tori.isIso_lift_bundlePart X (squareRootGerbe L) ι
  have hf : f = 𝟙 _ := by
    rw [← cancel_mono (prod.lift (Tori.bundlePart X (squareRootGerbe L) ι) (Tori.tuplePart _ ι))]
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, Prestack.prod.lift_fst, Category.id_comp, Prestack.prod.lift_fst]
      exact Tori.bundleRelabel_bundlePart _ _
    · rw [Category.assoc, Prestack.prod.lift_snd, Category.id_comp, Prestack.prod.lift_snd]
      exact (Tori.bundleRelabel_tuplePart _ _).trans
        ((congrArg (_ ≫ ·) (tuplesDiagonal_id X)).trans (Category.comp_id _))
  rw [← cancel_mono (halfTwistedProd L _).ι, labelPullback_ι, Category.id_comp]
  exact (congrArg ((halfTwistedProd L _).ι ≫ underlyingPullback ·) hf).trans
    ((congrArg (_ ≫ ·) (Prestack.underlyingPullback_id _)).trans (Category.comp_id _))

variable [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Half-twisted crystals have exterior products with crystals on the tuples**, in families. -/
theorem exists_exteriorFamily {X : Over (Spec (CommRingCat.of k))} {B : ClassicalPrestack k}
    {L : StackLine B} {ι : Type u} {T} (hT : (qcohMonoidal hq
      ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct T)
    (V : K ⟶ (QCoh (tuplesDeRham X ι) : SSet.{u + 1}))
    (x : K ⟶ (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1})) :
    ∃ z : K ⟶ (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}),
      z ≫ (halfTwistedProd L _).ι =
        lift (V ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι))
          (x ≫ (halfTwistedProd L _).ι) ≫ T :=
  ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ fun v => (vertex_mem_fullSubcomplex_iff _).1
    (Tori.mem_halfTwistedProd_tuplePart (x.app _ v).2 (V.app _ v) (by
      rw [Tori.sheafClass_lift_tensor hT, mul_comm, pullbackClass_sheafClass]
      rfl))), Subcomplex.lift_ι _ _⟩

/-- **Half-twisted crystals have tensor products with complexes of vector spaces**, in families. -/
theorem exists_constantFamily {B : ClassicalPrestack k} {L : StackLine B} {T}
    (hT : (qcohMonoidal hq (squareRootGerbe L).deRham).IsTensorProduct T)
    (V : K ⟶ (QCoh (point k) : SSet.{u + 1})) (y : K ⟶ (halfTwisted L : SSet.{u + 1})) :
    ∃ z : K ⟶ (halfTwisted L : SSet.{u + 1}), z ≫ (halfTwisted L).ι =
      lift (V ≫ underlyingPullback (toPoint _)) (y ≫ (halfTwisted L).ι) ≫ T := by
  refine ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ fun v => ?_), Subcomplex.lift_ι _ _⟩
  refine Tori.isNegatedBy_mul (gerbeCentre L) (gerbeCentre_mul_self L) (squareRootGerbeProj L)
    (fun _ => rfl) ((vertex_mem_fullSubcomplex_iff _).1 (y.app _ v).2)
    ((underlyingPullback (toPoint _)).app _ (V.app _ v)) ?_
  rw [Tori.sheafClass_lift_tensor hT, mul_comm, pullbackClass_sheafClass]
  refine congrArg (fun c => _ * c) (congrArg sheafClass ?_)
  exact congrArg (fun f : (QCoh (point k) : SSet.{u + 1}) ⟶ _ => f.app _ (V.app _ v))
    ((congrArg underlyingPullback (toPoint_ext _ (ClassicalPrestack.deRhamMap
      (squareRootGerbeProj L) ≫ toPoint _))).trans (Prestack.underlyingPullback_comp _ _))

/-- **Pullbacks of tensor products** in full subcategories. -/
theorem areNaturallyEquivalent_comp_of_tensor {A B : Prestack k} {f : A ⟶ B}
    {R : (QCoh B : SSet.{u + 1}).Subcomplex} {P : Set ((QCoh A : SSet.{u + 1}) _⦋0⦌)}
    {g : (R : SSet.{u + 1}) ⟶ InfinityCat.fullSubcomplex (QCoh A : SSet.{u + 1}) P}
    (hg : g ≫ (InfinityCat.fullSubcomplex (QCoh A : SSet.{u + 1}) P).ι =
      R.ι ≫ underlyingPullback f) {T} (hT : (qcohMonoidal hq B).IsTensorProduct T) {T'}
    (hT' : (qcohMonoidal hq A).IsTensorProduct T') {V W : K ⟶ (QCoh B : SSet.{u + 1})}
    {z : K ⟶ R} (hz : z ≫ R.ι = lift V W ≫ T)
    {z' : K ⟶ InfinityCat.fullSubcomplex (QCoh A : SSet.{u + 1}) P}
    (hz' : z' ≫ (InfinityCat.fullSubcomplex (QCoh A : SSet.{u + 1}) P).ι =
      lift (V ≫ underlyingPullback f) (W ≫ underlyingPullback f) ≫ T') :
    AreNaturallyEquivalent (z ≫ g) z' := by
  have := quasicategory_qcoh A
  refine areNaturallyEquivalent_of_comp_ι (AreNaturallyEquivalent.symm ?_)
  rw [hz', Category.assoc, hg, ← Category.assoc, hz]
  exact areNaturallyEquivalent_lift_comp_tensor (C := qcohMonoidal hq B) (D := qcohMonoidal hq A)
    (isSymMonFunctor_pullback hq f) hT hT' V W

end Products

variable {r t n : ℕ} {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {K : SSet.{u + 1}}

include hL hA in
/-- **Values of a colour at exterior products** are exterior products with its values. -/
theorem areNaturallyEquivalent_comp_exterior (hI : IsIdentityOnTuples S) {Hd : Type u} [CommRing Hd]
    [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}
    (hU : IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
    [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    {φ : Fin (n + 1) → Fin (t + 1)} {ψ : Fin (r + 1) → Fin (t + 1)}
    {C : (QCoh (spreadPrestack X BG (Labels.{u} r)) : SSet.{u + 1}) _⦋0⦌}
    {a : (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} t))}
    (ha : IsAction χ hχ ψ (SSet.const C ≫ fromSpreadSheaves X BG r ≫ fibreMap S hS.choose _)
      (labelPullback L φ ≫ crystalsToFibre hG (t + 1)) (a ≫ crystalsToFibre hG (t + 1)))
    {b : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} r))}
    (hb : IsAction χ hχ id (SSet.const C ≫ fromSpreadSheaves X BG r ≫ fibreMap S hS.choose _)
      (halfTwistedFst L _ ≫ crystalsToFibre hG (r + 1)) (b ≫ crystalsToFibre hG (r + 1)))
    {y : K ⟶ (halfTwisted L : SSet.{u + 1})}
    {V : K ⟶ (QCoh (tuplesDeRham X (Labels.{u} n)) : SSet.{u + 1})}
    {T} (hT : (qcohMonoidal hq (rootedTuples L (n + 1)).deRham).IsTensorProduct T)
    {T'} (hT' : (qcohMonoidal hq (rootedTuples L (t + 1)).deRham).IsTensorProduct T')
    {z : K ⟶ (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1})}
    (hz : z ≫ (halfTwistedProd L _).ι =
      lift (V ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n)))
        ((y ≫ halfTwistedFst L _) ≫ (halfTwistedProd L _).ι) ≫ T)
    {z' : K ⟶ (halfTwistedProd L (pointsStack X (Labels.{u} t)) : SSet.{u + 1})}
    (hz' : z' ≫ (halfTwistedProd L _).ι =
      lift ((V ≫ underlyingPullback (tuplesDiagonal X fun i : Labels.{u} n =>
          (ULift.up (φ i.down) : Labels.{u} t))) ≫
        underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} t)))
        (((y ≫ b) ≫ labelPullback L ψ) ≫ (halfTwistedProd L _).ι) ≫ T') :
    AreNaturallyEquivalent (z ≫ a) z' := by
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  obtain ⟨z₁, hz₁⟩ := exists_exteriorFamily hT' (V ≫ underlyingPullback (tuplesDiagonal X
    fun i : Labels.{u} n => (ULift.up (φ i.down) : Labels.{u} t))) (y ≫ halfTwistedFst L _)
  have h₁ := ha.precomp z
  have h₂ := hb.precomp y
  rw [← Category.assoc, SSet.comp_const] at h₁ h₂
  have h₃ := IsAction.exteriorProduct hS hG hL hA hI hU ψ (B := SSet.const C) (x := y ≫ b)
    ((congrArg (IsAction χ hχ _ _ _) (Category.assoc _ _ _).symm).mp h₂) hT' hz₁ hz'
  have e₁ : (V ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} n))) ≫
      underlyingPullback (ClassicalPrestack.deRhamMap (relabel L fun i : Labels.{u} n =>
        (ULift.up (φ i.down) : Labels.{u} t))) =
      (V ≫ underlyingPullback (tuplesDiagonal X fun i : Labels.{u} n =>
        (ULift.up (φ i.down) : Labels.{u} t))) ≫
          underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} t)) := by
    rw [Category.assoc, Category.assoc, ← Prestack.underlyingPullback_comp,
      ← Prestack.underlyingPullback_comp]
    exact congrArg (V ≫ underlyingPullback ·) (Tori.bundleRelabel_tuplePart _ _)
  have e₂ : ((y ≫ halfTwistedFst L _) ≫ (halfTwistedProd L _).ι) ≫
      underlyingPullback (ClassicalPrestack.deRhamMap (relabel L fun i : Labels.{u} n =>
        (ULift.up (φ i.down) : Labels.{u} t))) =
      (y ≫ halfTwistedFst L _) ≫ (halfTwistedProd L _).ι := by
    rw [Category.assoc, ← halfTwistedFst_comp_labelPullback L φ, Category.assoc, Category.assoc,
      Category.assoc, labelPullback_ι]
    rfl
  have h₄ : AreNaturallyEquivalent (z ≫ labelPullback L φ) z₁ :=
    areNaturallyEquivalent_comp_of_tensor (labelPullback_ι L φ) hT hT' hz
      (hz₁.trans (congrArg₂ (fun v w => lift v w ≫ T') e₁.symm e₂.symm))
  have h₅ := h₁.of_areNaturallyEquivalent hA hR.1 (areNaturallyEquivalent_refl _)
    (h₄.comp_right (crystalsToFibre hG (t + 1))) (areNaturallyEquivalent_refl _)
  have := (CoarseFunctor.isStableCategory_halfTwistedProd L
    (pointsStack X (Labels.{u} t))).quasicategory
  exact (isEquivalence_crystalsToFibre hG (t + 1)).cancel_right (h₅.unique hG hL hA h₃)

include hL hA in
/-- **Values of a colour are linear over the complexes of vector spaces.** -/
theorem areNaturallyEquivalent_comp_constant (hI : IsIdentityOnTuples S) {Hd : Type u}
    [CommRing Hd] [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}
    (hU : IsUnitalAt (satakeFamily.proj hχ S)
      (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
    [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    {C : (QCoh (spreadPrestack X BG (Labels.{u} r)) : SSet.{u + 1}) _⦋0⦌}
    {b : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} r))}
    (hb : IsAction χ hχ id (SSet.const C ≫ fromSpreadSheaves X BG r ≫ fibreMap S hS.choose _)
      (halfTwistedFst L _ ≫ crystalsToFibre hG (r + 1)) (b ≫ crystalsToFibre hG (r + 1)))
    {y y' : K ⟶ (halfTwisted L : SSet.{u + 1})} {V : K ⟶ (QCoh (point k) : SSet.{u + 1})}
    {T} (hT : (qcohMonoidal hq (squareRootGerbe L).deRham).IsTensorProduct T)
    (hy : y' ≫ (halfTwisted L).ι =
      lift (V ≫ underlyingPullback (toPoint _)) (y ≫ (halfTwisted L).ι) ≫ T)
    {T'} (hT' : (qcohMonoidal hq (rootedTuples L (r + 1)).deRham).IsTensorProduct T')
    {z : K ⟶ (halfTwistedProd L (pointsStack X (Labels.{u} r)) : SSet.{u + 1})}
    (hz : z ≫ (halfTwistedProd L _).ι =
      lift (V ≫ underlyingPullback (toPoint _)) ((y ≫ b) ≫ (halfTwistedProd L _).ι) ≫ T') :
    AreNaturallyEquivalent (y' ≫ b) z := by
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  let V' := V ≫ underlyingPullback (toPoint (tuplesDeRham X (Labels.{u} r)))
  obtain ⟨z₁, hz₁⟩ := exists_exteriorFamily hT' V' (y ≫ halfTwistedFst L _)
  have h₁ := hb.precomp y'
  have h₂ := hb.precomp y
  rw [← Category.assoc, SSet.comp_const] at h₁ h₂
  have e₁ : V' ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) (Labels.{u} r)) =
      V ≫ underlyingPullback (toPoint _) := by
    rw [Category.assoc, ← Prestack.underlyingPullback_comp, DeRhamLine.comp_toPoint]
  have h₃ := IsAction.exteriorProduct hS hG hL hA hI hU id (B := SSet.const C) (x := y ≫ b)
    ((congrArg (IsAction χ hχ _ _ _) (Category.assoc _ _ _).symm).mp h₂) hT' hz₁ (z' := z)
      (by rw [hz, e₁, labelPullback_id, Category.comp_id])
  have h₄ : AreNaturallyEquivalent (y' ≫ halfTwistedFst L _) z₁ := by
    refine areNaturallyEquivalent_comp_of_tensor (CoarseFunctor.halfTwistedFst_ι L _) hT hT' hy
      (hz₁.trans (congrArg₂ (fun v w => lift v w ≫ T') (e₁.trans ?_) ?_))
    · rw [Category.assoc, ← Prestack.underlyingPullback_comp, DeRhamLine.comp_toPoint]
    · rw [Category.assoc, Category.assoc, CoarseFunctor.halfTwistedFst_ι]
      rfl
  have h₅ := h₁.of_areNaturallyEquivalent hA hR.1 (areNaturallyEquivalent_refl _)
    (h₄.comp_right (crystalsToFibre hG (r + 1))) (areNaturallyEquivalent_refl _)
  have := (CoarseFunctor.isStableCategory_halfTwistedProd L
    (pointsStack X (Labels.{u} r))).quasicategory
  exact (isEquivalence_crystalsToFibre hG (r + 1)).cancel_right (h₅.unique hG hL hA h₃)

end SatakeTheory.ModuleFibre

end
