import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TensorClasses
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.GeneratedProducts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ColourGenerators
import Canon.Lemmas.MainEquivalence.TStructure.KilledParts
import Canon.Lemmas.MainEquivalence.TStructure.ReadDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.RepresentationBound
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.FramedModel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsAtPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.RationalPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualRepresentations
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ExteriorClasses

/-!
# Values of representations at a point and the left adjoint of a Langlands functor

Let a Langlands functor `c` with left adjoint `e` kill the part of negative degrees of the values of
the representations at the points of the curve at the half-twisted crystals of degrees at least
zero.  If `e K` has degrees at most `b`, so has `e (V ⊗ K)` for the value `V` of any representation
at any point.  So there is one bound for the products of all these values with one compact colour.

## Main results

* `SatakeTheory.MainEquivalence.le_leftAdjoint_evaluation`: one representation.
* `SatakeTheory.MainEquivalence.exists_forall_le_leftAdjoint_of_truncLT`: compact colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry DerivedGeometry.Prestack
  InfinityCat LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.Tori Triangulated MonoidalCategory
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] uniqueLabels

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {t : TStructure (StableHomotopy (isStableCategory_halfTwisted L))}
  (hex : ∀ {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))},
    IsColourValue hS.1 hG' b → ∀ p (O : RepresentationSheaf X η) F, t.ge 0 F →
      IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c).obj ((t.truncLT 0).obj
          ((StableHomotopy.map _ _ (actionAtPoint b p O.1)).obj F))))
  (x : point k ⟶ schemeDeRham X)

include hG hGd hη hc hc' adj hex

/-- **Values of representations at a point** do not raise the degrees of the left adjoint. -/
theorem le_leftAdjoint_evaluation {K : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    {a : ℤ} (hK : t.le a (e.obj K)) {V : FDComod.{u, u} k Hd} {v : SheafClasses BG}
    (hv : IsRepresentationClass η (degreeZero V) v) :
    t.le a (e.obj ((hoTensor (pullbackClass (evaluationAt x BG) v)).obj K)) := by
  have := (isStableCategory_halfTwisted L).quasicategory
  have : Quasicategory (QCoh (localSystems X BG) : SSet.{u + 1}) :=
    (isStableCategory_qcoh (localSystems X BG)).quasicategory
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc
  let := adj.leftAdjointCommShift ℤ
  obtain ⟨χ, hχ, h⟩ := exists_map_actionAtPoint_iso hG hGd hη hS hc'
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨b, hb⟩ := exists_isColourValue hS.1 (hglobal L χ hχ) hlocal
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) 0
  obtain ⟨z, p, hz, hp⟩ := exists_withConstant_entryPoint (ι := Labels.{u} 0) x
  obtain ⟨W, -, hW⟩ := exists_exactPairing_of_isRepresentationClass hη V
  obtain ⟨χ', hχ', -⟩ := exists_representationClass hη
  obtain ⟨o, rfl⟩ : ∃ o : sheafColours BG, toSkeleton o = v := Quotient.exists_rep v
  obtain ⟨o', ho'⟩ : ∃ o' : sheafColours BG, toSkeleton o' = χ' W := Quotient.exists_rep _
  have hW' := ho' ▸ hχ' W
  obtain ⟨_⟩ := hW hv hW'
  let _ := Functor.Monoidal.mapExactPairing (LanglandsSpectral.colourPullback (evaluationAt x BG))
    o o'
  obtain ⟨a'⟩ := nonempty_adjunction_tensorClass
    ((LanglandsSpectral.colourPullback (evaluationAt x BG)).obj o)
    ((LanglandsSpectral.colourPullback (evaluationAt x BG)).obj o')
  rw [toSkeleton_colourPullback, toSkeleton_colourPullback] at a'
  obtain ⟨O, hO⟩ := exists_sheafClass_eq
    (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) (toSkeleton o'))
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_halfTwisted L) (preservesSmallColimits_actionAtPoint p O hG hb)
  refine t.le_leftAdjoint_of_truncLT adj (Φ := StableHomotopy.map _ _ (actionAtPoint b p O))
    (W := hoTensor _) a' (fun F hF => hex hb p ⟨O, W, _, hW', hO⟩ F hF) (fun F => ?_) hK
  have h' := h hb (hp _) hO F
  rwa [hz] at h'

/-- **One bound for compact colours** and the values of all representations at a point. -/
theorem exists_forall_le_leftAdjoint_of_truncLT
    (ht : ∀ A, factorsFiniteSums.{u} _ A → ∃ n, t.IsLE A n) {J : Type*}
    {V : J → FDComod.{u, u} k Hd} {y : J → SheafClasses BG}
    (hy : ∀ j, IsRepresentationClass η (degreeZero (V j)) (y j)) {ι : Type*} [Fintype ι]
    {W : ι → FDComod.{u, u} k Hd} {v : ι → SheafClasses BG}
    (hv : ∀ i, IsRepresentationClass η (degreeZero (W i)) (v i))
    {N : ι → StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} 0)))}
    (hN : ∀ i, factorsFiniteSums.{u} _ (N i))
    {E : ι → (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (hE : ∀ i, IsColour (universalMap X BG) (fun _ : Labels.{u} 0 => v i) (N i) (hoObj (E i))) :
    ∃ a, ∀ j, t.le a (e.obj ((hoTensor (pullbackClass (evaluationAt x BG) (y j) *
      ∏ i, sheafClass (E i))).obj (unitObject _))) := by
  have : Algebra.Smooth k Hd := hGd.1
  have hY : IsPerfectArtinStack (localSystems X BG) :=
    LanglandsSpectral.isPerfectArtinStack_localSystems hGd hη
  have := (isStableCategory_halfTwisted L).quasicategory
  have : Quasicategory (QCoh (localSystems X BG) : SSet.{u + 1}) :=
    (isStableCategory_qcoh (localSystems X BG)).quasicategory
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := isStableCategory_halfTwisted L)
    (isCocomplete_halfTwisted L)
  have := FurtherTheory.StableHomotopy.hasCoproducts
    (hC := isStableCategory_qcoh (localSystems X BG)) (isCocomplete_qcoh _)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c) :=
    DiscreteDiagram.preservesCoproducts.{u, u + 1} _ (isCocomplete_halfTwisted L) fun S hS =>
      (preservesSmallColimits_iff _).1 hc _ fun _ => hS
  let q := ∏ i, sheafClass (E i)
  let K := (hoTensor q).obj (unitObject (localSystems X BG))
  have hq : q ∈ dualisableClasses (localSystems X BG) := Submonoid.prod_mem _ fun i _ =>
    (_root_.MainEquivalence.factorsFiniteSums_iff_mem_dualisableClasses hY).1
      ((hE i).factorsFiniteSums X hη hGd hY
        (fun _ => mem_dualisableClasses_of_isRepresentationClass hη (hv i)) (hN i))
  have hK' : sheafClass K.as.as = q := (sheafClass_hoTensor q _).trans
    ((congrArg (· * q) (sheafClass_structureSheaf (localSystems X BG))).trans (one_mul q))
  have hK : factorsFiniteSums.{u} _ K :=
    (_root_.MainEquivalence.factorsFiniteSums_iff_mem_dualisableClasses hY).2 (hK' ▸ hq)
  obtain ⟨a, ha⟩ := ht _ (Triangulated.factorsFiniteSums_obj adj hK)
  refine ⟨a, fun j => ?_⟩
  obtain ⟨i⟩ := nonempty_tensorClass_mul_iso q (pullbackClass (evaluationAt x BG) (y j))
  rw [mul_comm]
  exact (t.le a).prop_of_iso (e.mapIso (i.app (unitObject (localSystems X BG))))
    (le_leftAdjoint_evaluation hG hGd hη hS hc hc' adj hex x ha.le (hy j))

end SatakeTheory.MainEquivalence
