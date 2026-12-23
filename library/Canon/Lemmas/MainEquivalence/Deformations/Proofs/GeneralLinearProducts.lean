import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.DiagonalTelescope
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.ExteriorCharacters
import Canon.Lemmas.MainEquivalence.CompactValues.ReachedObjects
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.DirectImageProducts
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.ConnectiveCones
import Canon.Lemmas.MainEquivalence.Groups.LinearFunctions
import Canon.Lemmas.MainEquivalence.Groups.Product
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.SummandOfColours
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FixedValues
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TuplePoint

/-!
# Local systems of the general linear group are reached from products

Let `F` be an exact functor on the sheaves on the local systems of the general linear group that
keeps sums, and let `P` be a compact object.  All maps from `P` to values of `F` are sums of maps
through values at integrals of products of representations at moving points.

The functions on the local systems with values in the quotient of the matrices by pairs of
invertible matrices are direct summands of sums of such integrals, for pairs of representations, and
all sheaves are telescopes of direct images of multiples of these functions.

## Main results

* `SatakeTheory.MainEquivalence.reachedObjects_of_inv`: reached objects, along an equivalence.
* `SatakeTheory.MainEquivalence.reachedObjects_generalLinear`: the theorem.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  SSet Simplicial InfinityCat MonoidalCategory Pretriangulated Functor.LaxMonoidal
  Functor.OplaxMonoidal HopfAlgebra SatakeTheory Triangulated.CompactThick BraidRep
open LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations SatakeTheory.Tori _root_.MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours

/-- Objects reached from a class, along an equivalence. -/
theorem reachedObjects_of_inv {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive E] (G : C ⥤ D) [G.IsEquivalence] {S : ObjectProperty C} {H : C ⥤ E} {P : E} {X : C}
    (h : reachedObjects (fun N => S (G.inv.obj N)) (G.inv ⋙ H) P (G.obj X)) :
    reachedObjects S H P X := by
  refine (reachedObjects S H P).prop_of_iso (G.asEquivalence.unitIso.symm.app X) fun a =>
    AddSubgroup.closure_mono ?_ (h a)
  rintro _ ⟨N, hN, b, f, rfl⟩
  exact ⟨_, hN, b, G.inv.map f, rfl⟩

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{u} D]

/-- **Sheaves on the local systems of the general linear group** are reached from products. -/
theorem reachedObjects_generalLinear [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H) {n : ℕ}
    {u : Fin n → Fin n → H} (hu : IsGeneralLinear (k := k) u) {L : Prestack k}
    {η : classifyingPoints k H ⟶ L.obj} (hη : IsClassifyingStack k H η)
    {V : FDComod.{u, u} k H ⥤ sheafColours L}
    (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))
    {F : StableHomotopy (isStableCategory_qcoh (localSystems X L)) ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F] {P : D}
    (hP : factorsFiniteSums.{u} D P) (W) : reachedObjects (IsProductColour V) F P W := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k (H ⊗[k] H) := .trans (S := H) inferInstance inferInstance
  obtain ⟨hHH, _⟩ := isReductive_tensorProduct hH hH
  have : Algebra.Smooth k (H ⊗[k] H) := hHH.1
  have hη' := isClassifyingStack_productClassifyingMap hη hη
  have hL := isPerfectArtinStack_localSystems (X := X) hH hη
  have hLL := isPerfectArtinStack_localSystems (X := X) hHH hη'
  -- the quotient of matrices
  obtain ⟨Z, f, ζ, hζ⟩ := exists_isAffineQuotient hη' hu.coaction
  let A (U₁ U₂ : FDComod.{u, u} k H) : ColoursQCoh hm (prod L L) :=
    (pullbackColourMap hm (prod.fst L L)).obj (V.obj U₁) ⊗
      (pullbackColourMap hm (prod.snd L L)).obj (V.obj U₂)
  have hA (U₁ U₂) : toSkeleton (A U₁ U₂) = pullbackClass (prod.fst L L) (toSkeleton (V.obj U₁)) *
      pullbackClass (prod.snd L L) (toSkeleton (V.obj U₂)) := by
    rw [Skeleton.toSkeleton_tensorObj, RK1.toSkeleton_pullbackColourMap,
      RK1.toSkeleton_pullbackColourMap]
  have hd := isGroupLikeElem_det hu.isComatrix
  let O := A (characterComodule _ hd) (characterComodule _ hd.antipode)
  have hO : IsRepresentationClass (productClassifyingMap η η)
      (degreeZero (characterComodule _ hu.isGroupLikeElem_determinantRatio)) (toSkeleton O) :=
    hA _ _ ▸ isRepresentationClass_exteriorCharacter hη hη hd hd.antipode _ (hV _) (hV _)
  -- functions on the local systems with values in the quotient
  obtain ⟨U₁, U₂, w, e, he, hw⟩ := hu.exists_hom_functionComodule
  have hN : IsRepresentationClass (productClassifyingMap η η)
      (inDegreeZero (FDComod.externalTensor U₁ U₂).toComod) (toSkeleton (A U₁ U₂)) :=
    hA _ _ ▸ isRepresentationClass_externalTensor hη hη (hV _) (hV _)
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  obtain ⟨R, aR, -⟩ := exists_colourPullback_adjunction (localSystemsMap X f)
    (hasPerfectFibres_of_isAffineMorphism (isAffineMorphism_localSystemsMap (X := X)
      hζ.leftFibrations_points (hζ.isAffineMorphism hη')))
  let aR : pullbackColourMap hm (localSystemsMap X f) ⊣ R := aR
  have hα (K) : Function.Bijective fun φ : K ⟶ R.obj (𝟙_ _) =>
      (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ aR.counit.app _ :=
    (aR.homEquiv K (𝟙_ _)).symm.bijective
  have : HasCoproducts.{u} (sheafColours (localSystems X (prod L L))) :=
    inferInstanceAs (HasCoproducts.{u} (ColoursQCoh hm _))
  obtain ⟨E, ⟨r⟩, e₀, hE⟩ := hζ.exists_retract_functions X hHH hη' he hw hN hα
  -- direct images
  obtain ⟨x₀⟩ := nonempty_tuplePoint X PUnit
  let x := x₀ ≫ entryPoint X PUnit.unit
  have hg := hasPerfectFibres_localSystemsMap_fst (V := L) hL
  obtain ⟨Q, aQ, -⟩ := exists_colourPullback_adjunction _ hg
  let aQ : pullbackColourMap hm (localSystemsMap X (prod.fst L L)) ⊣ Q := aQ
  have hQ := preservesCoproducts_directImage hg aQ
  let K := SatakeTheory.CoarseFunctor.toColours hm (localSystems X L)
  obtain ⟨_, _⟩ := exists_isTriangulated_inv_toColours hm (localSystems X L)
  refine reachedObjects_of_inv K ?_
  obtain ⟨s, a, b, hT⟩ := hu.exists_telescope x hH hη hζ hO hα aQ hQ (K.obj W)
  refine reachedObjects_telescope hP hT fun m => ?_
  let Y := (pullbackColourMap hm (localSystemsMap X (prod.snd L L))).obj (K.obj W)
  let Φ : ColoursQCoh hm (localSystems X (prod L L)) ⥤ ColoursQCoh hm (localSystems X L) :=
    tensorRight ((pullbackColourMap hm (evaluationAt x (prod L L))).obj (tensorPow O m)) ⋙
      tensorRight Y ⋙ Q
  have : PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) Φ := by
    have := hQ (ULift.{u} ℕ)
    have := preservesCoproducts_tensorRight Y (ULift.{u} ℕ)
    have := preservesCoproducts_tensorRight
      ((pullbackColourMap hm (evaluationAt x (prod L L))).obj (tensorPow O m)) (ULift.{u} ℕ)
    exact comp_preservesColimitsOfShape _ _
  refine ObjectProperty.prop_of_retract _ ((r.map Φ).trans
    (Retract.ofIso (PreservesCoproduct.iso Φ fun m : ULift.{u} ℕ => E m.down))) ?_
  refine reachedObjects_sigma hP fun m' => reachedObjects_of_prop ?_
  have hE' : Nonempty (E m'.down ≅ 𝟙_ _) ∨ ∃ m, IsPushedClass (prod.fst _ (tuplesDeRham X
      (Labels.{u} m))) (valuesClass (universalMap X _) fun _ =>
        pullbackClass (prod.fst L L) (toSkeleton (V.obj U₁)) *
          pullbackClass (prod.snd L L) (toSkeleton (V.obj U₂))) (toSkeleton (E m'.down)) := by
    obtain ⟨_ | l⟩ := m'
    · exact .inl e₀
    · exact .inr ⟨l, hA U₁ U₂ ▸ hE l⟩
  obtain ⟨l, U, v, d, hd⟩ := exists_isPushedClass_tensorPow hη hV x (hA _ _) hE' m
  exact isProductColour_directImage hL hL hLL aQ U hd (K.obj W)
    ⟨K.asEquivalence.counitIso.app _⟩

end SatakeTheory.MainEquivalence
