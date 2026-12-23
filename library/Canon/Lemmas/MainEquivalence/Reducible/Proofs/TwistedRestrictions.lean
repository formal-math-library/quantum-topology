import Canon.Lemmas.MainEquivalence.CurveClasses.LineDegree
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.EdgeTerms

/-!
# Maps from the vacuum object to twisted restrictions

Let `P` be the attractor of a dominant one-parameter group of the dual group and `e` the left
adjoint of a Langlands functor.  The vacuum object has no maps to the images under `e` of the direct
images of twisted restrictions of representations to `P` of negative weight.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_twistedReps`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack Limits Pretriangulated LanglandsStatement LanglandsTheory
  LanglandsSpectral LanglandsSpectral.RankOne ClassicalLanglands HopfAlgebra SatakeTheory
  SatakeTheory.DerivedFoundations SatakeTheory.Parabolic PositiveGradedBialgebra
  SatakeTheory.CoarseFunctor _root_.MainEquivalence
  MonoidalCategory

open LanglandsTheory.RanTuples (Labels)
open Triangulated.CompactThick (factorsFiniteSums telescopeMap)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {l : Module.Dual ℤ Λ →+ ℤ} (x : point k ⟶ schemeDeRham X)
  {B : Type u} [CommRing B] [HopfAlgebra k B] {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}
  {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
  {ι' : ParabolicFunctions Pd.torus l →ₐc[k] B}
  {ρ' : B →ₐc[k] ParabolicFunctions Pd.torus l} (hD' : IsLeviDatum Pd.torus l
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l)) ι' ρ' ζ)
  (D' : ParabolicStack (Bialgebra.Quotient.mkBialgHom (R := k)
    (attractorIdeal (innerAction Pd.torus) l)) ι' ρ' η ηM)

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hD' hηM

/-- **CTC/S.4** no maps from the vacuum object to the direct images of twisted restrictions of
negative weight. -/
theorem eq_zero_of_twistedReps {μ : Module.Dual ℤ Λ} {d : Hd}
    {g : GroupLike k (ParabolicFunctions Pd.torus l)} (hl : Pd.toBorelTorus.IsDominant l)
    (hl₀ : ∃ α ∈ Pd.toBorelTorus.roots, l α ≠ 0) (hd : IsCellFunction Pd.torus l d g)
    (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1)
    (hlμ : ∀ α ∈ Pd.toBorelTorus.positiveRoots, ∀ c, Pd.toBorelTorus.IsCoroot α c →
      (l α = 0 ↔ c μ = 0)) {m : ℕ} {w : Labels.{u} m → ℤ} (hw : ∑ i, w i < 0)
    {V : Labels.{u} m → FDComod.{u, u} k Hd} {b : Labels.{u} m → ℕ}
    (hV : ∀ i, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus)
      (w i + b i * l μ) (V i).toComod) {v : Labels.{u} m → SheafClasses D'.stack}
    (hv : ∀ i, IsRepresentationClass D'.toStack (degreeZero (twistedRep (V i) (g ^ (-b i : ℤ))))
      (v i)) {N : _} {E : StableHomotopy (isStableCategory_qcoh (reducedSystems x D'.ofLevi))}
    (hE : IsColour (prod.map (fibreProduct.fst (evaluationAt x D'.stack) D'.ofLevi) (𝟙 _) ≫
      Tori.universalMap X D'.stack) v N E) {R : _} (a : inverseImage (D'.toWholeSystems X x) ⊣ R)
    (n : ℤ) (f : (e.obj (hoObj (structureSheaf (localSystems X BG))))⟦n⟧ ⟶ e.obj (R.obj E)) :
    f = 0 := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let _ (R : Type u) [CommRing R] [Algebra k R] :
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  have := hGd.1
  obtain ⟨t, ht⟩ := exists_hasLineDegree X.hom hθ
  -- the classifying stack of the multiplicative group, and the cone
  obtain ⟨BL, ηL, hηL⟩ : ∃ (BL : Prestack k)
      (ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj), IsClassifyingStack k _ ηL :=
    have ⟨W, θ, hθ⟩ := exists_isUniversalMapTo_isDerivedStack _
    ⟨⟨W, hθ.1⟩, θ, hθ⟩
  have hηB := isClassifyingStack_productClassifyingMap hη hηL
  have : Algebra.FiniteType k (Hd ⊗[k] AddMonoidAlgebra k ℤ) :=
    .trans (S := Hd) inferInstance inferInstance
  obtain ⟨r, hr⟩ := LanglandsTheory.exists_inducedMap D'.isClassifyingStack hηL (groupLikeHom g⁻¹)
  obtain ⟨Z, p, ζ', hp⟩ := exists_isAffineQuotient hηB (invariantCoaction (graphHom
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l)) g))
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  obtain ⟨G, aG, -⟩ := exists_colourPullback_adjunction (localSystemsMap X p)
    (hasPerfectFibres_of_isAffineMorphism
      (isAffineMorphism_localSystemsMap hp.leftFibrations_points (hp.isAffineMorphism hηB)))
  let aG' : pullbackColourMap hm (localSystemsMap X p) ⊣ G := aG
  obtain ⟨D, aD, -⟩ := exists_colourPullback_adjunction (localSystemsMap X (prod.fst BG BL))
    (hasPerfectFibres_localSystemsMap_fst
      (isPerfectArtinStack_localSystems (isReductive_addMonoidAlgebra k ℤ) hηL))
  let aD' : pullbackColourMap hm (localSystemsMap X (prod.fst BG BL)) ⊣ D := aD
  have hα (N) : Function.Bijective fun φ : N ⟶ G.obj (𝟙_ _) =>
      (pullbackColourMap hm (localSystemsMap X p)).map φ ≫ aG'.counit.app (𝟙_ _) :=
    (aG'.homEquiv N (𝟙_ _)).symm.bijective
  -- the irreducible representations of the highest weights `n • μ`, and the characters
  choose U hUs u hu hug hU using hd.exists_simple_isHighestWeight hGd Pd.toBorelTorus hl hdμ
  obtain ⟨cG, hcG, -⟩ := exists_isRepresentationClass hη
  obtain ⟨cL, hcL, -⟩ := exists_isRepresentationClass hηL
  choose 𝒱 h𝒱 using fun n => Quotient.exists_rep (cG (degreeZero (U n)))
  choose χ hχ using fun n : ℕ => Quotient.exists_rep (cL (degreeZero (characterComodule
    (AddMonoidAlgebra.single (n : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _))))
  have hcχ (n : ℕ) := (congrArg (IsRepresentationClass ηL _) (hχ n)).mpr (hcL (degreeZero
    (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
      (AddMonoidAlgebra.isGroupLikeElem_single_one _))))
  obtain rfl : v = fun i => pullbackClass D'.toWhole (cG (degreeZero (V i))) *
      pullbackClass r (toSkeleton (χ (b i))) :=
    funext fun i => (hv i).unique D'.isClassifyingStack (isRepresentationClass_tensor_character
      D'.isClassifyingStack D'.isInduced_toWhole hr _ (hcG _) (hcχ _))
  -- the left adjoint is exact and keeps coproducts
  have hY := isPerfectArtinStack_localSystems (X := X) hGd hη
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (isCocomplete_halfTwisted L)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BG)) hY.2.1.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystems X BG)) (isCocomplete_halfTwisted L) hc
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) e := adj.leftAdjoint_preservesColimits.1
  -- it is enough to look at the generators
  obtain ⟨𝒬, h𝒬, h𝒬'⟩ := exists_isLocalizing_directImage hGd hD' hη hηM D' a
    (isCocomplete_halfTwisted L) hc adj
  refine (h𝒬' _).1 (hE.prop_of_localSystems (q := D'.toWholeSystems X x)
    (s := fibreProduct.fst _ _ ≫ localSystemsMap X r) (prodMap_comp_universalMap _)
    (prodMap_comp_universalMap _) 𝒬 fun N₁ E₁ N₂ K hN₁ hE₁ hN₂ hK M hM => (h𝒬' _).2 fun n f => ?_)
      n f
  -- a compact object has no maps to the telescope
  obtain ⟨Y, hY'⟩ : ∃ Y : ColoursQCoh hm (localSystems X BG),
      toSkeleton Y = ∏ i, sheafClass (E₁ i) := Quotient.exists_rep _
  have hc𝒱 (n : ℕ) := (congrArg (IsRepresentationClass η _) (h𝒱 n)).mpr (hcG (degreeZero (U n)))
  obtain ⟨T, s, p', q', hT, ⟨i⟩⟩ := exists_telescope_directImage x hGd hη hl hl₀ hd hdμ hlμ hηL hp
    hα aD' hηM hD' D' hr hu hug hc𝒱 hcχ a K Y (hY' ▸ hM)
  let C := CoarseFunctor.toColours hm (localSystems X BG)
  let : C.CommShift ℤ := commShiftToColours hm _
  have : C.IsTriangulated := isTriangulated_toColours hm _
  let ac : C ⊣ C.inv := C.asEquivalence.toAdjunction
  let : C.inv.CommShift ℤ := ac.rightAdjointCommShift ℤ
  have := ac.commShift_of_leftAdjoint ℤ
  have := ac.isTriangulated_rightAdjoint
  obtain ⟨n₀, h₀⟩ := exists_forall_hom_term_eq_zero hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj x
    hl hl₀ hd hdμ hlμ hηL hp hα aD' ht hU hc𝒱 (fun i => hcG (degreeZero (V i))) hN₁ hE₁ hw hV hcχ
    hN₂ hK n
  have key (W : ColoursQCoh hm (localSystems X BG)) :
      sheafClass (C.inv.obj W).as.as = toSkeleton W :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨C.asEquivalence.counitIso.app W⟩
  have hO := (factorsFiniteSums.{u} _).le_shift n _
    (Triangulated.factorsFiniteSums_obj adj (factorsFiniteSums_structureSheaf hY))
  refine (cancel_mono (e.map i.hom)).1 (Eq.trans (eq_zero_of_telescope (C.inv ⋙ e) hO hT
    (fun j v => ⟨max j n₀, le_max_left _ _, h₀ (max j n₀) (le_max_right _ _) (C.inv.obj _)
      ((key _).trans ?_) _⟩) (f ≫ e.map i.hom)) zero_comp.symm)
  rw [Skeleton.toSkeleton_tensorObj, Skeleton.toSkeleton_tensorObj,
    LanglandsSpectral.RK1.toSkeleton_pullbackColourMap, hY', mul_comm]

end SatakeTheory.MainEquivalence
