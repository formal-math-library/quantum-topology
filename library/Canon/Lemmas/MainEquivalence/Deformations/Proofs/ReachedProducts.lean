import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.ReachedFrames
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.StructureSheafImages
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.LocalSystemMembers
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.GeneralLinearProducts
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductPullbacks
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.RepresentationFunctor
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.UnitBijective
import Canon.Lemmas.MainEquivalence.Groups.InverseTranspose

/-!
# Families of local systems are reached from products

Let `F` be an exact functor that keeps sums and `P` a compact object.  All maps from `P` to the
value of `F` at the direct image of a noetherian family of local systems are sums of maps through
values at integrals of products of crystals and of representations at moving points.

Over the local systems of the general linear group all sheaves are reached from such integrals.  A
noetherian family has a flat neighbour in the fibre product with itself over these, so it is reached
from inverse images.

## Main results

* `SatakeTheory.MainEquivalence.reachedObjects_isProductColour`: the theorem.
* `SatakeTheory.MainEquivalence.mem_closure_isProductColour`: the case of a left adjoint `e` and of
  the maps from the vacuum object.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat FDComod
  HopfAlgebra InfinityCat LanglandsStatement LanglandsSpectral SatakeTheory.DerivedFoundations
  Simplicial TensorProduct SatakeTheory.Tori Limits Pretriangulated Triangulated.CompactThick
open SSet (hoObj)

open _root_.MainEquivalence (generalLinearCoaction IsAffineQuotient IsGeneralLinear)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{u} D]

omit [IsAlgClosed k] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [HasCoproducts.{u} D] in
/-- Inverse images of sheaves that are reached from products. -/
theorem reachedObjects_inverseImage [IsProper X.hom] {W W' : Prestack k} {r : W ⟶ W'} {A A' : Type*}
    [Category* A] [Category* A'] {V : A ⥤ sheafColours W} {V' : A' ⥤ sheafColours W'}
    (hr : ∀ U : A', ∃ U₀ : A,
      Nonempty (V.obj U₀ ≅ (LanglandsSpectral.colourPullback r).obj (V'.obj U)))
    {F : StableHomotopy (isStableCategory_qcoh (localSystems X W)) ⥤ D} {P : D} {N}
    (h : reachedObjects (IsProductColour V') (inverseImage (localSystemsMap X r) ⋙ F) P N) :
    reachedObjects (IsProductColour V) F P ((inverseImage (localSystemsMap X r)).obj N) := by
  refine fun a => AddSubgroup.closure_mono ?_ (h a)
  rintro _ ⟨M, hM, b, f, rfl⟩
  exact ⟨_, hM.inverseImage hr, b, (inverseImage (localSystemsMap X r)).map f, rfl⟩

/-- **Noetherian families of local systems are reached from products.** -/
theorem reachedObjects_isProductColour [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
    {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {V : FDComod.{u, u} k H ⥤ sheafColours BG}
    (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))
    {F : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ D} [F.CommShift ℤ]
    [F.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F] {P : D}
    (hP : factorsFiniteSums.{u} D P) {T : Prestack k} {σ : T ⟶ localSystems X BG}
    (hσ : SSet.leftFibrations (Hom.points σ)) {x : (dgPoints T : SSet.{u + 1}) _⦋0⦌}
    (hx : IsStronglyInitial x) {B} (hxB : (dgPoints.algebra T).app _ x = algebraVertex B)
    (hB : IsNoetherianRing B.1.zeroHomology) {Q} (adj : inverseImage σ ⊣ Q) :
    reachedObjects (IsProductColour V) F P (Q.obj (hoObj (structureSheaf T))) := by
  obtain ⟨n, C, _, _, u, hu, φ, -, L, ηL, hηL, g, hg, R', a', h⟩ :=
    exists_reachedObjects_frames hH hη (F := F) hP hσ hx hxB hB (IsProductColour V) adj
  have := hu.finiteType
  have := hu.connectedSpace
  have hC := hu.isReductive
  have : Algebra.Smooth k C := hC.1
  have hL := isPerfectArtinStack_localSystems (X := X) hC hηL
  obtain ⟨VL, _, _, hVL⟩ := exists_representationFunctor hηL
  obtain ⟨R, ⟨a⟩⟩ := exists_rightAdjoint_inverseImage hL (σ ≫ localSystemsMap X g) hx hxB
  obtain ⟨b⟩ := nonempty_baseChange_structureSheaf_iso
    (isAffineMorphism_of_isArtinStack hL.1 (σ ≫ localSystemsMap X g) hx) (localSystemsMap X g) a a'
  refine h ((reachedObjects _ F P).prop_of_iso b (reachedObjects_inverseImage
    (fun U => ⟨_, nonempty_restrictRep_iso hη hg hV hVL U⟩) ?_))
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh
    (localSystems X L)) hL.2.1.2.1
  have hc := preservesSmallColimits_underlyingPullback_field (localSystemsMap X g)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh
    (localSystems X L)) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have := FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (hC := isStableCategory_qcoh
    (localSystems X L)) (hD := isStableCategory_qcoh (localSystems X BG)) hL.2.1.2.1 hc
  exact reachedObjects_generalLinear hC hu hηL hVL hP _

end SatakeTheory.MainEquivalence

section

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral Limits Pretriangulated
  DerivedGeometry.Prestack MonoidalCategory SatakeTheory.Tori Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}

/-- **The maps from the vacuum object** to the direct image of a noetherian family of local systems
come from products. -/
theorem mem_closure_isProductColour (hGd : HopfAlgebra.IsReductive k Hd)
    (hη : IsClassifyingStack k Hd η)
    {D : SSet.{u + 1}} {hD : IsStableCategory D} (hD' : SSet.IsCocomplete.{u} D)
    {c : D ⟶ Prestack.QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ StableHomotopy hD}
    (adj : e ⊣ StableHomotopy.map hD (isStableCategory_qcoh (localSystems X BG)) c)
    {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj}
    {V : FDComod.{u, u} k Hd ⥤ sheafColours BG}
    (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))
    {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
    [IsNoetherianRing A.toBunPoint.algebra] {Q : StableHomotopy (isStableCategory_qcoh _) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (adjQ : StableHomotopy.map _ _ (underlyingPullback (localSystemMap f A)) ⊣ Q) {i : ℤ}
    (a : (e.obj (hoObj (structureSheaf (localSystems X BG))))⟦i⟧ ⟶
      e.obj (Q.obj (hoObj (structureSheaf _)))) :
    a ∈ AddSubgroup.closure {b | ∃ (N : _) (_ : IsProductColour V N) (a' : _ ⟶ e.obj N)
      (g : N ⟶ _), b = a' ≫ e.map g} := by
  have : Algebra.Smooth k Hd := hGd.1
  have hY := isPerfectArtinStack_localSystems (X := X) hGd hη
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hD) hD'
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BG)) hY.2.1.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hD)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hD)
    (hD := isStableCategory_qcoh (localSystems X BG)) hD' hc
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) e :=
    adj.leftAdjoint_preservesColimits.1
  obtain ⟨s, h⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X Hd)) (Over.w f)
  obtain ⟨ε, hε⟩ := h.exists_edge ⟨A, trivial⟩
  obtain ⟨x, hx, hx'⟩ := exists_isStronglyInitial_pointSlice ε hε
  have hxB : (dgPoints.algebra _).app _ x =
      algebraVertex (resolvedObj k A.toBunPoint.algebra) := by
    refine Eq.trans ?_ (h.algebra_app ⟨A, trivial⟩)
    rw [← hx', ← dgPointsMap_algebra]
    rfl
  have hB : IsNoetherianRing (resolvedObj k A.toBunPoint.algebra).1.zeroHomology :=
    isNoetherianRing_of_ringEquiv A.toBunPoint.algebra
      (RingEquiv.ofBijective _ (bijective_resolvedZeroProj A.toBunPoint.algebra)).symm
  exact reachedObjects_isProductColour hGd hη hV (F := e)
    ((factorsFiniteSums _).le_shift i _ (Triangulated.factorsFiniteSums_obj adj
      (factorsFiniteSums_structureSheaf hY)))
    (pointSlice.leftFibrations_points _ _) hx hxB hB adjQ a

end SatakeTheory.MainEquivalence

end
