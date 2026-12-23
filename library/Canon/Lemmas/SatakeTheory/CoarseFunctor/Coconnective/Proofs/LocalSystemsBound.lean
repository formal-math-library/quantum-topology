import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.BoundedFamilies
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.FramedModel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.GraphPerfect
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.TorsorStack
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.Proofs.FramedPoints

/-!
# Sheaves on local systems bounded below at a point

Let `M` be a quasi-coherent sheaf on the local systems on a curve for a connected reductive group.
If for each compact sheaf there is one bound for its maps to the products of `M` with the values at
a point of all irreducible representations, then `M` is bounded below.  For local systems are affine
over a smooth stack of bundles with a connection with poles, which has no hidden isomorphisms after
a choice of frames at a point.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.

## Main results

* `SatakeTheory.CoarseFunctor.isEventuallyCoconnective_of_evaluations`: the theorem.
* `SatakeTheory.CoarseFunctor.isEventuallyCoconnective_of_boundedMaps`: values of a functor with a
  left adjoint.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement
  ClassicalLanglands SatakeTheory.Tori
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Sheaves on local systems** are bounded below if their products with the values at a point of
all irreducible representations are so for compact sheaves, with one bound for each of these. -/
theorem isEventuallyCoconnective_of_evaluations (hG : HopfAlgebra.IsReductive k (A := H))
    {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {M : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hM : ∀ (x : Prestack.point k ⟶ schemeDeRham X)
      (K : StableHomotopy (isStableCategory_qcoh (localSystems X BG))),
      factorsFiniteSums.{u} _ K → ∃ b : ℤ, ∀ (V : FDComod.{u, u} k H) (c : SheafClasses BG),
        IsRepresentationClass η (degreeZero V) c → ∀ i > b,
          Subsingleton (K⟦i⟧ ⟶ (tensorClass (pullbackClass (evaluationAt x BG) c)).obj M)) :
    IsEventuallyCoconnective (connectiveSheaves (localSystems X BG)) M.as.as := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨-, -, ψ, hψ⟩ := exists_classifyingData hη
  obtain ⟨P, hP, ι, u, h, -, ⟨hZ, -⟩, -, hpolar, hpole, y, hy, hat, hcov⟩ :=
    exists_poleModel (X := X) hG hη
  have := P.C.infinite_point
  obtain ⟨x⟩ : Nonempty (P.C.A →ₐ[k] k) := inferInstance
  obtain ⟨σ, hσ⟩ := exists_section_poleTorsors (x.comp P.C.i₁) ψ
  obtain ⟨hY, hs, z, -, hz, -⟩ := isPerfectArtinStack_torsor hη (poleValue P BG u σ) hZ y
    (hat.1 ⟨⟩) hcov
  have hc : HasCartesianInjections (torsor η (poleValue P BG u σ)) :=
    hasCartesianInjections_torsor_poleValue hP η hψ _ hσ u
  refine isEventuallyCoconnective_of_frames (f := toOpenPole h) (hm := hm) hG hη
    (isPerfectArtinStack_localSystems hG hη) hZ
    (isAffineMorphism_toOpenPole h (PoleChart.isEquivalence_toZeroLocus hη hP) hpolar hpole)
    (poleValue P BG u σ)
    (fun N hN => isEventuallyCoconnective_of_hasCartesianInjections hY hs hc z hz hN) fun K hK => ?_
  rw [openRestrictPole_poleValue h σ]
  with_reducible exact hM _ K hK

/-- **The coarse functor sends an object to a sheaf bounded below** if it has a left adjoint and
carries functors `Φ x` to the products with the values of representations at `x`, and the maps to
the values of all these functors at the object have one bound for each compact source. -/
theorem isEventuallyCoconnective_of_boundedMaps (hG : HopfAlgebra.IsReductive k (A := H))
    {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η)
    {C : SSet.{u + 1}} {hC : IsStableCategory C} (hCc : SSet.IsCocomplete.{u} C)
    {c : C ⟶ QCoh (localSystems X BG)} (hc : SSet.PreservesSmallColimits.{u} c)
    [hr : (StableHomotopy.map hC (isStableCategory_qcoh (localSystems X BG)) c).IsRightAdjoint]
    {F : StableHomotopy hC} {J : (Prestack.point k ⟶ schemeDeRham X) → Type*}
    {Φ : ∀ x, J x → StableHomotopy hC ⥤ StableHomotopy hC}
    (hF : ∀ x A, factorsFiniteSums.{u} _ A → HasBoundedMaps (Φ x) A F)
    (h : ∀ (x) (V : FDComod.{u, u} k H) (w : SheafClasses BG),
      IsRepresentationClass η (degreeZero V) w → ∃ j, Nonempty
        ((StableHomotopy.map hC (isStableCategory_qcoh (localSystems X BG)) c).obj ((Φ x j).obj F) ≅
          (tensorClass (pullbackClass (evaluationAt x BG) w)).obj
            ((StableHomotopy.map hC (isStableCategory_qcoh (localSystems X BG)) c).obj F))) :
    IsEventuallyCoconnective (connectiveSheaves (localSystems X BG)) (c.app _ F.as.as) := by
  let R := StableHomotopy.map hC (isStableCategory_qcoh (localSystems X BG)) c
  refine isEventuallyCoconnective_of_evaluations hG hη (M := R.obj F) fun x K hK => ?_
  let adj := CategoryTheory.Adjunction.ofIsRightAdjoint R
  have := hC.quasicategory
  have : Quasicategory (QCoh (localSystems X BG) : SSet.{u + 1}) :=
    (isStableCategory_qcoh (localSystems X BG)).quasicategory
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hC)
    (hD := isStableCategory_qcoh (localSystems X BG)) hc
  let : R.leftAdjoint.CommShift ℤ := adj.leftAdjointCommShift ℤ
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hC) hCc
  have := FurtherTheory.StableHomotopy.hasCoproducts
    (hC := isStableCategory_qcoh (localSystems X BG)) (isCocomplete_qcoh _)
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R :=
    DiscreteDiagram.preservesCoproducts.{u, u + 1} _ hCc fun S hS =>
      (preservesSmallColimits_iff _).1 hc _ fun _ => hS
  obtain ⟨b, hb⟩ := hF x (R.leftAdjoint.obj K) (Triangulated.factorsFiniteSums_obj adj hK)
  refine ⟨b, fun V w hw i hi => ?_⟩
  obtain ⟨j, ⟨e⟩⟩ := h x V w hw
  have : Subsingleton ((R.leftAdjoint.obj K)⟦i⟧ ⟶ (Φ x j).obj F) :=
    ⟨fun f g => (hb i hi j f).trans (hb i hi j g).symm⟩
  exact (((((R.leftAdjoint.commShiftIso i).app K).homFromEquiv (Z := (Φ x j).obj F)).symm.trans
    (adj.homEquiv _ _)).trans e.homToEquiv).subsingleton_congr.1 this

end SatakeTheory.CoarseFunctor

end
