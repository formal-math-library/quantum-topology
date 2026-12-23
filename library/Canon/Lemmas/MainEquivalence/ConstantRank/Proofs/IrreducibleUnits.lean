import Canon.Lemmas.MainEquivalence.Connected.SmoothCurve
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.DeformedMembers
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ThickeningMaps
import Canon.Lemmas.MainEquivalence.Separated.Proofs.IrreducibleFamilies
import Canon.Lemmas.MainEquivalence.UnitMaps.Proofs.DirectImageMaps

/-!
# Langlands functors at irreducible local systems

Let `e` be the left adjoint of the Langlands functor of a semisimple group.  It is fully faithful at
a local system `A`, in symbols `HasUnitAt e f A`, if it is bijective on the maps from the structure
sheaf to the direct images from the point of `A`.  In a family of irreducible local systems this
passes from some members to all.

## Main results

* `SatakeTheory.MainEquivalence.hasUnitAt_of_isClosedPoint`: the members over the ground field
  suffice.
* `SatakeTheory.MainEquivalence.hasUnitAt_of_curve`: in a family over a smooth curve one member over
  the ground field suffices, or the general one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral Limits Pretriangulated
  DerivedGeometry.Prestack SSet.ArrowRetraction

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] [LieAlgebra.IsKilling k (HopfAlgebra.PointDerivation k Hd)]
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
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}
  {A B C : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}

include hG hGd hη hL hS hc hc' adj

omit [LieAlgebra.IsKilling k (HopfAlgebra.PointDerivation k Hd)] in
/-- If the left adjoint kills the maps from the structure sheaf to a point sheaf, there are no maps
from the vacuum object to the image of this point sheaf. -/
theorem eq_zero_of_forall_map_eq_zero (hA : IsClosedPoint A)
    {Q : StableHomotopy (isStableCategory_qcoh _) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (adjQ : StableHomotopy.map _ _ (underlyingPullback (localSystemMap f A)) ⊣ Q)
    (h : ∀ g : hoObj (structureSheaf (localSystems X BG)) ⟶ Q.obj (hoObj (structureSheaf _)),
      e.map g = 0) (i : ℤ) (g : (e.obj (hoObj (structureSheaf (localSystems X BG))))⟦i⟧ ⟶
        e.obj (Q.obj (hoObj (structureSheaf _)))) : g = 0 := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨V, _, _, hV⟩ := exists_representationFunctor hη
  have : IsNoetherianRing A.toBunPoint.algebra :=
    isNoetherianRing_of_ringEquiv k (RingEquiv.ofBijective _ hA)
  exact eq_zero_of_mem_closure hG hS hL hη (isPerfectArtinStack_localSystems hGd hη) hc hc' adj
    adjQ h (mem_closure_isProductColour hGd hη (isCocomplete_halfTwisted L) hc adj hV adjQ g)

include hθω hdual hcoeff

variable (hf : IsLocalSystemDictionary η f)

include hf in
/-- **In a family of irreducible local systems the members over the ground field suffice**: if the
left adjoint is fully faithful at these, it is so at all members over fields. -/
theorem hasUnitAt_of_isClosedPoint [Algebra.FiniteType k C.toBunPoint.algebra]
    (hC : C.IsIrreducible)
    (h : ∀ A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))), IsClosedPoint A →
      Nonempty (C ⟶ A) → HasUnitAt e f A) (hA : IsField A.toBunPoint.algebra) (m : C ⟶ A) :
    HasUnitAt e f A := by
  obtain ⟨_, _, _⟩ := exists_isLocalizing_unitBijective hGd hη hc adj
  exact pointImages_le_of_closedPoints hGd hη e (fun A ⟨m⟩ _ Q adjQ i =>
    isFiniteFrom_of_isIrreducible hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hf (hC.of_hom m)
      adjQ i) (fun A hm hA => h A hA hm) hA m

include hθ

/-- **The classes of first-order deformations vanish** on the maps from the vacuum object. -/
theorem hasZeroJets [IsNoetherianRing C.toBunPoint.algebra] {s : _}
    (h : IsResolvedLift (nerveMap (localSystemAlgebras X Hd)) f.left s)
    {G : StableHomotopy (isStableCategory_moduleCategory (resolvedObj k C.toBunPoint.algebra)) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (adjG : h.value ⟨C, trivial⟩ ⊣ G) :
    HasZeroJets k (ordinaryModules C.toBunPoint.algebra) (G ⋙ e)
      (e.obj (hoObj (structureSheaf (localSystems X BG)))) :=
  hasZeroJets_of_forall_deformation h e (fun m σ hσ _ ht ht' _ adjG _ hd _ a =>
    comp_map_eq_zero_of_thickening hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj h m σ hσ ht ht'
      adjG rfl hd a) adjG

include hf

/-- **Families of irreducible local systems over a smooth curve**: the left adjoint is fully
faithful at all members over the ground field if it is so at one of them, or at the general
point. -/
theorem hasUnitAt_of_curve (hC : C.IsIrreducible)
    [IsDedekindDomain C.toBunPoint.algebra] [Algebra.FiniteType k C.toBunPoint.algebra]
    {t : C.toBunPoint.algebra} {δ : Derivation k C.toBunPoint.algebra C.toBunPoint.algebra}
    (hδ : δ t = 1) (h : (∃ A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
        IsClosedPoint A ∧ Nonempty (C ⟶ A) ∧ HasUnitAt e f A) ∨
      ∃ (Q : StableHomotopy (isStableCategory_qcoh _) ⥤
          StableHomotopy (isStableCategory_qcoh (localSystems X BG)))
        (_ : StableHomotopy.map _ _ (underlyingPullback (localSystemMap f C)) ⊣ Q),
        IsBijectiveUpToTorsion e (hoObj (structureSheaf (localSystems X BG))) Q
          (hoObj (structureSheaf _))) (hB : IsClosedPoint B) (β : C ⟶ B) : HasUnitAt e f B := by
  obtain ⟨_, _, _⟩ := exists_isLocalizing_unitBijective hGd hη hc adj
  have := smooth_of_derivation_eq_one hδ
  have := Algebra.FiniteType.isNoetherianRing k C.toBunPoint.algebra
  refine pointImages_le_of_curve hGd hη e hB β hδ (fun Q adjQ i => isFiniteFrom_of_isIrreducible hθω
    hG hGd hdual hη hL hS hcoeff hc hc' adj hf hC adjQ i) (fun h _ adjG => hasZeroJets hθ hθω hG hGd
      hdual hη hL hS hcoeff hc hc' adj h adjG) (fun Q adjQ h g => ?_) h
  rw [← cancel_epi ((shiftFunctorZero _ ℤ).hom.app _), comp_zero]
  exact eq_zero_of_forall_map_eq_zero hG hGd hη hL hS hc hc' adj hB adjQ h 0 _

/-- **Joined local systems**: the left adjoint is fully faithful at both or at none. -/
theorem hasUnitAt_of_joinedByCurve (hAB : A.JoinedByCurve B)
    (h : HasUnitAt e f A) : HasUnitAt e f B := by
  obtain ⟨hA, hB, C, t, δ, _, _, hδ, hC, hα, ⟨β⟩⟩ := hAB
  exact hasUnitAt_of_curve hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hf hC hδ
    (.inl ⟨A, hA, hα, h⟩) hB β

end SatakeTheory.MainEquivalence
