import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.Projectors
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.FieldMembers
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.UnitBijective

/-!
# Idempotents of the vacuum object

An idempotent of the vacuum object may kill all values at a local system.  In a family over a
domain such that the left adjoint of the Langlands functor is bijective on the maps from the
structure sheaf to the direct images from all members over fields, it does so at all members or at
none.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.IsKilledAt.of_members`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  LanglandsStatement ClassicalLanglands LanglandsSpectral DerivedGeometry.Prestack
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  {D : LanglandsDatum X P Pd}
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    D.LS.obj}

/-- An idempotent of the vacuum object that kills the values at one member of a family over a domain
kills them at all members, if the left adjoint is bijective on the maps from the structure sheaf to
the direct images from the members over fields. -/
theorem LanglandsDatum.IsKilledAt.of_members [ConnectedSpace (PrimeSpectrum Hd)]
    (hGd : HopfAlgebra.IsReductive k Hd)
    {A B C : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
    [IsDomain C.toBunPoint.algebra] [Algebra.FiniteType k C.toBunPoint.algebra]
    (hC : ∀ B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
      IsField B.toBunPoint.algebra → Nonempty (C ⟶ B) →
        pointImages D.LS (localSystemPoint f B).pt ≤ D.e.homBijectiveFrom D.unit)
    (m : C ⟶ A) (n : C ⟶ B) [Nontrivial A.toBunPoint.algebra] {p : D.vacuum ⟶ D.vacuum}
    (hp : p ≫ p = p) (h : D.IsKilledAt f p A) : D.IsKilledAt f p B := by
  obtain ⟨s, hs⟩ := exists_isResolvedLift (D := nerveMap (localSystemAlgebras X Hd)) (Over.w f)
  have : Algebra.Smooth k Hd := hGd.1
  have hY := isPerfectArtinStack_localSystems (X := X) hGd D.isClassifyingStack
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted D.L) (hD := isStableCategory_qcoh D.LS)
    D.preservesSmallColimits
  let := D.adj.leftAdjointCommShift ℤ
  have := D.adj.commShift_of_rightAdjoint ℤ
  have := D.adj.isTriangulated_leftAdjoint
  have := isLocalizing_unitBijective hY (isCocomplete_halfTwisted D.L) D.preservesSmallColimits
    D.adj
  obtain ⟨G, adj, _, _, _⟩ := exists_rightAdjoint_pointValue hY (hs.algebra_app ⟨C, trivial⟩)
  have : IsNoetherianRing C.toBunPoint.algebra := Algebra.FiniteType.isNoetherianRing k _
  have hC' := pointImages_le_of_isField hGd D.isClassifyingStack (D.e.homBijectiveFrom D.unit) hC
  have : IsDomain ((localSystemAlgebras X Hd).obj ⟨C, trivial⟩) := ‹_›
  have : Nontrivial ((localSystemAlgebras X Hd).obj ⟨A, trivial⟩) := ‹_›
  intro N hN i a
  refine hs.comp_eq_zero_of_members (c := ⟨C, trivial⟩) (a := ⟨A, trivial⟩) (b := ⟨B, trivial⟩)
    adj (e := D.e) hC' (ObjectProperty.homMk m) (ObjectProperty.homMk n) hp (fun N hN g => ?_) hN a
  exact (cancel_mono ((shiftFunctorZero D.Crystals ℤ).inv.app (D.e.obj N))).1
    ((Category.assoc _ _ _).trans ((h N hN 0 _).trans Limits.zero_comp.symm))

end SatakeTheory.MainEquivalence
