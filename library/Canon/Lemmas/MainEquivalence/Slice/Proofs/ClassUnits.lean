import Canon.Lemmas.MainEquivalence.Connected.JoinedByCurve
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.IrreducibleUnits
import Canon.Lemmas.MainEquivalence.GenusOne.Proofs.ReducibleClasses
import Canon.Lemmas.MainEquivalence.Groups.Adjoint
import Canon.Lemmas.MainEquivalence.Slice.Proofs.SliceCurves
import Canon.Lemmas.MainEquivalence.Slice.ReducibleClasses

/-!
# Irreducible local systems in the class of a reducible one

Let `e` be the left adjoint of the Langlands functor of a simply connected group, and assume that it
is fully faithful at all reducible local systems.  A slice through a reducible one has irreducible
members, and `e` is fully faithful at some of these.  All irreducible local systems of one class are
joined by families over curves, so `e` is fully faithful at each of them.

## Main results

* `SatakeTheory.MainEquivalence.exists_hasUnitAt_of_sliceFamily`: from the members of a slice where
  the parameter vanishes to one where it does not.
* `SatakeTheory.MainEquivalence.hasUnitAt_of_sameClass`: the irreducible local systems of a class with
  a reducible one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry.Prestack

open _root_.MainEquivalence (SliceFamily exists_isFundamental exists_isIrreducible_of_slice)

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
    (localSystems X BG).obj} (hf : IsLocalSystemDictionary η f)

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hf

/-- **From a slice to its neighbours**: if the left adjoint is fully faithful at the members of a
slice family where the parameter vanishes, it is so at one where it does not. -/
theorem exists_hasUnitAt_of_sliceFamily {p : Polynomial k} (hp : p.eval 0 ≠ 0)
    (F : SliceFamily Hd X (algebraMap (Polynomial k) (Localization.Away p) .X))
    (h : ∀ ρ (m : F.family ⟶ ρ), IsField ρ.toBunPoint.algebra →
      m.toBunHom.map.hom (F.param (algebraMap (Polynomial k) _ .X)) = 0 → HasUnitAt e f ρ) :
    ∃ (ρ : _) (m : F.family ⟶ ρ), IsClosedPoint ρ ∧
      m.toBunHom.map.hom (F.param (algebraMap (Polynomial k) _ .X)) ≠ 0 ∧ HasUnitAt e f ρ := by
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  obtain ⟨d, hd⟩ := exists_forall_le_of_connectiveHo hθω hG hGd hdual hη hL hS hcoeff hc hc' adj
  have : Algebra.FiniteType k (Localization.Away p) := .trans (S := Polynomial k) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (.powers p) _)
  obtain ⟨C, l, _, _, hC, hu, ⟨δ, hδ⟩, hQ⟩ := exists_curve_of_sliceFamily hG hGd hη hL hS hc hc' adj
    hf hp F h hd fun α β hβ hN hN' => exists_finset_of_isNilpotentAt hc hc' adj hθω hG hGd hη hcoeff
      α β hβ hN' fun _ hE _ hξ _ _ ht => isNilpotentAt_of_hasNoCodirection hG hGd hdual hη hS hN ht
        hE hξ
  have : Algebra.Smooth k Hd := hGd.1
  have := quasicategory_dgAlgebra k
  obtain ⟨Q, ⟨adjQ⟩⟩ := (isLeftAdjoint_hoPull (isPerfectArtinStack_localSystems (X := X) hGd
    hη).1.2.1 (localSystemMap f C) (HomInitial.isStronglyInitial_identity _)).exists_rightAdjoint
  obtain ⟨M, hM⟩ := Ideal.exists_maximal C.toBunPoint.algebra
  obtain ⟨B, b, -, -, hB⟩ := exists_hom_of_isMaximal M
  have : Nontrivial B.toBunPoint.algebra := hB.1.nontrivial
  exact ⟨B, l ≫ b, hB, (hu.map b.toBunHom.map.hom).ne_zero, hasUnitAt_of_curve hθ hθω hG hGd hdual
    hη hL hS hcoeff hc hc' adj hf hC hδ (.inr ⟨Q, adjQ, hQ adjQ⟩) hB b⟩

/-- In genus at least two each class with a reducible local system has an irreducible one at which
the left adjoint is fully faithful. -/
theorem exists_isIrreducible_hasUnitAt_of_closure
    (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤) (hX : 2 ≤ curveGenus X)
    (hred : ∀ A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
      IsField A.toBunPoint.algebra → ¬ A.IsIrreducible → HasUnitAt e f A)
    {B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} (hB : IsClosedPoint B)
    (hB' : ¬ B.IsIrreducible) :
    ∃ A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))), IsClosedPoint A ∧
      A.IsIrreducible ∧ A.toBunPoint.SameClass B.toBunPoint ∧ HasUnitAt e f A :=
  exists_isIrreducible_of_slice hX hGd Pd.toBorelTorus
    (fun _ hα => exists_isFundamental hGd hdual hP hα) hB hred
    (fun _ hp F h => exists_hasUnitAt_of_sliceFamily hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj
      hf hp F h) hB'

/-- **The left adjoint is fully faithful at the irreducible local systems of a class with a
reducible one**, if it is so at all reducible ones. -/
theorem hasUnitAt_of_sameClass (hP : AddSubgroup.closure P.toBorelTorus.positiveCoroots = ⊤)
    (hred : ∀ A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
      IsField A.toBunPoint.algebra → ¬ A.IsIrreducible → HasUnitAt e f A)
    {A B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))} (hA : IsClosedPoint A)
    (hA' : A.IsIrreducible) (hB : IsClosedPoint B) (hB' : ¬ B.IsIrreducible)
    (h : A.toBunPoint.SameClass B.toBunPoint) : HasUnitAt e f A := by
  have hX := two_le_curveGenus hGd hA hB h hA' hB'
  obtain ⟨A₀, h₀, h₀', h₁, h₂⟩ := exists_isIrreducible_hasUnitAt_of_closure hθ hθω hG hGd hdual hη
    hL hS hcoeff hc hc' adj hf hP hX hred hB hB'
  exact hasUnitAt_of_joinedByCurve hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hf
    (LocalSystemPoint.joinedByCurve hGd hX h₀ hA h₀' hA' (h₁.trans h.symm)) h₂

end SatakeTheory.MainEquivalence
