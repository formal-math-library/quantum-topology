import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.ExactBound
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.FieldGenerators

/-!
# Bounds of exact functors on sheaves on the stack of local systems

If an exact functor takes the direct images of connective modules on affine families of local
systems to degrees below one bound, then it does so for all connective sheaves.

## Main result

* `SatakeTheory.MainEquivalence.exists_forall_le_of_affineFamilies`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack LanglandsSpectral Triangulated SatakeTheory.CoarseFunctor
open ClassicalLanglands LanglandsStatement HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}

/-- **A bound of an exact functor** at connective sheaves on the stack of local systems, from affine
families. -/
theorem exists_forall_le_of_affineFamilies (hH : IsReductive k H) (hη : IsClassifyingStack k H η)
    {D : Type*} [Category* D] [Preadditive D] [Limits.HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] {s : TStructure D}
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ D} [e.CommShift ℤ]
    [e.IsTriangulated] {d : ℤ}
    (he : ∀ {Q : Prestack k} {w : (dgPoints Q : SSet.{u + 1}) _⦋0⦌}, IsStronglyInitial w →
      IsNoetherianRing (algebraOf ((dgPoints.algebra Q).app _ w)).1.zeroHomology →
      ∀ {f : Q ⟶ localSystems X BG} {N : StableHomotopy (isStableCategory_qcoh Q)},
        connectiveHo Q N → ∀ {E : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
          {ε : (hoPull f).obj E ⟶ N},
          (∀ Z, Function.Bijective fun g : Z ⟶ E => (hoPull f).map g ≫ ε) → s.le d (e.obj E)) :
    ∃ b : ℤ, ∀ M, connectiveHo _ M → s.le b (e.obj M) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base (localSystems X BG)
  have := hH.1
  obtain ⟨n, y, hy, hg⟩ := hasSmoothGenerators_localSystems (X := X)
    (hm := isCoCartesianFamily_moduleFamilyProj k) hH hη
  refine exists_forall_le_of_isGenerating (d := d) hg
    (fun i => pointSlice.leftFibrations_points _ (y i))
    (fun i x => ((hy i).exists_initial x).imp fun _ h => h.1)
    fun i E N ε hN hε => ?_
  obtain ⟨w, hw, hn, -⟩ := exists_dgPoint_pointSlice
    (isQuasiSmoothStack_and_atlas_localSystems X hH BG η hη).1 (hy i)
  exact he hw hn hN hε

end SatakeTheory.MainEquivalence
