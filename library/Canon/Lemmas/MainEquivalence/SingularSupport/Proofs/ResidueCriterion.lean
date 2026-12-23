import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.EigenvalueCondition
import Canon.Lemmas.MainEquivalence.SingularSupport.ResidueSupport

/-!
# Coherent sheaves with singular support in a closed condition

A coherent sheaf on a quasi-smooth stack has singular support in a closed condition once the maps
from its values at smooth points to the residue fields of closed points have support there, and of
this support the closed points are enough.

## Main definitions

* `SatakeTheory.MainEquivalence.residueSupport`: these closed points.

## Main results

* `SatakeTheory.MainEquivalence.mapSupport_subset_of_residueSupport`: over one ring.
* `SatakeTheory.MainEquivalence.mem_supportedCoherent_of_residueSupport`: on a stack.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.DG DerivedGeometry.DGModule CommDGAlgCat LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- The closed points of the support of the maps from a module to the residue fields of the closed
points below them. -/
def residueSupport {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (F : SemifreeModule R.1.obj) :
    Set (PrimeSpectrum (SingularityRing R.1)) :=
  {P | P.asIdeal.IsMaximal ∧ (P.asIdeal.comap (algebraMap (zeroHomology R.1) _)).IsMaximal ∧
    P ∈ Module.support (SingularityRing R.1) (TotalHom F (heartModule R
      (.of _ (zeroHomology R.1 ⧸ P.asIdeal.comap (algebraMap (zeroHomology R.1) _)))))}

/-- The singular support lies in a closed set if the residue support does. -/
theorem mapSupport_subset_of_residueSupport {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    [Algebra.FiniteType k (zeroHomology R.1)]
    (hR : (differentials R.1).IsPerfectOfTorAmplitude 0 1) {F : SemifreeModule R.1.obj}
    (hF : F.toDGModule.IsCoherent) {Z : Set (PrimeSpectrum (SingularityRing R.1))}
    (hZ : IsClosed Z) (h : residueSupport F ⊆ Z) : mapSupport F ⊆ Z :=
  mapSupport_subset_of_isMaximal hR hF hZ fun _ hP hPm hp =>
    h ⟨hPm, hp, mem_support_residue hR hF hP hp⟩

variable {Y : Prestack k} {N : SupportCondition Y}

/-- **Coherent sheaves with support in a closed condition**: it is enough to look at the maps from
the values at smooth points to the residue fields of closed points. -/
theorem mem_supportedCoherent_of_residueSupport (hY : IsQuasiSmoothStack Y)
    (hN : ∀ y, IsClosed (N y)) {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hx : x ∈ (supportedCoherent Y ⊤).obj (op ⦋0⦌))
    (h : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
      (hy : (dgPoints.algebra Y).app _ y.1 =
        algebraVertex (algebraOf ((smoothPoints.algebra Y).app _ y)))
      (M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj),
      (pointValue hy).app _ x = moduleObject (algebraOf ((smoothPoints.algebra Y).app _ y)) M →
        M.toDGModule.IsCoherent → residueSupport M ⊆ N y) :
    x ∈ (supportedCoherent Y N).obj (op ⦋0⦌) := by
  refine (vertex_mem_fullSubcomplex_iff x).2 fun y => ?_
  have hy : (dgPoints.algebra Y).app _ y.1 =
      algebraVertex (algebraOf ((smoothPoints.algebra Y).app _ y)) :=
    CoherentNerve.eq_ofNerve_zero _
  obtain ⟨M, hM⟩ := exists_eq_moduleObject ((pointValue hy).app _ x)
  have hcoh := (isCoherent_of_pointValue hx y hy hM).1
  have := finiteType_zeroHomology_smoothPoints hY.2.1 y
  have hs := mapSupport_subset_of_residueSupport (hY.isQuasiSmoothAlgebra y) hcoh (hN y)
    (h y hy M hM hcoh)
  have h₁ := (isCoherentWithSupport_moduleObject_iff M).2 ⟨hcoh, hs⟩
  rw [sectionValue_eq_underlyingEvaluation]
  have h₂ := congrArg (fun f : (QCoh Y : SSet.{u + 1}) ⟶ moduleFamily k => f.app _ x)
    (PerfectStacks.underlyingMap_evaluation_incl hy)
  rw [← hM] at h₁
  exact (congrArg (IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ y)) (N y))
    h₂).mpr h₁

end SatakeTheory.MainEquivalence

end
