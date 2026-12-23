import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.ReductionImages
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.ImageSheaves
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ClosedSystems
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PointImages

/-!
# The sheaf of a local system with a reduction

Let a local system over the ground field be induced from one of a second group. Its sheaf is the
direct image of the sheaf of the second one.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_bijective_of_reduction`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry.Prestack HopfAlgebra
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H H' : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H)]
  {π : H →ₐc[k] H'} {BG Z : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {η' : classifyingPoints k H' ⟶ Z.obj} {p : Z ⟶ BG}
  {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}
  {f' : Over.mk (nerveMap (localSystemAlgebras X H') ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X Z).obj}

/-- **The sheaf of a local system** with a reduction is the direct image of that of the reduction. -/
theorem exists_forall_bijective_of_reduction (hH : IsReductive k H)
    (hη : IsClassifyingStack k H η) (hp : IsInducedClassifyingMap π η' η p)
    (hf : IsLocalSystemDictionary η f) (hf' : IsLocalSystemDictionary η' f') {a : Reduction π X}
    (ha : IsClosedPoint a.small) {N' : StableHomotopy (isStableCategory_qcoh (localSystems X Z))}
    (hN' : IsPointSheaf (localSystems X Z) (localSystemPoint f' a.small).pt N')
    {N : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hN : IsPointSheaf (localSystems X BG) (localSystemPoint f a.bundle).pt N) :
    ∃ t : (hoPull (localSystemsMap X p)).obj N ⟶ N',
      ∀ V, Function.Bijective fun b : V ⟶ N => (hoPull (localSystemsMap X p)).map b ≫ t := by
  obtain ⟨o, ho⟩ : ∃ o : (point k).points _⦋0⦌, IsStronglyInitial o :=
    ⟨_, isStronglyInitial_discreteVertex (R := CommAlgCat.of k k) Function.bijective_id⟩
  obtain ⟨y, ⟨e⟩⟩ := exists_section_localSystemPoint (f := f') ha ho
  obtain ⟨i⟩ := nonempty_iso_small hH hη hp hf hf' a
    ((RingEquiv.ofBijective _ ha).symm.toMulEquiv.isField (Field.toIsField k))
  obtain ⟨w', hw'⟩ := exists_couniversal_of_isPointSheaf hN' ho e
  obtain ⟨w, hw⟩ := exists_couniversal_of_isPointSheaf (y := y ≫ localSystemsMap X p) hN ho
    (i.symm ≪≫ (hoFunctor.map (Hom.points (localSystemsMap X p))).toFunctor.mapIso e)
  exact exists_forall_bijective_comp (eqToIso (CoarseFunctor.hoPull_comp rfl)) hw' hw

end SatakeTheory.MainEquivalence

end
