import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.FramedBounds

/-!
# Inverse images on the trivial torsor are faithful

Let `p : Spec k ⟶ BG` be the trivial torsor of a connected reductive group.  The trivial
representation is a direct summand of the regular one, so each sheaf on `BG` is a direct summand of
`p_* p^*` of it, naturally.

## Main results

* `MainEquivalence.faithful_colourPullback_trivialTorsor`
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  SatakeTheory SatakeTheory.CoarseFunctor

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {B : Prestack k} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {η₀ : classifyingPoints k H ⟶ B.obj}

/-- **Pullback to the trivial torsor** is faithful. -/
theorem faithful_colourPullback_trivialTorsor [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η₀) :
    (colourPullback (pointSlice.toBase B (η₀.left.app _ (trivialTorsor k H)))).Faithful := by
  have := quasicategory_dgAlgebra k
  obtain ⟨Γ, adj, ⟨e⟩⟩ := exists_iso_tensorRight_of_affine (isCoCartesianFamily_moduleFamilyProj k)
    _ (pointSlice.leftFibrations_points B (η₀.left.app _ (trivialTorsor k H)))
      (isAffineMorphism_trivialTorsor hη).1
  obtain ⟨r⟩ := nonempty_retract_trivialTorsor hH hη adj
  exact faithful_of_retract ((Retract.ofIso (rightUnitorNatIso _).symm).trans
    ((r.map (tensoringRight _)).trans (.ofIso e.symm)))

end MainEquivalence

end
