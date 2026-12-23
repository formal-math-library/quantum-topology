import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SectionFactors

/-!
# Sheaves of irreducible representations

On the classifying stack of a connected reductive group, the sheaf of an irreducible representation
is not zero, and its dual is such a sheaf.

Original citation: Jantzen, Representations of Algebraic Groups.
See more: Timashev, Homogeneous spaces and equivariant embeddings, arXiv:math/0602228, §2, after
Corollary 2.1.

## Main results

* `MainEquivalence.id_ne_zero_of_simple`: the sheaf of an irreducible representation is not zero.
* `MainEquivalence.exists_simple_dual`: its dual.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor HopfAlgebra

namespace MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj} {V W : FDComod.{u, u} k H} {E F : ColoursQCoh hm Z}

/-- **The sheaf of an irreducible representation** is not zero. -/
theorem id_ne_zero_of_simple [Algebra.FiniteType k H] (hη : IsClassifyingStack k H η) [Simple V]
    (hE : IsRepresentationClass η (degreeZero V) (toSkeleton E)) : 𝟙 E ≠ 0 := by
  obtain ⟨Ψ, _, _, -, _, hΨ⟩ := exists_representationColours (hm := hm) hη
  obtain ⟨i⟩ := hΨ V.toComod E hE
  have : Ψ.Additive := additive_of_preservesCoproducts.{u}
  intro h
  have h₁ : 𝟙 V.toComod = 0 := Ψ.map_injective (by
    rw [Ψ.map_id, Ψ.map_zero, ← i.hom_inv_id, ← Category.id_comp i.inv, h, Limits.zero_comp,
      Limits.comp_zero])
  exact id_nonzero V (FDComod.hom_ext (Comod.hom_ext_iff.1 h₁))

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH

/-- **The dual of the sheaf of an irreducible representation** is the sheaf of one. -/
theorem exists_simple_dual (hη : IsClassifyingStack k H η) [Simple V] [ExactPairing E F]
    (hE : IsRepresentationClass η (degreeZero V) (toSkeleton E)) :
    ∃ V' : FDComod.{u, u} k H, Simple V' ∧
      IsRepresentationClass η (degreeZero V') (toSkeleton F) := by
  obtain ⟨V', ⟨p⟩, h⟩ := exists_dual_representationClass (O' := F) hη hE
  let _ : HasRightDual V := { rightDual := V', exact := p }
  exact ⟨V', simple_rightDual hH.isSemisimple_comod (V := V), h⟩

end MainEquivalence

end
