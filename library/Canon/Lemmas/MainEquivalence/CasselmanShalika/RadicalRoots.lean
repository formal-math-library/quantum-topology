import Canon.Lemmas.MainEquivalence.CasselmanShalika.BorelArcs

/-!
# Loops of the unipotent radical of a Borel subgroup

The unipotent radical of a Borel subgroup is the product of the subgroups of the positive roots, and
so are its loops.

## Main result

* `SatakeTheory.MainEquivalence.exists_eq_prod_of_radical`
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} [Algebra.Smooth k H] {ι : Type u} [Finite ι]
  {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
  (htor : D.torus = P.torus) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i})

include R htor hlpos hpos in
/-- Loops of the unipotent radical are products of loops of the positive roots. -/
theorem exists_eq_prod_of_radical {A : Type u} [CommRing A] [Algebra k A] {g : LoopGroup k H A}
    (hg : ∀ a ∈ P.radical, g.val.ofConv a = 0) :
    ∃ x : ι → LaurentSeries A, g = (D.lpos.map fun i => D.x i (x i)).prod :=
  D.exists_pos_eq R htor b hlpos fun a ha => hg a (radical_eq_radicalIdeal R hpos ▸ ha)

end SatakeTheory.MainEquivalence

end
