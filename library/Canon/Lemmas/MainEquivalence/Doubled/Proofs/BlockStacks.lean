import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning
import Canon.MainEquivalence.DoubledGroup

/-!
# The classifying stacks of a doubled Levi subgroup

The dual group of a Levi subgroup `M` of `G₂` is a subgroup of that of `G₂`.  If `M` is a doubled
group of `G`, it also maps to the dual group of `G` in two ways, with a common section.

## Main definitions

* `SatakeTheory.MainEquivalence.BlockStacks`: the maps of classifying stacks.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra SatakeTheory.Parabolic _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {P : Pinning k H Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {H₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z]
  [Module.Finite ℤ Z] {hG₂ : IsReductive k H₂} {P₂ : Pinning k H₂ Λ₂} {hGd₂ : IsReductive k Hd₂}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {l : Λ₂ →+ ℤ} {hl : P₂.IsDominant l}
  {m : Module.Dual ℤ Λ₂ →+ ℤ} {hm : Pd₂.IsDominant m}

/-- **The maps of classifying stacks** of a doubled Levi subgroup, for given classifying stacks of
its dual group and of that of the large group. -/
structure BlockStacks (M : DoubledGroup Z P Pd (leviPinning hG₂ P₂ hl) (leviPinning hGd₂ Pd₂ hm))
    {BM B₂ : Prestack k}
    (ηM : classifyingPoints k (Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m) ⟶ BM.obj)
    (η₂ : classifyingPoints k Hd₂ ⟶ B₂.obj) where
  {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  isClassifyingStack : IsClassifyingStack k Hd η
  fst : BM ⟶ BG
  snd : BM ⟶ BG
  diagonal : BG ⟶ BM
  inclusion : BM ⟶ B₂
  diagonal_fst : diagonal ≫ fst = 𝟙 BG
  diagonal_snd : diagonal ≫ snd = 𝟙 BG
  isInduced_fst : IsInducedClassifyingMap M.fst ηM η fst
  isInduced_snd : IsInducedClassifyingMap M.snd ηM η snd
  isInduced_diagonal : IsInducedClassifyingMap M.diagonal η ηM diagonal
  isInduced_inclusion : IsInducedClassifyingMap
    (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction Pd₂.torus) m)) ηM η₂ inclusion

end SatakeTheory.MainEquivalence

end
