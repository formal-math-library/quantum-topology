/-
The coordinates of a point of the big cell over a field.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Independent coordinates on the big cell

A point of the big cell over a field has independent coordinates if the functions on the group,
read through any map to the functions on the cell, embed in the field.  For the group and its big
cell have the same dimension.

## Main results

* `HopfAlgebra.IsDenseBasicOpenImmersion.injective_of_comp`: maps from a dense open part.
* `HopfAlgebra.CellDatum.cellEval_injective`: the coordinates on the big cell.
-/

noncomputable section

open Function

universe u

namespace HopfAlgebra

/-- **Maps from a dense open part** of an affine variety are injective on functions if they are so
on the functions of the whole variety, read through any map. -/
theorem IsDenseBasicOpenImmersion.injective_of_comp {k H A : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    {m : H →ₐ[k] A} (hm : IsDenseBasicOpenImmersion m) {L : Type*} [CommRing L] [Algebra k L]
    {φ : A →ₐ[k] L} {h : H →ₐ[k] A} (hφ : Injective (φ.comp h)) : Injective φ := by
  have : Nontrivial H := h.toRingHom.domain_nontrivial
  have hdeg (g : H →ₐ[k] A) (hg : Injective g) :
      let _ : Algebra H A := g.toRingHom.toAlgebra
      Algebra.trdeg k H + Algebra.trdeg H A = Algebra.trdeg k A := by
    let _ : Algebra H A := g.toRingHom.toAlgebra
    have : IsScalarTower k H A := .of_algebraMap_eq' g.comp_algebraMap.symm
    have : FaithfulSMul H A := (faithfulSMul_iff_algebraMap_injective _ _).2 hg
    have : FaithfulSMul k H := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
    exact trdeg_add_eq k H
  obtain ⟨hm, f, hf, hsurj⟩ := hm
  have hH : Algebra.trdeg k H = Algebra.trdeg k A := by
    rw [← hdeg m hm]
    let _ : Algebra H A := m.toRingHom.toAlgebra
    have : IsLocalization.Away f A := .mk f hf (fun p => let ⟨x, n, hn⟩ := hsurj p; ⟨n, x, hn⟩)
      fun p q hpq => ⟨0, by simpa using hm hpq⟩
    have := IsLocalization.isAlgebraic A (Submonoid.powers f)
    rw [trdeg_eq_zero (R := H), add_zero]
  have hh : Injective h := (show Injective (φ ∘ h) from hφ).of_comp
  have h0 := hdeg h hh
  let _ : Algebra H A := h.toRingHom.toAlgebra
  have : FaithfulSMul H A := (faithfulSMul_iff_algebraMap_injective _ _).2 hh
  have : Algebra.IsAlgebraic H A := by
    refine trdeg_eq_zero_iff.1 (Cardinal.eq_of_add_eq_add_left (h0.trans ?_)
      (hH.trans_lt trdeg_lt_aleph0_of_finiteType))
    rw [hH, add_zero]
  refine (injective_iff_map_eq_zero _).2 fun p hp => by_contra fun hp0 => ?_
  obtain ⟨x, hx, y, hy⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := H) p).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hp0)
  refine hx (hφ ?_)
  change φ (algebraMap H A x) = φ (h 0)
  rw [hy, map_mul, hp, zero_mul, map_zero, map_zero]

/-- **Coordinates of the big cell are independent** if the functions on the group embed through
them. -/
theorem CellDatum.cellEval_injective {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
    [Finite ι] [Module.Free ℤ X] [Module.Finite ℤ X] {L : Type u}
    [Field L] [Algebra k L] {t : Multiplicative X →* L} {a : ι → L}
    (h : H →ₐ[k] MvPolynomial ι (AddMonoidAlgebra k X))
    (hinj : Function.Injective ((cellEval (k := k) t a).comp h)) :
    Function.Injective (cellEval (k := k) t a) := by
  have : UniqueSums X :=
    (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
  have : IsDomain (AddMonoidAlgebra k X) := NoZeroDivisors.to_isDomain _
  have : AddMonoid.FG X := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›)
  have : Algebra.FiniteType k (MvPolynomial ι (AddMonoidAlgebra k X)) :=
    .trans (S := AddMonoidAlgebra k X) inferInstance inferInstance
  exact D.cell.injective_of_comp hinj

end HopfAlgebra
