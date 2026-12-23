import Canon.Lemmas.MainEquivalence.CentralCharacters.Types
import Canon.Lemmas.MainEquivalence.TypeA.UnitMultiples

/-!
# Multiples of types

The type of a local system for the dual group is a character of the torus, unique modulo roots. If
all local systems of its class are irreducible, then it is a unit multiple of each character of
which it is a multiple.

## Main results

* `SatakeTheory.MainEquivalence.HasType.exists_zsmul_sub_mem`
-/

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands HopfAlgebra LanglandsStatement

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] {P : Pinning k H Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {J : Type u} [Finite J]
  {C : CellDatum k Hd J (Module.Dual ℤ Λ) (Module.Dual ℤ Λ →+ ℤ)} {b : C.P.Base}

/-- **The type of a class without reducible local systems** is a unit multiple of what it is a
multiple of. -/
theorem HasType.exists_zsmul_sub_mem (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (hdual : P.IsDual Pd) (hC : IsCellDatumOf Pd.toBorelTorus C b)
    (hP : AddSubgroup.closure P.positiveCoroots = ⊤)
    {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra))
    (hA' : ∀ B : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))),
      Function.Bijective (algebraMap k B.toBunPoint.algebra) →
        A.toBunPoint.SameClass B.toBunPoint → B.IsIrreducible)
    {x y : Λ} (hx : HasType b A x) {n : ℤ}
    (h : x - n • y ∈ AddSubgroup.closure P.simpleRoots) :
    ∃ m : ℤ, y - m • x ∈ AddSubgroup.closure P.simpleRoots := by
  have := hC.isReduced
  have := _root_.MainEquivalence.finite_quotient_simpleRoots hG P hP
  have := _root_.MainEquivalence.isKilling_of_closure_positiveCoroots hGd hdual hP
  obtain ⟨T, i, hT⟩ := hx
  have hn : (Nat.card (Λ ⧸ AddSubgroup.closure P.simpleRoots) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.2 Nat.card_pos.ne'
  refine (exists_zsmul_sub_mem_or_exists_simpleRoot hdual
    (N := Nat.card (Λ ⧸ AddSubgroup.closure P.simpleRoots)) (by
      rw [← QuotientAddGroup.eq_zero_iff, natCast_zsmul, QuotientAddGroup.mk_nsmul,
        card_nsmul_eq_zero']) h).resolve_right ?_
  rintro ⟨α, hα, c, hc, z, hz⟩
  have hX : 1 ≤ curveGenus X := by
    by_contra hX
    have := subsingleton_pointDerivation_of_isIrreducible hGd (by omega) hA (hA' A hA (.refl _))
    exact (Pd.rootVector_ne_zero_iff α).2 hα (Subsingleton.elim _ _)
  obtain ⟨B, hB, hB', h⟩ := exists_not_isIrreducible hX hGd hC.torus_eq hC.hasBasedRootDatum
    hC.toLinearMap_apply hC.positiveRoots_eq hT hα hc hn hz
  exact hB' (hA' B hB ((BunPoint.joined_of_hom hA
    ⟨RingHom.injective _, fun x ↦ ⟨x, rfl⟩⟩ i).sameClass.trans h))

end SatakeTheory.MainEquivalence
