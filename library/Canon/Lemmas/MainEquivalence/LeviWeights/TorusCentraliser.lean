import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Regular.TorusCentralizer

/-!
# A maximal torus is its own centraliser

A point of a connected reductive group that commutes with the points of a maximal torus lies in the
torus.

## Main results

* `MainEquivalence.exists_torusPoint_eq`
-/

noncomputable section

universe u

open HopfAlgebra WithConv

namespace MainEquivalence

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X]

/-- **A maximal torus is its own centraliser.** -/
theorem exists_torusPoint_eq (hH : IsReductive k H) (T : BorelTorus k H X) {z : H →ₐ[k] k}
    (hz : ∀ s : Multiplicative X →* k, Commute (toConv (T.torusPoint s)) (toConv z)) :
    ∃ s : Multiplicative X →* k, T.torusPoint s = z := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition T.torus_surjective fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero T.torus_surjective T.isMaximalTorus hξ
  have := finiteType_addMonoidAlgebra k X
  have : IsReduced (AddMonoidAlgebra k X) := isReduced_of_charZero (k := k)
  have h (f : H) : T.torus (pointConjugation z f) = T.torus f := by
    rw [← sub_eq_zero]
    refine MvPolynomial.eq_zero_of_forall_algHom_apply_eq_zero (k := k) fun t ↦ ?_
    obtain ⟨s, rfl⟩ := (AddMonoidAlgebra.lift k k X).surjective t
    rw [map_sub, sub_eq_zero]
    refine (apply_conj (toConv z) (toConv (T.torusPoint s)) f).symm.trans ?_
    rw [← (hz s).eq, mul_inv_cancel_right]
    rfl
  obtain ⟨t, ht⟩ := FurtherTheory.mem_range_torusPointHom_of_adjoint_eq F (z := toConv z)
    fun ξ ↦ PointDerivation.ext fun f ↦ by
      rw [PointDerivation.adjoint_apply]
      exact congrArg (PointDerivation.toForm k _ ξ) (h f)
  obtain ⟨s, hs⟩ := (AddMonoidAlgebra.lift k k X).surjective t.ofConv
  exact ⟨s, (congrArg (AlgHom.comp · _) hs).trans (congrArg ofConv ht)⟩

end MainEquivalence
