/-
Existence of the indecomposable tilting module of a dominant highest weight, for a Cartan datum
of finite type.
-/
import Canon.Lemmas.Tilting.General.GreatestSummand
import Canon.Lemmas.Tilting.General.Ringel

/-!
# Existence of indecomposable tilting modules

Let `U` be the restricted quantum group of a Cartan datum `C` of finite type at a unit `ζ` of a
field of characteristic zero, and let `x` be a dominant weight.  Ringel's construction gives a
tilting module whose weights lie below `x` and in which `x` has multiplicity one
(`Tilting.exists_isTilting_greatest_of_isFiniteType`).  A tilting module with a greatest weight
`x` has an indecomposable tilting module of highest weight `x` as a direct summand
(`Tilting.exists_isIndecomposableTilting_of_greatest_of_isFiniteType`).  Hence:

* `Tilting.exists_isIndecomposableTilting_of_isDominant_of_isFiniteType`: for every dominant
  weight `x` there is an indecomposable tilting module of highest weight `x`.
-/

universe u

namespace Tilting

open QuantumGroup

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- For a Cartan datum of finite type and every dominant weight `x` there is an indecomposable
tilting module of highest weight `x`: the summand that contains the weight `x` of the tilting
module of Ringel's construction. -/
theorem exists_isIndecomposableTilting_of_isDominant_of_isFiniteType (hC : C.IsFiniteType)
    {x : I → ℤ} (hx : C.IsDominant x) :
    ∃ M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ),
      IsIndecomposableTilting C ζ x M := by
  obtain ⟨M, hM, h1, hmax⟩ := exists_isTilting_greatest_of_isFiniteType C ζ hC hx
  refine exists_isIndecomposableTilting_of_greatest_of_isFiniteType C ζ hC hM (fun h0 => ?_) hmax
  rw [h0, finrank_bot] at h1
  exact zero_ne_one h1

end Tilting
