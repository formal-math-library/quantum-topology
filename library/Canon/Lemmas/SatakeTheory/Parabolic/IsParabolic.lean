import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.Lemmas.SatakeTheory.Parabolic.Standard

/-!
# Attractors of cocharacters are parabolic subgroups

In a connected reductive group the attractor of every cocharacter of a maximal torus contains a
Borel subgroup.

## Main results

* `SatakeTheory.Parabolic.isParabolic_attractor`: the statement.
-/

universe u

open HopfAlgebra PositiveGradedBialgebra

namespace SatakeTheory.Parabolic

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- Borel subgroups are parabolic. -/
theorem isParabolic_borel (P : BorelTorus k H X) [P.borel.IsHopfIdeal k] :
    IsParabolic (Bialgebra.Quotient.mkBialgHom (R := k) P.borel) :=
  ⟨Ideal.Quotient.mk_surjective, P.borel, P.isBorel, fun _ ha =>
    Ideal.Quotient.eq_zero_iff_mem.1 ha⟩

/-- **The attractor of a cocharacter in a connected reductive group is a parabolic subgroup.** -/
theorem isParabolic_attractor (hH : IsReductive k H) (P : BorelTorus k H X) (l : X →+ ℤ) :
    IsParabolic (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction P.torus) l)) := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, hb⟩ := exists_base_nonneg (R := R) l
  refine ⟨Ideal.Quotient.mk_surjective, F.borelIdeal b, F.isBorel b, fun a ha => ?_⟩
  exact (attractorIdeal_le_borelIdeal_iff F l b).2 hb (Ideal.Quotient.eq_zero_iff_mem.1 ha)

end SatakeTheory.Parabolic
