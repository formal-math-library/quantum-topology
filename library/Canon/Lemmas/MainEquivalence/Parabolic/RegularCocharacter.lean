import Canon.Lemmas.LanglandsSatake.Pinning.OppositeBorel
import Canon.Lemmas.SatakeTheory.Parabolic.Standard

/-!
# Regular cocharacters

A Borel subgroup `B` of a connected reductive group with a maximal torus `T` is the attractor of the
negative of a cocharacter `l` that no root kills.  The centraliser of `l` is `T`, and `l` is
dominant for the opposite Borel subgroup.

## Main results

* `MainEquivalence.exists_regular_oppositeBorel`
-/

universe u

open HopfAlgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **Regular cocharacters** of a maximal torus: the attractors of `-l` and `l` are the given Borel
subgroup and the opposite one, and the centraliser of `l` is the torus. -/
theorem exists_regular_oppositeBorel (hH : IsReductive k H) (P : BorelTorus k H X) :
    ∃ (B : BorelTorus k H X) (l : X →+ ℤ), B.torus = P.torus ∧
      (∀ m, B.IsDominant m ↔ P.IsDominant (-m)) ∧ B.IsDominant l ∧
        (∀ α ∈ B.positiveRoots, l α ≠ 0) ∧ attractorIdeal (innerAction P.torus) (-l) = P.borel ∧
          RingHom.ker (P.torus : H →ₐ[k] AddMonoidAlgebra k X) ≤
            fixedIdeal (innerAction P.torus) l := by
  obtain ⟨B, hB, hroots, -, hdom, -⟩ := LanglandsSatake.exists_oppositeBorel hH P
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  obtain ⟨m, hm⟩ := exists_regular b
  have h : attractorIdeal (innerAction P.torus) m = P.borel :=
    (attractorIdeal_eq_borelIdeal F m fun i => (hm i).1.trans
      ⟨le_of_lt, fun h => h.lt_of_ne' (hm i).2⟩).trans hb.symm
  refine ⟨B, -m, hB, hdom, (hdom _).2 ?_, fun α hα h₀ => ?_, ?_, ?_⟩
  · rw [neg_neg]
    exact (attractorIdeal_le_borel_iff hH P m).1 h.le
  · obtain ⟨i, -, hi⟩ := F.positiveRoots_eq hb ▸ (hroots α).1 hα
    exact (hm i).2 (hi ▸ (map_neg m α).trans h₀)
  · rw [neg_neg, h]
  · rw [eq_generatedIdeal_idealLie (k := k) (fixedIdeal (innerAction P.torus) (-m)),
      toSubmodule_idealLie_fixed F]
    refine ker_le_generatedIdeal P.torus ?_
    rw [← range_torusLieHom]
    refine sup_le le_rfl (Submodule.span_le.2 ?_)
    rintro _ ⟨i, hi, rfl⟩
    exact absurd (neg_eq_zero.1 hi) (hm i).2

end MainEquivalence
