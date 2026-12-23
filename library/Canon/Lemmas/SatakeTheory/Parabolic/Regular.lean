import Canon.Lemmas.ClassicalLanglands.NilpotentCone.WeylAction
import Canon.Lemmas.SatakeTheory.Parabolic.Standard

/-!
# The centraliser of a regular cocharacter

## Main result

* `SatakeTheory.Parabolic.fixedIdeal_eq_ker`
-/

noncomputable section

universe u

open HopfAlgebra RootPairing

namespace SatakeTheory.Parabolic

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **The centraliser of a regular cocharacter of a maximal torus of a connected reductive group is
the torus.** -/
theorem fixedIdeal_eq_ker (hH : IsReductive k H) (P : BorelTorus k H X) {l : X →+ ℤ}
    (hl : ∀ α ∈ P.positiveRoots, l α ≠ 0) : fixedIdeal (innerAction P.torus) l =
      RingHom.ker (P.torus : H →ₐ[k] AddMonoidAlgebra k X) := by
  obtain ⟨ι, _, R, _, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  have hpos (i) (hi : b.IsPos i) : l (R.root i) ≠ 0 := hl _ (F.positiveRoots_eq hb ▸ ⟨i, hi, rfl⟩)
  have h : {i | l (R.root i) = 0} = ∅ := Set.eq_empty_of_forall_notMem fun i hi => by
    by_cases hi' : b.IsPos i
    · exact hpos i hi' hi
    · refine hpos (R.reflectionPerm i i) ((Base.IsPos.neg_iff_not b i).2 hi') ?_
      rw [root_reflectionPerm, reflection_apply_self, map_neg, neg_eq_zero]
      exact hi
  refine (eq_generatedIdeal_idealLie (k := k) _).trans ?_
  rw [toSubmodule_idealLie_fixed F, h, ker_eq_generatedIdeal_range_map, ← range_torusLieHom]
  simp [RootDecomposition.torusRootSpan, RootDecomposition.rootSpan]

end SatakeTheory.Parabolic
