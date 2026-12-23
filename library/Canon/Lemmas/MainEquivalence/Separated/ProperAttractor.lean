/-
The attractors of the cocharacters of a semisimple group.
-/
import Canon.Lemmas.SatakeTheory.Parabolic.IsParabolic
import Canon.Lemmas.StatementNotions.Transporter.Eigenvectors

/-!
# The attractors of the cocharacters of a semisimple group

The attractor of a cocharacter contains the root subgroups of the roots that are not negative on it.
If it is the whole group, all roots vanish on the cocharacter, which is then zero if the group is
semisimple.

## Main results

* `MainEquivalence.apply_root_eq_zero`: the roots vanish on the cocharacter.
* `MainEquivalence.eq_zero_of_attractorIdeal_eq_bot`: the statement for semisimple groups.
-/

universe u

open HopfAlgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- **The roots vanish on a cocharacter** whose attractor is the whole group. -/
theorem apply_root_eq_zero {P : BorelTorus k H X} {ι Y : Type*} [Finite ι] [AddCommGroup Y]
    {R : RootDatum ι X Y} (F : RootDecomposition P.torus R) {l : X →+ ℤ}
    (h : attractorIdeal (innerAction P.torus) l = ⊥) (i : ι) : l (R.root i) = 0 := by
  have h1 (i) : 0 ≤ l (R.root i) := by
    have h2 : F.rootVec i ∈
        (idealLie k (attractorIdeal (innerAction P.torus) l)).toSubmodule := fun a ha => by
      rw [h] at ha
      exact (congrArg _ ha).trans (map_zero _)
    rwa [toSubmodule_idealLie_attractor F l, F.rootVec_mem_torusRootSpan_iff] at h2
  refine le_antisymm ?_ (h1 i)
  have h3 := h1 (R.reflectionPerm i i)
  rw [R.root_reflectionPerm, R.reflection_apply_self, map_neg] at h3
  omega

/-- **In a semisimple group** the attractor of a cocharacter that is not zero is a proper
subgroup. -/
theorem eq_zero_of_attractorIdeal_eq_bot [ConnectedSpace (PrimeSpectrum H)]
    [LieAlgebra.IsKilling k (PointDerivation k H)] (hH : IsReductive k H) (P : BorelTorus k H X)
    {l : X →+ ℤ} (h : attractorIdeal (innerAction P.torus) l = ⊥) : l = 0 := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  let m : X →+ k := (Int.castAddHom k).comp l
  have h3 : torusVector k X m = 0 := StatementNotions.eq_of_forall_root F fun i => by
    rw [characterDifferential_torusVector]
    simp [m, apply_root_eq_zero F h]
  refine AddMonoidHom.ext fun x => ?_
  have h4 := characterDifferential_torusVector (k := k) x m
  rw [h3] at h4
  simpa [m] using h4.symm

end MainEquivalence
