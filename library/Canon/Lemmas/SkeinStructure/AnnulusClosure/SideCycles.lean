/-
Cycles and periods of the side by side join of two permutations of slots.
-/
import Canon.Lemmas.Homfly.Annulus.SideBySide

/-!
# The cycles of two monodromies side by side

## Main results

* `SkeinStructure.AnnulusClosure.existsUnique_sameCycle_side`: representatives of the cycles.
* `SkeinStructure.AnnulusClosure.period_castAdd`, `SkeinStructure.AnnulusClosure.period_natAdd`.
-/

namespace SkeinStructure.AnnulusClosure

open Homfly.AnnulusLoop

variable {n m : ℕ} {π : Equiv.Perm (Fin n)} {π' : Equiv.Perm (Fin m)}

/-- Powers of the join are the joins of the powers. -/
theorem sideEquiv_zpow (j : ℤ) :
    (sideEquiv π π' : Equiv.Perm (Fin (n + m))) ^ j = sideEquiv (π ^ j) (π' ^ j) := by
  rw [show ∀ σ σ', (sideEquiv σ σ' : Equiv.Perm (Fin (n + m))) =
      finSumFinEquiv.permCongrHom (Equiv.Perm.sumCongrHom (Fin n) (Fin m) (σ, σ')) from
    fun _ _ => rfl]
  exact (map_zpow ((finSumFinEquiv.permCongrHom).toMonoidHom.comp
    (Equiv.Perm.sumCongrHom (Fin n) (Fin m))) (π, π') j).symm

/-- The representatives of the cycles of two monodromies represent those of their join. -/
theorem existsUnique_sameCycle_side {k l : ℕ} {b : Fin k → Fin n} {b' : Fin l → Fin m}
    (hb : ∀ a, ∃! c : Fin k, π.SameCycle (b c) a) (hb' : ∀ a, ∃! c : Fin l, π'.SameCycle (b' c) a)
    (a : Fin (n + m)) : ∃! c : Fin (k + l), Equiv.Perm.SameCycle (sideEquiv π π')
      (Fin.append (fun i => Fin.castAdd m (b i)) (fun i => Fin.natAdd n (b' i)) c) a := by
  have hne : ∀ (x : Fin n) (y : Fin m), Fin.castAdd m x ≠ Fin.natAdd n y := fun x y h => by
    simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h
    omega
  refine Fin.addCases (fun x => ?_) (fun y => ?_) a
  · obtain ⟨c, ⟨j, hj⟩, huniq⟩ := hb x
    refine ⟨Fin.castAdd l c,
      ⟨j, by rw [sideEquiv_zpow, Fin.append_left, sideEquiv_castAdd, hj]⟩, ?_⟩
    refine Fin.addCases (fun c' => ?_) (fun c' => ?_)
    · rintro ⟨i, hi⟩
      rw [sideEquiv_zpow, Fin.append_left, sideEquiv_castAdd, Fin.castAdd_inj] at hi
      rw [huniq c' ⟨i, hi⟩]
    · rintro ⟨i, hi⟩
      rw [sideEquiv_zpow, Fin.append_right, sideEquiv_natAdd] at hi
      exact absurd hi.symm (hne _ _)
  · obtain ⟨c, ⟨j, hj⟩, huniq⟩ := hb' y
    refine ⟨Fin.natAdd k c, ⟨j, by rw [sideEquiv_zpow, Fin.append_right, sideEquiv_natAdd, hj]⟩, ?_⟩
    refine Fin.addCases (fun c' => ?_) (fun c' => ?_)
    · rintro ⟨i, hi⟩
      rw [sideEquiv_zpow, Fin.append_left, sideEquiv_castAdd] at hi
      exact absurd hi (hne _ _)
    · rintro ⟨i, hi⟩
      rw [sideEquiv_zpow, Fin.append_right, sideEquiv_natAdd, Fin.natAdd_inj] at hi
      rw [huniq c' ⟨i, hi⟩]

/-- A slot of the first permutation keeps its period in the join. -/
theorem period_castAdd (x : Fin n) :
    Function.minimalPeriod (sideEquiv π π') (Fin.castAdd m x) = Function.minimalPeriod π x :=
  Function.minimalPeriod_eq_minimalPeriod_iff.2 fun k => by
    have h : Function.Semiconj (Fin.castAdd m) π (sideEquiv π π') :=
      fun y => (sideEquiv_castAdd π π' y).symm
    show (⇑(sideEquiv π π'))^[k] (Fin.castAdd m x) = Fin.castAdd m x ↔ (⇑π)^[k] x = x
    rw [← (h.iterate_right k).eq, (Fin.castAdd_injective n m).eq_iff]

/-- A slot of the second permutation keeps its period in the join. -/
theorem period_natAdd (x : Fin m) :
    Function.minimalPeriod (sideEquiv π π') (Fin.natAdd n x) = Function.minimalPeriod π' x :=
  Function.minimalPeriod_eq_minimalPeriod_iff.2 fun k => by
    have h : Function.Semiconj (Fin.natAdd n) π' (sideEquiv π π') :=
      fun y => (sideEquiv_natAdd π π' y).symm
    show (⇑(sideEquiv π π'))^[k] (Fin.natAdd n x) = Fin.natAdd n x ↔ (⇑π')^[k] x = x
    rw [← (h.iterate_right k).eq, Fin.natAdd_inj]

end SkeinStructure.AnnulusClosure
