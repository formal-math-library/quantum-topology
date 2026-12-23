/-
Retracts of tilting modules of the restricted quantum group of rank one.
-/
import Canon.Lemmas.Tilting.RankOneUnique

/-!
# Retracts of tilting modules, in rank one

A representation of the restricted quantum group of rank one is a tilting module when it is a
retract of a finite direct sum of tilting modules.

## Main results

* `Published3.RestrictedTilting.isTilting_of_retract`: retracts of tilting modules.
* `Published3.RestrictedTilting.isTilting_of_sum`: retracts of finite direct sums.
-/

noncomputable section

namespace Published3.RestrictedTilting

open QuantumGroup CategoryTheory Tilting

universe u

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] {ζ : kˣ}

/-- In rank one a retract of a tilting module is a tilting module. -/
theorem isTilting_of_retract {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hN : isTilting C ζ N) (i : M ⟶ N) (p : N ⟶ M) (h : i ≫ p = 𝟙 M) : isTilting C ζ M := by
  have hip (m : M.V) : p.1 (i.1 m) = m := LinearMap.congr_fun (congrArg Subtype.val h) m
  let e : (M.V × LinearMap.ker p.1) ≃ₗ[k] N.V :=
    { i.1.coprod (LinearMap.ker p.1).subtype with
      invFun := fun n => (p.1 n, ⟨n - i.1 (p.1 n), by simp [hip]⟩)
      left_inv := fun ⟨m, w, hw⟩ => by
        have hw' : p.1 w = 0 := hw
        simp [hip, hw']
      right_inv := fun n => by simp }
  exact ((isTilting_prod_iff C ζ M (Hopf.FDRep.sub N (LinearMap.ker p.1)
    (Hopf.FDRep.isStable_ker p))).1 (isTilting_of_iso C ζ (Hopf.FDRep.isoOfLinearEquiv e
      fun a => LinearMap.ext fun x : M.V × LinearMap.ker p.1 =>
        (congrArg (· + N.ρ a x.2.1) (i.2.apply a x.1)).trans (map_add _ _ _).symm).symm hN)).1

/-- In rank one a retract of a finite direct sum of tilting modules is a tilting module. -/
theorem isTilting_of_sum {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    {J : Type*} [Fintype J] {T : J → Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (hT : ∀ j, isTilting C ζ (T j)) (i : ∀ j, M ⟶ T j) (p : ∀ j, T j ⟶ M)
    (h : ∑ j, i j ≫ p j = 𝟙 M) : isTilting C ζ M := by
  classical
  have key (S : Finset J) : ∃ N, isTilting C ζ N ∧ ∃ (i' : M ⟶ N) (p' : N ⟶ M),
      i' ≫ p' = ∑ j ∈ S, i j ≫ p j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, isTilting_unit_of_unique C ζ, 0, 0, by simp⟩
    | insert j S hj ih =>
      obtain ⟨N, hN, i', p', e⟩ := ih
      refine ⟨Hopf.FDRep.prod (T j) N, (isTilting_prod_iff C ζ _ _).2 ⟨hT j, hN⟩,
        ⟨(i j).1.prod i'.1, fun a => ?_⟩, ⟨(p j).1.coprod p'.1, fun a => ?_⟩, ?_⟩
      · exact LinearMap.ext fun m => Prod.ext ((i j).2.apply a m) (i'.2.apply a m)
      · refine LinearMap.ext fun x => ?_
        exact (congrArg₂ (· + ·) ((p j).2.apply a x.1) (p'.2.apply a x.2)).trans
          (map_add _ _ _).symm
      · rw [Finset.sum_insert hj, ← e]
        rfl
  obtain ⟨N, hN, i', p', e⟩ := key Finset.univ
  exact isTilting_of_retract C hN i' p' (e.trans h)

end Published3.RestrictedTilting
