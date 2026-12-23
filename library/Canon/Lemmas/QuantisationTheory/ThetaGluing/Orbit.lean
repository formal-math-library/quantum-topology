/-
A loop with a simple pole moves the highest weight vector.
-/
import Canon.Lemmas.ConformalBlock.Integrable.SpecialLinear
import Canon.QuantumRep.SUn.ThetaIdentification

/-!
# The orbit vector of a loop with a pole

At a positive level the loop `1 + a s⁻¹ E₀₁`, `a ≠ 0`, moves the highest weight vector of the basic
module: the root loop of degree `-1` does not kill it, as its bracket with the opposite root loop
multiplies it by minus the level.

## Main results

* `QuantisationTheory.ThetaGluing.loopOrbitVector_pole_ne`
-/

noncomputable section

open QuantumRep.SUn CFT LieAlgebra LieAlgebra.SpecialLinear
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuantisationTheory.ThetaGluing

/-- If the exponential of a nilpotent multiple of an operator fixes a vector, the operator kills
it. -/
theorem apply_eq_zero_of_sum_eq {M : Type*} [AddCommGroup M] [Module ℂ M] (X : Module.End ℂ M)
    {a : ℂ} (ha : a ≠ 0) {v : M} {n : ℕ} (hn : (X ^ n) v = 0)
    (h : ∑ k ∈ Finset.range n, ((k.factorial : ℂ)⁻¹ * a ^ k) • (X ^ k) v = v) : X v = 0 := by
  classical
  have hex : ∃ m, (X ^ m) v = 0 := ⟨n, hn⟩
  have hzero : ∀ j, Nat.find hex ≤ j → (X ^ j) v = 0 := fun j hj => by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm, pow_add, Module.End.mul_apply, Nat.find_spec hex, map_zero]
  rcases Nat.lt_or_ge (Nat.find hex) 2 with hlt | hge
  · have h1 := hzero 1 (by omega)
    rwa [pow_one] at h1
  · exfalso
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hge
    have hn' : 2 + r ≤ n := hr ▸ Nat.find_min' hex hn
    have h2 := congrArg (X ^ r) h
    rw [map_sum, Finset.sum_eq_add (0 : ℕ) 1 zero_ne_one] at h2
    · simp [← Module.End.mul_apply, ← pow_succ, ha] at h2
      exact Nat.find_min hex (by omega : r + 1 < Nat.find hex) h2
    · intro k hk hne
      rw [map_smul, ← Module.End.mul_apply, ← pow_add, hzero _ (by omega), smul_zero]
    · exact fun hm => absurd (Finset.mem_range.2 (by omega)) hm
    · exact fun hm => absurd (Finset.mem_range.2 (by omega)) hm

/-- **The loop with a simple pole moves the vacuum.** -/
theorem loopOrbitVector_pole_ne {N : ℕ} (hN : 2 ≤ N) {K : ℕ} (hK : K ≠ 0) {a : ℂ} (ha : a ≠ 0) :
    loopOrbitVector hN K [(⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩, -1, a)] ≠
      slHighestVector hN (vacuumWeight hN K) := by
  intro h
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  obtain ⟨-, hv, hpos, -, hwt, -⟩ := isIntegrableHighestWeight_slRep hN (vacuumWeight hN K)
  let ρ := vacuumRep hN K
  let v := slHighestVector hN (vacuumWeight hN K)
  let X := ρ.toLieHom (AffineLaurent.rootLoop _ _ i j hij (-1))
  obtain ⟨n, hn⟩ := slRep_rootLoop_pow_apply_eq_zero hN (vacuumWeight hN K) i j hij (-1) v
  have hsum : ∑ k ∈ Finset.range n, ((k.factorial : ℂ)⁻¹ * a ^ k) • (X ^ k) v = v := by
    refine Eq.trans ?_ h
    simp only [loopOrbitVector]
    rw [Module.End.locExp_apply_eq_truncExp _ (N := n) (I := n)
      (by rw [smul_pow, LinearMap.smul_apply, hn, smul_zero]) le_rfl]
    simp [Module.End.truncExp_apply, smul_pow, smul_smul, X, ρ, v, i, j]
  have hX : X v = 0 := apply_eq_zero_of_sum_eq X ha hn hsum
  have hY : ρ.toLieHom (AffineLaurent.rootLoop _ _ j i hij.symm 1) v = 0 :=
    hpos _ (fun l hl => HahnSeries.coeff_single_of_ne (by omega)) _
  have hbr := LieHom.map_lie ρ.toLieHom (AffineLaurent.rootLoop _ _ i j hij (-1))
    (AffineLaurent.rootLoop _ _ j i hij.symm 1)
  have h0 := congrArg (fun F : Module.End ℂ (vacuumModule hN K) => F v) hbr
  rw [LieRing.of_associative_ring_bracket, AffineLaurent.rootLoop_lie_rootLoop_symm
    (fun X Y => by rfl) hij, AffineLaurent.add_smul_center_apply] at h0
  simp only [LinearMap.sub_apply, Module.End.mul_apply, hY, map_zero, zero_sub] at h0
  rw [show ρ.toLieHom (AffineLaurent.rootLoop _ _ i j hij (-1)) v = 0 from hX, map_zero,
    neg_zero] at h0
  have hc : ρ.toLieHom (AffineLaurent.corootLoop _ _ i j (-1 + 1)) v = 0 := by
    rw [AffineLaurent.corootLoop, neg_add_cancel, HahnSeries.single_zero_one]
    refine (hwt ⟨0, by omega⟩).trans ?_
    simp [vacuumWeight]
    exact zero_smul ℂ _
  rw [hc, zero_add, if_pos (neg_add_cancel 1)] at h0
  refine hv ((smul_eq_zero.1 h0).resolve_left ?_)
  simp [hK]

end QuantisationTheory.ThetaGluing

end
