import Canon.Lemmas.MainEquivalence.Regular.Levels

/-!
# Regular vectors of the torus and unipotent points

A vector of the torus plus positive root vectors is conjugate to the vector of the torus under
unipotent points, if no positive root vanishes there.

## Main results

* `HopfAlgebra.WeightRep.exists_tangentAdjoint_torusTangent_eq`
-/

noncomputable section

open Matrix TrivSqZeroExt
open Multiplicative (ofAdd)

universe u

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] {D : CellDatum k H ι X Y} {R : Type u} [CommRing R] [Algebra k R]

/-- A root point moves a vector of the torus by a multiple of the root vector. -/
theorem CellDatum.tangentAdjoint_x_torusTangent (i : ι) (r : R) (s : X →+ R) :
    tangentAdjoint (D.x i r) (torusTangent D.torus s) =
      torusTangent D.torus s + (-(s (D.P.root i) * r)) • (D.isRootHom i).rootTangent R := by
  refine tangentPoint_injective ?_
  rw [tangentPoint_tangentAdjoint, tangentPoint_add, tangentPoint_torusTangent,
    (D.isRootHom i).tangentPoint_smul_rootTangent, D.map_x, mul_inv_eq_iff_eq_mul, mul_assoc]
  change _ * D.tor (dualCharacter s) =
    D.tor (dualCharacter s) * (D.x i (inr (-(s (D.P.root i) * r))) * D.x i (inlAlgHom k R r))
  rw [← D.x_add, mul_inv_eq_iff_eq_mul.1 (D.tor_x (dualCharacter s) i _)]
  congr 2
  ext <;> simp

namespace WeightRep

variable {n : ℕ} (V : WeightRep D.torus n) [Fintype ι] [NeZero (2 : k)] (b : D.P.Base)

variable {s : X →+ R} (hs : ∀ p, b.IsPos p → IsUnit (s (D.P.root p)))

omit [NeZero (2 : k)] in
/-- Root vectors raise the level by twice the height. -/
theorem tangentMat_rootTangent_mem [NeZero (2 : k)] (p : ι) :
    V.tangentMat ((D.isRootHom p).rootTangent R) ∈ raising R (V.level b) (2 * b.height p) :=
  fun i j h ↦ by
    rw [V.tangentMat_rootTangent] at h
    exact (V.level_sub_of_rootMat_ne_zero b fun h0 ↦ h (by simp [h0])).ge

include hs

/-- Unipotent points produce all positive root vectors from a regular vector of the torus, up to
terms of higher level. -/
theorem exists_tangentAdjoint_torusTangent_eq_add {v : tangentSpace k H R} {m : ℤ} (hm : 0 < m)
    (hv : V.tangentMat v ∈ raising R (V.level b) m) : ∃ q ∈ D.rootSubgroup {i | b.IsPos i},
      ∃ w, V.tangentMat w ∈ raising R (V.level b) (m + 1) ∧
        tangentAdjoint q (torusTangent D.torus s) = torusTangent D.torus s + v + w := by
  classical
  obtain ⟨c, a, rfl⟩ := D.exists_bigCellTangent_eq v
  obtain ⟨hc, ha⟩ := V.coord_eq_zero_of_mem_raising b hv
  let e (p : ι) : tangentSpace k H R := a p • (D.isRootHom p).rootTangent R
  have he (p : ι) : V.tangentMat (e p) ∈ raising R (V.level b) (2 * b.height p) := by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (V.tangentMat_rootTangent_mem b p)
  have key (S : Finset ι) (hS : ∀ p ∈ S, 2 * b.height p = m) :
      ∃ q ∈ D.rootSubgroup {i | b.IsPos i}, ∃ w, V.tangentMat w ∈ raising R (V.level b) (m + 1) ∧
        tangentAdjoint q (torusTangent D.torus s) = torusTangent D.torus s + ∑ p ∈ S, e p + w := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, 0, by rw [map_zero]; exact zero_mem _, by
        rw [tangentAdjoint_one, Finset.sum_empty, add_zero, add_zero, LinearMap.id_apply]⟩
    | insert p S hp ih =>
      obtain ⟨q, hq, w, hw, h⟩ := ih fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
      have hpm := hS p (Finset.mem_insert_self p S)
      have hpos : b.IsPos p := by
        change 0 < b.height p
        omega
      obtain ⟨u, hu⟩ := hs p hpos
      have hx : D.x p (-(↑u⁻¹ * a p)) ∈ D.rootSubgroup {i | b.IsPos i} :=
        D.x_mem_rootSubgroup hpos _
      obtain ⟨w', hw', h'⟩ := V.exists_tangentAdjoint_eq_add b hx (v := ∑ p ∈ S, e p + w) (m := m)
        (by
          rw [map_add, map_sum]
          refine add_mem (sum_mem fun p hp ↦ ?_) (raising_anti (by omega) hw)
          rw [← hS p (Finset.mem_insert_of_mem hp)]
          exact he p)
      refine ⟨_, mul_mem hx hq, w + w', ?_, ?_⟩
      · rw [map_add]
        exact add_mem hw (raising_anti (by omega) hw')
      · rw [tangentAdjoint_mul, LinearMap.comp_apply, h, add_assoc, map_add, h',
          D.tangentAdjoint_x_torusTangent, ← hu, Finset.sum_insert hp]
        have h1 : -((u : R) * -(↑u⁻¹ * a p)) = a p := by
          rw [mul_neg, neg_neg, Units.mul_inv_cancel_left]
        rw [h1]
        change _ + e p + _ = _
        abel
  obtain ⟨q, hq, w, hw, h⟩ := key (Finset.univ.filter fun p ↦ 2 * b.height p = m) fun p hp ↦
    (Finset.mem_filter.1 hp).2
  refine ⟨q, hq, w + (-1 : R) • ∑ p with ¬ 2 * b.height p = m, e p, ?_, ?_⟩
  · rw [map_add, map_smul, map_sum]
    refine add_mem hw (Submodule.smul_mem _ _ (sum_mem fun p hp ↦ ?_))
    rcases lt_or_gt_of_ne (Finset.mem_filter.1 hp).2 with h1 | h1
    · rw [show e p = 0 by rw [← zero_smul R ((D.isRootHom p).rootTangent R), ← ha p h1], map_zero]
      exact zero_mem _
    · exact raising_anti h1 (he p)
  · rw [h, bigCellTangent_apply, hc hm, map_zero, zero_add]
    change _ = _ + ∑ p, e p + _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun p ↦ 2 * b.height p = m]
    module

/-- **Regular vectors of the torus.** A vector of the torus on which no positive root vanishes is
conjugate under unipotent points to its sum with any positive root vectors. -/
theorem exists_tangentAdjoint_torusTangent_eq {v : tangentSpace k H R}
    (hv : V.tangentMat v ∈ raising R (V.level b) 1) : ∃ q ∈ D.rootSubgroup {i | b.IsPos i},
      tangentAdjoint q (torusTangent D.torus s) = torusTangent D.torus s + v := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ p, 2 * b.height p < M + 1 := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun p ↦ (2 * b.height p).toNat).bddAbove
    exact ⟨M, fun p ↦ by have h : (2 * b.height p).toNat ≤ M := hM ⟨p, rfl⟩; omega⟩
  have key (d : ℕ) (hd : d ≤ M) : ∀ v : tangentSpace k H R,
      V.tangentMat v ∈ raising R (V.level b) (M + 1 - d) → ∃ q ∈ D.rootSubgroup {i | b.IsPos i},
        tangentAdjoint q (torusTangent D.torus s) = torusTangent D.torus s + v := by
    induction d with
    | zero =>
      intro v hv
      obtain ⟨c, a, rfl⟩ := D.exists_bigCellTangent_eq v
      obtain ⟨hc, ha⟩ := V.coord_eq_zero_of_mem_raising b hv
      have h0 : bigCellTangent D.isRootHom (c, a) = 0 := by
        rw [hc (by omega), show a = 0 from funext fun p ↦ ha p (by simpa using hM p)]
        exact map_zero _
      exact ⟨1, one_mem _, by rw [tangentAdjoint_one, h0, add_zero, LinearMap.id_apply]⟩
    | succ d ih =>
      intro v hv
      obtain ⟨q, hq, w, hw, h⟩ :=
        V.exists_tangentAdjoint_torusTangent_eq_add b hs (by push_cast; omega) hv
      have hd' : (M + 1 - (d + 1 : ℕ) + 1 : ℤ) = M + 1 - d := by push_cast; ring
      rw [hd'] at hw
      obtain ⟨w', hw', h'⟩ := V.exists_tangentAdjoint_eq_add b (inv_mem hq) hw
      obtain ⟨q', hq', h''⟩ := ih (by omega) ((-1 : R) • tangentAdjoint q⁻¹ w) (by
        rw [map_smul, h', map_add]
        exact Submodule.smul_mem _ _ (add_mem hw (raising_anti (by omega) hw')))
      refine ⟨q * q', mul_mem hq hq', ?_⟩
      have h1 : tangentAdjoint q (tangentAdjoint q⁻¹ w) = w := by
        rw [← LinearMap.comp_apply, ← tangentAdjoint_mul, mul_inv_cancel, tangentAdjoint_one,
          LinearMap.id_apply]
      rw [tangentAdjoint_mul, LinearMap.comp_apply, h'', map_add, h, map_smul, h1]
      module
  exact key M le_rfl v (by simpa using hv)

end WeightRep

end HopfAlgebra

end
