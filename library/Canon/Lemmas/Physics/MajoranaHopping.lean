/-
Bilinears of Majorana operators and the gauge operators of the four-Majorana representation.
-/
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Majorana
import Mathlib.Tactic.NoncommRing

/-!
# Hopping terms commute with the gauge operators

In the four-Majorana representation each Majorana operator of a spin anticommutes with the gauge
operator of that spin and commutes with those of the other spins.  Hence every product
`b_j^α b_k^α c_j c_k` commutes with every gauge operator.

## Main results

* `FermionicModes.majorana_anticomm`: distinct Majorana operators of fermionic modes anticommute.
* `MajoranaSpinRep.commute_hopping_gaugeOperator`: `D_l` commutes with `b_j^α b_k^α (c_j c_k)`.
* `MajoranaSpinRep.hopping_eq_pauli_mul_pauli`: `b_j^α b_k^α (c_j c_k) = σ̃^α_j σ̃^α_k`.
* `MajoranaSpinRep.pauli_mul_pauli_comm`: `σ̃^α_j` and `σ̃^α_k` commute for `j ≠ k`.
* `MajoranaSpinRep.mapsTo_physicalSubspace`: what commutes with every gauge operator preserves
  the physical subspace.
-/

open Complex

noncomputable section

namespace FermionicModes

variable {ι A : Type*} [DecidableEq ι] [Ring A] [StarRing A] [Algebra ℂ A]

/-- Distinct Majorana operators of a family of fermionic modes anticommute. -/
theorem majorana_anticomm (F : FermionicModes ι A) {p q : ι × Fin 2} (h : p ≠ q) :
    F.majorana p * F.majorana q = -(F.majorana q * F.majorana p) := by
  obtain ⟨j, s⟩ := p
  obtain ⟨k, t⟩ := q
  rw [eq_neg_iff_add_eq_zero]
  have h4 : star (F.a j) * star (F.a k) + star (F.a k) * star (F.a j) = 0 := by
    simpa only [star_add, star_mul, star_zero] using congrArg star (F.anticomm k j)
  have hh : (F.a j * star (F.a k) + star (F.a k) * F.a j) =
      (F.a k * star (F.a j) + star (F.a j) * F.a k) := by
    rw [F.anticomm_star j k, F.anticomm_star k j]
    simp only [eq_comm]
  have e : ∀ (a b : ℂ),
      (F.a j + a • star (F.a j)) * (F.a k + b • star (F.a k)) +
        (F.a k + b • star (F.a k)) * (F.a j + a • star (F.a j)) =
      (a + b) • (F.a j * star (F.a k) + star (F.a k) * F.a j) := by
    intro a b
    calc _ = (F.a j * F.a k + F.a k * F.a j) + b • (F.a j * star (F.a k) + star (F.a k) * F.a j) +
          a • (F.a k * star (F.a j) + star (F.a j) * F.a k) +
          (a * b) • (star (F.a j) * star (F.a k) + star (F.a k) * star (F.a j)) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add,
            mul_comm b a]
          abel
      _ = _ := by rw [F.anticomm j k, h4, ← hh, smul_zero, zero_add, add_zero, add_smul, add_comm]
  have hp : ∀ (i : ι) (u : Fin 2), F.majorana (i, u) =
      (![1, -I] u) • (F.a i + (![1, -1] u : ℂ) • star (F.a i)) := by
    intro i u
    fin_cases u <;> simp [FermionicModes.majorana, sub_eq_add_neg]
  rw [hp, hp, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (![1, -I] t), ← smul_add, e]
  by_cases hjk : j = k
  · subst hjk
    have hst : s ≠ t := fun h' => h (by rw [h'])
    fin_cases s <;> fin_cases t <;> simp_all
  · rw [F.anticomm_star j k, if_neg hjk, smul_zero, smul_zero]

end FermionicModes

namespace MajoranaSpinRep

variable {J κ : Type*} [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ]
  (S : MajoranaSpinRep J κ)

/-- The index of the Majorana operator `i` of a spin among those of the modes: `b^x`, `b^y`,
`b^z`, `c` for `i = 0, 1, 2, 3`. -/
def majoranaIndex (j : J) (i : Fin 4) : (J × Fin 2) × Fin 2 :=
  ![((j, 0), 0), ((j, 0), 1), ((j, 1), 0), ((j, 1), 1)] i

/-- Every Majorana operator of the spin `j` anticommutes with `D_j` and commutes with `D_l` for
`l ≠ j`. -/
theorem majorana_mul_gaugeOperator (j l : J) (i : Fin 4) :
    S.modes.majorana (majoranaIndex j i) * S.gaugeOperator l =
      (if j = l then (-1 : ℂ) else 1) •
        (S.gaugeOperator l * S.modes.majorana (majoranaIndex j i)) := by
  have one : ∀ i', S.modes.majorana (majoranaIndex j i) * S.modes.majorana (majoranaIndex l i') =
      (if j = l ∧ i = i' then (1 : ℂ) else -1) •
        (S.modes.majorana (majoranaIndex l i') * S.modes.majorana (majoranaIndex j i)) := by
    intro i'
    split_ifs with h
    · rw [h.1, h.2, one_smul]
    · rw [neg_one_smul]
      refine S.modes.majorana_anticomm fun he => h ?_
      fin_cases i <;> fin_cases i' <;> simp_all [majoranaIndex]
  have hD : S.gaugeOperator l = S.modes.majorana (majoranaIndex l 0) *
      S.modes.majorana (majoranaIndex l 1) * S.modes.majorana (majoranaIndex l 2) *
        S.modes.majorana (majoranaIndex l 3) := rfl
  have key : ∀ (x a b c d : Matrix κ κ ℂ) (sa sb sc sd : ℂ), x * a = sa • (a * x) →
      x * b = sb • (b * x) → x * c = sc • (c * x) → x * d = sd • (d * x) →
      x * (a * b * c * d) = (sa * sb * sc * sd) • (a * b * c * d * x) := by
    intro x a b c d sa sb sc sd ha hb hc hd
    calc x * (a * b * c * d) = (x * a) * b * c * d := by simp only [mul_assoc]
      _ = sa • (a * (x * b) * c * d) := by rw [ha]; simp only [smul_mul_assoc, mul_assoc]
      _ = (sa * sb) • (a * b * (x * c) * d) := by
        rw [hb]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      _ = (sa * sb * sc) • (a * b * c * (x * d)) := by
        rw [hc]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      _ = (sa * sb * sc * sd) • (a * b * c * d * x) := by
        rw [hd]; simp only [mul_smul_comm, smul_smul, mul_assoc]
  rw [hD, key _ _ _ _ _ _ _ _ _ (one 0) (one 1) (one 2) (one 3)]
  congr 1
  by_cases hjl : j = l <;> fin_cases i <;> simp [hjl]

/-- The gauge operators commute with the products `b_j^α b_k^α (c_j c_k)`. -/
theorem commute_hopping_gaugeOperator (j k l : J) (α : Fin 3) :
    Commute (S.b j α * S.b k α * (S.c j * S.c k)) (S.gaugeOperator l) := by
  have hb : ∀ m, S.b m α = S.modes.majorana (majoranaIndex m α.castSucc) := fun m => by
    fin_cases α <;> rfl
  have hc : ∀ m, S.c m = S.modes.majorana (majoranaIndex m 3) := fun m => rfl
  rw [hb, hb, hc, hc]
  set x := S.modes.majorana (majoranaIndex j α.castSucc)
  set y := S.modes.majorana (majoranaIndex k α.castSucc)
  set z := S.modes.majorana (majoranaIndex j 3)
  set w := S.modes.majorana (majoranaIndex k 3)
  set D := S.gaugeOperator l
  have hx : x * D = (if j = l then (-1 : ℂ) else 1) • (D * x) := S.majorana_mul_gaugeOperator j l α.castSucc
  have hy : y * D = (if k = l then (-1 : ℂ) else 1) • (D * y) := S.majorana_mul_gaugeOperator k l α.castSucc
  have hz : z * D = (if j = l then (-1 : ℂ) else 1) • (D * z) := S.majorana_mul_gaugeOperator j l 3
  have hw : w * D = (if k = l then (-1 : ℂ) else 1) • (D * w) := S.majorana_mul_gaugeOperator k l 3
  change x * y * (z * w) * D = D * (x * y * (z * w))
  calc x * y * (z * w) * D = x * y * (z * (w * D)) := by simp only [mul_assoc]
    _ = (if k = l then (-1 : ℂ) else 1) • (x * y * (z * D * w)) := by
      rw [hw]; simp only [mul_smul_comm, mul_assoc]
    _ = ((if k = l then (-1 : ℂ) else 1) * if j = l then (-1 : ℂ) else 1) •
        (x * (y * D) * (z * w)) := by
      rw [hz]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    _ = ((if k = l then (-1 : ℂ) else 1) * (if j = l then (-1 : ℂ) else 1) *
        if k = l then (-1 : ℂ) else 1) • (x * D * (y * (z * w))) := by
      rw [hy]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    _ = _ := by
      rw [hx]; simp only [smul_mul_assoc, smul_smul, mul_assoc]
      split_ifs <;> simp

/-- For two different spins the product `b_j^α b_k^α (c_j c_k)` is the product of the Pauli
representatives `σ̃^α_j σ̃^α_k`. -/
theorem hopping_eq_pauli_mul_pauli {j k : J} (h : j ≠ k) (α : Fin 3) :
    S.b j α * S.b k α * (S.c j * S.c k) = S.pauli j α * S.pauli k α := by
  have hcb : S.b k α * S.c j = -(S.c j * S.b k α) :=
    S.modes.majorana_anticomm (by fin_cases α <;> simp [h.symm])
  calc S.b j α * S.b k α * (S.c j * S.c k) = S.b j α * (S.b k α * S.c j) * S.c k := by
        simp only [mul_assoc]
    _ = -(S.b j α * S.c j * (S.b k α * S.c k)) := by rw [hcb]; noncomm_ring
    _ = _ := by
      rw [pauli, pauli, smul_mul_smul_comm, I_mul_I, neg_one_smul]

/-- The Pauli representatives of two different spins with the same index commute. -/
theorem pauli_mul_pauli_comm {j k : J} (h : j ≠ k) (α : Fin 3) :
    S.pauli j α * S.pauli k α = S.pauli k α * S.pauli j α := by
  rw [← S.hopping_eq_pauli_mul_pauli h, ← S.hopping_eq_pauli_mul_pauli h.symm]
  have hb : S.b j α * S.b k α = -(S.b k α * S.b j α) :=
    S.modes.majorana_anticomm (by fin_cases α <;> simp [h])
  have hc : S.c j * S.c k = -(S.c k * S.c j) := S.modes.majorana_anticomm (by simp [h])
  rw [hb, hc, neg_mul_neg]

/-- An operator commuting with every gauge operator preserves the physical subspace. -/
theorem mapsTo_physicalSubspace {T : Matrix κ κ ℂ} (hT : ∀ l, Commute T (S.gaugeOperator l))
    (v : κ → ℂ) (hv : v ∈ S.physicalSubspace) :
    Matrix.toLin' T v ∈ S.physicalSubspace := by
  simp only [physicalSubspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, one_smul] at hv ⊢
  intro l
  rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← (hT l).eq, Matrix.toLin'_mul,
    LinearMap.comp_apply, hv l]

end MajoranaSpinRep
