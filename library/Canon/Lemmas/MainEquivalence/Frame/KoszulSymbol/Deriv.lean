import Canon.Lemmas.ClassicalLanglands.Koszul.Coordinates
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.LinearCombination

open CochainComplex

namespace Koszul

variable {n : ℕ} {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Two elements may be removed in any order, up to the sign. -/
theorem koszulSign_mul_erase {t : Finset (Fin n)} {i j : Fin n} (hi : i ∈ t) (hj : j ∈ t)
    (hij : i ≠ j) : koszulSign t i * koszulSign (t.erase i) j =
      -(koszulSign t j * koszulSign (t.erase j) i) := by
  wlog h : i < j generalizing i j
  · rw [this hj hi hij.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm), neg_neg]
  have h1 : (t.erase i).filter (· < j) = (t.filter (· < j)).erase i := by
    ext l; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  have h2 : (t.erase j).filter (· < i) = t.filter (· < i) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h' => ⟨⟨(h'.2.trans h).ne, h'.1⟩, h'.2⟩⟩
  have h3 : i ∈ t.filter (· < j) := Finset.mem_filter.2 ⟨hi, h⟩
  simp only [koszulSign, h1, h2]
  rw [← Finset.card_erase_add_one h3, pow_succ]
  ring

theorem koszulSign_mul_self (t : Finset (Fin n)) (i : Fin n) :
    koszulSign t i * koszulSign t i = 1 := by
  rw [koszulSign, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩

/-- The differential of the de Rham complex of operators `f i`, in coordinates. -/
def deriv (f : Fin n → Module.End R M) : Module.End R (Finset (Fin n) → M) :=
  LinearMap.pi fun t => ∑ i ∈ t, koszulSign t i • (f i ∘ₗ LinearMap.proj (t.erase i))

theorem deriv_apply (f : Fin n → Module.End R M) (a : Finset (Fin n) → M) (t : Finset (Fin n)) :
    deriv f a t = ∑ i ∈ t, koszulSign t i • f i (a (t.erase i)) := by
  simp [deriv]

/-- The square of the differential vanishes. -/
theorem deriv_deriv {f : Fin n → Module.End R M} (hf : ∀ i j, Commute (f i) (f j))
    (a : Finset (Fin n) → M) : deriv f (deriv f a) = 0 := by
  funext t
  simp only [deriv_apply, map_sum, map_zsmul, Finset.smul_sum, smul_smul, Pi.zero_apply]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hx
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.1 hx
    obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
    have h1 : f i (f j (a ((t.erase i).erase j))) = f j (f i (a ((t.erase j).erase i))) := by
      rw [Finset.erase_right_comm]
      exact LinearMap.congr_fun (hf i j) _
    rw [h1, koszulSign_mul_erase hi hj hji.symm, neg_smul, neg_add_cancel]
  · rintro ⟨i, j⟩ hx - h
    exact (Finset.mem_erase.1 (Finset.mem_sigma.1 hx).2).1 (congrArg Sigma.fst h)
  · rintro ⟨i, j⟩ hx
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.1 hx
    obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
    exact Finset.mem_sigma.2 ⟨hj, Finset.mem_erase.2 ⟨hji.symm, hi⟩⟩
  · rintro ⟨i, j⟩ -
    rfl

/-- Cochains of the top degree are cocycles. -/
theorem deriv_single_univ (f : Fin n → Module.End R M) (v : M) :
    deriv f (Pi.single Finset.univ v) = 0 := by
  funext t
  rw [deriv_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Pi.single_eq_of_ne, map_zero, smul_zero]
  exact fun h => Finset.notMem_erase i t (h ▸ Finset.mem_univ i)

/-- The contraction with the `i`-th vector. -/
def contract (i : Fin n) : Module.End R (Finset (Fin n) → M) :=
  LinearMap.pi fun t => if i ∈ t then 0 else
    koszulSign (insert i t) i • LinearMap.proj (insert i t)

theorem contract_apply (i : Fin n) (a : Finset (Fin n) → M) (t : Finset (Fin n)) :
    contract (R := R) i a t = if i ∈ t then 0 else koszulSign (insert i t) i • a (insert i t) := by
  simp only [contract, LinearMap.pi_apply]
  split_ifs <;> simp

/-- **The operators act on the cohomology as zero.** -/
theorem deriv_contract_add (f : Fin n → Module.End R M) (i : Fin n) (a : Finset (Fin n) → M)
    (t : Finset (Fin n)) :
    deriv f (contract (R := R) i a) t + contract (R := R) i (deriv f a) t = f i (a t) := by
  by_cases hi : i ∈ t
  · rw [contract_apply _ _ t, if_pos hi, add_zero, deriv_apply, Finset.sum_eq_single_of_mem i hi]
    · rw [contract_apply, if_neg (Finset.notMem_erase i t), Finset.insert_erase hi, map_zsmul,
        smul_smul, koszulSign_mul_self, one_smul]
    · intro j hj hji
      rw [contract_apply, if_pos (Finset.mem_erase.2 ⟨hji.symm, hi⟩), map_zero, smul_zero]
  · have h1 : (insert i t).erase i = t := Finset.erase_insert hi
    have hi' : i ∈ insert i t := Finset.mem_insert_self i t
    rw [contract_apply _ _ t, if_neg hi, deriv_apply, deriv_apply, Finset.sum_insert hi, h1,
      smul_add, smul_smul, koszulSign_mul_self, one_smul, Finset.smul_sum, add_left_comm,
      ← Finset.sum_add_distrib]
    refine add_eq_left.2 (Finset.sum_eq_zero fun j hj => ?_)
    have hji : i ≠ j := fun h => hi (h ▸ hj)
    have hj' : j ∈ insert i t := Finset.mem_insert_of_mem hj
    have h2 : insert i (t.erase j) = (insert i t).erase j := by
      rw [Finset.erase_insert_of_ne hji]
    have h3 := koszulSign_mul_erase hi' hj' hji
    rw [h1] at h3
    have h4 : koszulSign t j * koszulSign ((insert i t).erase j) i =
        -(koszulSign (insert i t) i * koszulSign (insert i t) j) := by
      have h5 := koszulSign_mul_self (insert i t) i
      have h6 := koszulSign_mul_self ((insert i t).erase j) i
      linear_combination (koszulSign (insert i t) i * koszulSign ((insert i t).erase j) i) * h3 -
        koszulSign t j * koszulSign ((insert i t).erase j) i * h5 -
        koszulSign (insert i t) i * koszulSign (insert i t) j * h6
    rw [contract_apply, if_neg fun h => hi (Finset.mem_of_mem_erase h), map_zsmul, smul_smul,
      smul_smul, h2, h4, neg_smul, neg_add_cancel]

end Koszul
