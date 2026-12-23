import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.Koszul
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# The square of a Koszul differential

The Koszul differential is the sum of one operator for each factor; two of them anticommute and
each squares to `a i * b i`, so the differential squares to `∑ a i * b i`.
-/

namespace Canon.LinkHomology.KhovanovRozansky

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The summand of the Koszul differential belonging to one factor. -/
def koszulTerm (a b : Fin m → R) (i : Fin m) : (Finset (Fin m) → R) →ₗ[R] (Finset (Fin m) → R) where
  toFun f S := koszulSign S i * (if i ∈ S then a i else b i) * f (symmDiff S {i})
  map_add' f g := by
    funext S
    exact mul_add _ _ _
  map_smul' c f := by
    funext S
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma koszulSign_symmDiff (S : Finset (Fin m)) (i j : Fin m) :
    koszulSign (symmDiff S {j}) i = (if i < j then -1 else 1) * (koszulSign S i : R) := by
  unfold koszulSign
  by_cases h : i < j
  · rw [if_pos h]
    by_cases hj : j ∈ S
    · have : S.filter (i < ·) = insert j ((symmDiff S {j}).filter (i < ·)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
        by_cases hr : r = j <;> simp [hr, h, hj]
      rw [this, Finset.card_insert_of_notMem (by simp [Finset.mem_symmDiff, hj]), pow_succ]
      ring
    · have : (symmDiff S {j}).filter (i < ·) = insert j (S.filter (i < ·)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
        by_cases hr : r = j <;> simp [hr, h, hj]
      rw [this, Finset.card_insert_of_notMem (by simp [hj]), pow_succ]
      ring
  · rw [if_neg h, one_mul]
    congr 2
    ext r
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
    by_cases hr : r = j <;> simp [hr, h]

lemma koszulDifferential_eq_sum (a b : Fin m → R) :
    koszulDifferential a b = ∑ i, koszulTerm a b i := by
  refine LinearMap.ext fun f => funext fun S => ?_
  rw [LinearMap.sum_apply, Finset.sum_apply, ← Finset.sum_add_sum_compl S]
  show (_ : R) + _ = _
  refine congrArg₂ (fun u v : R => u + v) (Finset.sum_congr rfl fun i hi => ?_)
    (Finset.sum_congr rfl fun i hi => ?_)
  · have h : symmDiff S {i} = S.erase i := by
      ext r
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hr : r = i <;> simp [hr, hi]
    have hs : koszulSign (S.erase i) i = (koszulSign S i : R) := by
      rw [← h, koszulSign_symmDiff, if_neg (lt_irrefl i), one_mul]
    simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, if_pos hi, h, hs]
  · rw [Finset.mem_compl] at hi
    have h : symmDiff S {i} = insert i S := by
      ext r
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hr : r = i <;> simp [hr, hi]
    simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, if_neg hi, h]

lemma koszulTerm_comp_self (a b : Fin m → R) (i : Fin m) (f : Finset (Fin m) → R) :
    koszulTerm a b i (koszulTerm a b i f) = (a i * b i) • f := by
  funext S
  simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
    koszulSign_symmDiff, lt_irrefl, if_false, one_mul, symmDiff_symmDiff_cancel_right]
  have h : koszulSign S i * koszulSign S i = (1 : R) := by
    unfold koszulSign
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  by_cases hi : i ∈ S
  · simp only [hi, if_true, Finset.mem_symmDiff, Finset.mem_singleton, not_true, and_false,
      or_self, if_false]
    linear_combination (a i * b i * f S) * h
  · simp only [hi, if_false, Finset.mem_symmDiff, Finset.mem_singleton, not_false_iff, and_true,
      or_true, if_true]
    linear_combination (a i * b i * f S) * h

lemma koszulTerm_anticomm (a b : Fin m → R) {i j : Fin m} (hij : i ≠ j) (f : Finset (Fin m) → R) :
    koszulTerm a b i (koszulTerm a b j f) + koszulTerm a b j (koszulTerm a b i f) = 0 := by
  funext S
  simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.zero_apply,
    koszulSign_symmDiff]
  rw [symmDiff_right_comm S {j} {i}]
  have hj : j ∈ symmDiff S {i} ↔ j ∈ S := by simp [Finset.mem_symmDiff, Ne.symm hij]
  have hi : i ∈ symmDiff S {j} ↔ i ∈ S := by simp [Finset.mem_symmDiff, hij]
  simp only [hj, hi]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [if_pos h, if_neg (asymm h)]
    ring
  · rw [if_neg (asymm h), if_pos h]
    ring

/-- The square of the differential of `{a, b}` is multiplication by `∑ a i * b i`. -/
theorem koszulDifferential_sq (a b : Fin m → R) (f : Finset (Fin m) → R) :
    koszulDifferential a b (koszulDifferential a b f) = (∑ i, a i * b i) • f := by
  rw [koszulDifferential_eq_sum]
  suffices H : ∀ I : Finset (Fin m),
      (∑ i ∈ I, koszulTerm a b i) ((∑ i ∈ I, koszulTerm a b i) f) = (∑ i ∈ I, a i * b i) • f from
    H Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, LinearMap.add_apply, LinearMap.add_apply,
      map_add, map_add, koszulTerm_comp_self, add_smul, ← ih]
    have hcross : koszulTerm a b i ((∑ k ∈ I, koszulTerm a b k) f) +
        (∑ k ∈ I, koszulTerm a b k) (koszulTerm a b i f) = 0 := by
      simp only [LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun k hk =>
        koszulTerm_anticomm a b (fun h : i = k => hi (h ▸ hk)) f
    rw [add_assoc, ← add_assoc (koszulTerm a b i ((∑ k ∈ I, koszulTerm a b k) f)), hcross, zero_add]

end Canon.LinkHomology.KhovanovRozansky
