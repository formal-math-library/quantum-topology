import Canon.Lemmas.MainEquivalence.Koszul.Cochains

/-!
# The first operator of a Koszul complex

The Koszul cochains of `n + 1` endomorphisms are pairs of cochains for all but the first. The
differential takes `(x, y)` to `(d x, f₀ x - d y)`.
-/

noncomputable section

open CochainComplex

namespace Finset

variable {n : ℕ}

/-- The elements of a subset of `Fin (n + 1)` other than the first. -/
def tailFin (t : Finset (Fin (n + 1))) : Finset (Fin n) := univ.filter fun i => i.succ ∈ t

@[simp]
theorem mem_tailFin {t : Finset (Fin (n + 1))} {i : Fin n} : i ∈ t.tailFin ↔ i.succ ∈ t := by
  simp [tailFin]

@[simp]
theorem tailFin_map (t : Finset (Fin n)) : (t.map (Fin.succEmb n)).tailFin = t := by
  ext; simp

@[simp]
theorem tailFin_insert (t : Finset (Fin n)) : (insert 0 (t.map (Fin.succEmb n))).tailFin = t := by
  ext; simp [Fin.succ_ne_zero]

theorem map_tailFin {t : Finset (Fin (n + 1))} (h : 0 ∉ t) :
    t.tailFin.map (Fin.succEmb n) = t := by
  ext i
  induction i using Fin.cases <;> simp [h, Fin.succ_ne_zero]

theorem insert_map_tailFin {t : Finset (Fin (n + 1))} (h : 0 ∈ t) :
    insert 0 (t.tailFin.map (Fin.succEmb n)) = t := by
  ext i
  induction i using Fin.cases <;> simp [h, Fin.succ_ne_zero]

theorem zero_notMem_map_succ (t : Finset (Fin n)) : 0 ∉ t.map (Fin.succEmb n) := by
  simp [Fin.succ_ne_zero]

end Finset

namespace Koszul

variable {n : ℕ} {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

variable (R) in
/-- The values of a cochain at the sets without the first endomorphism. -/
def fstPart : (Finset (Fin (n + 1)) → M) →ₗ[R] (Finset (Fin n) → M) :=
  LinearMap.funLeft R M fun t => t.map (Fin.succEmb n)

variable (R) in
/-- The values of a cochain at the sets with the first endomorphism. -/
def sndPart : (Finset (Fin (n + 1)) → M) →ₗ[R] (Finset (Fin n) → M) :=
  LinearMap.funLeft R M fun t => insert 0 (t.map (Fin.succEmb n))

theorem fstPart_apply (a : Finset (Fin (n + 1)) → M) (t : Finset (Fin n)) :
    fstPart R a t = a (t.map (Fin.succEmb n)) := rfl

theorem sndPart_apply (a : Finset (Fin (n + 1)) → M) (t : Finset (Fin n)) :
    sndPart R a t = a (insert 0 (t.map (Fin.succEmb n))) := rfl

theorem ext_parts {a b : Finset (Fin (n + 1)) → M} (h : fstPart R a = fstPart R b)
    (h' : sndPart R a = sndPart R b) : a = b := by
  funext t
  by_cases ht : 0 ∈ t
  · rw [← Finset.insert_map_tailFin ht]
    exact congrFun h' _
  · rw [← Finset.map_tailFin ht]
    exact congrFun h _

variable (R) in
theorem exists_parts_eq (x y : Finset (Fin n) → M) :
    ∃ a, fstPart R a = x ∧ sndPart R a = y := by
  refine ⟨fun t => if 0 ∈ t then y t.tailFin else x t.tailFin, funext fun t => ?_,
    funext fun t => ?_⟩
  · rw [fstPart_apply, if_neg (Finset.zero_notMem_map_succ t), Finset.tailFin_map]
  · rw [sndPart_apply, if_pos (Finset.mem_insert_self _ _), Finset.tailFin_insert]

variable (f : Fin (n + 1) → Module.End R M)

theorem koszulSign_map_succ (t : Finset (Fin n)) (i : Fin n) :
    koszulSign (t.map (Fin.succEmb n)) i.succ = koszulSign t i := by
  rw [koszulSign, koszulSign, Finset.filter_map, Finset.card_map]
  congr 3
  ext j
  simp

theorem koszulSign_insert_succ (t : Finset (Fin n)) (i : Fin n) :
    koszulSign (insert 0 (t.map (Fin.succEmb n))) i.succ = -koszulSign t i := by
  rw [← koszulSign_map_succ t, koszulSign, koszulSign, Finset.filter_insert, if_pos i.succ_pos,
    Finset.card_insert_of_notMem, pow_succ, mul_neg_one]
  exact fun h => Finset.zero_notMem_map_succ t (Finset.mem_filter.1 h).1

theorem koszulSign_insert_zero (t : Finset (Fin n)) :
    koszulSign (insert 0 (t.map (Fin.succEmb n))) 0 = 1 := by
  simp [koszulSign]

theorem fstPart_deriv (a : Finset (Fin (n + 1)) → M) :
    fstPart R (deriv f a) = deriv (fun i => f i.succ) (fstPart R a) := by
  funext t
  rw [fstPart_apply, deriv_apply, deriv_apply, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fstPart_apply, Finset.map_erase]
  exact congrArg (· • _) (koszulSign_map_succ t i)

theorem sndPart_deriv (a : Finset (Fin (n + 1)) → M) :
    sndPart R (deriv f a) =
      (fun t => f 0 (fstPart R a t)) - deriv (fun i => f i.succ) (sndPart R a) := by
  funext t
  rw [sndPart_apply, deriv_apply, Finset.sum_insert (Finset.zero_notMem_map_succ t),
    koszulSign_insert_zero, one_smul, Finset.erase_insert (Finset.zero_notMem_map_succ t),
    Pi.sub_apply, deriv_apply, Finset.sum_map, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have h : (insert 0 (t.map (Fin.succEmb n))).erase i.succ =
      insert 0 ((t.erase i).map (Fin.succEmb n)) := by
    rw [Finset.erase_insert_of_ne (Fin.succ_ne_zero i).symm, Finset.map_erase]
    rfl
  rw [sndPart_apply, ← h, ← neg_smul, ← koszulSign_insert_succ]
  rfl

end Koszul

end
