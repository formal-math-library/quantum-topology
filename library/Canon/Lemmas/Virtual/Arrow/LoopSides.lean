/-
Choosing a direction on every loop of a pair of fixed-point-free involutions.
-/
import Canon.Lemmas.Virtual.Arrow.CycleSums
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Directions of the loops of two involutions

Two fixed-point-free involutions `α` and `δ` of a finite set cut it into loops, and each loop is run
along by two cycles of `δ * α`, one for each direction.  If a weight `w` changes sign under `δ`, the
two cycles of a loop collect opposite sums of `w`.  So the directions can be chosen so that the
chosen sums add up to half the total of the absolute values over all cycles.

## Main results

* `Virtual.Arrow.not_sameCycle_apply`: the two directions of a loop are different cycles.
* `Virtual.Arrow.exists_sides`, `Virtual.Arrow.exists_sides_loopSums`: the choice of directions.
-/

open Finset

namespace Virtual.Arrow

variable {H : Type*} {α δ : Equiv.Perm H}

/-- One step backwards along a loop is the other involution followed by the first. -/
theorem inv_loop_apply (hα : ∀ x, α (α x) = x) (hδ : ∀ x, δ (δ x) = x) (x : H) :
    (δ * α)⁻¹ x = α (δ x) := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, Equiv.Perm.mul_apply, hα, hδ]

/-- No power of `δ * α` carries a point to its image under `α`: a loop has two directions. -/
theorem pow_loop_apply_ne (hα : ∀ x, α (α x) = x) (hα' : ∀ x, α x ≠ x) (hδ : ∀ x, δ (δ x) = x)
    (hδ' : ∀ x, δ x ≠ x) :
    ∀ (k : ℕ) (x : H), ((δ * α) ^ k) x ≠ α x := by
  suffices ∀ (k : ℕ) (x : H), ((δ * α) ^ k) x ≠ α x ∧ ((δ * α) ^ (k + 1)) x ≠ α x from
    fun k x => (this k x).1
  intro k
  induction k with
  | zero =>
    intro x
    refine ⟨fun h => hα' x (by simpa using h.symm), fun h => hδ' (α x) ?_⟩
    simpa using h
  | succ k ih =>
    intro x
    refine ⟨(ih x).2, fun h => (ih ((δ * α) x)).1 ?_⟩
    have e : ((δ * α) ^ (k + 1 + 1)) x = (δ * α) (((δ * α) ^ k) ((δ * α) x)) := by
      rw [pow_succ', pow_succ]
      rfl
    rw [e, ← Equiv.eq_symm_apply, ← Equiv.Perm.inv_def, inv_loop_apply hα hδ] at h
    simpa only [Equiv.Perm.mul_apply] using h

/-- The two directions of a loop are different cycles. -/
theorem not_sameCycle_apply [Finite H] (hα : ∀ x, α (α x) = x) (hα' : ∀ x, α x ≠ x)
    (hδ : ∀ x, δ (δ x) = x) (hδ' : ∀ x, δ x ≠ x) (x : H) :
    ¬ (δ * α).SameCycle x (α x) := by
  intro h
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  exact pow_loop_apply_ne hα hα' hδ hδ' k x hk

/-- The reflection `α` maps cycles to cycles. -/
theorem sameCycle_apply_iff (hα : ∀ x, α (α x) = x) (hδ : ∀ x, δ (δ x) = x) (x y : H) :
    (δ * α).SameCycle (α x) (α y) ↔ (δ * α).SameCycle x y := by
  have key : ∀ x y, (δ * α).SameCycle x y → (δ * α).SameCycle (α x) (α y) := by
    intro x y h
    have hconj : α * (δ * α) * α⁻¹ = (δ * α)⁻¹ := by
      refine Equiv.ext fun z => ?_
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        inv_loop_apply hα hδ, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    have := h.conj (g := α)
    rwa [hconj, Equiv.Perm.sameCycle_inv] at this
  exact ⟨fun h => by simpa [hα] using key _ _ h, key x y⟩

/-- **Directions with non-negative sums.**  For a weight that changes sign under `δ`, there is a
choice of directions of the loops, recorded as a set `T` of the points at which the chosen runs
meet `δ`, such that the total of the absolute cycle sums is twice the sum of the weight over `T`.
The cycles are named by any surjection `cl` that separates exactly the cycles. -/
theorem exists_sides [Fintype H] (hα : ∀ x, α (α x) = x) (hα' : ∀ x, α x ≠ x)
    (hδ : ∀ x, δ (δ x) = x) (hδ' : ∀ x, δ x ≠ x) (w : H → ℤ) (hw : ∀ x, w (δ x) = -w x)
    {Q : Type*} [Fintype Q] [DecidableEq Q] (cl : H → Q) (hsurj : Function.Surjective cl)
    (hcl : ∀ x y, cl x = cl y ↔ (δ * α).SameCycle x y) :
    ∃ T : H → Bool, (∀ x, T (α x) = !T x) ∧ (∀ x, T (δ x) = !T x) ∧
      ∑ q, |∑ x ∈ Finset.univ.filter (fun x => cl x = q), w (α x)| =
        2 * ∑ x, if T x then w x else 0 := by
  let φ : Equiv.Perm H := δ * α
  let c : Q → ℤ := fun q => ∑ x ∈ Finset.univ.filter (fun x => cl x = q), w (α x)
  have hclφ : ∀ x, cl (φ x) = cl x := fun x =>
    (hcl _ _).2 (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl φ x))
  -- the two directions collect opposite sums
  have hneg : ∀ z, c (cl (α z)) = -c (cl z) := by
    intro z
    simp only [c]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij' (fun u _ => φ⁻¹ (α u)) (fun v _ => α (φ v)) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have h1 : cl (φ⁻¹ (α u)) = cl (α u) := by
        rw [← hclφ (φ⁻¹ (α u)), Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
      rw [h1, hcl]
      have h2 := (sameCycle_apply_iff hα hδ u (α z)).2 ((hcl _ _).1 hu)
      rwa [hα] at h2
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [← hclφ v] at hv
      exact (hcl _ _).2 ((sameCycle_apply_iff hα hδ _ z).2 ((hcl _ _).1 hv))
    · intro u _
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hα]
    · intro v _
      simp only [Equiv.Perm.coe_inv, hα, Equiv.symm_apply_apply]
    · intro u _
      rw [inv_loop_apply hα hδ, hα, hw, neg_neg]
  let idx := Fintype.equivFin Q
  let U : H → Bool := fun z => decide (0 < c (cl z) ∨ (c (cl z) = 0 ∧ idx (cl z) < idx (cl (α z))))
  have hclα : ∀ x, cl (α (φ x)) = cl (α x) := fun x =>
    (hcl _ _).2 ((sameCycle_apply_iff hα hδ _ _).2
      (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl φ x)))
  have hUφ : ∀ z, U (φ z) = U z := fun z => by
    simp only [U, hclφ, hclα]
  have hUα : ∀ z, U (α z) = !U z := by
    intro z
    have hne : idx (cl (α z)) ≠ idx (cl z) := fun h =>
      not_sameCycle_apply hα hα' hδ hδ' z ((hcl _ _).1 (idx.injective h).symm)
    simp only [U, hα, hneg z, ← decide_not, decide_eq_decide]
    rcases lt_trichotomy (c (cl z)) 0 with h | h | h
    · simp [h, h.ne, lt_asymm h]
    · simp only [h, neg_zero, lt_irrefl, false_or, true_and, not_lt]
      exact ⟨fun h' => h'.le, fun h' => lt_of_le_of_ne h' hne⟩
    · simp [h, h.ne', lt_asymm h]
  refine ⟨fun x => U (α x), fun x => ?_, fun x => ?_, ?_⟩
  · show U (α (α x)) = !U (α x)
    rw [hα, hUα, Bool.not_not]
  · show U (α (δ x)) = !U (α x)
    rw [hUα x, Bool.not_not, show δ x = φ (α x) by simp [φ, hα], hUα, hUφ, hUα, Bool.not_not]
  · -- both sides, as sums over the points
    set d : H → ℤ := fun z => if U z then w (α z) else -w (α z) with hd
    have habs : ∀ q, |c q| = ∑ z ∈ Finset.univ.filter (fun z => cl z = q), d z := by
      intro q
      obtain ⟨z₀, rfl⟩ := hsurj q
      have hU : ∀ z, cl z = cl z₀ → U z = U z₀ := by
        intro z hz
        have hz' : cl (α z) = cl (α z₀) :=
          (hcl _ _).2 ((sameCycle_apply_iff hα hδ z z₀).2 ((hcl _ _).1 hz))
        simp only [U, hz, hz']
      have hsum : ∀ z ∈ Finset.univ.filter (fun z => cl z = cl z₀),
          d z = if U z₀ then w (α z) else -w (α z) := fun z hz => by
        simp only [hd, hU z (Finset.mem_filter.1 hz).2]
      show |c (cl z₀)| = ∑ z ∈ Finset.univ.filter (fun z => cl z = cl z₀), d z
      rw [Finset.sum_congr rfl hsum]
      cases hu : U z₀
      · simp only [Bool.false_eq_true, if_false, Finset.sum_neg_distrib]
        refine abs_of_nonpos (not_lt.1 fun h => ?_)
        simp [U, h] at hu
      · simp only [if_true]
        refine abs_of_nonneg ?_
        simp only [U, decide_eq_true_eq] at hu
        rcases hu with h | h
        · exact h.le
        · exact h.1.ge
    show ∑ q, |c q| = 2 * ∑ x, if U (α x) then w x else 0
    rw [Finset.sum_congr rfl fun q _ => habs q,
      Finset.sum_fiberwise Finset.univ cl d, hd]
    have hA : ∑ x, (if U (α x) then w x else 0) = ∑ z, if U z then w (α z) else 0 := by
      rw [← Equiv.sum_comp α fun x => if U (α x) then w x else 0]
      simp only [hα]
    -- the points outside `U` carry minus what those in `U` carry
    have hB : ∑ z, (if U z then 0 else -w (α z)) = ∑ z, if U z then w (α z) else 0 := by
      rw [← Equiv.sum_comp (α.trans φ⁻¹) fun z => if U z then w (α z) else 0]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 : U (φ⁻¹ (α z)) = !U z := by
        rw [← hUφ (φ⁻¹ (α z)), Equiv.Perm.coe_inv, Equiv.apply_symm_apply, hUα]
      rw [Equiv.trans_apply, h1, inv_loop_apply hα hδ, hα, hw]
      cases U z <;> simp
    rw [hA, two_mul]
    conv_rhs => arg 2; rw [← hB]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by cases hu : U z <;> simp [hu]

/-- The total of all loop sums, both directions counted, is twice the sum of the weight over a
suitable choice of directions. -/
theorem exists_sides_loopSums [Fintype H] [DecidableEq H] (hα : ∀ x, α (α x) = x)
    (hα' : ∀ x, α x ≠ x) (hδ : ∀ x, δ (δ x) = x) (hδ' : ∀ x, δ x ≠ x) (w : H → ℤ)
    (hw : ∀ x, w (δ x) = -w x) :
    ∃ T : H → Bool, (∀ x, T (α x) = !T x) ∧ (∀ x, T (δ x) = !T x) ∧
      (((loopSums α δ w).sum : ℕ) : ℤ) = 2 * ∑ x, if T x then w x else 0 := by
  obtain ⟨T, hTα, hTδ, hT⟩ := exists_sides (Q := {S // S ∈ univ.image (cycleSet (δ * α))}) hα hα'
    hδ hδ' w hw (fun x => ⟨cycleSet (δ * α) x, mem_image_of_mem _ (mem_univ x)⟩)
    (fun ⟨S, hS⟩ => by
      obtain ⟨x, -, rfl⟩ := mem_image.1 hS
      exact ⟨x, rfl⟩)
    (fun x y => by
      simp only [Subtype.mk.injEq]
      exact ⟨fun h => mem_cycleSet.1 (h ▸ self_mem_cycleSet _ y :),
        fun h => (cycleSet_eq_of_mem (mem_cycleSet.2 h)).symm⟩)
  refine ⟨T, hTα, hTδ, ?_⟩
  rw [← hT, loopSums, cycleSums, Nat.cast_multiset_sum, Multiset.map_map,
    ← Finset.sum_eq_multiset_sum]
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun S _ => ?_
  obtain ⟨S, hS⟩ := S
  simp only [Function.comp_apply, Int.natCast_natAbs]
  refine congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl)
  ext x
  simp only [mem_filter, mem_univ, true_and, Subtype.mk.injEq]
  obtain ⟨z, -, rfl⟩ := mem_image.1 hS
  exact ⟨fun h => cycleSet_eq_of_mem h, fun h => h ▸ self_mem_cycleSet _ x⟩

end Virtual.Arrow
