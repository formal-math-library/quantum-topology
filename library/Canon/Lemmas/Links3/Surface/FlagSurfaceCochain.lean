import Canon.Published3.Surface.FlagSurfaceCochain
import Canon.Lemmas.Links3.Surface.FlagSurface
import Mathlib.Algebra.CharP.Two
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Values of the coboundary of a surface given by flags

* `Published3.FlagSurface.coboundary_eq_sum`: the value at a cell, from one flag for every place on
  its boundary.
* `Published3.FlagSurface.coboundary_zero_apply`, `Published3.FlagSurface.coboundary_one_apply`: the
  values at an edge and at a face.
* `Published3.FlagSurface.coboundary_coboundary`: the coboundary of a coboundary is zero.
-/

namespace Published3.FlagSurface

variable {Φ : Type*} {S : FlagSurface Φ}

/-- The coboundary as a sum with incidence numbers. -/
theorem coboundary_apply [Finite Φ] (k : Fin 2) (f : S.Cell k.castSucc → ZMod 2)
    (c : S.Cell k.succ) : S.coboundary k f c = ∑ᶠ b, (S.incidence k b c : ZMod 2) * f b := by
  have := Fintype.ofFinite (S.Cell k.castSucc)
  rw [coboundary, LinearMap.pi_apply, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    LinearMap.sum_apply]
  rfl

open scoped Classical in
/-- An incidence number counts flags, one for every place on the boundary of the cell. -/
theorem incidence_eq_card {k : Fin 2} {c : S.Cell k.succ} {T : Finset Φ}
    (hT : ∀ t ∈ T, S.cellOf k.succ t = c)
    (hcov : ∀ x, S.cellOf k.succ x = c → x ∈ T ∨ S.switch (![2, 0] k) x ∈ T)
    (hinj : ∀ t ∈ T, S.switch (![2, 0] k) t ∈ T → S.switch (![2, 0] k) t = t)
    (b : S.Cell k.castSucc) :
    S.incidence k b c = {t ∈ T | S.cellOf k.castSucc t = b}.card := by
  have hj : ![2, 0] k ≠ k.castSucc ∧ ![2, 0] k ≠ k.succ :=
    (by decide : ∀ k : Fin 2, ![2, 0] k ≠ k.castSucc ∧ ![2, 0] k ≠ k.succ) k
  rw [← Set.ncard_coe_finset, incidence]
  have himg : (fun x => ({x, S.switch (![2, 0] k) x} : Set Φ)) ''
        {x | S.cellOf k.castSucc x = b ∧ S.cellOf k.succ x = c} =
      (fun x => ({x, S.switch (![2, 0] k) x} : Set Φ)) ''
        ({t ∈ T | S.cellOf k.castSucc t = b} : Finset Φ) := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, ⟨hb, hc⟩, rfl⟩
      obtain h | h := hcov x hc
      · exact ⟨x, by simp [h, hb], rfl⟩
      · refine ⟨S.switch (![2, 0] k) x, ?_, ?_⟩
        · simpa [h, cellOf_switch hj.1] using hb
        · simp [S.switch_switch, Set.pair_comm]
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨ht, hb⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
      exact ⟨t, ⟨hb, hT t ht⟩, rfl⟩
  rw [himg]
  refine Set.InjOn.ncard_image fun t ht u hu h => ?_
  have ht := (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).1
  have hu := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1
  have hmem : t ∈ ({u, S.switch (![2, 0] k) u} : Set Φ) := by
    rw [← show ({t, S.switch (![2, 0] k) t} : Set Φ) = _ from h]
    exact Or.inl rfl
  obtain h | h := hmem
  · exact h
  · subst h
    exact hinj u hu ht

/-- **The value of a coboundary at a cell**, from one flag for every place on its boundary. -/
theorem coboundary_eq_sum [Finite Φ] {k : Fin 2} {c : S.Cell k.succ} {T : Finset Φ}
    (hT : ∀ t ∈ T, S.cellOf k.succ t = c)
    (hcov : ∀ x, S.cellOf k.succ x = c → x ∈ T ∨ S.switch (![2, 0] k) x ∈ T)
    (hinj : ∀ t ∈ T, S.switch (![2, 0] k) t ∈ T → S.switch (![2, 0] k) t = t)
    (f : S.Cell k.castSucc → ZMod 2) :
    S.coboundary k f c = ∑ t ∈ T, f (S.cellOf k.castSucc t) := by
  classical
  have := Fintype.ofFinite (S.Cell k.castSucc)
  rw [coboundary_apply, finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise T (S.cellOf k.castSucc)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [incidence_eq_card hT hcov hinj, Finset.sum_congr rfl fun t ht => by
    rw [(Finset.mem_filter.1 ht).2], Finset.sum_const, nsmul_eq_mul]

/-- **The value of a coboundary at an edge** is the sum of the values at its ends. -/
theorem coboundary_zero_apply [Finite Φ] (f : S.Cell 0 → ZMod 2) (x : Φ) :
    S.coboundary 0 f (S.cellOf 1 x) = f (S.cellOf 0 x) + f (S.cellOf 0 (S.switch 0 x)) := by
  classical
  refine (coboundary_eq_sum (k := 0) (T := {x, S.switch 0 x}) ?_ ?_ ?_ f).trans
    (Finset.sum_pair (S.switch_zero_ne x).symm)
  · intro t ht
    obtain rfl | rfl : t = x ∨ t = S.switch 0 x := by simpa using ht
    · rfl
    · exact cellOf_switch (by decide) x
  · intro y hy
    show _ ∨ S.switch 2 y ∈ _
    obtain rfl | rfl | rfl | rfl := cellOf_one_eq_iff.1 (Eq.symm hy) <;>
      simp [S.switch_switch, S.switch_comm]
  · intro t ht
    show S.switch 2 t ∈ _ → S.switch 2 t = t
    obtain rfl | rfl : t = x ∨ t = S.switch 0 x := by simpa using ht
    · intro h
      obtain h | h : S.switch 2 t = t ∨ S.switch 2 t = S.switch 0 t := by simpa using h
      exacts [h, absurd h (S.switch_two_ne t)]
    · intro h
      obtain h | h : S.switch 2 (S.switch 0 x) = x ∨ S.switch 2 (S.switch 0 x) = S.switch 0 x := by
        simpa using h
      · have := S.switch_two_ne (S.switch 0 x)
        rw [S.switch_switch] at this
        exact absurd h this
      · exact h

/-- Turning round a face never leads to the same side with its other end. -/
theorem iterate_turn_ne (n : ℕ) (x : Φ) :
    (S.switch 1 ∘ S.switch 0)^[n] x ≠ S.switch 0 x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact (S.switch_zero_ne x).symm
  | one => exact S.switch_one_ne _
  | more n ih _ =>
    intro h
    refine ih (S.switch 1 (S.switch 0 x)) ((S.switch 0).injective ((S.switch 1).injective ?_))
    rw [S.switch_switch, S.switch_switch]
    exact (Function.iterate_succ_apply' (S.switch 1 ∘ S.switch 0) _ _).symm.trans h

/-- **The value of a coboundary at a face** is the sum of the values at its sides, which are met one
after the other in a turn round the face. -/
theorem coboundary_one_apply [Finite Φ] (f : S.Cell 1 → ZMod 2) (x : Φ) :
    S.coboundary 1 f (S.cellOf 2 x) =
      ∑ i ∈ Finset.range (Function.minimalPeriod (S.switch 1 ∘ S.switch 0) x),
        f (S.cellOf 1 ((S.switch 1 ∘ S.switch 0)^[i] x)) := by
  classical
  set r := S.switch 1 ∘ S.switch 0 with hr
  have hinj : Function.Injective r := (S.switch 1).injective.comp (S.switch 0).injective
  have hper : 0 < Function.minimalPeriod r x :=
    Function.minimalPeriod_pos_iff_mem_periodicPts.2 (hinj.mem_periodicPts x)
  set T := (Finset.range (Function.minimalPeriod r x)).image fun i => r^[i] x with hT
  have hmem : ∀ y, y ∈ T ↔ (S.switch 1 * S.switch 0).SameCycle x y := fun y => by
    rw [hT, Finset.mem_image]
    refine ⟨fun ⟨i, _, h⟩ => ⟨i, ?_⟩, fun h => ?_⟩
    · rw [zpow_natCast, Equiv.Perm.coe_pow]
      exact h
    · obtain ⟨i, h⟩ := h.exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow] at h
      exact ⟨i % Function.minimalPeriod r x, Finset.mem_range.2 (Nat.mod_lt _ hper),
        (Function.iterate_mod_minimalPeriod_eq).trans h⟩
  have hface : ∀ i, S.cellOf 2 (r^[i] x) = S.cellOf 2 x := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', hr, Function.comp_apply, ← hr, cellOf_switch (by decide),
        cellOf_switch (by decide), ih]
  refine (coboundary_eq_sum (k := 1) (T := T) ?_ ?_ ?_ f).trans ?_
  · intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact hface i
  · intro y hy
    refine (iff_of_eq (eq_of_cellOf_eq (f := fun y => y ∈ T ∨ S.switch 0 y ∈ T) ?_ hy)).2
      (Or.inl ((hmem x).2 (.refl _ _)))
    intro j hj z
    replace hj : j ≠ 2 := hj
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp only [S.switch_switch, or_comm]
    · have h₁ : S.switch 1 z ∈ T ↔ S.switch 0 z ∈ T := by
        rw [hmem, hmem, ← Equiv.Perm.sameCycle_apply_right (y := S.switch 0 z),
          Equiv.Perm.mul_apply, S.switch_switch]
      have h₂ : S.switch 0 (S.switch 1 z) ∈ T ↔ z ∈ T := by
        rw [hmem, hmem, ← Equiv.Perm.sameCycle_apply_right, Equiv.Perm.mul_apply, S.switch_switch,
          S.switch_switch]
      simp only [h₁, h₂, or_comm]
  · intro t ht h
    obtain ⟨i, hi⟩ := (((hmem t).1 ht).symm.trans ((hmem _).1 h)).exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hi
    exact absurd hi (iterate_turn_ne i t)
  · exact Finset.sum_image fun i hi j hj h =>
      Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h

/-- **The coboundary of a coboundary is zero**: in a turn round a face every side begins at the
vertex at which the last one ended. -/
theorem coboundary_coboundary [Finite Φ] (f : S.Cell 0 → ZMod 2) :
    S.coboundary 1 (S.coboundary 0 f) = 0 := by
  funext c
  obtain ⟨x, rfl⟩ := S.cellOf_surjective 2 c
  have hstep : ∀ y, S.coboundary 0 f (S.cellOf 1 y) =
      f (S.cellOf 0 y) + f (S.cellOf 0 (S.switch 1 (S.switch 0 y))) := fun y => by
    rw [coboundary_zero_apply, cellOf_switch (by decide) (S.switch 0 y)]
  refine (coboundary_one_apply _ x).trans ?_
  set r := S.switch 1 ∘ S.switch 0 with hr
  have hn := Function.iterate_minimalPeriod (f := r) (x := x)
  set n := Function.minimalPeriod r x
  have h₁ := Finset.sum_range_succ (fun i => f (S.cellOf 0 (r^[i] x))) n
  have h₂ := Finset.sum_range_succ' (fun i => f (S.cellOf 0 (r^[i] x))) n
  rw [hn] at h₁
  rw [Finset.sum_congr rfl fun i _ => hstep (r^[i] x), Finset.sum_add_distrib]
  have h₃ : ∀ i, S.switch 1 (S.switch 0 (r^[i] x)) = r^[i + 1] x := fun i =>
    (Function.iterate_succ_apply' r i x).symm
  simp only [h₃]
  rw [add_right_cancel (h₁.symm.trans h₂)]
  exact CharTwo.add_self_eq_zero _

end Published3.FlagSurface
