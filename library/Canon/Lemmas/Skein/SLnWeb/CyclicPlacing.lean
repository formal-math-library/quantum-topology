/-
Points on a circle can be permuted so that a given cyclic order becomes the counterclockwise one.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Data.Fintype.Sort
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cyclic orders and points on a circle

A cyclic order of a finite set is given by the permutation that takes every element to the next one.
Different angles can be permuted so that a given cyclic order becomes their order counterclockwise.

## Main results

* `Skein.exists_perm_sbtw`: the permutation.
-/

open Function Set

namespace Skein

/-- The fibres of a map of a finite set are the cycles of a permutation. -/
theorem exists_perm_sameCycle_iff {X Y : Type*} [Finite X] (f : X → Y) :
    ∃ τ : Equiv.Perm X, ∀ x y, τ.SameCycle x y ↔ f x = f y := by
  choose g hg using fun y => (Set.to_countable (Set.univ : Set {x // f x = y})).exists_cycleOn
  let τ := (Equiv.sigmaFiberEquiv f).permCongr (Equiv.Perm.sigmaCongrRight g)
  have hf : ∀ y x, f (τ x) = y ↔ f x = y := fun y x => by
    rw [show f (τ x) = f x from (g (f x) ⟨x, rfl⟩).2]
  have hg' : ∀ y, τ.subtypePerm (hf y) = g y := fun y => Equiv.ext fun ⟨x, hx⟩ => by
    subst hx
    rfl
  refine ⟨τ, fun x y => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨i, rfl⟩
    have h := ((τ.subtypePerm (p := fun z => f z = f x) (hf (f x)) ^ i) ⟨x, rfl⟩).2
    rw [Equiv.Perm.subtypePerm_zpow] at h
    exact h.symm
  · have h1 := (hg (f y)).1.2 (x := ⟨x, h⟩) trivial (y := ⟨y, rfl⟩) trivial
    rw [← hg'] at h1
    exact Equiv.Perm.sameCycle_subtypePerm.1 h1

/-- Angles in the order of their representatives from `-π` to `π` are in this cyclic order. -/
theorem sbtw_of_toReal_lt {α β γ : Real.Angle} (h : α.toReal < β.toReal)
    (h' : β.toReal < γ.toReal) : sbtw α β γ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hα := Real.Angle.toReal_mem_Ioc α
  have hγ := Real.Angle.toReal_mem_Ioc γ
  rw [sbtw_iff_not_btw, ← Real.Angle.coe_toReal α, ← Real.Angle.coe_toReal β,
    ← Real.Angle.coe_toReal γ]
  refine fun hb => h.not_ge ?_
  have hb := QuotientAddGroup.btw_coe_iff.1 hb
  rwa [(toIcoMod_eq_iff _ (c := β.toReal + 2 * Real.pi)).2 ⟨⟨by linarith [hα.1, hγ.2], by linarith⟩,
    -1, by simp⟩, (toIocMod_eq_iff _ (c := α.toReal + 2 * Real.pi)).2
      ⟨⟨by linarith [hα.1, hγ.2], by linarith⟩, -1, by simp⟩, add_le_add_iff_right] at hb

/-- **Points on a circle can be permuted so that a given cyclic order becomes the counterclockwise
one.** The permutation `ω` takes every element to the next one. -/
theorem exists_perm_sbtw {X : Type*} [Finite X] {θ : X → Real.Angle} (hθ : Injective θ)
    {ω : Equiv.Perm X} (hω : ω.IsCycleOn univ) :
    ∃ σ : Equiv.Perm X, ∀ x y, y ≠ x → y ≠ ω x → sbtw (θ (σ x)) (θ (σ (ω x))) (θ (σ y)) := by
  classical
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact ⟨1, fun x => isEmptyElim x⟩
  have := Fintype.ofFinite X
  -- The elements in the order of their angles.
  let _ : LinearOrder X :=
    LinearOrder.lift' (fun x => (θ x).toReal) (Real.Angle.toReal_injective.comp hθ)
  let e := Fintype.orderIsoFinOfCardEq X rfl
  have he : ∀ i j, i < j → (θ (e i)).toReal < (θ (e j)).toReal := fun i j h => e.strictMono h
  -- The elements in the cyclic order.
  rw [← Finset.coe_univ] at hω
  choose k hk hk' using fun x => hω.exists_pow_eq (Finset.mem_univ x₀) (Finset.mem_univ x)
  have hinj : Injective k := fun x y h => by rw [← hk' x, ← hk' y, h]
  have hnext : ∀ x, k (ω x) = k x + 1 ∨ k (ω x) = 0 ∧ ∀ y, k y ≤ k x := fun x => by
    have h := (hω.pow_apply_eq_pow_apply (Finset.mem_univ x₀) (m := k (ω x)) (n := k x + 1)).1 <| by
      rw [hk', pow_succ', Equiv.Perm.mul_apply, hk']
    rcases (Nat.succ_le_of_lt (hk x)).lt_or_eq with h' | h'
    · exact .inl (h.eq_of_lt_of_lt (hk _) h')
    · exact .inr ⟨(h.trans (h' ▸ Nat.modEq_zero_iff_dvd.2 dvd_rfl)).eq_of_lt_of_lt (hk _)
        ((Nat.zero_le _).trans_lt (hk x)), fun y => Nat.le_of_lt_succ (h' ▸ hk y)⟩
  let f : X ≃ Fin (Fintype.card X) := Equiv.ofBijective (fun x => ⟨k x, hk x⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y h => hinj (Fin.ext_iff.1 h), (Fintype.card_fin _).symm⟩)
  refine ⟨f.trans e.toEquiv, fun x y hx hy => ?_⟩
  have he' : ∀ {x y}, k x < k y → (θ (e (f x))).toReal < (θ (e (f y))).toReal := fun h => he _ _ h
  change sbtw (θ (e (f x))) (θ (e (f (ω x)))) (θ (e (f y)))
  rcases hnext x with h | ⟨h, h'⟩
  · rcases lt_or_gt_of_ne (hinj.ne hx) with hlt | hlt
    · exact (sbtw_of_toReal_lt (he' hlt) (he' (h ▸ Nat.lt_succ_self _))).cyclic_left
    · exact sbtw_of_toReal_lt (he' (h ▸ Nat.lt_succ_self _))
        (he' (lt_of_le_of_ne (h ▸ hlt) (hinj.ne hy).symm))
  · exact (sbtw_of_toReal_lt (he' (h ▸ Nat.pos_of_ne_zero (h ▸ hinj.ne hy)))
      (he' (lt_of_le_of_ne (h' y) (hinj.ne hx)))).cyclic_right

end Skein
