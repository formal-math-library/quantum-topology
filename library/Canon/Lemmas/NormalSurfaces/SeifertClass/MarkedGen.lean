/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.FillingGroup
import Canon.Lemmas.NormalSurfaces.SeifertClass.RelatorsData
import Canon.Lemmas.NormalSurfaces.SeifertClass.Reversal
import Mathlib.Algebra.Group.End

/-!
# Generators marked at the regular tube

The group of the bundle over the punctured base goes onto the group `P` off the core of the
regular tube, where the words of the cones already die, and on onto the group `Q` of the
manifold.  When the fibre and the meridian of the regular tube are one conjugate of the fibre and
of the base word, both with one sign, then after a reversal if need be and a conjugation the
generators in `P` have exactly this fibre and this meridian, and they present `Q`.

## Main results

* `NormalSurfaces.SeifertClass.IsTwistedFree.exists_markedGen`: the marked generators.
-/

namespace NormalSurfaces.SeifertClass

universe u v w

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- A conjugate family gives conjugate values. -/
theorem lift_conj_eq {X G : Type*} [Group G] (z : X → G) (u : G) (W : FreeGroup X) :
    FreeGroup.lift (fun a => u * z a * u⁻¹) W = u * FreeGroup.lift z W * u⁻¹ :=
  DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun a => u * z a * u⁻¹)
    ((MulAut.conj u).toMonoidHom.comp (FreeGroup.lift z)) fun a => by simp) W

/-- The reversed family reads a word without `h` as the original reads its reversal. -/
theorem lift_reverse_eq {G : Type*} [Group G] {z z' : Option (Gen ε g r) → G}
    (hz' : ∀ a, z' (some a) = FreeGroup.lift z (liftWord (reverseHom ε g r (FreeGroup.of a))))
    (W : FreeGroup (Gen ε g r)) :
    FreeGroup.lift z' (liftWord W) = FreeGroup.lift z (liftWord (reverseHom ε g r W)) :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift z').comp liftWord)
    (((FreeGroup.lift z).comp liftWord).comp (reverseHom ε g r)) fun a => by
      simp [liftWord, hz']) W

/-- A word that keeps the orientation commutes with the fibre. -/
theorem commute_lift_liftWord {G : Type*} [Group G] {f : Option (Gen ε g r) → G}
    (hf : ∀ a, f (some a) * f none * (f (some a))⁻¹ = f none ^ (baseSign a : ℤ))
    {W : FreeGroup (Gen ε g r)} (hW : wordSign ε g r W = 1) :
    Commute (FreeGroup.lift f (liftWord W)) (f none) := by
  have h := conj_lift_liftWord f hf W
  rw [hW, Units.val_one, zpow_one, mul_inv_eq_iff_eq_mul] at h
  exact h

/-- The reversed family satisfies the relations of the cones. -/
theorem lift_reverse_coneWord {G : Type*} [Group G] {z z' : Option (Gen ε g r) → G}
    (hz' : ∀ a, z' (some a) = FreeGroup.lift z (liftWord (reverseHom ε g r (FreeGroup.of a))))
    (hn : z' none = (z none)⁻¹)
    (hzconj : ∀ a, z (some a) * z none * (z (some a))⁻¹ = z none ^ (baseSign a : ℤ))
    (hcone : ∀ i, FreeGroup.lift z (liftWord (coneWord ε g α i) * fibreGen ^ β i) = 1) (i : Fin r) :
    FreeGroup.lift z' (liftWord (coneWord ε g α i) * fibreGen ^ β i) = 1 := by
  have hh : FreeGroup.lift z' fibreGen = (z none)⁻¹ := by simp [fibreGen, hn]
  have hzh : FreeGroup.lift z fibreGen = z none := by simp [fibreGen]
  rw [map_mul, map_zpow, lift_reverse_eq hz', hh]
  have hc : FreeGroup.lift z (liftWord (FreeGroup.of (cone i))) ^ α i = z none ^ (-β i) := by
    have h1 := hcone i
    rw [map_mul, map_zpow, hzh, mul_eq_one_iff_eq_inv, ← zpow_neg, coneWord, map_pow,
      map_pow] at h1
    exact h1
  have hsign : wordSign ε g r (tailProd (coneGen ε g) i) = 1 := by
    rw [tailProd, map_list_prod]
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_drop hy')
    simp [coneGen, baseSign]
  rw [coneWord, map_pow, show FreeGroup.of (cone i) = coneGen ε g i from rfl,
    reverseHom_coneGen, reverseFamily, map_pow, map_pow]
  simp only [map_mul, map_inv]
  rw [show FreeGroup.lift z (liftWord (coneGen ε g i)) =
    FreeGroup.lift z (liftWord (FreeGroup.of (cone i))) from rfl]
  set C := FreeGroup.lift z (liftWord (FreeGroup.of (cone i)))
  set T := FreeGroup.lift z (liftWord (tailProd (coneGen ε g) i))
  have hT : Commute T (z none) := commute_lift_liftWord hzconj hsign
  have hp : (T⁻¹ * C⁻¹ * T) ^ α i = T⁻¹ * (C ^ α i)⁻¹ * T := by
    simpa [inv_pow] using conj_pow (a := T⁻¹) (b := C⁻¹) (i := α i)
  rw [hp, hc, ← zpow_neg, neg_neg, (hT.inv_left.zpow_right (β i)).eq, inv_mul_cancel_right,
    inv_zpow', ← zpow_add, add_neg_cancel, zpow_zero]

variable {E : Type u} [Group E] {P : Type v} [Group P] {Q : Type w} [Group Q]
  {x : Option (Gen ε g r) → E}

/-- **The marked generators.** -/
theorem IsTwistedFree.exists_markedGen (hx : IsTwistedFree x) (ι : E →* P)
    (j : P →* Q)
    (hcone : ∀ i, ι (FreeGroup.lift x (liftWord (coneWord ε g α i) * fibreGen ^ β i)) = 1)
    {f m : P} (u : E) (d : ℤˣ) (hf : f = ι (u * x none ^ (-(d : ℤ)) * u⁻¹))
    (hm : m = ι (u * FreeGroup.lift x (liftWord (baseWord ε g r) * fibreGen ^ (-b)) ^ (-(d : ℤ)) *
      u⁻¹))
    (hkill : j m = 1) (hsurj : Function.Surjective (j.comp ι))
    (hext : ∀ {G : Type} [Group G] (θ : E →* G),
      θ (FreeGroup.lift x (liftWord (baseWord ε g r) * fibreGen ^ (-b))) = 1 →
      (∀ i, θ (FreeGroup.lift x (liftWord (coneWord ε g α i) * fibreGen ^ β i)) = 1) →
        ∃ φ : Q →* G, ∀ y, φ (j (ι y)) = θ y) :
    ∃ gen : Option (Gen ε g r) → P, gen none = f ∧
      (∀ a : Gen ε g r, FreeGroup.lift gen (FreeGroup.of (some a) * fibreGen *
        (FreeGroup.of (some a))⁻¹ * fibreGen ^ (-(baseSign a : ℤ))) = 1) ∧
      (∀ i, FreeGroup.lift gen (liftWord (coneWord ε g α i) * fibreGen ^ β i) = 1) ∧
      FreeGroup.lift gen (liftWord (baseWord ε g r) * fibreGen ^ (-b)) = m ∧
      ∃ e : SeifertGroup ε g α β b ≃* Q, ∀ a, e (PresentedGroup.of a) = j (gen a) := by
  set z : Option (Gen ε g r) → P := fun a => ι (x a) with hz
  have hιz : ∀ W, ι (FreeGroup.lift x W) = FreeGroup.lift z W := fun W =>
    DFunLike.congr_fun (FreeGroup.ext_hom (ι.comp (FreeGroup.lift x)) (FreeGroup.lift z)
      fun a => by simp [hz]) W
  have hzconj : ∀ a, z (some a) * z none * (z (some a))⁻¹ = z none ^ (baseSign a : ℤ) :=
    fun a => by simpa [hz] using congrArg ι (hx.conj a)
  set R := FreeGroup.lift z (liftWord (baseWord ε g r) * fibreGen ^ (-b)) with hR
  have hm' : m = ι u * R ^ (-(d : ℤ)) * (ι u)⁻¹ := by
    rw [hm, map_mul, map_mul, map_inv, map_zpow, hιz]
  have hjR : j R = 1 := by
    rw [hm', map_mul, map_mul, map_inv, conj_eq_one_iff, map_zpow] at hkill
    rcases Int.units_eq_one_or d with rfl | rfl <;> simpa using hkill
  obtain ⟨e₀, he₀⟩ := hx.exists_mulEquiv_of_filling (α := α) (β := β) (b := b) (j.comp ι) hsurj
    (by rw [MonoidHom.comp_apply, hιz]; exact hjR)
    (fun i => by rw [MonoidHom.comp_apply, hcone, map_one])
    fun θ h1 h2 => hext θ h1 h2
  have he₀W : ∀ W, e₀ (PresentedGroup.mk _ W) = j (FreeGroup.lift z W) := fun W =>
    DFunLike.congr_fun (FreeGroup.ext_hom (e₀.toMonoidHom.comp (PresentedGroup.mk _))
      (j.comp (FreeGroup.lift z)) fun a => by
        simpa [hz, PresentedGroup.of] using he₀ a) W
  have hcone' : ∀ i, FreeGroup.lift z (liftWord (coneWord ε g α i) * fibreGen ^ β i) = 1 :=
    fun i => by rw [← hιz]; exact hcone i
  rcases Int.units_eq_one_or d with rfl | rfl
  · -- the generators reversed
    set S := FreeGroup.lift z (liftWord (surfaceWord ε g r)) with hS
    set v := ι u * S⁻¹ with hv
    let z' : Option (Gen ε g r) → P := fun a => a.elim (z none)⁻¹ fun a =>
      FreeGroup.lift z (liftWord (reverseHom ε g r (FreeGroup.of a)))
    have hrev : ∀ W, FreeGroup.lift z' (liftWord W) =
        FreeGroup.lift z (liftWord (reverseHom ε g r W)) := lift_reverse_eq fun a => rfl
    have hh : FreeGroup.lift z' fibreGen = (z none)⁻¹ := by simp [fibreGen, z']
    have hzh : FreeGroup.lift z fibreGen = z none := by simp [fibreGen]
    have hSh : Commute S (z none) :=
      commute_lift_liftWord hzconj lift_baseSign_surfaceWord
    refine ⟨fun a => v * z' a * v⁻¹, ?_, fun a => ?_, fun i => ?_, ?_,
      (reverseEquiv ε g α β b).trans (e₀.trans (MulAut.conj (j v))), fun a => ?_⟩
    · show v * (z none)⁻¹ * v⁻¹ = f
      rw [hf, hv, map_mul, map_mul, map_inv, map_zpow, Units.val_one, zpow_neg, zpow_one]
      rw [show ι u * S⁻¹ * (z none)⁻¹ * (ι u * S⁻¹)⁻¹ =
        ι u * (S⁻¹ * (z none)⁻¹ * S) * (ι u)⁻¹ by group, (hSh.inv_inv).eq,
        inv_mul_cancel_right]
    · rw [lift_conj_eq, conj_eq_one_iff]
      simp only [map_mul, map_inv, map_zpow, hh, FreeGroup.lift_apply_of, z', Option.elim_some]
      rw [← conj_inv, conj_lift_liftWord z hzconj, wordSign_reverseHom, wordSign_of, inv_zpow',
        neg_neg, inv_mul_cancel]
    · rw [lift_conj_eq, conj_eq_one_iff]
      exact lift_reverse_coneWord (fun _ => rfl) rfl hzconj hcone' i
    · rw [lift_conj_eq, map_mul, map_zpow, hrev, hh, reverseHom_baseWord, hm', Units.val_one,
        zpow_neg_one, zpow_neg, hv]
      rw [hR]
      simp only [map_mul, map_inv, map_zpow, hzh, ← hS]
      set B := FreeGroup.lift z (liftWord (baseWord ε g r))
      have hB : Commute B (z none) :=
        commute_lift_liftWord hzconj (lift_baseSign_eq_one (α := α) (Set.mem_insert _ _))
      rw [mul_inv_rev, mul_inv_rev, ← zpow_neg, inv_zpow', neg_neg, inv_inv,
        show (ι u * S⁻¹) * (S * B⁻¹ * S⁻¹ * z none ^ b) * (S * (ι u)⁻¹) =
          ι u * (B⁻¹ * (S⁻¹ * z none ^ b * S)) * (ι u)⁻¹ by group,
        (hSh.inv_left.zpow_right b).eq, inv_mul_cancel_right, (hB.inv_left.zpow_right b).eq,
        zpow_neg, inv_inv]
    · show j v * e₀ (reverseEquiv ε g α β b (PresentedGroup.of a)) * (j v)⁻¹ = j (v * z' a * v⁻¹)
      rw [map_mul, map_mul, map_inv]
      cases a with
      | none => simp [reverseEquiv_none, he₀, z', hz, hv, mul_assoc]
      | some a =>
        have h : (PresentedGroup.of (some a) : SeifertGroup ε g α β b) =
            PresentedGroup.mk _ (liftWord (FreeGroup.of a)) := by
          simp [liftWord, PresentedGroup.of]
        rw [h, reverseEquiv_mk_liftWord, he₀W]
        simp [z', hv, mul_assoc]
  · refine ⟨fun a => ι u * z a * (ι u)⁻¹, ?_, fun a => ?_, fun i => ?_, ?_,
      e₀.trans (MulAut.conj (j (ι u))), fun a => ?_⟩
    · simp [hf, hz]
    · rw [lift_conj_eq, conj_eq_one_iff]
      simp [fibreGen, hzconj]
    · rw [lift_conj_eq, hcone', mul_one, mul_inv_cancel]
    · rw [lift_conj_eq, hm', ← hR]
      simp
    · simp [he₀, hz]

end NormalSurfaces.SeifertClass
