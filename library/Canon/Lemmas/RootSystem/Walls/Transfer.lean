/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RootSystem.TensorMultiplicityOne
import Canon.Lemmas.RootSystem.Walls.Distance
import Canon.Lemmas.RootSystem.Walls.Maps

/-!
# Strong linkage passes from a point to its neighbours

Let `C` be a Cartan datum of finite type and `ℓ` a natural number.  A chain of strong linkage
from a weight `a` down to `a'` (`QuantumGroup.CartanDatum.StronglyLinkedAt`) is a composite of
reflections in walls, each applied to a point which is not below the wall.  This composite is
one map of the linkage relation, and it carries strong linkage from `a` to its neighbours: a
weight `b` which no wall separates strictly from `a` is never strictly below the wall of the
next reflection, so its image is strongly linked to `b`.

## Main results

* `QuantumGroup.CartanDatum.StronglyLinkedAt.exists_weylGroup`: the map of a chain of strong
  linkage, and what it does to the neighbours of the upper end of the chain.
* `QuantumGroup.CartanDatum.StronglyLinkedAt.of_scaledWeightForm_le`: if `a'` is strongly linked
  to `a` and `x'` is linked to a neighbour `x` of `a`, with `x' - a'` not longer than `x - a`,
  then `x'` is strongly linked to `x`, provided that the weights linked to `x` which are not
  farther from `a` than `x` are `x` and its mirror images in walls through `a + ρ`, and that
  `x + ρ` is not below these walls.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

variable [DecidableEq I]

/-! ### The map of a chain of strong linkage -/

/-- A chain of strong linkage from `a` down to `a'` is realised by one map of the
linkage relation, which sends every `b` that no wall separates strictly from `a` to a weight
strongly linked to `b`, not separated from `a'`. -/
theorem StronglyLinkedAt.exists_weylGroup (hC : C.IsFiniteType) {ℓ : ℕ} {a a' : I → ℤ}
    (h : C.StronglyLinkedAt ℓ a' a) :
    ∃ w ∈ C.weylGroup, ∃ c : I → ℤ, (∀ i, (ℓ : ℤ) ∣ c i * (C.d i : ℤ)) ∧
      a' + C.rho = w (a + C.rho) + C.toWeight c ∧
      ∀ b b' : I → ℤ, C.NotSeparatedAt ℓ a b → b' + C.rho = w (b + C.rho) + C.toWeight c →
        C.StronglyLinkedAt ℓ b' b ∧ C.NotSeparatedAt ℓ a' b' := by
  unfold StronglyLinkedAt at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨1, one_mem _, 0, fun i => ?_, ?_, fun b b' hab hb' => ?_⟩
    · rw [Pi.zero_apply, zero_mul]
      exact dvd_zero _
    · rw [toWeight_zero, add_zero, LinearEquiv.coe_one, id]
    · rw [toWeight_zero, add_zero, LinearEquiv.coe_one, id] at hb'
      rw [add_right_cancel hb']
      exact ⟨StronglyLinkedAt.refl ℓ b, hab⟩
  | head hstep hchain ih =>
    rename_i a'' a₁
    obtain ⟨β, n, hwall, hn, hs⟩ := hstep
    obtain ⟨w, hw, c, hc, hwa, hb⟩ := ih
    rcases hn.eq_or_lt with heq | hlt
    · -- the point is on the wall: the step does nothing
      rw [wallReflection_of_corootPairing_eq heq.symm] at hs
      rw [add_right_cancel hs]
      exact ⟨w, hw, c, hc, hwa, hb⟩
    · -- the point is strictly above the wall: so are its neighbours, or they are on it
      have hsmem : C.wallReflection β n ∈ C.linkageMaps ℓ :=
        wallReflection_mem_linkageMaps hwall.1.1 hwall.2
      obtain ⟨ws, hws, cs, hcs, hsv⟩ := id hsmem
      obtain ⟨c', hc', hwc⟩ := C.exists_apply_toWeight_eq_of_dvd hws hc
      have hcomp : ∀ v : I → ℤ, (ws * w) v + C.toWeight (c' + cs) =
          C.wallReflection β n (w v + C.toWeight c) := fun v => by
        rw [hsv, map_add, hwc, LinearEquiv.mul_apply, toWeight_add, add_assoc]
      refine ⟨ws * w, mul_mem hws hw, c' + cs, fun i => ?_, ?_, fun b b'' hab hb'' => ?_⟩
      · rw [Pi.add_apply, add_mul]
        exact dvd_add (hc' i) (hcs i)
      · rw [hcomp, ← hwa, hs]
      · obtain ⟨b', hb'⟩ : ∃ b' : I → ℤ, b' + C.rho = w (b + C.rho) + C.toWeight c :=
          ⟨_ - C.rho, sub_add_cancel _ _⟩
        obtain ⟨hSL, hNS⟩ := hb b b' hab hb'
        have hb''s : b'' + C.rho = C.wallReflection β n (b' + C.rho) := by
          rw [hb'', hcomp, hb']
        refine ⟨(StronglyLinkedAt.of_wallReflection hwall (hNS.le_of_lt hwall hlt) hb''s).trans
          hSL, ?_⟩
        have h := hNS.dotAction hC hsmem
        rwa [dotAction, dotAction, ← hs, ← hb''s, add_sub_cancel_right, add_sub_cancel_right]
          at h

/-! ### Transfer of strong linkage -/

/-- **Transfer of strong linkage.**  Let no wall separate `a + ρ` and `x + ρ` strictly, let
every weight linked to `x` that is not farther from `a` than `x` be `x` or the dot reflection of
`x` in a wall through `a + ρ`, and let `x + ρ` be not below the walls through `a + ρ`.  If `a'`
is strongly linked to `a`, and `x'` is linked to `x` and `x' - a'` is not longer than `x - a`,
then `x'` is strongly linked to `x`. -/
theorem StronglyLinkedAt.of_scaledWeightForm_le (hC : C.IsFiniteType) {ℓ : ℕ}
    {a x a' x' : I → ℤ} (hax : C.NotSeparatedAt ℓ a x)
    (hdist : ∀ z : I → ℤ, C.IsLinkedAt ℓ x z →
      C.scaledWeightForm (z - a) (z - a) ≤ C.scaledWeightForm (x - a) (x - a) →
      z = x ∨ ∃ β n, C.IsWallAt ℓ β n ∧ C.corootPairing β (a + C.rho) = n ∧
        z + C.rho = C.wallReflection β n (x + C.rho))
    (habove : ∀ β n, C.IsWallAt ℓ β n → C.corootPairing β (a + C.rho) = n →
      n ≤ C.corootPairing β (x + C.rho))
    (ha' : C.StronglyLinkedAt ℓ a' a) (hx' : C.IsLinkedAt ℓ x x')
    (hle : C.scaledWeightForm (x' - a') (x' - a') ≤ C.scaledWeightForm (x - a) (x - a)) :
    C.StronglyLinkedAt ℓ x' x := by
  obtain ⟨w, hw, c, hc, hwa, hb⟩ := ha'.exists_weylGroup C hC
  -- the point `z` which the map of the chain sends to `x'`
  obtain ⟨z, hz⟩ : ∃ z : I → ℤ, z + C.rho = w⁻¹ (x' + C.rho - C.toWeight c) :=
    ⟨_ - C.rho, sub_add_cancel _ _⟩
  have hgz : x' + C.rho = w (z + C.rho) + C.toWeight c := by
    rw [hz, LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply, sub_add_cancel]
  -- it is linked to `x`
  have hxz : C.IsLinkedAt ℓ x z := by
    obtain ⟨w₁, hw₁, c₁, hc₁, h₁⟩ := hx'
    have hsub : ∀ i, (ℓ : ℤ) ∣ (c₁ - c) i * (C.d i : ℤ) := fun i => by
      rw [Pi.sub_apply, sub_mul]
      exact dvd_sub (hc₁ i) (hc i)
    obtain ⟨c₂, hc₂, hwc⟩ := C.exists_apply_toWeight_eq_of_dvd (inv_mem hw) hsub
    refine ⟨w⁻¹ * w₁, mul_mem (inv_mem hw) hw₁, c₂, hc₂, ?_⟩
    rw [hz, h₁, add_sub_assoc, ← toWeight_sub, map_add, hwc, LinearEquiv.mul_apply]
  -- and as far from `a` as `x'` is from `a'`
  have hnorm : C.scaledWeightForm (z - a) (z - a) = C.scaledWeightForm (x' - a') (x' - a') := by
    have e : x' - a' = w (z - a) := by
      have e1 : x' - a' = (x' + C.rho) - (a' + C.rho) := by abel
      have e2 : z - a = (z + C.rho) - (a + C.rho) := by abel
      rw [e1, e2, hgz, hwa, map_sub]
      abel
    rw [e, C.scaledWeightForm_apply_apply hw]
  rcases hdist z hxz (hnorm.trans_le hle) with hzx | ⟨β, n, hwall, hβa, hzs⟩
  · rw [hzx] at hgz
    exact (hb x x' hax hgz).1
  · have hzx : C.StronglyLinkedAt ℓ z x :=
      StronglyLinkedAt.of_wallReflection hwall (habove β n hwall hβa) hzs
    have haz : C.NotSeparatedAt ℓ a z := by
      have h := hax.dotAction hC (wallReflection_mem_linkageMaps hwall.1.1 hwall.2)
      rwa [dotAction, dotAction, wallReflection_of_corootPairing_eq hβa, ← hzs,
        add_sub_cancel_right, add_sub_cancel_right] at h
    exact (hb z x' haz hgz).1.trans hzx

/-- **The geometric half of the corrected Lemma 11.**  Let no wall separate `a + ρ` and
`x + ρ` strictly, let `a + ρ` lie on at most one wall, with `x + ρ` not below it, and let `a`
or `x` be regular.  If `a'` is strongly linked to `a`, and `x'` is linked to `x` and `x' - a'`
is not longer than `x - a`, then `x'` is strongly linked to `x`. -/
theorem IsSimple.stronglyLinkedAt_of_scaledWeightForm_le (hC : C.IsSimple) {ℓ : ℕ}
    (h0 : (0 : I → ℤ) ∈ C.alcove ℓ) {a x a' x' : I → ℤ} (hax : C.NotSeparatedAt ℓ a x)
    (ha : ∀ β n β' n', C.IsWallAt ℓ β n → C.IsWallAt ℓ β' n' →
      C.corootPairing β (a + C.rho) = n → C.corootPairing β' (a + C.rho) = n' → β = β')
    (hreg : C.IsRegularAt ℓ a ∨ C.IsRegularAt ℓ x)
    (habove : ∀ β n, C.IsWallAt ℓ β n → C.corootPairing β (a + C.rho) = n →
      n ≤ C.corootPairing β (x + C.rho))
    (ha' : C.StronglyLinkedAt ℓ a' a) (hx' : C.IsLinkedAt ℓ x x')
    (hle : C.scaledWeightForm (x' - a') (x' - a') ≤ C.scaledWeightForm (x - a) (x - a)) :
    C.StronglyLinkedAt ℓ x' x :=
  StronglyLinkedAt.of_scaledWeightForm_le C hC.1 hax
    (fun _ hz hle' =>
      hC.eq_or_eq_wallReflection_of_scaledWeightForm_le C h0 hax ha hreg hz hle')
    habove ha' hx' hle

end QuantumGroup.CartanDatum
