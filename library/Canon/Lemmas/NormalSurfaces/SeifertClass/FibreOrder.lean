/-
The fibre of a Seifert group over an infinite orbifold group has infinite order.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.InvariantsUpToSign

/-!
# The order of the fibre

Over an infinite orbifold group an equivariant function of Euler number one on the relators,
scaled and changed by a crossed homomorphism, takes the exponents of the fibre as its values on
the relators of a Seifert group. Together with the exponent of the fibre it is a function on the
kernel of the words that forget the fibre, zero on all relators and one on the fibre.

## Main results

* `NormalSurfaces.SeifertClass.exists_isEquivariant_values`: equivariant functions with given
  values on the relators.
* `NormalSurfaces.SeifertClass.not_isOfFinOrder_fibre`: the fibre has infinite order.
-/

open Finset

namespace NormalSurfaces.SeifertClass

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- The relators of an infinite orbifold group with exact orders have equivariant functions with
any values on the powers of the cones and on the relator of the base. -/
theorem exists_isEquivariant_values [Infinite (OrbifoldGroup ε g α)] (hα : ∀ i, α i ≠ 0)
    (hord : ∀ i, orderOf (PresentedGroup.of (cone i) : OrbifoldGroup ε g α) = α i)
    (v₀ : ℚ) (v : Fin r → ℚ) :
    ∃ χ, IsEquivariant (wordSign ε g r)
        (relators (fun i => FreeGroup.of (cone i)) α (baseWord ε g r)) χ ∧
      χ (baseWord ε g r) = v₀ ∧ ∀ i, χ (FreeGroup.of (cone i) ^ α i) = v i := by
  classical
  obtain ⟨χ₁, hχ, hone⟩ := exists_isEquivariant_orbifold (ε := ε) (g := g) hα hord
  have hD := isConeData_relators (α := α) ε g fun i => Nat.pos_of_ne_zero (hα i)
  rw [eulerNumber] at hone
  -- scale, then add a crossed homomorphism on the cones
  set e : ℚ := v₀ - ∑ i, v i / α i with he'
  obtain ⟨δ, hδ, hδv⟩ := exists_isCrossed_freeGroup (wordSign ε g r) (Sum.elim
    (fun i => (v i - e * χ₁ (FreeGroup.of (cone i) ^ α i)) / α i) fun _ => (0 : ℚ))
  have hα' : ∀ i, (α i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hα i)
  have hδE := hD.isEquivariant_of_isCrossed hδ
  refine ⟨fun u => e * χ₁ u + δ u, ⟨fun x hx y hy => ?_, fun u x hx => ?_⟩, ?_, fun i => ?_⟩
  · rw [hχ.add x hx y hy, hδE.add x hx y hy]
    ring
  · rw [hχ.conj u x hx, hδE.conj u x hx]
    ring
  · beta_reduce
    rw [hD.crossed_relator δ hδ]
    simp only [hδv, Sum.elim_inl, sub_div, sum_sub_distrib, mul_div_assoc, ← mul_sum]
    rw [he']
    linear_combination (v₀ - ∑ i, v i / α i) * hone
  · beta_reduce
    rw [hδ.map_pow (hD.char_cone i), hδv, Sum.elim_inl, mul_div_cancel₀ _ (hα' i)]
    ring

/-- **The fibre has infinite order** over an infinite orbifold group with exact orders. -/
theorem not_isOfFinOrder_fibre [Infinite (OrbifoldGroup ε g α)] (hα : ∀ i, α i ≠ 0)
    (hord : ∀ i, orderOf (PresentedGroup.of (cone i) : OrbifoldGroup ε g α) = α i) :
    ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup ε g α β b) := by
  obtain ⟨χ, hχ, hR, hc⟩ := exists_isEquivariant_values hα hord (b : ℚ) fun i => -(β i : ℚ)
  have hD := isConeData_relators (α := α) ε g fun i => Nat.pos_of_ne_zero (hα i)
  set N := relators (fun i => FreeGroup.of (cone i)) α (baseWord ε g r)
  -- forget the fibre, and count it
  let π : FreeGroup (Option (Gen ε g r)) →* FreeGroup (Gen ε g r) :=
    FreeGroup.lift fun a => a.elim 1 FreeGroup.of
  have hπ : ∀ W, π (liftWord W) = W := fun W => DFunLike.congr_fun
    (FreeGroup.ext_hom (π.comp liftWord) (MonoidHom.id _) fun a => by simp [π, liftWord]) W
  have hπh : π fibreGen = 1 := by simp [π, fibreGen]
  set w := (wordSign ε g r).comp π with hw
  obtain ⟨δ, hδ, hδv⟩ := exists_isCrossed_freeGroup w fun a => a.elim (1 : ℚ) fun _ => 0
  have hwN : ∀ x, π x ∈ N → w x = 1 := fun x hx => hD.char_relators hx
  have hchar : ∀ x, π x ∈ N → charValue w x = 1 := fun x hx => by simp [charValue, hwN x hx]
  have hδh : ∀ m : ℤ, δ (fibreGen ^ m) = m := fun m => by
    rw [hδ.map_zpow (hwN fibreGen (hπh ▸ one_mem _))]
    simp [fibreGen, hδv]
  have hδl : ∀ W, δ (liftWord W) = 0 := fun W => by
    induction W using FreeGroup.induction_on with
    | C1 => simp [hδ.map_one]
    | of a => simp [liftWord, hδv]
    | inv_of a ih => rw [map_inv, hδ.map_inv, ih]; simp
    | mul u v hu hv => rw [map_mul, hδ, hu, hv]; simp
  -- the words on which the count vanishes form a normal subgroup
  let K : Subgroup (FreeGroup (Option (Gen ε g r))) :=
    { carrier := {x | π x ∈ N ∧ χ (π x) + δ x = 0}
      one_mem' := ⟨by simp, by simp [hχ.map_one, hδ.map_one]⟩
      mul_mem' := fun {x y} hx hy => ⟨by rw [map_mul]; exact mul_mem hx.1 hy.1, by
        rw [map_mul, hχ.add _ hx.1 _ hy.1, hδ, hchar x hx.1]
        linear_combination hx.2 + hy.2⟩
      inv_mem' := fun {x} hx => ⟨by rw [map_inv]; exact inv_mem hx.1, by
        rw [map_inv, hχ.map_inv hx.1, hδ.map_inv, hchar x hx.1]
        linear_combination -hx.2⟩ }
  have hK : K.Normal := ⟨fun x hx u => ⟨by
      rw [map_mul, map_mul, map_inv]
      exact Subgroup.normalClosure_normal.conj_mem _ hx.1 _, by
      rw [map_mul, map_mul, map_inv, hχ.conj _ _ hx.1, hδ.map_conj u (hwN x hx.1),
        show charValue w u = charValue (wordSign ε g r) (π u) from rfl]
      linear_combination charValue (wordSign ε g r) (π u) * hx.2⟩⟩
  have hrels : seifertRels ε g α β b ⊆ K := by
    rintro x (⟨a, rfl⟩ | rfl | ⟨i, rfl⟩)
    · have h1 : π (FreeGroup.of (some a) * fibreGen * (FreeGroup.of (some a))⁻¹ *
          fibreGen ^ (-(baseSign a : ℤ))) = 1 := by simp [π, fibreGen]
      refine ⟨h1 ▸ one_mem _, ?_⟩
      have h2 : charValue w (FreeGroup.of (some a)) = ((baseSign a : ℤˣ) : ℤ) := by
        simp [charValue, hw, π]
      rw [h1, hχ.map_one, hδ, hδ.map_conj _ (hwN fibreGen (hπh ▸ one_mem _)), hδh]
      have h3 : charValue w
          (FreeGroup.of (some a) * fibreGen * (FreeGroup.of (some a))⁻¹) = 1 := by
        refine hchar _ ?_
        simp [π, fibreGen]
      have h4 := hδh 1
      rw [zpow_one] at h4
      rw [h2, h3, h4]
      push_cast
      ring
    · have h1 : π (liftWord (baseWord ε g r) * fibreGen ^ (-b)) = baseWord ε g r := by
        rw [map_mul, map_zpow, hπ, hπh, one_zpow, mul_one]
      have hm : baseWord ε g r ∈ N := Subgroup.subset_normalClosure (Set.mem_insert _ _)
      refine ⟨h1.symm ▸ hm, ?_⟩
      rw [h1, hR, hδ, hδl, hchar _ ((hπ _).symm ▸ hm), hδh]
      push_cast
      ring
    · have h1 : π (liftWord (coneWord ε g α i) * fibreGen ^ β i) =
          FreeGroup.of (cone i) ^ α i := by
        rw [map_mul, map_zpow, hπ, hπh, one_zpow, mul_one, coneWord]
      have hm : FreeGroup.of (cone i : Gen ε g r) ^ α i ∈ N :=
        Subgroup.subset_normalClosure (Or.inr ⟨i, rfl⟩)
      refine ⟨h1.symm ▸ hm, ?_⟩
      rw [h1, hc, hδ, hδl, hchar _ ((hπ _).symm ▸ hm), hδh]
      ring
  intro hfin
  obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  rw [PresentedGroup.of, ← map_pow] at hn'
  obtain ⟨-, h0⟩ := Subgroup.normalClosure_le_normal hrels (PresentedGroup.mk_eq_one_iff.1 hn')
  rw [show FreeGroup.of none ^ n = (fibreGen : FreeGroup (Option (Gen ε g r))) ^ (n : ℤ) by
    simp [fibreGen], map_zpow, hπh, one_zpow, hχ.map_one, hδh, zero_add] at h0
  exact hn.ne' (by exact_mod_cast h0)

end NormalSurfaces.SeifertClass
