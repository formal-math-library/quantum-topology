/-
The kernel of filling the last hole on the models of mapping class groups.
-/
import Canon.Lemmas.StableMappingClass.Closing.Push.Surjective

/-!
# Pushes in the disc groups

The loop of a push depends only on the class modulo the inner framed automorphisms, so it is a
homomorphism on the kernel of filling the last hole in the disc groups, onto `holedGroup g p`.
The twist about that hole is in the kernel, central, of infinite order, with trivial loop.

## Main definitions

* `StableMappingClass.Closing.discFillKernel g p`, `discPushLoop g p`: kernel and loop.

## Main results

* `StableMappingClass.Closing.discPushLoop_surjective`: every loop is pushed along.
* `StableMappingClass.Closing.discTwist_zpow_eq_one_iff`: the twist has infinite order.
-/

noncomputable section

namespace StableMappingClass.Closing

variable {g p q : ℕ}

/-- The kernel of filling the last hole. -/
abbrev discFillKernel (g p : ℕ) : Subgroup (discGroup g (p + 1)) :=
  (discMap g (fillMap p)).ker

/-- Filling the last hole of the holed surface groups is surjective. -/
theorem holedMap_fillMap_surjective : Function.Surjective (holedMap g (fillMap p)) := fun y =>
  ⟨holedMap g (doubleMap p (Fin.last p)) y, by
    rw [holedMap_holedMap,
      show (doubleMap p (Fin.last p)).comp (fillMap p) = OrderHom.id from
        OrderHom.ext _ _ (funext fun x => Fin.ext (by
          simp [doubleMap_val]
          omega)), holedMap_id]
    rfl⟩

/-- The class of a framed automorphism that dies on filling. -/
def fillKernelToDisc (g p : ℕ) : fillKernel g p →* discFillKernel g p :=
  ((QuotientGroup.mk' _).comp (fillKernel g p).subtype).codRestrict _ fun s => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, discMap_mk]
    exact congrArg QuotientGroup.mk (MonoidHom.mem_ker.1 s.2)

/-- Every class in the kernel has a representative that dies on filling. -/
theorem fillKernelToDisc_surjective : Function.Surjective (fillKernelToDisc g p) := by
  rintro ⟨c, hc⟩
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective c
  rw [MonoidHom.mem_ker, discMap_mk, QuotientGroup.eq_one_iff] at hc
  obtain ⟨y, hy⟩ := hc
  obtain ⟨y', rfl⟩ := holedMap_fillMap_surjective y
  refine ⟨⟨(innerPair g (p + 1) y')⁻¹ * s, ?_⟩, Subtype.ext ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, framedMap_innerPair, hy, inv_mul_cancel]
  · change QuotientGroup.mk' _ ((innerPair g (p + 1) y')⁻¹ * s) = QuotientGroup.mk' _ s
    rw [map_mul, map_inv]
    simp

/-- The representatives of the trivial class push along the trivial loop. -/
theorem ker_fillKernelToDisc_le : (fillKernelToDisc g p).ker ≤ (pushLoop g p).ker := by
  intro s hs
  obtain ⟨x, hx⟩ := (QuotientGroup.eq_one_iff _).1
    (congrArg Subtype.val (MonoidHom.mem_ker.1 hs))
  change innerPair g (p + 1) x = s.1 at hx
  have h := holedMap_fill_left s.2 0
  rw [← hx, innerPair_left, map_inv] at h
  rw [MonoidHom.mem_ker, pushLoop_apply, ← hx, innerPair_left, map_inv, h]

/-- **The loop of a push**, on the kernel of filling in the disc groups. -/
def discPushLoop (g p : ℕ) : discFillKernel g p →* holedGroup g p :=
  (fillKernelToDisc g p).liftOfSurjective fillKernelToDisc_surjective
    ⟨pushLoop g p, ker_fillKernelToDisc_le⟩

/-- The loop of a class is the loop of a representative. -/
@[simp]
theorem discPushLoop_toDisc (s : fillKernel g p) :
    discPushLoop g p (fillKernelToDisc g p s) = pushLoop g p s :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨pushLoop g p, ker_fillKernelToDisc_le⟩ s

/-- **Every loop is pushed along.** -/
theorem discPushLoop_surjective (hg : 0 < g) : Function.Surjective (discPushLoop g p) := fun y => by
  obtain ⟨s, rfl⟩ := pushLoop_surjective hg y
  exact ⟨fillKernelToDisc g p s, discPushLoop_toDisc s⟩

/-- A map of holes keeping the last apart carries the kernel to the kernel. -/
theorem discMap_addLast_mem {θ : Fin (q + 1) →o Fin (p + 1)} {c : discGroup g (p + 1)}
    (hc : c ∈ discFillKernel g p) : discMap g (addLastMap θ) c ∈ discFillKernel g q := by
  rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, discMap_comp, addLastMap_comp_fillMap,
    ← discMap_comp, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hc, map_one]

/-- The loop is natural in the holes. -/
theorem discPushLoop_addLast (θ : Fin (q + 1) →o Fin (p + 1)) (c : discFillKernel g p) :
    discPushLoop g q ⟨discMap g (addLastMap θ) c.1, discMap_addLast_mem c.2⟩ =
      holedMap g θ (discPushLoop g p c) := by
  obtain ⟨s, rfl⟩ := fillKernelToDisc_surjective c
  rw [discPushLoop_toDisc, ← pushLoop_addLast]
  exact discPushLoop_toDisc ⟨_, framedMap_addLast_mem s.2⟩

/-- The twist about a hole in the disc group. -/
def discTwist (g p : ℕ) (k : Fin (p + 1)) : discGroup g p := QuotientGroup.mk (holeTwist g p k)

/-- A twist about a hole is central. -/
theorem commute_discTwist (k : Fin (p + 1)) (c : discGroup g p) :
    Commute c (discTwist g p k) := by
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective c
  exact (commute_holeTwist k s).map (QuotientGroup.mk' _)

/-- The twist about the last hole dies on filling it. -/
theorem discTwist_last_mem : discTwist g (p + 1) (Fin.last (p + 1)) ∈ discFillKernel g p :=
  (fillKernelToDisc g p ⟨_, holeTwist_last_mem⟩).2

/-- It pushes along the trivial loop. -/
theorem discPushLoop_twist : discPushLoop g p ⟨_, discTwist_last_mem⟩ = 1 := by
  change discPushLoop g p (fillKernelToDisc g p ⟨_, holeTwist_last_mem⟩) = 1
  rw [discPushLoop_toDisc, pushLoop_holeTwist_last]

/-- The loop of the last of several holes is not trivial. -/
theorem circle_last_ne_one : circle g (p + 1) (Fin.last (p + 1)) ≠ 1 := fun h => by
  let f : holedGroup g (p + 1) →* Multiplicative ℤ :=
    FreeGroup.lift (Sum.elim (fun _ => 1) fun j => if j = 0 then Multiplicative.ofAdd 1 else 1)
  have hH : f.comp (handleHom g (p + 1)) = 1 := FreeGroup.ext_hom _ _ fun s => by
    simp [f, handleHom]
  have := congrArg f h
  rw [circle, Fin.lastCases_last, map_inv, map_mul, handleProd, ← MonoidHom.comp_apply, hH,
    MonoidHom.one_apply, one_mul, map_list_prod, List.map_ofFn, List.prod_ofFn] at this
  simp [f] at this

/-- Natural powers of the twist about the last of several holes are not trivial. -/
theorem discTwist_pow_eq_one_iff (n : ℕ) :
    discTwist g (p + 1) (Fin.last (p + 1)) ^ n = 1 ↔ n = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, pow_zero]⟩
  rw [discTwist, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
  obtain ⟨x, hx⟩ := h
  have h0 : ∀ n : ℕ, ((holeTwist g (p + 1) (Fin.last (p + 1))) ^ n).1.left 0 = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      rw [Subgroup.coe_mul, SemidirectProduct.mul_left, Pi.mul_apply, tupleAut_apply,
        holeTwist_right, holeTwist_left, ih, mul_one,
        Pi.mulSingle_eq_of_ne (show (0 : Fin (p + 2)) ≠ Fin.last (p + 1) by simp [Fin.ext_iff])]
  have hx1 : x = 1 := by
    have := congrArg (fun t : framedAut g (p + 1) => t.1.left 0) hx
    simpa only [innerPair_left, h0 n, inv_eq_one] using this
  have hk := congrArg (fun t : framedAut g (p + 1) => t.1.left (Fin.last (p + 1))) hx
  rw [hx1] at hk
  simp only [holeTwist_pow_left, innerPair_left, inv_one] at hk
  by_contra hn
  exact circle_last_ne_one (pow_left_injective hn (by simpa using hk.symm))

/-- The twist about the last of several holes has infinite order. -/
theorem discTwist_zpow_eq_one_iff (n : ℤ) :
    discTwist g (p + 1) (Fin.last (p + 1)) ^ n = 1 ↔ n = 0 := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩ <;>
    simp [discTwist_pow_eq_one_iff]

end StableMappingClass.Closing
