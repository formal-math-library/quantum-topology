/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.InvariantsUpToSign
import Mathlib.Tactic.Group

/-!
# Reversing the boundary

Each generator is inverted and conjugated by the product of the blocks after it, the two
generators of a handle changing places.  This reverses the product of the blocks, so it carries
the relator of the base to a conjugate of its inverse and each generator of a cone to a conjugate
of its inverse.  With the inversion of `h` it is an involution of the group of a Seifert fibred
manifold: it passes from one orientation of the boundary of the punctured base to the other.

## Main definitions

* `NormalSurfaces.SeifertClass.reverseHom`: the endomorphism of the free group.
* `NormalSurfaces.SeifertClass.reverseEquiv`: the involution of the Seifert group.

## Main results

* `NormalSurfaces.SeifertClass.reverseHom_baseWord`: the relator of the base is reversed.
* `NormalSurfaces.SeifertClass.reverseHom_involutive`: it is an involution.
-/

namespace NormalSurfaces.SeifertClass

variable {G : Type*} [Group G] {n : ℕ}

/-- The product of the entries after a given one. -/
def tailProd (f : Fin n → G) (i : Fin n) : G := ((List.ofFn f).drop (i + 1)).prod

/-- Each entry inverted and conjugated by the product of those after it. -/
def reverseFamily (f : Fin n → G) (i : Fin n) : G :=
  (tailProd f i)⁻¹ * (f i)⁻¹ * tailProd f i

/-- The tail after the first entry is the product of the others. -/
theorem tailProd_zero (f : Fin (n + 1) → G) :
    tailProd f 0 = (List.ofFn fun i => f i.succ).prod := by
  simp [tailProd, List.ofFn_succ]

/-- The tails after the first entry are those of the others. -/
theorem tailProd_succ (f : Fin (n + 1) → G) (i : Fin n) :
    tailProd f i.succ = tailProd (fun i => f i.succ) i := by
  simp [tailProd, List.ofFn_succ]

/-- The reversed family has the inverse product. -/
theorem prod_reverseFamily (f : Fin n → G) :
    (List.ofFn (reverseFamily f)).prod = (List.ofFn f).prod⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (fun i : Fin n => reverseFamily f i.succ) = reverseFamily fun i => f i.succ :=
      funext fun i => by simp [reverseFamily, tailProd_succ]
    rw [List.ofFn_succ, List.prod_cons, h, ih, List.ofFn_succ, List.prod_cons, reverseFamily,
      tailProd_zero]
    group

/-- The tails of the reversed family are the inverse tails. -/
theorem tailProd_reverseFamily (f : Fin n → G) (i : Fin n) :
    tailProd (reverseFamily f) i = (tailProd f i)⁻¹ := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have h : (fun i : Fin n => reverseFamily f i.succ) = reverseFamily fun i => f i.succ :=
      funext fun i => by simp [reverseFamily, tailProd_succ]
    cases i using Fin.cases with
    | zero => rw [tailProd_zero, h, prod_reverseFamily, tailProd_zero]
    | succ i => rw [tailProd_succ, h, ih, tailProd_succ]

/-- Homomorphisms carry tails to tails. -/
theorem map_tailProd {H : Type*} [Group H] (φ : G →* H) (f : Fin n → G) (i : Fin n) :
    φ (tailProd f i) = tailProd (fun j => φ (f j)) i := by
  rw [tailProd, tailProd, map_list_prod, List.map_drop, List.map_ofFn]
  rfl

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- The block of a handle or of a crosscap. -/
def handleWord : (ε : Bool) → (g r : ℕ) → Fin g → FreeGroup (Gen ε g r)
  | true, g, r, j => (FreeGroup.of (Sum.inr (j, false)) : FreeGroup (Gen true g r)) *
      FreeGroup.of (Sum.inr (j, true)) * (FreeGroup.of (Sum.inr (j, false)))⁻¹ *
      (FreeGroup.of (Sum.inr (j, true)))⁻¹
  | false, g, r, j => (FreeGroup.of (Sum.inr (j, ())) : FreeGroup (Gen false g r)) ^ 2

/-- The generators of the cones. -/
def coneGen (ε : Bool) (g : ℕ) {r : ℕ} (i : Fin r) : FreeGroup (Gen ε g r) :=
  FreeGroup.of (cone i)

/-- The relator of the surface is the product of its blocks. -/
theorem surfaceWord_eq : surfaceWord ε g r = (List.ofFn (handleWord ε g r)).prod := by
  cases ε <;> simp only [surfaceWord, List.ofFn_eq_map] <;> rfl

/-- The relator of the base is the product of the blocks. -/
theorem baseWord_eq :
    baseWord ε g r = (List.ofFn (coneGen ε g)).prod * surfaceWord ε g r := by
  rw [baseWord, List.ofFn_eq_map]
  rfl

/-- The images of the generators of the handles and crosscaps. -/
def reverseHandle : (ε : Bool) → (g r : ℕ) → Fin g × cond ε Bool Unit → FreeGroup (Gen ε g r)
  | true, g, r, (j, s) => (tailProd (handleWord true g r) j)⁻¹ *
      FreeGroup.of (Sum.inr (j, !s)) * tailProd (handleWord true g r) j
  | false, g, r, (j, _) => (tailProd (handleWord false g r) j)⁻¹ *
      (FreeGroup.of (Sum.inr (j, ())))⁻¹ * tailProd (handleWord false g r) j

/-- **The reversal** of the generators. -/
def reverseHom (ε : Bool) (g r : ℕ) : FreeGroup (Gen ε g r) →* FreeGroup (Gen ε g r) :=
  FreeGroup.lift (Sum.elim (reverseFamily (coneGen ε g)) (reverseHandle ε g r))

/-- The cones are reversed. -/
theorem reverseHom_coneGen (i : Fin r) :
    reverseHom ε g r (coneGen ε g i) = reverseFamily (coneGen ε g) i := by
  simp [reverseHom, coneGen]

/-- The blocks of the surface are reversed. -/
theorem reverseHom_handleWord (j : Fin g) :
    reverseHom ε g r (handleWord ε g r j) = reverseFamily (handleWord ε g r) j := by
  rw [reverseFamily]
  generalize ht : tailProd (handleWord ε g r) j = T
  cases ε <;> simp [reverseHom, reverseHandle, handleWord, ht, pow_two] <;> group

/-- The relator of the surface goes to its inverse. -/
theorem reverseHom_surfaceWord :
    reverseHom ε g r (surfaceWord ε g r) = (surfaceWord ε g r)⁻¹ := by
  rw [surfaceWord_eq, map_list_prod, List.map_ofFn, ← prod_reverseFamily]
  exact congrArg _ (congrArg _ (funext fun j => reverseHom_handleWord j))

/-- **The relator of the base goes to a conjugate of its inverse.** -/
theorem reverseHom_baseWord :
    reverseHom ε g r (baseWord ε g r) =
      surfaceWord ε g r * (baseWord ε g r)⁻¹ * (surfaceWord ε g r)⁻¹ := by
  rw [baseWord_eq, map_mul, map_list_prod, List.map_ofFn, reverseHom_surfaceWord,
    show (reverseHom ε g r : _ → _) ∘ coneGen ε g = reverseFamily (coneGen ε g) from
      funext fun i => reverseHom_coneGen i, prod_reverseFamily]
  group

/-- **The reversal is an involution.** -/
theorem reverseHom_involutive : Function.Involutive (reverseHom ε g r) := by
  refine fun u => DFunLike.congr_fun (FreeGroup.ext_hom
    ((reverseHom ε g r).comp (reverseHom ε g r)) (MonoidHom.id _) fun a => ?_) u
  rcases a with i | ⟨j, s⟩
  · show reverseHom ε g r (reverseHom ε g r (coneGen ε g i)) = coneGen ε g i
    rw [reverseHom_coneGen, reverseFamily, map_mul, map_mul, map_inv, map_inv, map_tailProd,
      reverseHom_coneGen, funext fun i => reverseHom_coneGen i, tailProd_reverseFamily,
      reverseFamily]
    group
  · have ht : reverseHom ε g r (tailProd (handleWord ε g r) j) =
        (tailProd (handleWord ε g r) j)⁻¹ := by
      rw [map_tailProd, funext fun i => reverseHom_handleWord i, tailProd_reverseFamily]
    cases ε <;> cases s <;> simp [reverseHom, reverseHandle] at ht ⊢ <;> rw [ht] <;> group

/-- The reversal keeps the orientation character. -/
theorem wordSign_reverseHom (u : FreeGroup (Gen ε g r)) :
    wordSign ε g r (reverseHom ε g r u) = wordSign ε g r u := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom ((wordSign ε g r).comp (reverseHom ε g r))
    (wordSign ε g r) fun a => ?_) u
  rcases a with i | ⟨j, s⟩
  · simp [reverseHom, reverseFamily, coneGen, baseSign, Int.units_inv_eq_self]
  · cases ε <;> simp [reverseHom, reverseHandle, wordSign, baseSign, Int.units_inv_eq_self]

/-- The images of the generators and of `h` under the reversal of the Seifert group. -/
def reverseGen (ε : Bool) (g : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ) (b : ℤ) :
    Option (Gen ε g r) → SeifertGroup ε g α β b
  | none => (PresentedGroup.of none)⁻¹
  | some a => PresentedGroup.mk _ (liftWord (reverseHom ε g r (FreeGroup.of a)))

/-- A word that keeps the orientation commutes with the fibre. -/
theorem commute_fibre_liftWord {W : FreeGroup (Gen ε g r)} (hW : wordSign ε g r W = 1) :
    Commute (PresentedGroup.mk (seifertRels ε g α β b) (liftWord W)) (PresentedGroup.of none) := by
  have h := conj_fibre (PresentedGroup.mk (seifertRels ε g α β b) (liftWord W))
  rw [toOrbifold_mk_liftWord, orbifoldSign_mk, hW, Units.val_one, zpow_one,
    mul_inv_eq_iff_eq_mul] at h
  exact h

/-- The relators go to one. -/
theorem lift_reverseGen_eq_one {W : FreeGroup (Option (Gen ε g r))}
    (hW : W ∈ seifertRels ε g α β b) : FreeGroup.lift (reverseGen ε g α β b) W = 1 := by
  set π := PresentedGroup.mk (seifertRels ε g α β b) with hπ
  have hlift : ∀ u, FreeGroup.lift (reverseGen ε g α β b) (liftWord u) =
      π (liftWord (reverseHom ε g r u)) := fun u => DFunLike.congr_fun (FreeGroup.ext_hom
    ((FreeGroup.lift (reverseGen ε g α β b)).comp liftWord)
    ((π.comp liftWord).comp (reverseHom ε g r)) fun a => by simp [liftWord, reverseGen, π]) u
  have hh : FreeGroup.lift (reverseGen ε g α β b) fibreGen =
      (PresentedGroup.of none : SeifertGroup ε g α β b)⁻¹ := by simp [fibreGen, reverseGen]
  rcases hW with ⟨a, rfl⟩ | rfl | ⟨i, rfl⟩
  · have h := conj_fibre (π (liftWord (reverseHom ε g r (FreeGroup.of a))))
    rw [toOrbifold_mk_liftWord, orbifoldSign_mk, wordSign_reverseHom, wordSign_of] at h
    rw [map_mul, map_mul, map_mul, map_inv, map_zpow, hh, FreeGroup.lift_apply_of, reverseGen,
      ← conj_inv, h, inv_zpow', neg_neg, inv_mul_cancel]
  · have hb : π (liftWord (baseWord ε g r)) = PresentedGroup.of none ^ b := by
      have h1 := PresentedGroup.one_of_mem (rels := seifertRels ε g α β b)
        (Or.inr (Set.mem_insert _ _))
      rw [map_mul, map_zpow, mul_eq_one_iff_eq_inv, ← zpow_neg, neg_neg] at h1
      exact h1
    have hS : wordSign ε g r (surfaceWord ε g r) = 1 := lift_baseSign_surfaceWord
    rw [map_mul, map_zpow, hlift, hh, reverseHom_baseWord]
    simp only [map_mul, map_inv, hb, inv_zpow', neg_neg, ← zpow_neg]
    rw [((commute_fibre_liftWord hS).zpow_right (-b)).eq, mul_inv_cancel_right, ← zpow_add,
      neg_add_cancel, zpow_zero]
  · have hc : π (liftWord (coneWord ε g α i)) = PresentedGroup.of none ^ (-β i) := by
      have h1 := PresentedGroup.one_of_mem (rels := seifertRels ε g α β b)
        (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
      rw [map_mul, map_zpow, mul_eq_one_iff_eq_inv, ← zpow_neg] at h1
      exact h1
    have hT : wordSign ε g r (tailProd (coneGen ε g) i) = 1 := by
      rw [tailProd, map_list_prod]
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_drop hy)
      simp [coneGen, baseSign]
    have hr : reverseHom ε g r (coneWord ε g α i) = (tailProd (coneGen ε g) i)⁻¹ *
        (coneWord ε g α i)⁻¹ * tailProd (coneGen ε g) i := by
      rw [coneWord, map_pow, show FreeGroup.of (cone i) = coneGen ε g i from rfl,
        reverseHom_coneGen, reverseFamily]
      simpa [inv_inv, inv_pow] using
        conj_pow (a := (tailProd (coneGen ε g) i)⁻¹) (b := (coneGen ε g i)⁻¹) (i := α i)
    rw [map_mul, map_zpow, hlift, hh, hr]
    simp only [map_mul, map_inv, hc, inv_zpow', zpow_neg, inv_inv]
    rw [((commute_fibre_liftWord hT).inv_left.zpow_right (β i)).eq, mul_assoc _ _ (π (liftWord _)),
      inv_mul_cancel, mul_one, mul_inv_cancel]

/-- The reversal of the Seifert group, a homomorphism. -/
def reverseGroupHom (ε : Bool) (g : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ) (b : ℤ) :
    SeifertGroup ε g α β b →* SeifertGroup ε g α β b :=
  PresentedGroup.toGroup (f := reverseGen ε g α β b) fun _ hW => lift_reverseGen_eq_one hW

/-- On a word without `h` the reversal is that of the word. -/
theorem reverseGroupHom_mk_liftWord (u : FreeGroup (Gen ε g r)) :
    reverseGroupHom ε g α β b (PresentedGroup.mk _ (liftWord u)) =
      PresentedGroup.mk _ (liftWord (reverseHom ε g r u)) :=
  DFunLike.congr_fun (FreeGroup.ext_hom
    ((reverseGroupHom ε g α β b).comp ((PresentedGroup.mk _).comp liftWord))
    (((PresentedGroup.mk _).comp liftWord).comp (reverseHom ε g r)) fun a => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, liftWord, FreeGroup.map.of,
        ← PresentedGroup.of, reverseGroupHom, PresentedGroup.toGroup.of]
      rfl) u

/-- The reversal of the Seifert group is an involution. -/
theorem reverseGroupHom_comp_self :
    (reverseGroupHom ε g α β b).comp (reverseGroupHom ε g α β b) = MonoidHom.id _ :=
  PresentedGroup.ext fun a => by
    cases a with
    | none => simp [reverseGroupHom, reverseGen]
    | some a =>
      rw [MonoidHom.comp_apply, MonoidHom.id_apply,
        show (PresentedGroup.of (some a) : SeifertGroup ε g α β b) =
          PresentedGroup.mk _ (liftWord (FreeGroup.of a)) by simp [liftWord, PresentedGroup.of],
        reverseGroupHom_mk_liftWord, reverseGroupHom_mk_liftWord, reverseHom_involutive]

/-- **The reversal of the Seifert group**, which inverts `h`. -/
def reverseEquiv (ε : Bool) (g : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ) (b : ℤ) :
    SeifertGroup ε g α β b ≃* SeifertGroup ε g α β b :=
  (reverseGroupHom ε g α β b).toMulEquiv (reverseGroupHom ε g α β b) reverseGroupHom_comp_self
    reverseGroupHom_comp_self

/-- The reversal inverts `h`. -/
theorem reverseEquiv_none :
    reverseEquiv ε g α β b (PresentedGroup.of none) = (PresentedGroup.of none)⁻¹ := by
  simp [reverseEquiv, reverseGroupHom, reverseGen]

/-- The reversal on a word without `h`. -/
theorem reverseEquiv_mk_liftWord (u : FreeGroup (Gen ε g r)) :
    reverseEquiv ε g α β b (PresentedGroup.mk _ (liftWord u)) =
      PresentedGroup.mk _ (liftWord (reverseHom ε g r u)) :=
  reverseGroupHom_mk_liftWord u

end NormalSurfaces.SeifertClass
