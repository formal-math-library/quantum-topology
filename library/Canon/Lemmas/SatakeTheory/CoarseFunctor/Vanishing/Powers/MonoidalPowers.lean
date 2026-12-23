import Canon.Lemmas.BraidRep.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.GroupTheory.Perm.Fin

/-!
# Symmetric and exterior powers in a symmetric monoidal category

Permutations act on the tensor powers of an object of a symmetric monoidal category.  If the
category is linear over the rational numbers and idempotents split, the symmetric and the exterior
powers are the images of the averages of this action and of its twist by the sign.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.permPow`: the action of permutations.
* `SatakeTheory.CoarseFunctor.symPow`, `SatakeTheory.CoarseFunctor.altPow`: the powers.
* `SatakeTheory.CoarseFunctor.isZero_ihom_charPow_iff`: there are no internal homomorphisms from a
  power iff the maps from the tensor power with the right symmetry vanish.
-/

universe v u

open CategoryTheory Limits MonoidalCategory BraidRep Equiv

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]

section Action

/-- Permutations act on the tensor powers of an object. -/
def permPow (X : D) (n : ℕ) : Perm (Fin n) →* Aut (tensorPow X n) :=
  (exists_rep_eq_comp_toPerm X n).choose

theorem permPow_swap_castSucc (X : D) (n : ℕ) (i : Fin n) :
    permPow X (n + 1) (swap i.castSucc i.succ) = gen X n i := by
  rw [← rep_σ X n i, (exists_rep_eq_comp_toPerm X (n + 1)).choose_spec, MonoidHom.comp_apply,
    Braid.BraidGroup.toPerm_σ_eq_swap]
  rfl

/-- A property of permutations that holds for the transpositions of neighbours and is
multiplicative holds for all. -/
theorem perm_induction {n : ℕ} {P : Perm (Fin (n + 1)) → Prop}
    (swap : ∀ i : Fin n, P (swap i.castSucc i.succ)) (one : P 1)
    (mul : ∀ σ τ, P σ → P τ → P (σ * τ)) (σ : Perm (Fin (n + 1))) : P σ := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) :=
    Perm.mclosure_swap_castSucc_succ n ▸ Submonoid.mem_top σ
  induction hσ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact swap i
  | one => exact one
  | mul x y _ _ hx hy => exact mul x y hx hy

theorem decomposeFin_symm_zero_mul {n : ℕ} (σ τ : Perm (Fin n)) :
    Perm.decomposeFin.symm (0, σ * τ) =
      Perm.decomposeFin.symm (0, σ) * Perm.decomposeFin.symm (0, τ) := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

/-- Permutations that fix the first place. -/
theorem permPow_decomposeFin (X : D) (n : ℕ) (σ : Perm (Fin n)) :
    permPow X (n + 1) (Perm.decomposeFin.symm (0, σ)) = whiskerLeftIso X (permPow X n σ) := by
  have h1 (n : ℕ) : permPow X (n + 1) (Perm.decomposeFin.symm (0, 1)) =
      whiskerLeftIso X (permPow X n 1) := by
    rw [Perm.decomposeFin_symm_of_one, swap_self, ← Perm.one_def, map_one, map_one]
    exact Iso.ext (MonoidalCategory.whiskerLeft_id _ _).symm
  cases n with
  | zero => rw [Subsingleton.elim σ 1, h1]
  | succ n =>
    induction σ using perm_induction with
    | swap i =>
      have h : Perm.decomposeFin.symm (0, swap i.castSucc i.succ) =
          swap i.succ.castSucc i.succ.succ := by
        ext l
        refine Fin.cases ?_ (fun l => ?_) l
        · simp [swap_apply_of_ne_of_ne (Fin.succ_ne_zero i.castSucc).symm
            (Fin.succ_ne_zero i.succ).symm]
        · simp [(Fin.succ_injective _).swap_apply i.castSucc i.succ l]
      rw [h, permPow_swap_castSucc, permPow_swap_castSucc, gen_succ]
    | one => exact h1 _
    | mul σ τ hσ hτ =>
      rw [decomposeFin_symm_zero_mul, map_mul, map_mul, hσ, hτ]
      exact Iso.ext (MonoidalCategory.whiskerLeft_comp _ _ _).symm

theorem permPow_swap (X : D) (n : ℕ) :
    permPow X (n + 2) (swap 0 1) = braidFirst X (tensorPow X n) :=
  permPow_swap_castSucc X (n + 1) 0

theorem permPow_naturality {X Y : D} (f : X ⟶ Y) (n : ℕ) (σ : Perm (Fin n)) :
    (permPow X n σ).hom ≫ tensorPowMap f n = tensorPowMap f n ≫ (permPow Y n σ).hom := by
  have h1 (n : ℕ) : (permPow X n 1).hom ≫ tensorPowMap f n =
      tensorPowMap f n ≫ (permPow Y n 1).hom := by
    rw [map_one, map_one]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  cases n with
  | zero => rw [Subsingleton.elim σ 1, h1]
  | succ n =>
    induction σ using perm_induction with
    | swap i =>
      rw [permPow_swap_castSucc, permPow_swap_castSucc]
      exact tensorPowMap_gen f n i
    | one => exact h1 _
    | mul σ τ hσ hτ =>
      rw [map_mul, map_mul]
      change ((permPow X (n + 1) τ).hom ≫ (permPow X (n + 1) σ).hom) ≫ _ =
        _ ≫ (permPow Y (n + 1) τ).hom ≫ (permPow Y (n + 1) σ).hom
      rw [Category.assoc, hσ, ← Category.assoc, hτ, Category.assoc]

end Action

variable [Preadditive D] [Linear ℚ D]

/-- The average of the action of the permutations on a tensor power, twisted by a character. -/
def average (χ : ℤˣ →* ℤˣ) (X : D) (n : ℕ) : tensorPow X n ⟶ tensorPow X n :=
  (n.factorial : ℚ)⁻¹ • ∑ σ, ((χ (Perm.sign σ) : ℤˣ) : ℤ) • (permPow X n σ).hom

theorem permPow_comp_average (χ : ℤˣ →* ℤˣ) (X : D) (n : ℕ) (σ : Perm (Fin n)) :
    (permPow X n σ).hom ≫ average χ X n = ((χ (Perm.sign σ) : ℤˣ) : ℤ) • average χ X n := by
  rw [average, Linear.comp_smul, Preadditive.comp_sum, smul_comm]
  refine congrArg _ ?_
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
  have h : (permPow X n (τ * σ)).hom = (permPow X n σ).hom ≫ (permPow X n τ).hom := by
    rw [map_mul]
    rfl
  rw [Equiv.coe_mulRight, h, Preadditive.comp_zsmul, smul_smul, map_mul, map_mul, Units.val_mul,
    mul_left_comm, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]

/-- A morphism on which the permutations act by the character absorbs the average. -/
theorem map_average_comp (χ : ℤˣ →* ℤˣ) {X Y : D} {n : ℕ} (F : D ⥤ D) [F.Additive]
    {f : F.obj (tensorPow X n) ⟶ Y}
    (hf : ∀ σ, F.map (permPow X n σ).hom ≫ f = ((χ (Perm.sign σ) : ℤˣ) : ℤ) • f) :
    F.map (average χ X n) ≫ f = f := by
  rw [average, F.map_smul, F.map_sum, Linear.smul_comp, Preadditive.sum_comp]
  have h (σ : Perm (Fin n)) :
      F.map (((χ (Perm.sign σ) : ℤˣ) : ℤ) • (permPow X n σ).hom) ≫ f = f := by
    rw [F.map_zsmul, Preadditive.zsmul_comp, hf, smul_smul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_smul]
  rw [Finset.sum_congr rfl fun σ _ => h σ, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero), one_smul]

theorem average_comp_self (χ : ℤˣ →* ℤˣ) (X : D) (n : ℕ) :
    average χ X n ≫ average χ X n = average χ X n :=
  map_average_comp χ (𝟭 D) (permPow_comp_average χ X n)

variable [IsIdempotentComplete D]

/-- The symmetric powers of an object (for the trivial character) and its exterior powers (for the
identity). -/
def charPow (χ : ℤˣ →* ℤˣ) (X : D) (n : ℕ) : D :=
  (IsIdempotentComplete.idempotents_split _ _ (average_comp_self χ X n)).choose

/-- The symmetric powers of an object. -/
abbrev symPow (X : D) (n : ℕ) : D :=
  charPow 1 X n

/-- The exterior powers of an object. -/
abbrev altPow (X : D) (n : ℕ) : D :=
  charPow (MonoidHom.id _) X n

/-- The inclusion of a symmetric or exterior power in the tensor power. -/
def charPow.ι (χ : ℤˣ →* ℤˣ) (X : D) (n : ℕ) : charPow χ X n ⟶ tensorPow X n :=
  (IsIdempotentComplete.idempotents_split _ _ (average_comp_self χ X n)).choose_spec.choose

/-- The projection of the tensor power to a symmetric or exterior power. -/
def charPow.π (χ : ℤˣ →* ℤˣ) (X : D) (n : ℕ) : tensorPow X n ⟶ charPow χ X n :=
  (IsIdempotentComplete.idempotents_split _ _
    (average_comp_self χ X n)).choose_spec.choose_spec.choose

theorem charPow.ι_π (χ : ℤˣ →* ℤˣ) (X : D) (n : ℕ) : charPow.ι χ X n ≫ charPow.π χ X n = 𝟙 _ :=
  (IsIdempotentComplete.idempotents_split _ _
    (average_comp_self χ X n)).choose_spec.choose_spec.choose_spec.1

theorem charPow.π_ι (χ : ℤˣ →* ℤˣ) (X : D) (n : ℕ) :
    charPow.π χ X n ≫ charPow.ι χ X n = average χ X n :=
  (IsIdempotentComplete.idempotents_split _ _
    (average_comp_self χ X n)).choose_spec.choose_spec.choose_spec.2

theorem permPow_comp_π (χ : ℤˣ →* ℤˣ) (X : D) (n : ℕ) (σ : Perm (Fin n)) :
    (permPow X n σ).hom ≫ charPow.π χ X n = ((χ (Perm.sign σ) : ℤˣ) : ℤ) • charPow.π χ X n := by
  rw [← Category.comp_id (charPow.π χ X n), ← charPow.ι_π, ← Category.assoc (charPow.π χ X n),
    charPow.π_ι, ← Category.assoc, permPow_comp_average, Preadditive.zsmul_comp]

/-- The powers of orders `0` and `1` are the tensor powers. -/
def charPowIso (χ : ℤˣ →* ℤˣ) (X : D) (n : ℕ) [Subsingleton (Perm (Fin n))] :
    charPow χ X n ≅ tensorPow X n where
  hom := charPow.ι χ X n
  inv := charPow.π χ X n
  hom_inv_id := charPow.ι_π χ X n
  inv_hom_id := by
    rw [charPow.π_ι]
    refine (Category.comp_id _).symm.trans (map_average_comp χ (𝟭 D) fun σ => ?_)
    rw [Subsingleton.elim σ 1, map_one, map_one, map_one, Units.val_one, one_smul]
    exact Category.comp_id _

/-- There are no maps from a power of `X` to `Y` with parameters iff all maps from the tensor power
on which permutations act by the character vanish. -/
theorem isZero_ihom_charPow_iff [MonoidalPreadditive D] [MonoidalClosed D] [HasZeroObject D]
    (χ : ℤˣ →* ℤˣ) (X Y : D) (n : ℕ) :
    IsZero ((ihom (charPow χ X n)).obj Y) ↔ ∀ (Z : D) (f : tensorPow X n ⊗ Z ⟶ Y),
      (∀ σ, (permPow X n σ).hom ▷ Z ≫ f = ((χ (Perm.sign σ) : ℤˣ) : ℤ) • f) → f = 0 := by
  refine ⟨fun h Z f hf => ?_, fun h => ?_⟩
  · have h0 : charPow.ι χ X n ▷ Z ≫ f = 0 := MonoidalClosed.curry_injective (h.eq_of_tgt _ _)
    rw [← map_average_comp χ (tensorRight Z) hf, ← charPow.π_ι]
    change (charPow.π χ X n ≫ charPow.ι χ X n) ▷ Z ≫ f = 0
    rw [comp_whiskerRight, Category.assoc, h0, comp_zero]
  · have h0 (Z : D) (g : charPow χ X n ⊗ Z ⟶ Y) : g = 0 := by
      rw [← Category.id_comp g, ← id_whiskerRight, ← charPow.ι_π, comp_whiskerRight,
        Category.assoc, h Z (charPow.π χ X n ▷ Z ≫ g) fun σ => ?_, comp_zero]
      rw [← Category.assoc, ← comp_whiskerRight, permPow_comp_π]
      change (tensorRight Z).map _ ≫ g = _
      rw [Functor.map_zsmul, Preadditive.zsmul_comp]
      rfl
    rw [IsZero.iff_id_eq_zero]
    exact MonoidalClosed.uncurry_injective ((h0 _ _).trans (h0 _ _).symm)

end SatakeTheory.CoarseFunctor

end
