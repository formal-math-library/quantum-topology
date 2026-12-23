/-
The invariant sesquilinear form of the Fox Jacobians of braid automorphisms.
-/
import Canon.Lemmas.Braid.ArtinWord
import Canon.Lemmas.Gauge.SplittingTorsion.Fox
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# The form of Squier at a representation

Let `R` be a commutative ring with an involution and `ρ` a representation of the free group on
`x_0, …, x_{N-1}` by matrices over `R` with `(ρ g)ᴴ = ρ g⁻¹`.  The form `squierForm ρ` has the
blocks `(1 - ρ xᵢ) (1 - ρ xⱼ⁻¹)` above the diagonal, `1 - ρ xᵢ⁻¹` on it and `0` below.  The Fox
Jacobian `J` at `ρ` of the automorphism `θ` of a braid word carries it to the form at `ρ ∘ θ`:
`J * squierForm ρ * Jᴴ = squierForm (ρ ∘ θ)`.

## Main results

* `TwistedAlexanderB.Detection.autJacobian_mul_squierForm`
-/

noncomputable section

open Matrix Gauge.SplittingTorsion

namespace TwistedAlexanderB.Detection

variable {N : ℕ} {ι n R : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  [CommRing R]

/-- The blocks of a matrix. -/
abbrev toBlocksEquiv : Matrix (ι × n) (ι × n) R ≃+* Matrix ι ι (Matrix n n R) :=
  (compRingEquiv ι n R).symm

/-- The block of the generator `i` in the Fox derivatives of `g`. -/
def foxBlock (ρ : FreeGroup ι →* Matrix n n R) (g : FreeGroup ι) (i : ι) : Matrix n n R :=
  (fox ρ g).submatrix id (Prod.mk i)

theorem toBlocksEquiv_foxJacobian (ρ : FreeGroup ι →* Matrix n n R) (w : ι → FreeGroup ι) (k i : ι) :
    toBlocksEquiv (foxJacobian ρ w) k i = foxBlock ρ (w k) i :=
  rfl

theorem foxBlock_of (ρ : FreeGroup ι →* Matrix n n R) (j i : ι) :
    foxBlock ρ (.of j) i = if i = j then 1 else 0 := by
  ext a b
  rcases eq_or_ne i j with rfl | h
  · simp [foxBlock, Matrix.one_apply, eq_comm]
  · simp [foxBlock, h]

theorem foxBlock_mul (ρ : FreeGroup ι →* Matrix n n R) (g h : FreeGroup ι) (i : ι) :
    foxBlock ρ (g * h) i = foxBlock ρ g i + ρ g * foxBlock ρ h i := by
  ext a b
  simp [foxBlock, fox_mul, Matrix.mul_apply]

@[simp]
theorem foxBlock_one (ρ : FreeGroup ι →* Matrix n n R) (i : ι) : foxBlock ρ 1 i = 0 := by
  ext a b
  simp [foxBlock]

theorem foxBlock_inv (ρ : FreeGroup ι →* Matrix n n R) (g : FreeGroup ι) (i : ι) :
    foxBlock ρ g⁻¹ i = -(ρ g⁻¹ * foxBlock ρ g i) := by
  ext a b
  simp [foxBlock, fox_inv, Matrix.mul_apply]

/-- The fundamental identity in blocks. -/
theorem sum_foxBlock_mul (ρ : FreeGroup ι →* Matrix n n R) (g : FreeGroup ι) :
    ∑ i, foxBlock ρ g i * (ρ (.of i) - 1) = ρ g - 1 := by
  rw [← fox_mul_foxColumn ρ g]
  ext a b
  simp [foxBlock, foxColumn, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]

/-- The Fox Jacobian of an endomorphism. -/
abbrev autJacobian (ρ : FreeGroup ι →* Matrix n n R) (f : FreeGroup ι →* FreeGroup ι) :
    Matrix (ι × n) (ι × n) R :=
  foxJacobian ρ (f ∘ FreeGroup.of)

theorem autJacobian_comp (ρ : FreeGroup ι →* Matrix n n R) (f g : FreeGroup ι →* FreeGroup ι) :
    autJacobian ρ (f.comp g) = autJacobian (ρ.comp f) g * autJacobian ρ f := by
  have hf : FreeGroup.lift (f ∘ FreeGroup.of) = f := FreeGroup.ext_hom _ _ fun i => by simp
  have h := foxJacobian_comp ρ (f ∘ FreeGroup.of) (g ∘ FreeGroup.of)
  rwa [hf] at h

theorem autJacobian_id (ρ : FreeGroup ι →* Matrix n n R) :
    autJacobian ρ (MonoidHom.id _) = 1 :=
  foxJacobian_of ρ

/-- The blocks of the form of Squier. -/
def squierBlock (ρ : FreeGroup (Fin N) →* Matrix n n R) (i j : Fin N) : Matrix n n R :=
  if i < j then (1 - ρ (.of i)) * (1 - ρ (.of j)⁻¹) else if i = j then 1 - ρ (.of i)⁻¹ else 0

/-- The form of Squier at a representation. -/
def squierForm (ρ : FreeGroup (Fin N) →* Matrix n n R) : Matrix (Fin N × n) (Fin N × n) R :=
  comp _ _ _ _ R (Matrix.of (squierBlock ρ))

theorem toBlocksEquiv_squierForm (ρ : FreeGroup (Fin N) →* Matrix n n R) (i j : Fin N) :
    toBlocksEquiv (squierForm ρ) i j = squierBlock ρ i j :=
  rfl

theorem squierBlock_lt (ρ : FreeGroup (Fin N) →* Matrix n n R) {i j : Fin N} (h : i < j) :
    squierBlock ρ i j = (1 - ρ (.of i)) * (1 - ρ (.of j)⁻¹) :=
  if_pos h

theorem squierBlock_self (ρ : FreeGroup (Fin N) →* Matrix n n R) (i : Fin N) :
    squierBlock ρ i i = 1 - ρ (.of i)⁻¹ := by
  simp [squierBlock]

theorem squierBlock_gt (ρ : FreeGroup (Fin N) →* Matrix n n R) {i j : Fin N} (h : j < i) :
    squierBlock ρ i j = 0 := by
  simp [squierBlock, h.not_gt, h.ne']

variable [StarRing R]

omit [DecidableEq ι] [DecidableEq n] in
theorem toBlocksEquiv_conjTranspose (A : Matrix (ι × n) (ι × n) R) :
    toBlocksEquiv Aᴴ = (toBlocksEquiv A)ᴴ :=
  rfl

/-- A representation that takes inverses to conjugate transposes. -/
def IsUnitary {G : Type*} [Group G] (ρ : G →* Matrix n n R) : Prop :=
  ∀ g, (ρ g)ᴴ = ρ g⁻¹

theorem IsUnitary.comp {G H : Type*} [Group G] [Group H] {ρ : G →* Matrix n n R}
    (h : IsUnitary ρ) (f : H →* G) : IsUnitary (ρ.comp f) := fun g => by
  simp [h (f g)]

/-- **A positive letter.** -/
theorem autJacobian_artinHom_mul_squierForm {a b : Fin N} (hb : b.val = a.val + 1)
    (ρ : FreeGroup (Fin N) →* Matrix n n R) (hρ : IsUnitary ρ) :
    autJacobian ρ (FreeGroup.artinHom a b) * squierForm ρ *
      (autJacobian ρ (FreeGroup.artinHom a b))ᴴ = squierForm (ρ.comp (FreeGroup.artinHom a b)) := by
  classical
  have hab : a ≠ b := fun h => by simp [h] at hb
  apply toBlocksEquiv.injective
  rw [map_mul, map_mul, toBlocksEquiv_conjTranspose]
  set J := toBlocksEquiv (autJacobian ρ (FreeGroup.artinHom a b)) with hJ
  set X := ρ (.of a)
  set X' := ρ (.of a)⁻¹
  set Y := ρ (.of b)
  set Y' := ρ (.of b)⁻¹
  set P : Matrix n n R := 1 - X * Y * X'
  have hXX' : X * X' = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hX'X : X' * X = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hXX'z : ∀ z, X * (X' * z) = z := fun z => by rw [← mul_assoc, hXX', one_mul]
  have hX'Xz : ∀ z, X' * (X * z) = z := fun z => by rw [← mul_assoc, hX'X, one_mul]
  have hPs : star P = 1 - X * Y' * X' := by
    have : P = 1 - ρ (.of a * .of b * (.of a)⁻¹) := by simp [P, X, Y, X']
    rw [this, star_sub, star_one, star_eq_conjTranspose, hρ]
    simp [X, Y', X', mul_assoc]
  have hXs : star X = X' := hρ _
  have hrow : ∀ i l, J i l = if i = a then (if l = a then P else if l = b then X else 0)
      else if i = b then (if l = a then 1 else 0) else if l = i then 1 else 0 := by
    intro i l
    rw [hJ, toBlocksEquiv_foxJacobian, Function.comp_apply]
    by_cases hia : i = a
    · subst hia
      rw [FreeGroup.artinHom_of_left, foxBlock_mul, foxBlock_mul, foxBlock_inv, foxBlock_of,
        foxBlock_of, if_pos rfl]
      by_cases hla : l = i
      · subst hla
        simp [hab, P, X, Y, X', sub_eq_add_neg, mul_assoc]
      · by_cases hlb : l = b
        · subst hlb
          simp [hla, X]
        · simp [hla, hlb]
    by_cases hib : i = b
    · subst hib
      rw [FreeGroup.artinHom_of_right hab, foxBlock_of, if_neg hia, if_pos rfl]
    · rw [FreeGroup.artinHom_of_ne hia hib, foxBlock_of, if_neg hia, if_neg hib]
  have hleft : ∀ (i : Fin N) (v : Fin N → Matrix n n R), ∑ l, J i l * v l =
      if i = a then P * v a + X * v b else if i = b then v a else v i := by
    intro i v
    simp only [hrow]
    split_ifs with hia hib
    · rw [Fintype.sum_eq_add a b hab fun l hl => by simp [hl.1, hl.2]]
      simp [hab.symm]
    · simp
    · simp
  have hright : ∀ (k : Fin N) (v : Fin N → Matrix n n R), ∑ l, v l * star (J k l) =
      if k = a then v a * star P + v b * X' else if k = b then v a else v k := by
    intro k v
    have h := congrArg star (hleft k fun l => star (v l))
    simp only [star_sum, star_mul, star_star] at h
    rw [h]
    split_ifs <;> simp [hXs]
  have hcase : ∀ l : Fin N, l = a ∨ l = b ∨ (l < a ∧ l < b) ∨ (a < l ∧ b < l) := fun l => by
    rcases eq_or_ne l a with h | h
    · exact .inl h
    rcases eq_or_ne l b with h' | h'
    · exact .inr (.inl h')
    have h1 : l.val ≠ a.val := fun e => h (Fin.ext e)
    have h2 : l.val ≠ b.val := fun e => h' (Fin.ext e)
    simp only [Fin.lt_def]
    omega
  have hlt : a < b := by rw [Fin.lt_def]; omega
  have hA : (ρ.comp (FreeGroup.artinHom a b)) (.of a) = X * Y * X' := by simp [X, Y, X']
  have hA' : (ρ.comp (FreeGroup.artinHom a b)) (.of a)⁻¹ = X * Y' * X' := by
    simp [X, Y', X', mul_assoc]
  have hB : (ρ.comp (FreeGroup.artinHom a b)) (.of b) = X := by simp [X, hab]
  have hB' : (ρ.comp (FreeGroup.artinHom a b)) (.of b)⁻¹ = X' := by simp [X', hab]
  have hC : ∀ l, l ≠ a → l ≠ b → (ρ.comp (FreeGroup.artinHom a b)) (.of l) = ρ (.of l) ∧
      (ρ.comp (FreeGroup.artinHom a b)) (.of l)⁻¹ = ρ (.of l)⁻¹ := fun l h h' => by simp [h, h']
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, hright, hleft, toBlocksEquiv_squierForm]
  rcases hcase i with hi | hi | hi | hi <;> rcases hcase k with hk | hk | hk | hk
  · subst hi hk
    simp only [if_pos, squierBlock_self, squierBlock_lt _ hlt, squierBlock_gt _ hlt, hPs, hA']
    simp [P, mul_sub, sub_mul, add_mul, mul_assoc, hXX', hX'X, hX'Xz, X, X', Y, Y']
    abel
  · subst hi hk
    simp only [if_neg hab.symm, if_pos, squierBlock_self, squierBlock_lt _ hlt,
      squierBlock_gt _ hlt, hA, hB', P]
    simp [X']
  · subst hi
    rw [if_neg hk.1.ne, if_neg hk.2.ne, if_pos rfl, squierBlock_gt _ hk.1, squierBlock_gt _ hk.2,
      squierBlock_gt _ hk.1]
    simp
  · subst hi
    rw [if_neg hk.1.ne', if_neg hk.2.ne', if_pos rfl, squierBlock_lt _ hk.1, squierBlock_lt _ hk.2,
      squierBlock_lt _ hk.1, hA, (hC k hk.1.ne' hk.2.ne').2]
    simp [P, mul_sub, sub_mul, mul_assoc, hX'X, hX'Xz, X, X', Y]
    abel
  · subst hi hk
    simp only [if_neg hab.symm, if_pos, squierBlock_self, squierBlock_lt _ hlt,
      squierBlock_gt _ hlt, hPs]
    simp [mul_sub, sub_mul, mul_assoc, hXX', hX'Xz, X, X', Y']
    abel
  · subst hi hk
    simp only [if_neg hab.symm, if_pos, squierBlock_self, hB']
    rfl
  · subst hi
    rw [if_neg hk.1.ne, if_neg hk.2.ne, if_neg hab.symm, if_pos rfl, squierBlock_gt _ hk.1,
      squierBlock_gt _ hk.2]
  · subst hi
    rw [if_neg hk.1.ne', if_neg hk.2.ne', if_neg hab.symm, if_pos rfl, squierBlock_lt _ hk.1,
      squierBlock_lt _ hk.2, hB, (hC k hk.1.ne' hk.2.ne').2]
  · subst hk
    simp only [if_neg hi.1.ne, if_neg hi.2.ne, if_pos, squierBlock_lt _ hi.1,
      squierBlock_lt _ hi.2, hPs, (hC i hi.1.ne hi.2.ne).1, hA']
    simp [mul_sub, sub_mul, mul_assoc, hX'Xz, X, X', Y']
    abel
  · subst hk
    simp only [if_neg hi.1.ne, if_neg hi.2.ne, if_neg hab.symm, if_pos, squierBlock_lt _ hi.1,
      squierBlock_lt _ hi.2, (hC i hi.1.ne hi.2.ne).1, hB']
    rfl
  · simp only [if_neg hi.1.ne, if_neg hi.2.ne, if_neg hk.1.ne, if_neg hk.2.ne, squierBlock,
      (hC i hi.1.ne hi.2.ne), (hC k hk.1.ne hk.2.ne)]
  · simp only [if_neg hi.1.ne, if_neg hi.2.ne, if_neg hk.1.ne', if_neg hk.2.ne', squierBlock,
      (hC i hi.1.ne hi.2.ne), (hC k hk.1.ne' hk.2.ne')]
  · subst hk
    simp only [if_neg hi.1.ne', if_neg hi.2.ne', if_pos, squierBlock_gt _ hi.1,
      squierBlock_gt _ hi.2]
    simp
  · subst hk
    simp only [if_neg hi.1.ne', if_neg hi.2.ne', if_neg hab.symm, if_pos, squierBlock_gt _ hi.1,
      squierBlock_gt _ hi.2]
  · simp only [if_neg hi.1.ne', if_neg hi.2.ne', if_neg hk.1.ne, if_neg hk.2.ne, squierBlock,
      (hC i hi.1.ne' hi.2.ne'), (hC k hk.1.ne hk.2.ne)]
  · simp only [if_neg hi.1.ne', if_neg hi.2.ne', if_neg hk.1.ne', if_neg hk.2.ne', squierBlock,
      (hC i hi.1.ne' hi.2.ne'), (hC k hk.1.ne' hk.2.ne')]

/-- **The invariance of the form.** -/
theorem autJacobian_mul_squierForm (w : List (Fin (N - 1) × Bool))
    (ρ : FreeGroup (Fin N) →* Matrix n n R) (hρ : IsUnitary ρ) :
    autJacobian ρ (Braid.artinWordEquiv w).toMonoidHom * squierForm ρ *
        (autJacobian ρ (Braid.artinWordEquiv w).toMonoidHom)ᴴ =
      squierForm (ρ.comp (Braid.artinWordEquiv w).toMonoidHom) := by
  induction w generalizing ρ with
  | nil =>
    rw [show (Braid.artinWordEquiv ([] : List (Fin (N - 1) × Bool))).toMonoidHom = MonoidHom.id _
      from rfl, autJacobian_id, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]
    rfl
  | cons c w ih =>
    have hletter : ∀ (ρ : FreeGroup (Fin N) →* Matrix n n R), IsUnitary ρ →
        autJacobian ρ (Braid.artinLetterEquiv c).toMonoidHom * squierForm ρ *
            (autJacobian ρ (Braid.artinLetterEquiv c).toMonoidHom)ᴴ =
          squierForm (ρ.comp (Braid.artinLetterEquiv c).toMonoidHom) := by
      intro ρ hρ
      obtain ⟨i, _ | _⟩ := c
      · have hp : (⟨i.val + 1, by omega⟩ : Fin N).val = (⟨i.val, by omega⟩ : Fin N).val + 1 := rfl
        have hne : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]
        set L := FreeGroup.artinHom (⟨i.val, by omega⟩ : Fin N) ⟨i.val + 1, by omega⟩
        set L' := FreeGroup.artinInvHom (⟨i.val, by omega⟩ : Fin N) ⟨i.val + 1, by omega⟩
        have h := autJacobian_artinHom_mul_squierForm hp (ρ.comp L') (hρ.comp L')
        have e : (ρ.comp L').comp L = ρ := by
          rw [MonoidHom.comp_assoc, FreeGroup.artinInvHom_comp_artinHom hne, MonoidHom.comp_id]
        rw [e] at h
        have hone : autJacobian (ρ.comp L') L * autJacobian ρ L' = 1 := by
          rw [← autJacobian_comp, FreeGroup.artinInvHom_comp_artinHom hne, autJacobian_id]
        have hone' : autJacobian ρ L' * autJacobian (ρ.comp L') L = 1 :=
          mul_eq_one_comm.1 hone
        change autJacobian ρ L' * squierForm ρ * (autJacobian ρ L')ᴴ = squierForm (ρ.comp L')
        rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hone', Matrix.one_mul, Matrix.mul_assoc,
          ← conjTranspose_mul, hone', conjTranspose_one, Matrix.mul_one]
      · exact autJacobian_artinHom_mul_squierForm rfl ρ hρ
    have hcomp : (Braid.artinWordEquiv (c :: w)).toMonoidHom =
        (Braid.artinWordEquiv w).toMonoidHom.comp (Braid.artinLetterEquiv c).toMonoidHom := rfl
    rw [hcomp, autJacobian_comp, conjTranspose_mul, ← MonoidHom.comp_assoc,
      ← hletter _ (hρ.comp _), ← ih ρ hρ]
    simp only [Matrix.mul_assoc]

end TwistedAlexanderB.Detection

end
