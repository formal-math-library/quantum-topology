/-
The cyclic algebra of a central trivialisation of a tensor power is separable.
-/
import Canon.Lemmas.TensorCat.CyclicAlgebra
import Canon.TensorCat.SeparableAlgebra
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Separability of the cyclic algebra

Let `A = 𝟙 ⊕ z ⊕ ⋯ ⊕ z^{⊗m}` be the cyclic algebra of a central morphism
`φ : z^{⊗(m+1)} ⟶ 𝟙` (`TensorCat.CyclicAlgebra.mon`), with generator `x`.  When `φ` is an
isomorphism and `m + 1` is invertible in the ground field, `A` is separable
(`TensorCat.CyclicAlgebra.isSeparableAlgebra`): the morphism
`a ↦ (m+1)⁻¹ ∑ i ≤ m, a x^i ⊗ x^{-i}` is a section of the multiplication and a morphism of
bimodules.

The inverse powers of the generator are never formed.  Multiplication by the generator on the
left, the shift `z ⊗ A ⟶ A`, is an isomorphism (`isIso_shift`), and the section is built from
the endomorphism `a ⊗ b ↦ a x ⊗ x⁻¹ b` of `A ⊗ A` (`twist`): the right multiplication by `x`
on the first factor after the inverse of the shift on the second.  The twist preserves the
multiplication and commutes with the two outer actions of `A`, its `n`-th iterate sends
`a ⊗ x^n b` to `a x^n ⊗ b` (`whiskerLeft_act_twistPow`), so its `(m+1)`-st iterate is the
identity (`twistPow_last`), `x^{m+1}` being `φ` on both sides.  The average `avg` of the iterates
is therefore invariant under the twist, and the section is `a ↦ avg (a ⊗ 1)`.  That it commutes
with the right action follows from `mul_sec`: the average is the multiplication followed by the
section.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidRep FrobeniusSchur

universe w v u

namespace TensorCat

namespace CyclicAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [HasFiniteBiproducts C] (z : C) (m : ℕ)
  (φ : tensorPow z (m + 1) ⟶ 𝟙_ C)

section ShiftInv

omit [MonoidalPreadditive C] in
/-- Morphisms out of `A` are determined by their restrictions to the summands. -/
theorem hom_ext_incl {Y : C} {f g : obj z m ⟶ Y} (h : ∀ i, incl z m i ≫ f = incl z m i ≫ g) :
    f = g :=
  biproduct.hom_ext' _ _ h

/-- The component on the `i`-th summand of the inverse of the shift. -/
noncomputable def shiftInvComp [IsIso φ] : (i : Fin (m + 1)) → (tensorPow z i ⟶ z ⊗ obj z m) :=
  Fin.cases (motive := fun i => (tensorPow z i ⟶ z ⊗ obj z m))
    (show 𝟙_ C ⟶ z ⊗ obj z m from inv φ ≫ z ◁ incl z m (Fin.last m))
    (fun j => z ◁ incl z m j.castSucc)

omit [MonoidalPreadditive C] in
theorem shiftInvComp_zero [IsIso φ] :
    shiftInvComp z m φ 0 = inv φ ≫ z ◁ incl z m (Fin.last m) :=
  Fin.cases_zero (motive := fun i => (tensorPow z i ⟶ z ⊗ obj z m))

omit [MonoidalPreadditive C] in
theorem shiftInvComp_succ [IsIso φ] (j : Fin m) :
    shiftInvComp z m φ j.succ = z ◁ incl z m j.castSucc :=
  Fin.cases_succ (motive := fun i => (tensorPow z i ⟶ z ⊗ obj z m)) j

/-- The inverse of the shift, when `φ` is an isomorphism. -/
noncomputable def shiftInv [IsIso φ] : obj z m ⟶ z ⊗ obj z m :=
  ∑ i, proj z m i ≫ shiftInvComp z m φ i

omit [MonoidalPreadditive C] in
theorem incl_shiftInv [IsIso φ] (i : Fin (m + 1)) :
    incl z m i ≫ shiftInv z m φ = shiftInvComp z m φ i := by
  rw [shiftInv, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [incl_proj_self_assoc]
  · intro j _ hj
    rw [incl_proj_ne_assoc z m (Ne.symm hj), zero_comp]
  · intro h
    exact absurd (Finset.mem_univ i) h

omit [MonoidalPreadditive C] in
theorem unit_shiftInv [IsIso φ] :
    unit z m ≫ shiftInv z m φ = inv φ ≫ z ◁ incl z m (Fin.last m) :=
  (incl_shiftInv z m φ 0).trans (shiftInvComp_zero z m φ)

theorem shift_shiftInv [IsIso φ] : shift z m φ ≫ shiftInv z m φ = 𝟙 (z ⊗ obj z m) := by
  refine hom_ext_whiskerLeft z m fun i => ?_
  rw [← Category.assoc, whiskerLeft_incl_shift, Category.comp_id]
  induction i using Fin.lastCases with
  | last =>
    rw [shiftComp_last]
    change (φ ≫ unit z m) ≫ shiftInv z m φ = z ◁ incl z m (Fin.last m)
    rw [Category.assoc, unit_shiftInv]
    exact IsIso.hom_inv_id_assoc φ _
  | cast i =>
    rw [shiftComp_castSucc]
    exact (incl_shiftInv z m φ i.succ).trans (shiftInvComp_succ z m φ i)

theorem shiftInv_shift [IsIso φ] : shiftInv z m φ ≫ shift z m φ = 𝟙 (obj z m) := by
  refine hom_ext_incl z m fun i => ?_
  rw [← Category.assoc, incl_shiftInv, Category.comp_id]
  induction i using Fin.cases with
  | zero =>
    have h : z ◁ incl z m (Fin.last m) ≫ shift z m φ = φ ≫ unit z m := by
      rw [whiskerLeft_incl_shift, shiftComp_last]
    have h2 : (inv φ ≫ z ◁ incl z m (Fin.last m)) ≫ shift z m φ = unit z m :=
      (Category.assoc _ _ _).trans
        ((congrArg (inv φ ≫ ·) h).trans (IsIso.inv_hom_id_assoc φ _))
    exact (congrArg (· ≫ shift z m φ) (shiftInvComp_zero z m φ)).trans h2
  | succ j =>
    rw [shiftInvComp_succ]
    change z ◁ incl z m j.castSucc ≫ shift z m φ = incl z m j.succ
    rw [whiskerLeft_incl_shift, shiftComp_castSucc]

instance isIso_shift [IsIso φ] : IsIso (shift z m φ) :=
  ⟨shiftInv z m φ, shift_shiftInv z m φ, shiftInv_shift z m φ⟩

end ShiftInv

section Twist

/-- Right multiplication by the generator. -/
noncomputable def rmul : obj z m ⊗ z ⟶ obj z m := obj z m ◁ gen z m φ ≫ mul z m φ

variable (hφ : φ ▷ z ≫ (λ_ z).hom = (tensorPowShift z (m + 1)).hom ≫ z ◁ φ ≫ (ρ_ z).hom)

include hφ in
/-- The product `a (x b)` is `(a x) b`. -/
@[reassoc]
theorem whiskerLeft_shift_mul :
    obj z m ◁ shift z m φ ≫ mul z m φ =
      (α_ (obj z m) z (obj z m)).inv ≫ rmul z m φ ▷ obj z m ≫ mul z m φ := by
  rw [rmul, comp_whiskerRight, Category.assoc, mul_assoc z m φ hφ,
    ← associator_inv_naturality_middle_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, gen_whiskerRight_mul z m φ hφ]

include hφ in
/-- The product `a (b x)` is `(a b) x`. -/
theorem whiskerLeft_rmul_mul :
    obj z m ◁ rmul z m φ ≫ mul z m φ =
      (α_ (obj z m) (obj z m) z).inv ≫ mul z m φ ▷ z ≫ rmul z m φ := by
  rw [rmul, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc,
    mul_assoc z m φ hφ, ← associator_inv_naturality_right_assoc, Iso.inv_hom_id_assoc]

include hφ in
/-- Right multiplication by the next power of the generator. -/
theorem whiskerLeft_pow_succ_mul (n : ℕ) :
    obj z m ◁ pow z m φ (n + 1) ≫ mul z m φ =
      (α_ (obj z m) z (tensorPow z n)).inv ≫ rmul z m φ ▷ tensorPow z n ≫
        obj z m ◁ pow z m φ n ≫ mul z m φ := by
  change obj z m ◁ (z ◁ pow z m φ n ≫ shift z m φ) ≫ mul z m φ = _
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_shift_mul z m φ hφ,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc]

/-- The twist of `A ⊗ A`: `a ⊗ b ↦ a x ⊗ x⁻¹ b`. -/
noncomputable def twist [IsIso φ] : obj z m ⊗ obj z m ⟶ obj z m ⊗ obj z m :=
  obj z m ◁ inv (shift z m φ) ≫ (α_ (obj z m) z (obj z m)).inv ≫ rmul z m φ ▷ obj z m

@[reassoc]
theorem whiskerLeft_shift_twist [IsIso φ] :
    obj z m ◁ shift z m φ ≫ twist z m φ =
      (α_ (obj z m) z (obj z m)).inv ≫ rmul z m φ ▷ obj z m := by
  rw [twist, ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

include hφ in
@[reassoc]
theorem twist_mul [IsIso φ] : twist z m φ ≫ mul z m φ = mul z m φ := by
  rw [twist, Category.assoc, Category.assoc, ← whiskerLeft_shift_mul z m φ hφ,
    ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The iterates of the twist. -/
noncomputable def twistPow [IsIso φ] : ℕ → (obj z m ⊗ obj z m ⟶ obj z m ⊗ obj z m)
  | 0 => 𝟙 _
  | n + 1 => twist z m φ ≫ twistPow n

include hφ in
theorem twistPow_mul [IsIso φ] (n : ℕ) : twistPow z m φ n ≫ mul z m φ = mul z m φ := by
  induction n with
  | zero => exact Category.id_comp _
  | succ n ih =>
    change (twist z m φ ≫ twistPow z m φ n) ≫ mul z m φ = _
    rw [Category.assoc, ih, twist_mul z m φ hφ]

include hφ in
/-- The `n`-th iterate of the twist is `a ⊗ b ↦ a x^n ⊗ x^{-n} b`. -/
theorem whiskerLeft_act_twistPow [IsIso φ] (n : ℕ) :
    obj z m ◁ act (shift z m φ) n ≫ twistPow z m φ n =
      (α_ (obj z m) (tensorPow z n) (obj z m)).inv ≫
        (obj z m ◁ pow z m φ n ≫ mul z m φ) ▷ obj z m := by
  induction n with
  | zero =>
    change obj z m ◁ (λ_ (obj z m)).hom ≫ 𝟙 _ = (α_ (obj z m) (𝟙_ C) (obj z m)).inv ≫
      (obj z m ◁ unit z m ≫ mul z m φ) ▷ obj z m
    rw [whiskerLeft_unit_mul, Category.comp_id, triangle_assoc_comp_right]
  | succ n ih =>
    change obj z m ◁ ((α_ z (tensorPow z n) (obj z m)).hom ≫ z ◁ act (shift z m φ) n ≫
        shift z m φ) ≫ twist z m φ ≫ twistPow z m φ n =
      (α_ (obj z m) (z ⊗ tensorPow z n) (obj z m)).inv ≫
        (obj z m ◁ pow z m φ (n + 1) ≫ mul z m φ) ▷ obj z m
    rw [whiskerLeft_pow_succ_mul z m φ hφ]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [whiskerLeft_shift_twist_assoc, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc, ih]
    monoidal

include hφ in
/-- The twist has order dividing `m + 1`. -/
theorem twistPow_last [IsIso φ] : twistPow z m φ (m + 1) = 𝟙 _ := by
  have h := whiskerLeft_act_twistPow z m φ hφ (m + 1)
  have h1 : obj z m ◁ pow z m φ (m + 1) ≫ mul z m φ = obj z m ◁ φ ≫ (ρ_ (obj z m)).hom := by
    rw [pow_last, MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_unit_mul]
  rw [act_shift_last z m φ hφ, h1] at h
  have h2 : (α_ (obj z m) (tensorPow z (m + 1)) (obj z m)).inv ≫
      (obj z m ◁ φ ≫ (ρ_ (obj z m)).hom) ▷ obj z m =
      obj z m ◁ (φ ▷ obj z m ≫ (λ_ (obj z m)).hom) := by
    monoidal
  rw [h2] at h
  exact (cancel_epi (obj z m ◁ (φ ▷ obj z m ≫ (λ_ (obj z m)).hom))).1
    (h.trans (Category.comp_id _).symm)

include hφ in
/-- The twist commutes with multiplication on the left of the first factor. -/
theorem whiskerLeft_twist_comm [IsIso φ] :
    obj z m ◁ twist z m φ ≫ (α_ (obj z m) (obj z m) (obj z m)).inv ≫ mul z m φ ▷ obj z m =
      ((α_ (obj z m) (obj z m) (obj z m)).inv ≫ mul z m φ ▷ obj z m) ≫ twist z m φ := by
  have h1 : obj z m ◁ (rmul z m φ ▷ obj z m) ≫ (α_ (obj z m) (obj z m) (obj z m)).inv ≫
      mul z m φ ▷ obj z m = (α_ (obj z m) (obj z m ⊗ z) (obj z m)).inv ≫
        ((α_ (obj z m) (obj z m) z).inv ≫ mul z m φ ▷ z ≫ rmul z m φ) ▷ obj z m := by
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight,
      whiskerLeft_rmul_mul z m φ hφ]
  have h2 : mul z m φ ▷ obj z m ≫ obj z m ◁ inv (shift z m φ) =
      (obj z m ⊗ obj z m) ◁ inv (shift z m φ) ≫ mul z m φ ▷ (z ⊗ obj z m) :=
    (whisker_exchange _ _).symm
  rw [twist]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h1, reassoc_of% h2]
  monoidal

include hφ in
/-- The inverse of the shift commutes with multiplication on the right. -/
theorem mul_inv_shift [IsIso φ] :
    mul z m φ ≫ inv (shift z m φ) =
      inv (shift z m φ) ▷ obj z m ≫ (α_ z (obj z m) (obj z m)).hom ≫ z ◁ mul z m φ := by
  rw [IsIso.comp_inv_eq, Category.assoc, Category.assoc, ← shift_whiskerRight_mul z m φ hφ,
    ← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]

include hφ in
/-- The twist commutes with multiplication on the right of the second factor. -/
theorem whiskerRight_twist_comm [IsIso φ] :
    twist z m φ ▷ obj z m ≫ (α_ (obj z m) (obj z m) (obj z m)).hom ≫ obj z m ◁ mul z m φ =
      ((α_ (obj z m) (obj z m) (obj z m)).hom ≫ obj z m ◁ mul z m φ) ≫ twist z m φ := by
  have h1 : (rmul z m φ ▷ obj z m) ▷ obj z m ≫ (α_ (obj z m) (obj z m) (obj z m)).hom ≫
      obj z m ◁ mul z m φ = (α_ (obj z m ⊗ z) (obj z m) (obj z m)).hom ≫
        (obj z m ⊗ z) ◁ mul z m φ ≫ rmul z m φ ▷ obj z m := by
    rw [associator_naturality_left_assoc, whisker_exchange]
  have h2 : obj z m ◁ mul z m φ ≫ obj z m ◁ inv (shift z m φ) =
      obj z m ◁ (inv (shift z m φ) ▷ obj z m ≫ (α_ z (obj z m) (obj z m)).hom ≫
        z ◁ mul z m φ) := by
    rw [← MonoidalCategory.whiskerLeft_comp, mul_inv_shift z m φ hφ]
  rw [twist]
  simp only [comp_whiskerRight, Category.assoc]
  rw [h1, reassoc_of% h2]
  monoidal

end Twist

section Average

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]
  (hφ : φ ▷ z ≫ (λ_ z).hom = (tensorPowShift z (m + 1)).hom ≫ z ◁ φ ≫ (ρ_ z).hom)

/-- The average of the iterates of the twist: `a ⊗ b ↦ (m+1)⁻¹ ∑ i, a x^i ⊗ x^{-i} b`. -/
noncomputable def avg [IsIso φ] : obj z m ⊗ obj z m ⟶ obj z m ⊗ obj z m :=
  ((m + 1 : ℕ) : k)⁻¹ • ∑ i ∈ Finset.range (m + 1), twistPow z m φ i

omit [MonoidalLinear k C] in
include hφ in
theorem twist_avg [IsIso φ] : twist z m φ ≫ avg z m φ k = avg z m φ k := by
  have h1 : ∑ i ∈ Finset.range (m + 1), twist z m φ ≫ twistPow z m φ i =
      ∑ i ∈ Finset.range m, twistPow z m φ (i + 1) + twistPow z m φ (m + 1) :=
    Finset.sum_range_succ (fun i => twistPow z m φ (i + 1)) m
  have h2 : ∑ i ∈ Finset.range (m + 1), twistPow z m φ i =
      ∑ i ∈ Finset.range m, twistPow z m φ (i + 1) + 𝟙 _ :=
    Finset.sum_range_succ' (fun i => twistPow z m φ i) m
  rw [avg, Linear.comp_smul, Preadditive.comp_sum, h1, twistPow_last z m φ hφ, ← h2]

omit [MonoidalLinear k C] in
include hφ in
theorem avg_mul [IsIso φ] (hl : ((m + 1 : ℕ) : k) ≠ 0) :
    avg z m φ k ≫ mul z m φ = mul z m φ := by
  rw [avg, Linear.smul_comp, Preadditive.sum_comp,
    Finset.sum_congr rfl (fun i _ => twistPow_mul z m φ hφ i), Finset.sum_const,
    Finset.card_range, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hl, one_smul]

omit [MonoidalLinear k C] in
/-- A morphism that the twist commutes with, the twist being transported by an operation `G`
on endomorphisms which respects identities, composition, sums and scalars, commutes with the
average. -/
theorem avg_comm [IsIso φ] {Y : C}
    (G : (obj z m ⊗ obj z m ⟶ obj z m ⊗ obj z m) → (Y ⟶ Y)) (X : Y ⟶ obj z m ⊗ obj z m)
    (hid : G (𝟙 _) = 𝟙 _) (hcomp : ∀ f g, G (f ≫ g) = G f ≫ G g)
    (hsum : ∀ (s : Finset ℕ) (f : ℕ → (obj z m ⊗ obj z m ⟶ obj z m ⊗ obj z m)),
      G (∑ i ∈ s, f i) = ∑ i ∈ s, G (f i))
    (hsmul : ∀ (c : k) f, G (c • f) = c • G f)
    (h : G (twist z m φ) ≫ X = X ≫ twist z m φ) :
    G (avg z m φ k) ≫ X = X ≫ avg z m φ k := by
  have key : ∀ n : ℕ, G (twistPow z m φ n) ≫ X = X ≫ twistPow z m φ n := by
    intro n
    induction n with
    | zero =>
      change G (𝟙 _) ≫ X = X ≫ 𝟙 _
      rw [hid, Category.id_comp, Category.comp_id]
    | succ n ih =>
      change G (twist z m φ ≫ twistPow z m φ n) ≫ X = X ≫ twist z m φ ≫ twistPow z m φ n
      rw [hcomp, Category.assoc, ih, reassoc_of% h]
  rw [avg, hsmul, hsum, Linear.smul_comp, Preadditive.sum_comp, Linear.comp_smul,
    Preadditive.comp_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => key i)

/-- The section of the multiplication: `a ↦ (m+1)⁻¹ ∑ i, a x^i ⊗ x^{-i}`. -/
noncomputable def sec [IsIso φ] : obj z m ⟶ obj z m ⊗ obj z m :=
  (ρ_ (obj z m)).inv ≫ obj z m ◁ unit z m ≫ avg z m φ k

omit [MonoidalLinear k C] in
include hφ in
theorem sec_mul [IsIso φ] (hl : ((m + 1 : ℕ) : k) ≠ 0) :
    sec z m φ k ≫ mul z m φ = 𝟙 (obj z m) := by
  rw [sec, Category.assoc, Category.assoc, avg_mul z m φ k hφ hl, whiskerLeft_unit_mul,
    Iso.inv_hom_id]

include hφ in
/-- The section commutes with multiplication on the left. -/
theorem whiskerLeft_sec [IsIso φ] :
    obj z m ◁ sec z m φ k ≫ (α_ (obj z m) (obj z m) (obj z m)).inv ≫ mul z m φ ▷ obj z m =
      mul z m φ ≫ sec z m φ k := by
  have h := avg_comm z m φ k (fun f => obj z m ◁ f)
    ((α_ (obj z m) (obj z m) (obj z m)).inv ≫ mul z m φ ▷ obj z m)
    (MonoidalCategory.whiskerLeft_id _ _) (fun f g => MonoidalCategory.whiskerLeft_comp _ f g)
    (fun s f => whiskerLeft_sum _ s f) (fun c f => MonoidalLinear.whiskerLeft_smul _ c f)
    (by simpa only [Category.assoc] using whiskerLeft_twist_comm z m φ hφ)
  rw [sec]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at h ⊢
  rw [h, associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  monoidal

omit [MonoidalLinear k C] in
include hφ in
theorem whiskerLeft_shift_avg [IsIso φ] :
    obj z m ◁ shift z m φ ≫ avg z m φ k =
      (α_ (obj z m) z (obj z m)).inv ≫ rmul z m φ ▷ obj z m ≫ avg z m φ k := by
  have h : obj z m ◁ shift z m φ ≫ avg z m φ k =
      obj z m ◁ shift z m φ ≫ twist z m φ ≫ avg z m φ k := by
    rw [twist_avg z m φ k hφ]
  rw [h, whiskerLeft_shift_twist_assoc]

omit [MonoidalLinear k C] in
include hφ in
theorem whiskerLeft_pow_mul_sec [IsIso φ] (n : ℕ) :
    obj z m ◁ pow z m φ n ≫ mul z m φ ≫ sec z m φ k = obj z m ◁ pow z m φ n ≫ avg z m φ k := by
  induction n with
  | zero =>
    change obj z m ◁ unit z m ≫ mul z m φ ≫ sec z m φ k = obj z m ◁ unit z m ≫ avg z m φ k
    rw [← Category.assoc, whiskerLeft_unit_mul, sec, Iso.hom_inv_id_assoc]
  | succ n ih =>
    have h1 : obj z m ◁ pow z m φ (n + 1) ≫ mul z m φ ≫ sec z m φ k =
        (α_ (obj z m) z (tensorPow z n)).inv ≫ rmul z m φ ▷ tensorPow z n ≫
          obj z m ◁ pow z m φ n ≫ mul z m φ ≫ sec z m φ k := by
      change obj z m ◁ (z ◁ pow z m φ n ≫ shift z m φ) ≫ mul z m φ ≫ sec z m φ k = _
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        whiskerLeft_shift_mul_assoc z m φ hφ, associator_inv_naturality_right_assoc,
        whisker_exchange_assoc]
    have h2 : obj z m ◁ pow z m φ (n + 1) ≫ avg z m φ k =
        (α_ (obj z m) z (tensorPow z n)).inv ≫ rmul z m φ ▷ tensorPow z n ≫
          obj z m ◁ pow z m φ n ≫ avg z m φ k := by
      change obj z m ◁ (z ◁ pow z m φ n ≫ shift z m φ) ≫ avg z m φ k = _
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        whiskerLeft_shift_avg z m φ k hφ, associator_inv_naturality_right_assoc,
        whisker_exchange_assoc]
    rw [h1, h2, ih]

omit [MonoidalLinear k C] in
include hφ in
/-- Multiplying and then applying the section is the average of the iterates of the twist. -/
theorem mul_sec [IsIso φ] : mul z m φ ≫ sec z m φ k = avg z m φ k := by
  refine hom_ext_whiskerLeft z m fun i => ?_
  rw [← pow_val z m φ i]
  exact whiskerLeft_pow_mul_sec z m φ k hφ i

include hφ in
/-- The section commutes with multiplication on the right. -/
theorem whiskerRight_sec [IsIso φ] :
    sec z m φ k ▷ obj z m ≫ (α_ (obj z m) (obj z m) (obj z m)).hom ≫ obj z m ◁ mul z m φ =
      mul z m φ ≫ sec z m φ k := by
  have h := avg_comm z m φ k (fun f => f ▷ obj z m)
    ((α_ (obj z m) (obj z m) (obj z m)).hom ≫ obj z m ◁ mul z m φ)
    (id_whiskerRight _ _) (fun f g => comp_whiskerRight f g _)
    (fun s f => sum_whiskerRight s f _) (fun c f => MonoidalLinear.smul_whiskerRight c f _)
    (by simpa only [Category.assoc] using whiskerRight_twist_comm z m φ hφ)
  rw [mul_sec z m φ k hφ, sec]
  simp only [comp_whiskerRight, Category.assoc] at h ⊢
  rw [h, associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    unit_whiskerRight_mul, triangle_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]

include hφ in
/-- The cyclic algebra of a central isomorphism `φ : z^{⊗(m+1)} ≅ 𝟙` is separable, when
`m + 1` is invertible in the ground field. -/
theorem isSeparableAlgebra [IsIso φ] (hl : ((m + 1 : ℕ) : k) ≠ 0) :
    IsSeparableAlgebra (mon z m φ hφ).X :=
  ⟨sec z m φ k, sec_mul z m φ k hφ hl, whiskerLeft_sec z m φ k hφ,
    whiskerRight_sec z m φ k hφ⟩

end Average

end CyclicAlgebra

end TensorCat
