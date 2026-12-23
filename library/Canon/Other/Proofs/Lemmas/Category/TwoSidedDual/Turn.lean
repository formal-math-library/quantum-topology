import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Lemmas.Category.TwoSidedDual.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Trace

/-!
# The turn operator on morphisms between balanced objects

Turning is linear. Between a balanced simple object of non-zero loop and a balanced object in a
semisimple category it is an involution, so its trace is an integer. The loop of a balanced
object is the sum, over a decomposition into simple objects, of their loops times these traces.
-/

open CategoryTheory MonoidalCategory ExactPairing Module

namespace Canon.TwoSidedDual

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

variable {V V' U U' : C} [ExactPairing V V'] [ExactPairing V' V] [ExactPairing U U']
  [ExactPairing U' U]

variable (k V' U') in
/-- Turning, as a linear map. -/
def turnHom : (V ⟶ U) →ₗ[k] (V ⟶ U) where
  toFun := turn (V' := V') (U' := U')
  map_add' f g := by
    simp [turn, ofRightMate, untranspose, leftMate, leftAdjointMate]
  map_smul' c f := by
    simp [turn, ofRightMate, untranspose, leftMate, leftAdjointMate]

@[simp]
theorem turnHom_apply (f : V ⟶ U) : turnHom k V' U' f = turn (V' := V') (U' := U') f :=
  rfl

variable (k) [HasScalarEnd_o k (𝟙_ C)]

variable (V') in
/-- The scalar of a loop. -/
noncomputable def loopScalar (m : V ⟶ V) : k :=
  endScalar k (loopLeft V' m)

theorem loopScalar_smul (c : k) (m : V ⟶ V) :
    loopScalar k V' (c • m) = c * loopScalar k V' m := by
  simp [loopScalar, loopLeft]

theorem loopScalar_sum {α : Type*} [Fintype α] (m : α → (V ⟶ V)) :
    loopScalar k V' (∑ x, m x) = ∑ x, loopScalar k V' (m x) := by
  let L : (V ⟶ V) →ₗ[k] k :=
    { toFun := loopScalar k V'
      map_add' := fun a b => by simp [loopScalar, loopLeft]
      map_smul' := fun c a => loopScalar_smul k c a }
  exact map_sum L m Finset.univ

theorem loopScalar_eq_mul [HasScalarEnd_o k V] (m : V ⟶ V) :
    loopScalar k V' m = endScalar k m * loopScalar k V' (𝟙 V) := by
  rw [← loopScalar_smul, endScalar_smul_id]

omit [HasScalarEnd_o k (𝟙_ C)] in
/-- An object with scalar endomorphisms is balanced as soon as its two loops agree at the
identity. -/
theorem isBalanced_of_hasScalarEnd [HasScalarEnd_o k V]
    (h : loopLeft V' (𝟙 V) = loopRight V' (𝟙 V)) : IsBalanced V V' := fun m => by
  rw [← endScalar_smul_id (k := k) m]
  simp only [loopLeft, loopRight, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  exact congrArg (endScalar k m • ·) h

/-- The loop of a tensor product is the product of the loops. -/
theorem loopScalar_tensor_id :
    loopScalar k (U' ⊗ V') (𝟙 (V ⊗ U)) = loopScalar k V' (𝟙 V) * loopScalar k U' (𝟙 U) := by
  have h : closeRight U' (𝟙 (V ⊗ U)) = loopScalar k U' (𝟙 U) • 𝟙 V := by
    calc
      _ = (ρ_ V).inv ≫ V ◁ loopLeft U' (𝟙 U) ≫ (ρ_ V).hom := by
        dsimp only [closeRight, loopLeft]; monoidal
      _ = _ := by
        conv_lhs => rw [← endScalar_smul_id (k := k) (loopLeft U' (𝟙 U))]
        unfold loopScalar
        generalize endScalar k (loopLeft U' (𝟙 U)) = c
        simp
  rw [loopScalar, loopLeft_tensor, h, ← loopScalar, loopScalar_smul, mul_comm]

variable (hV : IsBalanced V V') (hU : IsBalanced U U')
include hV hU

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- In a balanced situation a morphism moves once around a loop as its turn. -/
theorem loopScalar_comp (f : V ⟶ U) (g : U ⟶ V) :
    loopScalar k V' (f ≫ g) = loopScalar k U' (g ≫ turn (V' := V') (U' := U') f) := by
  rw [loopScalar, loopScalar, hV, hU, loopRight_comp V' U']

omit hV hU [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem loopScalar_turn_comp (f : V ⟶ U) (g : U ⟶ V) :
    loopScalar k V' (turn (V' := V') (U' := U') f ≫ g) = loopScalar k U' (g ≫ f) := by
  rw [loopScalar, loopScalar, loopLeft_turn_comp V' U']

/-- Turning twice changes nothing, when morphisms out of `V` are detected by `U ⟶ V`. -/
theorem turn_turn [HasScalarEnd_o k V] (hd : loopScalar k V' (𝟙 V) ≠ 0)
    (hdet : ∀ h : V ⟶ U, (∀ g : U ⟶ V, h ≫ g = 0) → h = 0) (f : V ⟶ U) :
    turn (V' := V') (U' := U') (turn (V' := V') (U' := U') f) = f := by
  refine sub_eq_zero.1 (hdet _ fun g => ?_)
  rw [Preadditive.sub_comp, sub_eq_zero]
  have h : endScalar k (turn (V' := V') (U' := U') (turn (V' := V') (U' := U') f) ≫ g) =
      endScalar k (f ≫ g) := by
    refine mul_right_cancel₀ hd ?_
    rw [← loopScalar_eq_mul, ← loopScalar_eq_mul, loopScalar_turn_comp,
      loopScalar_comp k hV hU]
  rw [← endScalar_smul_id (k := k) (turn (V' := V') (U' := U')
    (turn (V' := V') (U' := U') f) ≫ g), h, endScalar_smul_id]

omit [HasScalarEnd_o k (𝟙_ C)] hV hU in
/-- The trace of turning, through a decomposition of the target into objects with scalar
endomorphisms and no morphisms between distinct ones. -/
theorem trace_turn_into {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (X : ι → C) (horth : ∀ i j, i ≠ j → ∀ h : X i ⟶ X j, h = 0)
    [∀ i, HasScalarEnd_o k (X i)] (π : ∀ i, α i → (U ⟶ X i)) (ι' : ∀ i, α i → (X i ⟶ U))
    (htot : ∑ i, ∑ a, π i a ≫ ι' i a = 𝟙 U) (i : ι) {X' : C} [ExactPairing (X i) X']
    [ExactPairing X' (X i)] [Module.Finite k (X i ⟶ U)] :
    LinearMap.trace k (X i ⟶ U) (turnHom k X' U') =
      ∑ a, endScalar k (turn (V' := X') (U' := U') (ι' i a) ≫ π i a) := by
  let φ : α i → (X i ⟶ U) →ₗ[k] k := fun a =>
    { toFun := fun f => endScalar k (turn (V' := X') (U' := U') f ≫ π i a)
      map_add' := fun f g => by
        rw [← turnHom_apply (k := k), map_add, Preadditive.add_comp, endScalar_add]
        rfl
      map_smul' := fun c f => by
        rw [← turnHom_apply (k := k), map_smul, Linear.smul_comp, endScalar_smul]
        rfl }
  have hT : turnHom k X' U' = ∑ a, (φ a).smulRight (ι' i a) := by
    refine LinearMap.ext fun f => ?_
    rw [LinearMap.sum_apply, turnHom_apply]
    conv_lhs => rw [← Category.comp_id (turn (V' := X') (U' := U') f), ← htot]
    rw [Preadditive.comp_sum, Finset.sum_eq_single i
      (fun j _ hj => by
        rw [Preadditive.comp_sum]
        exact Finset.sum_eq_zero fun a _ => by
          rw [← Category.assoc, horth i j (Ne.symm hj) (_ ≫ π j a), Limits.zero_comp])
      (fun h => absurd (Finset.mem_univ i) h), Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Category.assoc, ← endScalar_smul_id (k := k) (turn (V' := X') (U' := U') f ≫ π i a),
      Linear.smul_comp, Category.id_comp]
    simp [φ]
  rw [hT, map_sum]
  exact Finset.sum_congr rfl fun a _ => LinearMap.trace_smulRight _ _

omit [HasScalarEnd_o k (𝟙_ C)] hV hU in
/-- The trace of turning, through a decomposition of the source. -/
theorem trace_turn_out {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (X : ι → C) (horth : ∀ i j, i ≠ j → ∀ h : X i ⟶ X j, h = 0)
    [∀ i, HasScalarEnd_o k (X i)] (π : ∀ i, α i → (U ⟶ X i)) (ι' : ∀ i, α i → (X i ⟶ U))
    (htot : ∑ i, ∑ a, π i a ≫ ι' i a = 𝟙 U) (i : ι) {X' : C} [ExactPairing (X i) X']
    [ExactPairing X' (X i)] [Module.Finite k (U ⟶ X i)] :
    LinearMap.trace k (U ⟶ X i) (turnHom k U' X') =
      ∑ a, endScalar k (ι' i a ≫ turn (V' := U') (U' := X') (π i a)) := by
  let φ : α i → (U ⟶ X i) →ₗ[k] k := fun a =>
    { toFun := fun f => endScalar k (ι' i a ≫ turn (V' := U') (U' := X') f)
      map_add' := fun f g => by
        rw [← turnHom_apply (k := k), map_add, Preadditive.comp_add, endScalar_add]
        rfl
      map_smul' := fun c f => by
        rw [← turnHom_apply (k := k), map_smul, Linear.comp_smul, endScalar_smul]
        rfl }
  have hT : turnHom k U' X' = ∑ a, (φ a).smulRight (π i a) := by
    refine LinearMap.ext fun f => ?_
    rw [LinearMap.sum_apply, turnHom_apply]
    conv_lhs => rw [← Category.id_comp (turn (V' := U') (U' := X') f), ← htot]
    rw [Preadditive.sum_comp, Finset.sum_eq_single i
      (fun j _ hj => by
        rw [Preadditive.sum_comp]
        exact Finset.sum_eq_zero fun a _ => by
          rw [Category.assoc, horth j i hj (ι' j a ≫ _), Limits.comp_zero])
      (fun h => absurd (Finset.mem_univ i) h), Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Category.assoc, ← endScalar_smul_id (k := k) (ι' i a ≫ turn (V' := U') (U' := X') f),
      Linear.comp_smul, Category.comp_id]
    simp [φ]
  rw [hT, map_sum]
  exact Finset.sum_congr rfl fun a _ => LinearMap.trace_smulRight _ _

omit hV hU in
/-- The loop of a balanced object is the sum, over a decomposition into objects with scalar
endomorphisms, of their loops times the traces of turning on the morphisms from them. -/
theorem loopScalar_id_eq_sum_into {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (X X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
    [∀ i, ExactPairing (X' i) (X i)] (horth : ∀ i j, i ≠ j → ∀ h : X i ⟶ X j, h = 0)
    [∀ i, HasScalarEnd_o k (X i)] [∀ i, Module.Finite k (X i ⟶ U)]
    (π : ∀ i, α i → (U ⟶ X i)) (ι' : ∀ i, α i → (X i ⟶ U))
    (htot : ∑ i, ∑ a, π i a ≫ ι' i a = 𝟙 U) :
    loopScalar k U' (𝟙 U) = ∑ i, LinearMap.trace k (X i ⟶ U) (turnHom k (X' i) U') *
      loopScalar k (X' i) (𝟙 (X i)) := by
  rw [← htot, loopScalar_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [loopScalar_sum, trace_turn_into k X horth π ι' htot i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by
    rw [← loopScalar_turn_comp (V' := X' i) k, ← loopScalar_eq_mul]

omit hV in
/-- The same, with the traces taken on the morphisms to the summands. -/
theorem loopScalar_id_eq_sum_out {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (X X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
    [∀ i, ExactPairing (X' i) (X i)] (hX : ∀ i, IsBalanced (X i) (X' i))
    (horth : ∀ i j, i ≠ j → ∀ h : X i ⟶ X j, h = 0)
    [∀ i, HasScalarEnd_o k (X i)] [∀ i, Module.Finite k (U ⟶ X i)]
    (π : ∀ i, α i → (U ⟶ X i)) (ι' : ∀ i, α i → (X i ⟶ U))
    (htot : ∑ i, ∑ a, π i a ≫ ι' i a = 𝟙 U) :
    loopScalar k U' (𝟙 U) = ∑ i, LinearMap.trace k (U ⟶ X i) (turnHom k U' (X' i)) *
      loopScalar k (X' i) (𝟙 (X i)) := by
  rw [← htot, loopScalar_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [loopScalar_sum, trace_turn_out k X horth π ι' htot i, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by
    rw [loopScalar_comp k hU (hX i), ← loopScalar_eq_mul]

end Canon.TwoSidedDual

namespace Canon

universe w v

/-- The trace of a linear involution is an integer of the parity of the dimension. -/
theorem exists_trace_eq_of_involutive {k : Type w} [Field k] [CharZero k] {M : Type v}
    [AddCommGroup M] [Module k M] [Module.Finite k M] (T : M →ₗ[k] M) (hT : ∀ x, T (T x) = x) :
    ∃ r : ℕ, LinearMap.trace k M T = ((2 * (r : ℤ) - Module.finrank k M : ℤ) : k) := by
  let P : M →ₗ[k] M := (2 : k)⁻¹ • (LinearMap.id + T)
  have hP : LinearMap.IsProj (LinearMap.range P) P := by
    refine ⟨fun x => LinearMap.mem_range_self P x, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h2 : T (P x) = P x := by
      simp [P, hT, add_comm]
    show P (P x) = P x
    conv_lhs => simp only [P, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]
    rw [show T ((2 : k)⁻¹ • (x + T x)) = (2 : k)⁻¹ • (x + T x) from h2, ← two_smul k
      ((2 : k)⁻¹ • (x + T x)), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rfl
  refine ⟨Module.finrank k (LinearMap.range P), ?_⟩
  have h := hP.trace
  rw [show LinearMap.trace k M P =
    (2 : k)⁻¹ * (Module.finrank k M + LinearMap.trace k M T) by
      simp [P, map_add, LinearMap.trace_id, mul_add]] at h
  push_cast
  rw [← h]
  field_simp
  ring

end Canon
