import Canon.Lemmas.OblomkovRozansky.ExteriorDerivation
import Canon.Lemmas.StatementNotions.CommutingPairs.Basic
import Canon.Lemmas.StatementNotions.CommutingPairs.Twisted

/-!
# Forms with values in the Lie algebra

The differential of the forms on a flag variety extends to forms with values in the Lie algebra. The
differential of the Koszul variables moves a constant form `a` to a closed form with values in the
subalgebra `B`, if `a` is invariant.

## Main definitions and results

* `StatementNotions.CommutingPairs.coordinate`: the value of a linear form on a form.
* `StatementNotions.CommutingPairs.TriangularBasis.twist`: the differential.
* `StatementNotions.CommutingPairs.TriangularBasis.borelPart`: the form with values in `B`.
* `StatementNotions.CommutingPairs.twist_borelPart`: it is closed.
-/

open TensorProduct

noncomputable section

namespace StatementNotions.CommutingPairs

open OblomkovRozansky

variable {K L Q : Type*} [Field K] [LieRing L] [LieAlgebra K L] [CommRing Q] [Algebra K Q] {n : ℕ}

section OddVar

variable (p : Fin 3) (i : Fin n)

theorem oddVar_mul (u : Forms K Q n) :
    oddVar K Q p i * u = parity K Q n u * oddVar K Q p i := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v h h' => rw [mul_add, h, h', map_add, add_mul]
  | tmul x q => simp [oddVar, parity, ExteriorDerivation.ι_mul]

theorem parity_oddVar : parity K Q n (oddVar K Q p i) = -oddVar K Q p i :=
  (congrArg (· ⊗ₜ[K] (1 : Q)) (CliffordAlgebra.involute_ι _)).trans (neg_tmul _ _)

end OddVar

section Coordinate

variable {A M : Type*} [AddCommGroup A] [Module K A] [AddCommGroup M] [Module K M]
  (ξ : Module.Dual K M)

/-- The value of a linear form on an element of a module with coefficients in another module. -/
def coordinate : A ⊗[K] M →ₗ[K] A :=
  TensorProduct.rid K A ∘ₗ ξ.lTensor A

@[simp]
theorem coordinate_tmul (u : A) (x : M) : coordinate ξ (u ⊗ₜ x) = ξ x • u := by
  simp [coordinate]

variable (K Q n) in
/-- The inclusion of the coefficients into the forms. -/
def coeff : Q →ₗ[K] Forms K Q n :=
  TensorProduct.mk K _ Q 1

@[simp]
theorem coeff_apply (q : Q) : coeff K Q n q = 1 ⊗ₜ q :=
  rfl

theorem coordinate_coeff (a : Q ⊗[K] M) :
    coordinate ξ ((coeff K Q n).rTensor M a) = 1 ⊗ₜ coordinate ξ a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b h h' => simp only [map_add, h, h', tmul_add]
  | tmul q x => simp

theorem value_eq_coordinate (ξ : Module.Dual K L) (a : Q ⊗[K] L) : value ξ a = coordinate ξ a :=
  rfl

end Coordinate

namespace TriangularBasis

variable (T : TriangularBasis K L n)

section Proj

variable {A : Type*} [AddCommGroup A] [Module K A]

theorem ξ_proj (i : Fin n) (x : L) : T.ξ i (T.proj x) = 0 := by
  simp [proj, T.ξ_e]

theorem lTensor_proj (X : A ⊗[K] L) :
    T.proj.lTensor A X = X - ∑ i, coordinate (T.ξ i) X ⊗ₜ T.e i := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y h h' =>
    simp only [map_add, h, h', add_tmul, Finset.sum_add_distrib]
    abel
  | tmul u x => simp [proj, tmul_sum, smul_tmul]

/-- A linear map kills the elements of `B` with coefficients, if it does so for pure tensors. -/
theorem map_eq_zero {N : Type*} [AddCommGroup N] [Module K N] {X : A ⊗[K] L}
    (hX : ∀ i, coordinate (T.ξ i) X = 0) (G : A ⊗[K] L →ₗ[K] N)
    (hG : ∀ u x, (∀ i, T.ξ i x = 0) → G (u ⊗ₜ x) = 0) : G X = 0 := by
  have h (Y : A ⊗[K] L) : G (T.proj.lTensor A Y) = 0 := by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y Y' h h' => rw [map_add, map_add, h, h', add_zero]
    | tmul u x => exact hG u _ (T.ξ_proj · x)
  simpa [T.lTensor_proj, hX] using h X

end Proj

theorem ξ_lie_f (i g : Fin n) (x : L) : T.ξ i ⁅T.f g, x⁆ = ∑ j, T.ξ i ⁅T.f g, T.e j⁆ * T.ξ j x := by
  have h := T.ξ_lie _ _ (T.ξ_f · g) (T.ξ_proj · x) i
  simp only [proj, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply, lie_sub, lie_sum,
    map_sub, map_sum, LinearMap.smulRight_apply, lie_smul, map_smul, sub_eq_zero] at h
  simp [h, mul_comm]

/-- The differential of the forms with values in the Lie algebra. -/
abbrev twist (D : Forms K Q n →ₗ[K] Forms K Q n) :
    Forms K Q n ⊗[K] L →ₗ[K] Forms K Q n ⊗[K] L :=
  CommutingPairs.twist D (oddVar K Q 0) fun g ↦ LieAlgebra.ad K L (T.f g)

theorem coordinate_twist (D : Forms K Q n →ₗ[K] Forms K Q n) (i : Fin n) (X : Forms K Q n ⊗[K] L) :
    coordinate (T.ξ i) (T.twist D X) = D (coordinate (T.ξ i) X) +
      ∑ g, ∑ j, T.ξ i ⁅T.f g, T.e j⁆ • (oddVar K Q 0 g * coordinate (T.ξ j) X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add X Y h h' =>
    simp only [map_add, h, h', mul_add, smul_add, Finset.sum_add_distrib]
    abel
  | tmul u x => simp [T.ξ_lie_f i _ x, Finset.sum_smul, smul_smul]

variable (Q) in
/-- The odd variables of a family as a form with values in the Lie algebra. -/
def koszul (p : Fin 3) : Forms K Q n ⊗[K] L :=
  ∑ i, oddVar K Q p i ⊗ₜ T.e i

theorem coordinate_koszul (p : Fin 3) (i : Fin n) :
    coordinate (T.ξ i) (T.koszul Q p) = oddVar K Q p i := by
  simp [koszul, T.ξ_e]

/-- An element with coefficients in `Q`, moved to `B` by the differential. -/
def borelPart (D : Forms K Q n →ₗ[K] Forms K Q n) (p : Fin 3) (a : Q ⊗[K] L) :
    Forms K Q n ⊗[K] L :=
  (coeff K Q n).rTensor L a - T.twist D (T.koszul Q p)

end TriangularBasis

open TriangularBasis

theorem parity_coeff (a : Q ⊗[K] L) : (parity K Q n).toLinearMap.rTensor L
    ((coeff K Q n).rTensor L a) = (coeff K Q n).rTensor L a := by
  have h : (parity K Q n).toLinearMap ∘ₗ coeff K Q n = coeff K Q n :=
    LinearMap.ext fun q ↦ by simp [parity]
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h]

section Koszul

variable {T : TriangularBasis K L n} {d : Fin n → Derivation K Q Q} {a : Q ⊗[K] L}
  {D : Forms K Q n →ₗ[K] Forms K Q n} {p : Fin 3}
  (hp : ∀ i, D (oddVar K Q p i) = 1 ⊗ₜ value (T.ξ i) a -
    ∑ g, ∑ j, T.ξ i ⁅T.f g, T.e j⁆ • (oddVar K Q 0 g * oddVar K Q p j))

include hp

theorem coordinate_borelPart (i : Fin n) : coordinate (T.ξ i) (T.borelPart D p a) = 0 := by
  simp [borelPart, coordinate_coeff, T.coordinate_twist, coordinate_koszul, hp, value_eq_coordinate]

theorem parity_borelPart :
    (parity K Q n).toLinearMap.rTensor L (T.borelPart D p a) = T.borelPart D p a := by
  have h (i : Fin n) : parity K Q n (D (oddVar K Q p i)) = D (oddVar K Q p i) := by
    have h (q : Q) : parity K Q n (1 ⊗ₜ q) = 1 ⊗ₜ q := by simp [parity]
    simp [hp, parity_oddVar, h]
  rw [borelPart, map_sub, parity_coeff]
  simp [koszul, h, parity_oddVar]

omit hp in
theorem twist_coeff {a' b' : Q ⊗[K] L} (hD : IsDifferential T d a' b' D)
    (ha : ∀ i, (d i : Q →ₗ[K] Q).rTensor L a + (LieAlgebra.ad K L (T.f i)).lTensor Q a = 0) :
    T.twist D ((coeff K Q n).rTensor L a) = 0 := by
  rw [TriangularBasis.twist, twist_rTensor (d := fun i ↦ (d i : Q →ₗ[K] Q)) hD.map_coeff]
  exact Finset.sum_eq_zero fun g _ ↦ by rw [ha, map_zero]

theorem twist_borelPart [CharZero K] {a' b' : Q ⊗[K] L} (hD : IsDifferential T d a' b' D)
    (ha : ∀ i, (d i : Q →ₗ[K] Q).rTensor L a + (LieAlgebra.ad K L (T.f i)).lTensor Q a = 0) :
    T.twist D (T.borelPart D p a) = 0 := by
  have h₁ := twist_coeff hD ha
  have h₂ : T.twist D (T.twist D (T.koszul Q p)) = ∑ i, D (D (oddVar K Q p i)) ⊗ₜ T.e i := by
    rw [koszul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ twist_twist_tmul hD.map_mul (oddVar_mul 0)
      (parity_oddVar 0) (c := T.c) (fun g h x ↦ ?_) hD.map_zero _ _
    simp [← lie_lie, T.lie_f, sum_lie]
  have h₃ (i : Fin n) : D (D (oddVar K Q p i)) = 0 := by
    have h := T.coordinate_twist D i (T.borelPart D p a)
    rw [borelPart, map_sub, h₁, h₂, ← borelPart] at h
    simpa [coordinate_borelPart hp, T.ξ_e] using h
  simp [borelPart, h₁, h₂, h₃]

end Koszul

end StatementNotions.CommutingPairs
