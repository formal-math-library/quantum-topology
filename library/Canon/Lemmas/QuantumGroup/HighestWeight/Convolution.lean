/-
Convolution of an element of an integral group ring with an integer-valued function.
-/
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Finsupp.SMul
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Convolution of a group ring element with a function

Let `P` be an additive commutative group. The integral group ring `ℤ[P]` acts on the functions
`P → ℤ` of arbitrary support by translations: the basis element at `μ` sends `G` to
`z ↦ G (z - μ)`. `QuantumGroup.conv a G` is the result of letting `a` act on `G`.

* `QuantumGroup.conv.mul_left`: this is an action, `conv (a * b) G = conv a (conv b G)`.
* `QuantumGroup.conv.coe_right`: on the coefficient function of `b` it is the product `a * b`.
* `QuantumGroup.conv.eq_zero_of_conv_eq_zero`: if `G 0 = 1` and `G` vanishes outside the negative
  of a submonoid `Q` that contains no pair of nonzero opposite elements, then `conv a G = 0`
  forces `a = 0`.
-/

namespace QuantumGroup

/-- The action of the integral group ring of `P` on the integer-valued functions on `P` by
translations: `conv a G z` is the sum over `μ` of the coefficient of `a` at `μ` times
`G (z - μ)`. -/
noncomputable def conv {P : Type*} [AddCommGroup P] (a : AddMonoidAlgebra ℤ P) (G : P → ℤ) :
    P → ℤ :=
  fun z => a.coeff.sum fun μ c => c * G (z - μ)

namespace conv

variable {P : Type*} [AddCommGroup P]

/-- The value of a convolution at a point, as a sum over the support of the group ring
element. -/
theorem apply (a : AddMonoidAlgebra ℤ P) (G : P → ℤ) (z : P) :
    conv a G z = a.coeff.sum fun μ c => c * G (z - μ) := rfl

/-- The zero element of the group ring sends every function to zero. -/
theorem zero_left (G : P → ℤ) : conv 0 G = 0 := by
  funext z
  simp [conv]

/-- Every element of the group ring sends the zero function to zero. -/
theorem zero_right (a : AddMonoidAlgebra ℤ P) : conv a 0 = 0 := by
  funext z
  simp [conv]

/-- Convolution is additive in the group ring element. -/
theorem add_left (a b : AddMonoidAlgebra ℤ P) (G : P → ℤ) :
    conv (a + b) G = conv a G + conv b G := by
  funext z
  simp only [conv, AddMonoidAlgebra.coeff_add, Pi.add_apply]
  exact Finsupp.sum_add_index' (fun μ => zero_mul _) (fun μ c₁ c₂ => add_mul _ _ _)

/-- Convolution is additive in the function. -/
theorem add_right (a : AddMonoidAlgebra ℤ P) (G H : P → ℤ) :
    conv a (G + H) = conv a G + conv a H := by
  funext z
  simp only [conv, Pi.add_apply, mul_add]
  exact Finsupp.sum_add

/-- Convolution commutes with negation of the group ring element. -/
theorem neg_left (a : AddMonoidAlgebra ℤ P) (G : P → ℤ) : conv (-a) G = -conv a G := by
  have h := add_left (-a) a G
  rw [neg_add_cancel, zero_left] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Convolution commutes with negation of the function. -/
theorem neg_right (a : AddMonoidAlgebra ℤ P) (G : P → ℤ) : conv a (-G) = -conv a G := by
  have h := add_right a (-G) G
  rw [neg_add_cancel, zero_right] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Convolution commutes with subtraction of group ring elements. -/
theorem sub_left (a b : AddMonoidAlgebra ℤ P) (G : P → ℤ) :
    conv (a - b) G = conv a G - conv b G := by
  rw [sub_eq_add_neg, add_left, neg_left, sub_eq_add_neg]

/-- Convolution commutes with subtraction of functions. -/
theorem sub_right (a : AddMonoidAlgebra ℤ P) (G H : P → ℤ) :
    conv a (G - H) = conv a G - conv a H := by
  rw [sub_eq_add_neg, add_right, neg_right, sub_eq_add_neg]

/-- Convolution commutes with multiplication of the group ring element by an integer. -/
theorem smul_left (c : ℤ) (a : AddMonoidAlgebra ℤ P) (G : P → ℤ) :
    conv (c • a) G = c • conv a G := by
  funext z
  simp only [conv, AddMonoidAlgebra.coeff_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finsupp.sum_smul_index (fun μ => zero_mul _), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun μ _ => mul_assoc _ _ _

/-- Convolution commutes with multiplication of the function by an integer. -/
theorem smul_right (c : ℤ) (a : AddMonoidAlgebra ℤ P) (G : P → ℤ) :
    conv a (c • G) = c • conv a G := by
  funext z
  simp only [conv, Pi.smul_apply, smul_eq_mul]
  rw [Finsupp.mul_sum]
  exact Finsupp.sum_congr fun μ _ => mul_left_comm _ _ _

/-- Convolution commutes with finite sums of group ring elements. -/
theorem sum_left {ι : Type*} (s : Finset ι) (a : ι → AddMonoidAlgebra ℤ P) (G : P → ℤ) :
    conv (∑ j ∈ s, a j) G = ∑ j ∈ s, conv (a j) G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_left]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, add_left, ih]

/-- Convolution commutes with finite sums of functions. -/
theorem sum_right {ι : Type*} (s : Finset ι) (a : AddMonoidAlgebra ℤ P) (G : ι → P → ℤ) :
    conv a (∑ j ∈ s, G j) = ∑ j ∈ s, conv a (G j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_right]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, add_right, ih]

/-- A multiple of a basis element of the group ring translates the function and scales it. -/
theorem single_apply (μ : P) (c : ℤ) (G : P → ℤ) (z : P) :
    conv (AddMonoidAlgebra.single μ c) G z = c * G (z - μ) := by
  simp [conv]

/-- The unit of the group ring acts as the identity. -/
theorem one_left (G : P → ℤ) : conv 1 G = G := by
  funext z
  rw [AddMonoidAlgebra.one_def, single_apply, one_mul, sub_zero]

/-- Convolution is an action of the group ring: a product acts as the composite. -/
theorem mul_left (a b : AddMonoidAlgebra ℤ P) (G : P → ℤ) :
    conv (a * b) G = conv a (conv b G) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, zero_left, zero_left]
  | add a₁ a₂ h₁ h₂ => rw [add_mul, add_left, add_left, h₁, h₂]
  | single μ c =>
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, zero_left, zero_right]
    | add b₁ b₂ h₁ h₂ => rw [mul_add, add_left, add_left, add_right, h₁, h₂]
    | single ν d =>
      funext z
      rw [AddMonoidAlgebra.single_mul_single, single_apply, single_apply, single_apply,
        sub_sub, mul_assoc]

/-- The convolution of a group ring element with the coefficient function of another one is the
coefficient function of their product. -/
theorem coe_right (a b : AddMonoidAlgebra ℤ P) : conv a (⇑b.coeff) = ⇑(a * b).coeff := by
  funext z
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  exact Finsupp.sum_congr fun μ _ => by rw [neg_add_eq_sub]

/-- Convolution is compatible with an automorphism of the group, applied to the group ring
element and to the function. -/
theorem comp_addEquiv (e : P ≃+ P) (a : AddMonoidAlgebra ℤ P) (G : P → ℤ) :
    conv (AddMonoidAlgebra.mapDomain e a) (G ∘ e.symm) = conv a G ∘ e.symm := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero =>
    rw [AddMonoidAlgebra.mapDomain_zero, zero_left, zero_left]
    rfl
  | add a₁ a₂ h₁ h₂ =>
    rw [AddMonoidAlgebra.mapDomain_add, add_left, add_left, h₁, h₂]
    rfl
  | single μ c =>
    funext z
    rw [AddMonoidAlgebra.mapDomain_single, single_apply, Function.comp_apply,
      Function.comp_apply, single_apply, map_sub, AddEquiv.symm_apply_apply]

/-- Let `Q` be a submonoid of `P` in which only zero has its negative in `Q`, and let `G` be a
function with `G 0 = 1` that vanishes at every `z` with `-z` outside `Q`. Then the only group
ring element whose convolution with `G` vanishes is zero: at a point of the support that is
maximal for the order defined by `Q`, the convolution is the coefficient at that point. -/
theorem eq_zero_of_conv_eq_zero (Q : AddSubmonoid P) (hQ : ∀ z ∈ Q, -z ∈ Q → z = 0)
    {G : P → ℤ} (hG0 : G 0 = 1) (hG : ∀ z, G z ≠ 0 → -z ∈ Q)
    {a : AddMonoidAlgebra ℤ P} (h : conv a G = 0) : a = 0 := by
  by_contra ha
  have hne : a.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 => ha (AddMonoidAlgebra.coeff_eq_zero.1 h0)
  let _ : PartialOrder P :=
    { le := fun z z' => z' - z ∈ Q
      le_refl := fun z => by simp
      le_trans := fun x y z hxy hyz => by
        have := Q.add_mem hyz hxy
        rwa [sub_add_sub_cancel] at this
      le_antisymm := fun x y hxy hyx => by
        have := hQ (y - x) hxy (by rwa [neg_sub])
        exact (sub_eq_zero.1 this).symm }
  obtain ⟨z₀, hz₀⟩ := a.coeff.support.exists_maximal hne
  have hmem : z₀ ∈ a.coeff.support := hz₀.prop
  have hval : conv a G z₀ = a.coeff z₀ := by
    rw [apply, Finsupp.sum, Finset.sum_eq_single z₀]
    · rw [sub_self, hG0, mul_one]
    · intro μ hμ hne'
      by_contra hterm
      have hGne : G (z₀ - μ) ≠ 0 := fun h0 => hterm (by rw [h0, mul_zero])
      have hle : z₀ ≤ μ := by
        have := hG _ hGne
        rwa [neg_sub] at this
      exact hne' (le_antisymm (hz₀.le_of_ge hμ hle) hle)
    · intro hnot
      exact absurd hmem hnot
  rw [h] at hval
  exact (Finsupp.mem_support_iff.1 hmem) hval.symm

end conv

end QuantumGroup
