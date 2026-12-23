import Canon.Lemmas.Soergel.Singular.Homotopy
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Tensor products of rings balanced over variables

When the terms of two complexes of bimodules are rings on which the middle variables act by
multiplication with elements, the tensor product of two terms over the middle ring is the image
of the ring `R ⊗ S` divided by the differences of these elements.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Soergel.Balanced.lift`, `Soergel.Balanced.algHom_ext`: homomorphisms out of the ring.
* `Soergel.Balanced.toTensor_left_mul_right`: the map into the tensor product of two complexes.
-/

open TensorProduct

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {κ : Type} {R S : Type} [CommRing R] [Algebra k R] [CommRing S]
  [Algebra k S] (l : κ → R) (r : κ → S)

variable (k) in
/-- The ideal of the differences of the elements on the two sides. -/
def balancedIdeal : Ideal (R ⊗[k] S) :=
  Ideal.span (Set.range fun y => l y ⊗ₜ[k] (1 : S) - (1 : R) ⊗ₜ[k] r y)

variable (k) in
/-- The tensor product of the two rings balanced over the variables. -/
def Balanced : Type := (R ⊗[k] S) ⧸ balancedIdeal k l r

instance : CommRing (Balanced k l r) :=
  inferInstanceAs (CommRing ((R ⊗[k] S) ⧸ balancedIdeal k l r))

instance : Algebra k (Balanced k l r) :=
  inferInstanceAs (Algebra k ((R ⊗[k] S) ⧸ balancedIdeal k l r))

namespace Balanced

/-- The class in the balanced ring. -/
def mk : R ⊗[k] S →ₐ[k] Balanced k l r := Ideal.Quotient.mkₐ k _

theorem mk_surjective : Function.Surjective (mk (k := k) l r) :=
  Ideal.Quotient.mk_surjective

/-- The first factor. -/
def left : R →ₐ[k] Balanced k l r :=
  (mk l r).comp Algebra.TensorProduct.includeLeft

/-- The second factor. -/
def right : S →ₐ[k] Balanced k l r :=
  (mk l r).comp Algebra.TensorProduct.includeRight

theorem left_eq_right (y : κ) : left l r (l y) = right (k := k) l r (r y) :=
  Ideal.Quotient.eq.2 (Ideal.subset_span ⟨y, rfl⟩)

/-- A product of the two factors is the class of a pure tensor. -/
theorem left_mul_right (x : R) (y : S) :
    left (k := k) l r x * right (k := k) l r y = mk (k := k) l r (x ⊗ₜ[k] y) := by
  simp [left, right, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]

/-- Products of the two factors span. -/
theorem induction {motive : Balanced k l r → Prop}
    (mul : ∀ x y, motive (left l r x * right l r y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (z : Balanced k l r) : motive z := by
  obtain ⟨u, rfl⟩ := mk_surjective l r z
  induction u using TensorProduct.induction_on with
  | zero => simpa using mul 0 0
  | tmul x y => rw [← left_mul_right]; exact mul x y
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

variable {U : Type*} [CommRing U] [Algebra k U] (f : R →ₐ[k] U) (g : S →ₐ[k] U)

/-- Two homomorphisms that agree on the variables give one out of the balanced ring. -/
def lift (h : ∀ y, f (l y) = g (r y)) : Balanced k l r →ₐ[k] U :=
  Ideal.Quotient.liftₐ _ (Algebra.TensorProduct.lift f g fun _ _ => Commute.all _ _) (by
    change balancedIdeal k l r ≤ RingHom.ker (Algebra.TensorProduct.lift f g _)
    rw [balancedIdeal, Ideal.span_le]
    rintro _ ⟨y, rfl⟩
    simp [h])

@[simp]
theorem lift_left (h : ∀ y, f (l y) = g (r y)) (x : R) :
    lift l r f g h (left l r x) = f x :=
  (Algebra.TensorProduct.lift_tmul f g (fun _ _ => Commute.all _ _) x 1).trans (by simp)

@[simp]
theorem lift_right (h : ∀ y, f (l y) = g (r y)) (y : S) :
    lift l r f g h (right l r y) = g y :=
  (Algebra.TensorProduct.lift_tmul f g (fun _ _ => Commute.all _ _) 1 y).trans (by simp)

/-! ### Into the tensor product of two complexes -/

open GradedBimoduleComplex

variable {ι μ : Type} {wl : ι → ℤ} {wm : κ → ℤ} {wr : μ → ℤ}
  {M : GradedBimoduleComplex k wl wm} {N : GradedBimoduleComplex k wm wr}
  (a : R →ₗ[k] M.carrier) (b : S →ₗ[k] N.carrier)
  (ha : ∀ y x, M.xr y (a x) = a (l y * x)) (hb : ∀ y x, N.xl y (b x) = b (r y * x))

/-- `x ⊗ y ↦ a x ⊗ b y`. -/
def toTensor : Balanced k l r →ₗ[k] (M.tensor N).carrier :=
  ((balancedIdeal k l r).restrictScalars k).liftQ
    (TensorProduct.lift ((tmulₗ M N).compl₁₂ a b)) (by
      suffices h : ∀ u ∈ balancedIdeal k l r, ∀ c,
          TensorProduct.lift ((tmulₗ M N).compl₁₂ a b) (c * u) = 0 from
        fun u hu => LinearMap.mem_ker.2 (one_mul u ▸ h u hu 1)
      intro u hu
      rw [balancedIdeal] at hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨y, rfl⟩ := hu
        intro c
        induction c using TensorProduct.induction_on with
        | zero => rw [zero_mul, map_zero]
        | tmul x x' =>
          rw [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            map_sub, mul_one, mul_one, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
            sub_eq_zero, mul_comm x, mul_comm x']
          show tmul M N (a (l y * x)) (b x') = tmul M N (a x) (b (r y * x'))
          rw [← ha, xr_tmul, hb]
        | add c c' hc hc' => rw [add_mul, map_add, hc, hc', add_zero]
      | zero => exact fun c => by rw [mul_zero, map_zero]
      | add u v _ _ hu hv => exact fun c => by rw [mul_add, map_add, hu, hv, add_zero]
      | smul d v _ hv => exact fun c => by rw [smul_eq_mul, ← mul_assoc]; exact hv _)

/-- The value on a product of the two factors. -/
theorem toTensor_left_mul_right (x : R) (y : S) :
    toTensor l r a b ha hb (left l r x * right l r y) = tmul M N (a x) (b y) := by
  rw [left_mul_right]
  rfl

/-- A left variable that multiplies the first ring multiplies the balanced ring. -/
theorem xl_toTensor {i : ι} {v : R} (hv : ∀ x, M.xl i (a x) = a (v * x)) (z : Balanced k l r) :
    (M.tensor N).xl i (toTensor l r a b ha hb z) = toTensor l r a b ha hb (left l r v * z) := by
  induction z using Balanced.induction with
  | mul x y =>
    rw [← mul_assoc, ← map_mul, toTensor_left_mul_right, toTensor_left_mul_right, tensor_xl_tmul,
      hv]
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add, map_add]

/-- A right variable that multiplies the second ring multiplies the balanced ring. -/
theorem xr_toTensor {i : μ} {v : S} (hv : ∀ y, N.xr i (b y) = b (v * y)) (z : Balanced k l r) :
    (M.tensor N).xr i (toTensor l r a b ha hb z) = toTensor l r a b ha hb (right l r v * z) := by
  induction z using Balanced.induction with
  | mul x y =>
    rw [mul_left_comm, ← map_mul, toTensor_left_mul_right, toTensor_left_mul_right, tensor_xr_tmul,
      hv]
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add, map_add]

/-- The component of the tensor product in the balanced ring, from components of the two
complexes. -/
def fromTensor (p : M.carrier →ₗ[k] R) (q : N.carrier →ₗ[k] S)
    (hp : ∀ y m, p (M.xr y m) = l y * p m) (hq : ∀ y n, q (N.xl y n) = r y * q n) :
    (M.tensor N).carrier →ₗ[k] Balanced k l r :=
  tensorLift M N ((LinearMap.mul k (Balanced k l r)).compl₁₂
      ((left l r).toLinearMap ∘ₗ p) ((right l r).toLinearMap ∘ₗ q)) fun y m n => by
    show left l r (p (M.xr y m)) * right l r (q n) = left l r (p m) * right l r (q (N.xl y n))
    rw [hp, hq, map_mul, map_mul, left_eq_right]
    ring

/-- The value on a pure tensor. -/
theorem fromTensor_tmul (p : M.carrier →ₗ[k] R) (q : N.carrier →ₗ[k] S)
    (hp : ∀ y m, p (M.xr y m) = l y * p m) (hq : ∀ y n, q (N.xl y n) = r y * q n)
    (m : M.carrier) (n : N.carrier) :
    fromTensor l r p q hp hq (tmul M N m n) = left l r (p m) * right l r (q n) := rfl

end Balanced

end Soergel
