import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The dual of a Hopf algebra that is finite and free as a module

For a Hopf algebra `A` over a commutative ring `R` which is finite and free as an `R`-module, the
linear functionals on `A` form a Hopf algebra: the product is the transpose of the comultiplication
of `A`, the coproduct the transpose of its multiplication, the unit and the counit are exchanged,
and the antipode is the transpose of the antipode.
-/

open TensorProduct Coalgebra WithConv
open LinearMap (mul')

namespace Canon

noncomputable section

universe u v

variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [HopfAlgebra R A]

/-- The dual algebra of the coalgebra underlying `A`: the linear functionals on `A`, with the
convolution product and the counit as unit. When `A` is finite and free as a module it is the
carrier of the dual Hopf algebra `DualHopf.hopfAlgebra`.


-/
def DualHopf : Type (max u v) := WithConv (Module.Dual R A)

instance : Ring (DualHopf R A) := inferInstanceAs (Ring (WithConv (A →ₗ[R] R)))

instance : Module R (DualHopf R A) := inferInstanceAs (Module R (WithConv (A →ₗ[R] R)))

namespace DualHopf

variable {R A}

theorem smul_mul_eq (r : R) (f g : DualHopf R A) : r • f * g = r • (f * g) :=
  smul_mul_assoc r (show WithConv (A →ₗ[R] R) from f) (show WithConv (A →ₗ[R] R) from g)

theorem mul_smul_eq (r : R) (f g : DualHopf R A) : f * r • g = r • (f * g) :=
  mul_smul_comm r (show WithConv (A →ₗ[R] R) from f) (show WithConv (A →ₗ[R] R) from g)

instance : Algebra R (DualHopf R A) := Algebra.ofModule smul_mul_eq mul_smul_eq

/-- The functional underlying an element of the dual Hopf algebra, as a linear equivalence. -/
def toDual : DualHopf R A ≃ₗ[R] Module.Dual R A := WithConv.linearEquiv R _

theorem toDual_ext {f g : DualHopf R A} (h : ∀ a, toDual f a = toDual g a) : f = g :=
  toDual.injective (LinearMap.ext h)

theorem toDual_one (a : A) : toDual (1 : DualHopf R A) a = counit (R := R) a := rfl

theorem toDual_mul (f g : DualHopf R A) {a : A} {ι : Type*} {s : Finset ι} {l r : ι → A}
    (h : ∑ i ∈ s, l i ⊗ₜ[R] r i = comul a) :
    toDual (f * g) a = ∑ i ∈ s, toDual f (l i) * toDual g (r i) := by
  change mul' R R (TensorProduct.map (toDual f) (toDual g) (comul a)) = _
  rw [← h]
  simp

/-- The pairing of two functionals with a tensor of two elements. -/
def pairing : DualHopf R A ⊗[R] DualHopf R A →ₗ[R] Module.Dual R (A ⊗[R] A) :=
  dualDistrib R A A ∘ₗ TensorProduct.map toDual.toLinearMap toDual.toLinearMap

@[simp]
theorem pairing_tmul (f g : DualHopf R A) (a b : A) :
    pairing (f ⊗ₜ[R] g) (a ⊗ₜ b) = toDual f a * toDual g b := rfl

variable [Module.Finite R A] [Module.Free R A]

theorem pairing_bijective : Function.Bijective (pairing (R := R) (A := A)) :=
  ((TensorProduct.congr toDual toDual).trans (dualDistribEquiv R A A)).bijective

/-- The coproduct of a functional: the transpose of the multiplication of `A`. -/
def comulDual : DualHopf R A →ₗ[R] DualHopf R A ⊗[R] DualHopf R A :=
  (LinearEquiv.ofBijective pairing pairing_bijective).symm.toLinearMap ∘ₗ
    (mul' R A).dualMap ∘ₗ toDual.toLinearMap

@[simp]
theorem pairing_comulDual (f : DualHopf R A) (a b : A) :
    pairing (comulDual f) (a ⊗ₜ b) = toDual f (a * b) := by
  have h : pairing (comulDual f) = (mul' R A).dualMap (toDual f) :=
    LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective pairing pairing_bijective) _
  simp [h, LinearMap.dualMap_apply]

theorem pairing_ext {x y : DualHopf R A ⊗[R] DualHopf R A}
    (h : ∀ a b : A, pairing x (a ⊗ₜ b) = pairing y (a ⊗ₜ b)) : x = y :=
  pairing_bijective.1 (TensorProduct.ext' h)

/-- The counit of the dual: evaluation at the unit of `A`. -/
def counitDual : DualHopf R A →ₗ[R] R := LinearMap.applyₗ (1 : A) ∘ₗ toDual.toLinearMap

omit [Module.Finite R A] [Module.Free R A] in
@[simp]
theorem counitDual_apply (f : DualHopf R A) : counitDual f = toDual f 1 := rfl

/-- The pairing of three functionals with a tensor of three elements. -/
def pairing₃ : DualHopf R A ⊗[R] (DualHopf R A ⊗[R] DualHopf R A) →ₗ[R]
    Module.Dual R (A ⊗[R] (A ⊗[R] A)) :=
  dualDistrib R A (A ⊗[R] A) ∘ₗ TensorProduct.map toDual.toLinearMap pairing

theorem pairing₃_bijective : Function.Bijective (pairing₃ (R := R) (A := A)) :=
  ((TensorProduct.congr toDual (LinearEquiv.ofBijective pairing pairing_bijective)).trans
    (dualDistribEquiv R A (A ⊗[R] A))).bijective

omit [Module.Finite R A] [Module.Free R A] in
@[simp]
theorem pairing₃_tmul (f : DualHopf R A) (x : DualHopf R A ⊗[R] DualHopf R A) (a : A)
    (y : A ⊗[R] A) : pairing₃ (f ⊗ₜ[R] x) (a ⊗ₜ y) = toDual f a * pairing x y := rfl

omit [Module.Finite R A] [Module.Free R A] in
theorem pairing₃_assoc_tmul (x : DualHopf R A ⊗[R] DualHopf R A) (h : DualHopf R A) (a b c : A) :
    pairing₃ (TensorProduct.assoc R _ _ _ (x ⊗ₜ[R] h)) (a ⊗ₜ (b ⊗ₜ c)) =
      pairing x (a ⊗ₜ b) * toDual h c := by
  induction x with
  | zero => simp [zero_tmul]
  | tmul f g => simp [mul_assoc]
  | add x y hx hy => simp [add_tmul, hx, hy, add_mul]

theorem comulDual_coassoc :
    (TensorProduct.assoc R (DualHopf R A) (DualHopf R A) (DualHopf R A)).toLinearMap ∘ₗ
      comulDual.rTensor (DualHopf R A) ∘ₗ comulDual =
      comulDual.lTensor (DualHopf R A) ∘ₗ comulDual := by
  refine LinearMap.ext fun f => pairing₃_bijective.1 ?_
  refine TensorProduct.ext_threefold' fun a b c => ?_
  have h₁ : ∀ x : DualHopf R A ⊗[R] DualHopf R A,
      pairing₃ (TensorProduct.assoc R _ _ _ (comulDual.rTensor _ x)) (a ⊗ₜ (b ⊗ₜ c)) =
        pairing x ((a * b) ⊗ₜ c) := by
    intro x
    induction x with
    | zero => simp
    | tmul g h => simp [pairing₃_assoc_tmul]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  have h₂ : ∀ x : DualHopf R A ⊗[R] DualHopf R A,
      pairing₃ (comulDual.lTensor _ x) (a ⊗ₜ (b ⊗ₜ c)) = pairing x (a ⊗ₜ (b * c)) := by
    intro x
    induction x with
    | zero => simp
    | tmul g h => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  simp [h₁, h₂, mul_assoc]

theorem counitDual_rTensor_comulDual :
    counitDual.rTensor (DualHopf R A) ∘ₗ comulDual = TensorProduct.mk R R (DualHopf R A) 1 := by
  refine LinearMap.ext fun f => (TensorProduct.lid R (DualHopf R A)).injective (toDual_ext ?_)
  intro a
  have h : ∀ x : DualHopf R A ⊗[R] DualHopf R A,
      toDual (TensorProduct.lid R _ (counitDual.rTensor _ x)) a = pairing x (1 ⊗ₜ a) := by
    intro x
    induction x with
    | zero => simp
    | tmul g h => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  simp [h]

theorem counitDual_lTensor_comulDual :
    counitDual.lTensor (DualHopf R A) ∘ₗ comulDual =
      (TensorProduct.mk R (DualHopf R A) R).flip 1 := by
  refine LinearMap.ext fun f => (TensorProduct.rid R (DualHopf R A)).injective (toDual_ext ?_)
  intro a
  have h : ∀ x : DualHopf R A ⊗[R] DualHopf R A,
      toDual (TensorProduct.rid R _ (counitDual.lTensor _ x)) a = pairing x (a ⊗ₜ 1) := by
    intro x
    induction x with
    | zero => simp
    | tmul g h => simp [mul_comm]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  simp [h]

/-- The coalgebra structure of the dual. -/
instance coalgebra : Coalgebra R (DualHopf R A) where
  comul := comulDual
  counit := counitDual
  coassoc := comulDual_coassoc
  rTensor_counit_comp_comul := counitDual_rTensor_comulDual
  lTensor_counit_comp_comul := counitDual_lTensor_comulDual

theorem counit_eq (f : DualHopf R A) : counit (R := R) f = toDual f 1 := rfl

@[simp]
theorem pairing_comul (f : DualHopf R A) (a b : A) :
    pairing (comul f) (a ⊗ₜ b) = toDual f (a * b) := pairing_comulDual f a b

/-- A representation of the coproduct of a functional evaluates as the functional on products. -/
theorem sum_comul_apply (f : DualHopf R A) {ι : Type*} {s : Finset ι}
    {l r : ι → DualHopf R A} (h : ∑ i ∈ s, l i ⊗ₜ[R] r i = comul f) (a b : A) :
    ∑ i ∈ s, toDual (l i) a * toDual (r i) b = toDual f (a * b) := by
  rw [← pairing_comul, ← h]
  simp

theorem comul_one_eq : comul (R := R) (1 : DualHopf R A) = 1 := by
  refine pairing_ext fun a b => ?_
  rw [pairing_comul, Algebra.TensorProduct.one_def, pairing_tmul]
  simp [toDual_one]

theorem comul_mul_eq (f g : DualHopf R A) : comul (R := R) (f * g) = comul f * comul g := by
  refine pairing_ext fun a b => ?_
  have hab : comul (R := R) (a * b) = comul a * comul b := Bialgebra.comul_mul a b
  rw [pairing_comul, toDual_mul f g (s := (ℛ R a).index ×ˢ (ℛ R b).index)
    (l := fun p => (ℛ R a).left p.1 * (ℛ R b).left p.2)
    (r := fun p => (ℛ R a).right p.1 * (ℛ R b).right p.2) (by
      rw [hab, ← (ℛ R a).eq, ← (ℛ R b).eq, Finset.sum_mul_sum, Finset.sum_product]
      simp)]
  simp only [← sum_comul_apply f (ℛ R f).eq, ← sum_comul_apply g (ℛ R g).eq, ← (ℛ R f).eq,
    ← (ℛ R g).eq, Finset.sum_mul_sum, Algebra.TensorProduct.tmul_mul_tmul, map_sum,
    LinearMap.sum_apply, pairing_tmul, toDual_mul _ _ (ℛ R a).eq, toDual_mul _ _ (ℛ R b).eq]
  simp only [Finset.sum_product]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

omit [Module.Finite R A] [Module.Free R A] in
theorem counitDual_one : counitDual (1 : DualHopf R A) = 1 := by
  simp [toDual_one]

omit [Module.Finite R A] [Module.Free R A] in
theorem counitDual_mul (f g : DualHopf R A) :
    counitDual (f * g) = counitDual f * counitDual g := by
  rw [counitDual_apply, counitDual_apply, counitDual_apply,
    toDual_mul f g (s := {()}) (l := fun _ => (1 : A)) (r := fun _ => (1 : A))
      (by simp [Algebra.TensorProduct.one_def])]
  simp

/-- The bialgebra structure of the dual. -/
instance bialgebra : Bialgebra R (DualHopf R A) :=
  Bialgebra.mk' R (DualHopf R A) counitDual_one (fun {f g} => counitDual_mul f g) comul_one_eq
    (fun {f g} => comul_mul_eq f g)

/-- The antipode of the dual: the transpose of the antipode of `A`. -/
def antipodeDual : DualHopf R A →ₗ[R] DualHopf R A :=
  toDual.symm.toLinearMap ∘ₗ (HopfAlgebra.antipode R (A := A)).dualMap ∘ₗ toDual.toLinearMap

omit [Module.Finite R A] [Module.Free R A] in
@[simp]
theorem toDual_antipodeDual (f : DualHopf R A) (a : A) :
    toDual (antipodeDual f) a = toDual f (HopfAlgebra.antipode R a) := by
  simp [antipodeDual, LinearMap.dualMap_apply]

/-- The dual Hopf algebra of a Hopf algebra that is finite and free as a module: the product is
the transpose of the coproduct, the coproduct that of the product, the unit is the counit, the
counit is evaluation at the unit and the antipode is the transpose of the antipode.


-/
instance hopfAlgebra : HopfAlgebra R (DualHopf R A) where
  antipode := antipodeDual
  mul_antipode_rTensor_comul := by
    refine LinearMap.ext fun f => toDual_ext fun a => ?_
    simp only [LinearMap.comp_apply, ← (ℛ R f).eq, map_sum, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply, LinearMap.sum_apply, toDual_mul _ _ (ℛ R a).eq, toDual_antipodeDual]
    rw [Finset.sum_comm]
    simp only [sum_comul_apply f (ℛ R f).eq, ← map_sum,
      HopfAlgebra.sum_antipode_mul_eq_smul, map_smul, Algebra.linearMap_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, toDual_one, counit_eq, smul_eq_mul,
      mul_comm]
  mul_antipode_lTensor_comul := by
    refine LinearMap.ext fun f => toDual_ext fun a => ?_
    simp only [LinearMap.comp_apply, ← (ℛ R f).eq, map_sum, LinearMap.lTensor_tmul,
      LinearMap.mul'_apply, LinearMap.sum_apply, toDual_mul _ _ (ℛ R a).eq, toDual_antipodeDual]
    rw [Finset.sum_comm]
    simp only [sum_comul_apply f (ℛ R f).eq, ← map_sum,
      HopfAlgebra.sum_mul_antipode_eq_smul, map_smul, Algebra.linearMap_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, toDual_one, counit_eq, smul_eq_mul,
      mul_comm]

theorem toDual_antipode (f : DualHopf R A) (a : A) :
    toDual (HopfAlgebra.antipode R f) a = toDual f (HopfAlgebra.antipode R a) :=
  toDual_antipodeDual f a

instance : Module.Finite R (DualHopf R A) := Module.Finite.equiv toDual.symm

instance : Module.Free R (DualHopf R A) := Module.Free.of_equiv toDual.symm

end DualHopf

end

end Canon
