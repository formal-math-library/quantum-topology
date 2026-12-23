import Canon.Skein.QuantumTorus
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Algebra.Opposite

/-!
# The quantum torus: basis and first identities

The generators `e a` of `Skein.QuantumTorus R q ω` form an `R`-basis. Linear independence comes
from the left regular representation on `Λ →₀ R`, in which `e a` acts by
`single b r ↦ single (a + b) (q ^ ω a b * r)`.

## Main results

* `Skein.QuantumTorus.basis`: the basis `e`.
* `Skein.QuantumTorus.linearMap_ext`: linear maps out of the quantum torus are determined on `e`.
* `Skein.QuantumTorus.threaded_mul_threaded`: the product-to-sum formula.
* `Skein.QuantumTorus.map`, `Skein.QuantumTorus.mapOp`: functoriality in the lattice.
* `Skein.QuantumTorus.symmetricSubalgebra_toSubmodule`: the symmetric part is spanned by `1` and
  the elements `e a + e (-a)`.
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The product of two generators: `e a * e b = q ^ ω a b • e (a + b)`. -/
theorem e_mul_e (a b : Λ) :
    e q ω a * e q ω b = ((q ^ ω a b : Rˣ) : R) • e q ω (a + b) := by
  have h := RingQuot.mkAlgHom_rel R (s := Rel q ω) (Or.inl ⟨a, b, rfl, rfl⟩)
  rw [map_mul, map_smul] at h
  exact h

/-- The generator attached to `0` is the unit. -/
theorem e_zero : e q ω (0 : Λ) = 1 := by
  have h := RingQuot.mkAlgHom_rel R (s := Rel q ω) (x := FreeAlgebra.ι R 0) (y := 1)
    (Or.inr ⟨rfl, rfl⟩)
  rw [map_one] at h
  exact h

section Lift

variable {B : Type*} [Ring B] [Algebra R B]

/-- The universal property of the quantum torus: a family `f : Λ → B` in an `R`-algebra `B` with
`f a * f b = q ^ ω a b • f (a + b)` and `f 0 = 1` extends to an algebra map sending `e a` to
`f a`. -/
noncomputable def lift (f : Λ → B)
    (hmul : ∀ a b, f a * f b = ((q ^ ω a b : Rˣ) : R) • f (a + b)) (hone : f 0 = 1) :
    QuantumTorus R q ω →ₐ[R] B :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, by
    rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [hmul]
    · simp [hone]⟩

/-- `lift f` sends the generator `e a` to `f a`. -/
theorem lift_e (f : Λ → B) (hmul : ∀ a b, f a * f b = ((q ^ ω a b : Rˣ) : R) • f (a + b))
    (hone : f 0 = 1) (a : Λ) : lift f hmul hone (e q ω a) = f a :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply f a)

/-- Two algebra maps out of the quantum torus that agree on the generators `e a` are equal. -/
theorem algHom_ext {f g : QuantumTorus R q ω →ₐ[R] B} (h : ∀ a, f (e q ω a) = g (e q ω a)) :
    f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext a
  exact h a

end Lift

/-- `sigmaHom` sends the generator `e a` to `e (-a)`. -/
theorem sigmaHom_e (a : Λ) : sigmaHom q ω (e q ω a) = e q ω (-a) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ a)

/-- `sigma` sends the generator `e a` to `e (-a)`. -/
theorem sigma_e (a : Λ) : sigma q ω (e q ω a) = e q ω (-a) :=
  sigmaHom_e a

/-- Membership in the symmetric part: `x` is fixed by `sigma`. -/
theorem mem_symmetricSubalgebra {x : QuantumTorus R q ω} :
    x ∈ symmetricSubalgebra q ω ↔ sigma q ω x = x :=
  Iff.rfl

/-- The underlying element of the symmetrisation of `x` is `x + σ x`. -/
theorem coe_symmetrization (x : QuantumTorus R q ω) :
    (symmetrization q ω x : QuantumTorus R q ω) = x + sigma q ω x :=
  rfl

/-- The underlying element of `threaded q ω a` is `e a + e (-a)`. -/
theorem coe_threaded (a : Λ) :
    (threaded q ω a : QuantumTorus R q ω) = e q ω a + e q ω (-a) :=
  (coe_symmetrization (e q ω a)).trans (congrArg (e q ω a + ·) (sigma_e a))

/-- The element `e a + e (-a)` lies in the symmetric part. -/
theorem e_add_e_neg_mem_symmetricSubalgebra (a : Λ) :
    e q ω a + e q ω (-a) ∈ symmetricSubalgebra q ω :=
  coe_threaded (q := q) (ω := ω) a ▸ (threaded q ω a).2

/-- The operator by which `e a` acts in the left regular representation on `Λ →₀ R`:
`single b r ↦ single (a + b) (q ^ ω a b * r)`. -/
noncomputable def regOp (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a : Λ) : Module.End R (Λ →₀ R) :=
  Finsupp.linearCombination R fun b => ((q ^ ω a b : Rˣ) : R) • Finsupp.single (a + b) (1 : R)

/-- The value of `regOp` on a basis vector. -/
theorem regOp_single (a b : Λ) (r : R) :
    regOp q ω a (Finsupp.single b r) = Finsupp.single (a + b) (((q ^ ω a b : Rˣ) : R) * r) := by
  simp only [regOp, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  congr 1
  ring

/-- The operators `regOp a` multiply like the generators of the quantum torus. -/
theorem regOp_mul (a b : Λ) :
    regOp q ω a * regOp q ω b = ((q ^ ω a b : Rˣ) : R) • regOp q ω (a + b) := by
  apply Finsupp.lhom_ext
  intro c r
  simp only [Module.End.mul_apply, LinearMap.smul_apply, regOp_single, Finsupp.smul_single,
    smul_eq_mul, map_add, AddMonoidHom.add_apply, zpow_add, Units.val_mul, add_assoc]
  congr 1
  ring

/-- `regOp 0` is the identity. -/
theorem regOp_zero : regOp q ω (0 : Λ) = 1 := by
  apply Finsupp.lhom_ext
  intro c r
  simp [regOp_single]

/-- The left regular representation of the quantum torus on `Λ →₀ R`. -/
noncomputable def regRep (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) :
    QuantumTorus R q ω →ₐ[R] Module.End R (Λ →₀ R) :=
  lift (regOp q ω) regOp_mul regOp_zero

/-- The coefficient map of the quantum torus: `x ↦ x • single 0 1` in the left regular
representation. It sends `e a` to `single a 1`. -/
noncomputable def coeff (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) : QuantumTorus R q ω →ₗ[R] (Λ →₀ R) :=
  (LinearMap.applyₗ (Finsupp.single (0 : Λ) (1 : R))) ∘ₗ (regRep q ω).toLinearMap

/-- The coefficient map sends the generator `e a` to the basis vector at `a`. -/
theorem coeff_e (a : Λ) : coeff q ω (e q ω a) = Finsupp.single a 1 := by
  simp [coeff, regRep, lift_e, regOp_single]

/-- The generators `e a` are linearly independent. -/
theorem linearIndependent_e : LinearIndependent R (e q ω : Λ → QuantumTorus R q ω) := by
  rw [linearIndependent_iff]
  intro l hl
  have h := congrArg (coeff q ω) hl
  rw [Finsupp.linearCombination_apply, map_finsuppSum, map_zero] at h
  simpa [coeff_e, Finsupp.sum_single] using h

/-- The generators `e a` span the quantum torus as a module. -/
theorem span_e : Submodule.span R (Set.range (e q ω : Λ → QuantumTorus R q ω)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel q ω) x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← e_zero (q := q) (ω := ω)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | grade1 a => exact Submodule.subset_span ⟨a, rfl⟩
  | mul x y hx hy =>
    rw [map_mul]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨b, rfl⟩
        rw [e_mul_e]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a + b, rfl⟩)
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
      · intro r u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- The basis of the quantum torus formed by the generators `e a`, `a : Λ`. -/
noncomputable def basis (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) : Module.Basis Λ R (QuantumTorus R q ω) :=
  Module.Basis.mk linearIndependent_e span_e.ge

/-- The vectors of `basis` are the generators `e a`. -/
theorem basis_apply (a : Λ) : basis q ω a = e q ω a := by
  simp [basis]

/-- Linear maps out of the quantum torus that agree on the generators are equal. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : QuantumTorus R q ω →ₗ[R] M} (h : ∀ a, f (e q ω a) = g (e q ω a)) : f = g :=
  (basis q ω).ext fun a => by simpa [basis_apply] using h a

/-- The generators `e a` are pairwise distinct over a nontrivial ring. -/
theorem e_injective [Nontrivial R] : Function.Injective (e q ω : Λ → QuantumTorus R q ω) :=
  linearIndependent_e.injective

/-- No generator vanishes over a nontrivial ring. -/
theorem e_ne_zero [Nontrivial R] (a : Λ) : e q ω a ≠ 0 :=
  linearIndependent_e.ne_zero a

/-- Scalars `q ^ n` on the quantum torus multiply by adding exponents. -/
theorem zpow_smul_zpow_smul (m n : ℤ) (x : QuantumTorus R q ω) :
    ((q ^ m : Rˣ) : R) • ((q ^ n : Rˣ) : R) • x = ((q ^ (m + n) : Rˣ) : R) • x := by
  rw [smul_smul, zpow_add, Units.val_mul]

/-- Two generators commute up to the scalar `q ^ (ω a b - ω b a)`. -/
theorem e_mul_e_comm (a b : Λ) :
    e q ω a * e q ω b = ((q ^ (ω a b - ω b a) : Rˣ) : R) • (e q ω b * e q ω a) := by
  rw [e_mul_e, e_mul_e, zpow_smul_zpow_smul, sub_add_cancel, add_comm]

/-- The product of `e a` and `e (-a)` is a unit multiple of `1`. -/
theorem e_mul_e_neg (a : Λ) : e q ω a * e q ω (-a) = ((q ^ (-ω a a) : Rˣ) : R) • 1 := by
  rw [e_mul_e, add_neg_cancel, e_zero, map_neg]

/-- The product of `e (-a)` and `e a` is a unit multiple of `1`. -/
theorem e_neg_mul_e (a : Λ) : e q ω (-a) * e q ω a = ((q ^ (-ω a a) : Rˣ) : R) • 1 := by
  rw [e_mul_e, neg_add_cancel, e_zero, map_neg, AddMonoidHom.neg_apply]

/-- The generator `e a` as a unit of the quantum torus, with inverse `q ^ ω a a • e (-a)`. -/
noncomputable def eUnit (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a : Λ) : (QuantumTorus R q ω)ˣ where
  val := e q ω a
  inv := ((q ^ ω a a : Rˣ) : R) • e q ω (-a)
  val_inv := by
    rw [mul_smul_comm, e_mul_e_neg, zpow_smul_zpow_smul, add_neg_cancel, zpow_zero, Units.val_one,
      one_smul]
  inv_val := by
    rw [smul_mul_assoc, e_neg_mul_e, zpow_smul_zpow_smul, add_neg_cancel, zpow_zero, Units.val_one,
      one_smul]

/-- The underlying element of `eUnit q ω a` is `e q ω a`. -/
theorem coe_eUnit (a : Λ) : (eUnit q ω a : QuantumTorus R q ω) = e q ω a := rfl

/-- Every generator is a unit. -/
theorem isUnit_e (a : Λ) : IsUnit (e q ω a) := ⟨eUnit q ω a, rfl⟩

/-- The product-to-sum formula for the symmetric elements `threaded a = e a + e (-a)`. -/
theorem threaded_mul_threaded (a b : Λ) :
    threaded q ω a * threaded q ω b =
      ((q ^ ω a b : Rˣ) : R) • threaded q ω (a + b) +
        ((q ^ (-ω a b) : Rˣ) : R) • threaded q ω (a - b) := by
  apply Subtype.ext
  have h1 : ω a (-b) = -ω a b := by simp
  have h2 : ω (-a) b = -ω a b := by simp
  have h3 : ω (-a) (-b) = ω a b := by simp
  simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul, coe_threaded, mul_add,
    add_mul, e_mul_e, h1, h2, h3, smul_add, neg_add, sub_eq_add_neg, neg_neg]
  rw [add_comm (-a) b]
  abel

/-- The symmetric element at `0` is `2`. -/
theorem threaded_zero : threaded q ω (0 : Λ) = 2 := by
  apply Subtype.ext
  rw [coe_threaded, neg_zero, e_zero, one_add_one_eq_two]
  rfl

/-- The symmetric elements at `a` and `-a` coincide. -/
theorem threaded_neg (a : Λ) : threaded q ω (-a) = threaded q ω a := by
  apply Subtype.ext
  rw [coe_threaded, coe_threaded, neg_neg, add_comm]

variable {Λ' : Type*} [AddCommGroup Λ'] {ω' : Λ' →+ Λ' →+ ℤ}

/-- Functoriality of the quantum torus: an additive map `φ : Λ →+ Λ'` that carries the form `ω`
to `ω'` induces the algebra map `e a ↦ e (φ a)`. -/
noncomputable def map (φ : Λ →+ Λ') (h : ∀ a b, ω' (φ a) (φ b) = ω a b) :
    QuantumTorus R q ω →ₐ[R] QuantumTorus R q ω' :=
  lift (fun a => e q ω' (φ a)) (fun a b => by rw [e_mul_e, h, map_add])
    (by rw [map_zero, e_zero])

/-- `map φ` sends `e a` to `e (φ a)`. -/
theorem map_e (φ : Λ →+ Λ') (h : ∀ a b, ω' (φ a) (φ b) = ω a b) (a : Λ) :
    map (q := q) φ h (e q ω a) = e q ω' (φ a) :=
  lift_e _ _ _ a

/-- The contravariant form of functoriality: an additive map `φ : Λ →+ Λ'` with
`ω' (φ b) (φ a) = ω a b` induces an algebra map into the opposite algebra, `e a ↦ op (e (φ a))`,
that is, an anti-homomorphism of quantum tori. -/
noncomputable def mapOp (φ : Λ →+ Λ') (h : ∀ a b, ω' (φ b) (φ a) = ω a b) :
    QuantumTorus R q ω →ₐ[R] (QuantumTorus R q ω')ᵐᵒᵖ :=
  lift (fun a => MulOpposite.op (e q ω' (φ a)))
    (fun a b => by
      rw [← MulOpposite.op_mul, e_mul_e, h, MulOpposite.op_smul, map_add, add_comm])
    (by rw [map_zero, e_zero, MulOpposite.op_one])

/-- `mapOp φ` sends `e a` to `op (e (φ a))`. -/
theorem mapOp_e (φ : Λ →+ Λ') (h : ∀ a b, ω' (φ b) (φ a) = ω a b) (a : Λ) :
    mapOp (q := q) φ h (e q ω a) = MulOpposite.op (e q ω' (φ a)) :=
  lift_e _ _ _ a

/-- For `a` with `ω a a = 0`, the map `n ↦ e (n • a)` is multiplicative. -/
theorem eUnit_zsmul_mul (a : Λ) (h : ω a a = 0) (m n : ℤ) :
    eUnit q ω (m • a) * eUnit q ω (n • a) = eUnit q ω ((m + n) • a) := by
  apply Units.ext
  have h0 : ω (m • a) (n • a) = 0 := by simp [h]
  rw [Units.val_mul, coe_eUnit, coe_eUnit, coe_eUnit, e_mul_e, h0, zpow_zero, Units.val_one,
    one_smul, add_smul]

/-- For `a` with `ω a a = 0`, the powers of the unit `e a` are the units `e (n • a)`. -/
theorem eUnit_zpow (a : Λ) (h : ω a a = 0) (n : ℤ) :
    eUnit q ω a ^ n = eUnit q ω (n • a) := by
  have h1 : eUnit q ω ((1 : ℤ) • a) = eUnit q ω a := by rw [one_smul]
  induction n using Int.induction_on with
  | zero =>
    apply Units.ext
    rw [zpow_zero, zero_smul, coe_eUnit, e_zero, Units.val_one]
  | succ n ih =>
    rw [zpow_add, zpow_one, ih, ← eUnit_zsmul_mul a h, h1]
  | pred n ih =>
    rw [zpow_sub, zpow_one, ih, mul_inv_eq_iff_eq_mul]
    conv_rhs => rw [← h1]
    rw [eUnit_zsmul_mul a h, sub_add_cancel]

/-- The coordinates of the generator `e a` in the basis `e`. -/
theorem repr_e (a : Λ) : (basis q ω).repr (e q ω a) = Finsupp.single a 1 := by
  rw [← basis_apply, Module.Basis.repr_self]

/-- The involution `sigma` acts on coordinates by `a ↦ -a`. -/
theorem repr_sigma (x : QuantumTorus R q ω) (a : Λ) :
    (basis q ω).repr (sigma q ω x) a = (basis q ω).repr x (-a) := by
  have h : ((Finsupp.lapply a).comp ((basis q ω).repr : QuantumTorus R q ω →ₗ[R] Λ →₀ R)).comp
        (sigma q ω : QuantumTorus R q ω ≃ₐ[R] QuantumTorus R q ω).toLinearMap =
      (Finsupp.lapply (-a)).comp ((basis q ω).repr : QuantumTorus R q ω →ₗ[R] Λ →₀ R) := by
    apply linearMap_ext
    intro b
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, sigma_e, LinearEquiv.coe_coe,
      repr_e, Finsupp.lapply_apply]
    classical
    rw [Finsupp.single_apply, Finsupp.single_apply]
    simp only [neg_eq_iff_eq_neg]
  exact congrArg (fun f => f x) h

/-- The symmetric part of the quantum torus is spanned, as a module, by `1` and the symmetric
elements `e a + e (-a)`, provided `Λ` has no element of order two. -/
theorem symmetricSubalgebra_toSubmodule (h2 : ∀ a : Λ, a + a = 0 → a = 0) :
    Subalgebra.toSubmodule (symmetricSubalgebra q ω) =
      Submodule.span R
        (insert 1 (Set.range fun a => (threaded q ω a : QuantumTorus R q ω))) := by
  classical
  apply le_antisymm
  · intro x hx
    rw [Subalgebra.mem_toSubmodule, mem_symmetricSubalgebra] at hx
    generalize hn : ((basis q ω).repr x).support.card = n
    induction n using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      by_cases hs : ((basis q ω).repr x).support = ∅
      · have hx0 : x = 0 := by
          rw [Finsupp.support_eq_empty] at hs
          exact (basis q ω).repr.map_eq_zero_iff.mp hs
        rw [hx0]
        exact Submodule.zero_mem _
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        set c := (basis q ω).repr x a with hc
        have hc0 : c ≠ 0 := Finsupp.mem_support_iff.mp ha
        by_cases ha0 : a = 0
        · -- remove the coefficient of `1`
          set x' := x - c • (1 : QuantumTorus R q ω) with hx'
          have hx'σ : sigma q ω x' = x' := by
            rw [hx', map_sub, map_smul, map_one, hx]
          have hrepr : (basis q ω).repr x' = ((basis q ω).repr x).erase 0 := by
            rw [hx', map_sub, map_smul, ← e_zero (q := q) (ω := ω), repr_e]
            ext b
            by_cases hb : b = 0
            · subst hb; simp [hc, ha0]
            · simp [hb]
          have hcard : ((basis q ω).repr x').support.card < n := by
            rw [hrepr, Finsupp.support_erase, ← hn]
            exact Finset.card_erase_lt_of_mem (ha0 ▸ ha)
          have := ih _ hcard hx'σ rfl
          have hxeq : x = x' + c • 1 := by rw [hx']; abel
          rw [hxeq]
          exact Submodule.add_mem _ this
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        · -- remove the coefficients of `e a` and `e (-a)`
          have hneg : -a ≠ a := fun h => ha0 (h2 a (by
            nth_rewrite 1 [← h]
            exact neg_add_cancel a))
          have hcneg : (basis q ω).repr x (-a) = c := by
            rw [← repr_sigma, hx]
          set x' := x - c • (threaded q ω a : QuantumTorus R q ω) with hx'
          have hσt : sigma q ω (threaded q ω a : QuantumTorus R q ω) = threaded q ω a :=
            (threaded q ω a).2
          have hx'σ : sigma q ω x' = x' := by
            rw [hx', map_sub, map_smul, hx, hσt]
          have hrepr : (basis q ω).repr x' =
              (((basis q ω).repr x).erase a).erase (-a) := by
            rw [hx', map_sub, map_smul, coe_threaded, map_add, repr_e, repr_e]
            ext b
            by_cases hb : b = a
            · subst hb
              simp [hneg, hc, Finsupp.erase_ne hneg.symm]
            · by_cases hb' : b = -a
              · subst hb'
                simp [hneg.symm, hcneg]
              · simp [hb, hb']
          have hcard : ((basis q ω).repr x').support.card < n := by
            rw [hrepr, Finsupp.support_erase, Finsupp.support_erase, ← hn]
            exact lt_of_le_of_lt (Finset.card_le_card (Finset.erase_subset _ _))
              (Finset.card_erase_lt_of_mem ha)
          have := ih _ hcard hx'σ rfl
          have hxeq : x = x' + c • (threaded q ω a : QuantumTorus R q ω) := by rw [hx']; abel
          rw [hxeq]
          exact Submodule.add_mem _ this
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨a, rfl⟩)))
  · rw [Submodule.span_le]
    rintro x (rfl | ⟨a, rfl⟩)
    · exact (symmetricSubalgebra q ω).one_mem
    · exact (threaded q ω a).2

/-- Over a ring in which `2` is invertible, and for `Λ` without elements of order two, the
symmetric part of the quantum torus is spanned by the symmetric elements `e a + e (-a)`. -/
theorem symmetricSubalgebra_toSubmodule_of_invertible [Invertible (2 : R)]
    (h2 : ∀ a : Λ, a + a = 0 → a = 0) :
    Subalgebra.toSubmodule (symmetricSubalgebra q ω) =
      Submodule.span R (Set.range fun a => (threaded q ω a : QuantumTorus R q ω)) := by
  rw [symmetricSubalgebra_toSubmodule h2]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x (rfl | hx)
    · have h1 : (1 : QuantumTorus R q ω) = (⅟2 : R) • (threaded q ω (0 : Λ) : QuantumTorus R q ω) := by
        rw [coe_threaded, neg_zero, e_zero, ← two_smul R (1 : QuantumTorus R q ω), smul_smul,
          invOf_mul_self, one_smul]
      rw [SetLike.mem_coe, h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.subset_span hx
  · exact Submodule.span_mono (Set.subset_insert _ _)

end QuantumTorus

end Skein
