/-
The Cartan elements whose values at all weights are Laurent polynomials.
-/
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.RationalLaurent
import Canon.QuantumGroup.DeConciniKac
import Canon.QuantumGroup.RootLattice
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The integral part of the Cartan algebra of the De Concini–Kac form

An element of the group algebra of the root lattice over `k(v)` has a value at every
`m : I → ℤ`, the weight with `α_i ↦ d_i m_i`.  Those all of whose values are Laurent polynomials
are stable under products and under the twists by weights, they contain the image of
`[K_i; 0]`, and the values separate the elements.

* `Uq.cartanEval`, `Uq.cartanTwist`, `Uq.cartanAlgMap`: the values, the twists, and the map to the
  quantum group.
* `Uq.IsLaurentValued`: all values are Laurent polynomials.
* `Uq.eq_zero_of_cartanEval_eq_zero`: the values separate.
-/

noncomputable section

open AddMonoidAlgebra

namespace QuantumGroup

namespace Uq

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I)

/-- The weight with values `d_i m_i` on the simple roots. -/
def scaledWeight (m : I → ℤ) : (I →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun i => zmultiplesHom ℤ ((C.d i : ℤ) * m i)

/-- The weight on a simple root. -/
@[simp]
theorem scaledWeight_single (m : I → ℤ) (i : I) (n : ℤ) :
    scaledWeight C m (Finsupp.single i n) = n * ((C.d i : ℤ) * m i) := by
  simp [scaledWeight]

/-- The weight is additive in `m`. -/
theorem scaledWeight_add (m n : I → ℤ) (μ : I →₀ ℤ) :
    scaledWeight C (m + n) μ = scaledWeight C m μ + scaledWeight C n μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; ring
  | single i a => simp [mul_add]

/-- The pairing with a simple root is such a weight. -/
theorem rootLattice_pairing_eq_scaledWeight (i : I) (μ : I →₀ ℤ) :
    (RootDatum.rootLattice C).pairing i μ = scaledWeight C (fun j => C.cartan j i) μ :=
  rfl

/-- The power of the parameter at the value of a weight. -/
def scaledWeightChar (m : I → ℤ) : Multiplicative (I →₀ ℤ) →* RatFunc k where
  toFun μ := ((genericParameter k ^ scaledWeight C m μ.toAdd : (RatFunc k)ˣ) : RatFunc k)
  map_one' := by simp
  map_mul' μ ν := by rw [toAdd_mul, map_add, zpow_add, Units.val_mul]

/-- The value at `m` of an element of the group algebra of the root lattice. -/
def cartanEval (m : I → ℤ) : AddMonoidAlgebra (RatFunc k) (I →₀ ℤ) →ₐ[RatFunc k] RatFunc k :=
  AddMonoidAlgebra.lift (RatFunc k) (RatFunc k) (I →₀ ℤ) (scaledWeightChar k C m)

/-- The value of a monomial. -/
theorem cartanEval_single (m : I → ℤ) (μ : I →₀ ℤ) (a : RatFunc k) :
    cartanEval k C m (single μ a) =
      a * ((genericParameter k ^ scaledWeight C m μ : (RatFunc k)ˣ) : RatFunc k) := by
  rw [cartanEval, AddMonoidAlgebra.lift_single, smul_eq_mul]
  rfl

/-- The twist of the group algebra by a weight. -/
def cartanTwist (m : I → ℤ) :
    AddMonoidAlgebra (RatFunc k) (I →₀ ℤ) →ₐ[RatFunc k]
      AddMonoidAlgebra (RatFunc k) (I →₀ ℤ) :=
  AddMonoidAlgebra.lift (RatFunc k) _ (I →₀ ℤ)
    { toFun := fun μ => single μ.toAdd (scaledWeightChar k C m μ)
      map_one' := by rw [toAdd_one, map_one, one_def]
      map_mul' := fun μ ν => by rw [toAdd_mul, map_mul, single_mul_single] }

/-- The twist of a monomial. -/
theorem cartanTwist_single (m : I → ℤ) (μ : I →₀ ℤ) (a : RatFunc k) :
    cartanTwist k C m (single μ a) =
      single μ (a * ((genericParameter k ^ scaledWeight C m μ : (RatFunc k)ˣ) : RatFunc k)) := by
  rw [cartanTwist, AddMonoidAlgebra.lift_single]
  exact smul_single a μ _

/-- A twist moves the values. -/
theorem cartanEval_cartanTwist (m n : I → ℤ) (c : AddMonoidAlgebra (RatFunc k) (I →₀ ℤ)) :
    cartanEval k C n (cartanTwist k C m c) = cartanEval k C (m + n) c := by
  induction c using induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single μ a =>
    rw [cartanTwist_single, cartanEval_single, cartanEval_single, scaledWeight_add, zpow_add,
      Units.val_mul, mul_assoc]

/-- All values at weights are Laurent polynomials. -/
def IsLaurentValued (c : AddMonoidAlgebra (RatFunc k) (I →₀ ℤ)) : Prop :=
  ∀ m : I → ℤ, cartanEval k C m c ∈ laurentSubalgebra k k

variable {k C}

/-- Products of Laurent valued elements are Laurent valued. -/
theorem IsLaurentValued.mul {a b : AddMonoidAlgebra (RatFunc k) (I →₀ ℤ)}
    (ha : IsLaurentValued k C a) (hb : IsLaurentValued k C b) :
    IsLaurentValued k C (a * b) := fun m => by
  rw [map_mul]
  exact mul_mem (ha m) (hb m)

/-- Twists of Laurent valued elements are Laurent valued. -/
theorem IsLaurentValued.twist {a : AddMonoidAlgebra (RatFunc k) (I →₀ ℤ)}
    (ha : IsLaurentValued k C a) (m : I → ℤ) :
    IsLaurentValued k C (cartanTwist k C m a) := fun n => by
  rw [cartanEval_cartanTwist]
  exact ha _

/-- The monomials are Laurent valued. -/
theorem isLaurentValued_single (μ : I →₀ ℤ) :
    IsLaurentValued k C (single μ (1 : RatFunc k)) := fun m => by
  rw [cartanEval_single, one_mul]
  exact zpow_mem_adjoin_unit _ _

/-- The unit is Laurent valued. -/
theorem isLaurentValued_one : IsLaurentValued k C 1 := fun m => by
  rw [map_one]
  exact one_mem _

/-- For a unit `x` with `x^±1` in a subring, so is `(x ^ n - x ^ (-n)) / (x - x⁻¹)`. -/
theorem div_zpow_sub_mem {L : Type*} [Field L] {R : Type*} [CommRing R] [Algebra R L]
    (S : Subalgebra R L) (x : Lˣ) (hx : ∀ n : ℤ, ((x ^ n : Lˣ) : L) ∈ S)
    (h0 : (x : L) - ((x⁻¹ : Lˣ) : L) ≠ 0) (n : ℤ) :
    ((x : L) - ((x⁻¹ : Lˣ) : L))⁻¹ * (((x ^ n : Lˣ) : L) - ((x ^ (-n) : Lˣ) : L)) ∈ S := by
  set e : L := ((x : L) - ((x⁻¹ : Lˣ) : L))⁻¹ with he
  have key : ∀ p : ℤ, e * (((x ^ (p + 1) : Lˣ) : L) - ((x ^ (-(p + 1)) : Lˣ) : L)) =
      (x : L) * (e * (((x ^ p : Lˣ) : L) - ((x ^ (-p) : Lˣ) : L))) + ((x ^ (-p) : Lˣ) : L) := by
    intro p
    rw [zpow_add, zpow_one, neg_add, zpow_add, zpow_neg_one, Units.val_mul, Units.val_mul, he]
    linear_combination ((x ^ (-p) : Lˣ) : L) * inv_mul_cancel₀ h0
  induction n using Int.induction_on with
  | zero => simp [zero_mem]
  | succ p ih =>
    rw [key]
    refine add_mem (mul_mem ?_ ih) (hx _)
    simpa using hx 1
  | pred p ih =>
    have h := key (-(p : ℤ) - 1)
    rw [sub_add_cancel] at h
    have h2 : e * (((x ^ (-(p : ℤ) - 1) : Lˣ) : L) - ((x ^ (-(-(p : ℤ) - 1)) : Lˣ) : L)) =
        ((x⁻¹ : Lˣ) : L) * (e * (((x ^ (-(p : ℤ)) : Lˣ) : L) - ((x ^ (-(-(p : ℤ))) : Lˣ) : L)) -
          ((x ^ (-(-(p : ℤ) - 1)) : Lˣ) : L)) := by
      rw [h, add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
    rw [h2]
    refine mul_mem ?_ (sub_mem ih (hx _))
    simpa using hx (-1)

variable (k C)

/-- The element of the group algebra that maps to `[K_i; 0] = (K_i - K_i⁻¹) / (v_i - v_i⁻¹)`. -/
def cartanBracket (i : I) : AddMonoidAlgebra (RatFunc k) (I →₀ ℤ) :=
  (((genericParameter k ^ C.d i : (RatFunc k)ˣ) : RatFunc k) -
      (((genericParameter k ^ C.d i)⁻¹ : (RatFunc k)ˣ) : RatFunc k))⁻¹ •
    (single (Finsupp.single i 1) 1 - single (-Finsupp.single i 1) 1)

/-- `[K_i; 0]` is Laurent valued. -/
theorem isLaurentValued_cartanBracket (i : I) : IsLaurentValued k C (cartanBracket k C i) := by
  intro m
  have h0 := val_sub_val_inv_ne_zero (genericParameter k ^ C.d i)
    (pow_zpow_eq_one _ (genericParameter_zpow_eq_one k) (C.d_pos i).ne')
  rw [cartanBracket, map_smul, map_sub, cartanEval_single, cartanEval_single, map_neg,
    scaledWeight_single, one_mul, one_mul, one_mul, ← mul_neg, zpow_mul, zpow_mul, zpow_natCast,
    smul_eq_mul]
  refine div_zpow_sub_mem _ _ (fun n => ?_) h0 (m i)
  rw [← zpow_natCast, ← zpow_mul]
  exact zpow_mem_adjoin_unit _ _

/-- **The values separate the elements of the group algebra.** -/
theorem eq_zero_of_cartanEval_eq_zero {c : AddMonoidAlgebra (RatFunc k) (I →₀ ℤ)}
    (hc : ∀ m, cartanEval k C m c = 0) : c = 0 := by
  let χ : (I →₀ ℤ) → (Multiplicative (I → ℤ) →* RatFunc k) := fun μ =>
    { toFun := fun m => scaledWeightChar k C m.toAdd (Multiplicative.ofAdd μ)
      map_one' := by
        show ((genericParameter k ^ scaledWeight C 0 μ : (RatFunc k)ˣ) : RatFunc k) = 1
        have h : scaledWeight C 0 μ = 0 := by
          have := scaledWeight_add C 0 0 μ
          rw [add_zero] at this
          omega
        rw [h, zpow_zero, Units.val_one]
      map_mul' := fun m n => by
        show ((genericParameter k ^ scaledWeight C (m.toAdd + n.toAdd) μ : (RatFunc k)ˣ) :
          RatFunc k) = _
        rw [scaledWeight_add, zpow_add, Units.val_mul]
        rfl }
  have hinj : Function.Injective χ := by
    classical
    intro μ ν h
    ext i
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single i 1))
    change ((genericParameter k ^ scaledWeight C (Pi.single i 1) μ : (RatFunc k)ˣ) : RatFunc k) =
      ((genericParameter k ^ scaledWeight C (Pi.single i 1) ν : (RatFunc k)ˣ) : RatFunc k) at h1
    have hval : ∀ ρ : I →₀ ℤ, scaledWeight C (Pi.single i 1) ρ = ρ i * C.d i := by
      intro ρ
      induction ρ using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, ha, hb, Finsupp.add_apply, add_mul]
      | single j a =>
        rw [scaledWeight_single]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
    have h2 : genericParameter k ^ (μ i * C.d i - ν i * C.d i) = 1 := by
      rw [zpow_sub, ← hval, ← hval, Units.ext h1, mul_inv_cancel]
    have h3 := genericParameter_zpow_eq_one k _ h2
    have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
    exact mul_right_cancel₀ hd (by omega)
  have hli := (linearIndependent_monoidHom (Multiplicative (I → ℤ)) (RatFunc k)).comp χ hinj
  have hlc : ∀ (m : Multiplicative (I → ℤ)) (e : AddMonoidAlgebra (RatFunc k) (I →₀ ℤ)),
      Finsupp.linearCombination (RatFunc k) (fun μ => (χ μ : _ → RatFunc k)) e.coeff m =
        cartanEval k C m.toAdd e := by
    intro m e
    induction e using induction_linear with
    | zero => simp
    | add a b ha hb => simp only [coeff_add, map_add, Pi.add_apply, ha, hb]
    | single μ a =>
      rw [coeff_single, Finsupp.linearCombination_single, cartanEval_single, Pi.smul_apply,
        smul_eq_mul]
      rfl
  have h := linearIndependent_iff.mp hli c.coeff
    (funext fun m => (hlc m c).trans (hc m.toAdd))
  exact coeff_injective (by rw [h, coeff_zero])

/-- The map of the group algebra of the root lattice to the quantum group, `μ ↦ K_μ`. -/
def cartanAlgMap : AddMonoidAlgebra (RatFunc k) (I →₀ ℤ) →ₐ[RatFunc k]
    Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) :=
  AddMonoidAlgebra.lift (RatFunc k) _ (I →₀ ℤ)
    { toFun := fun μ => K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) μ.toAdd
      map_one' := by rw [toAdd_one, K_zero]
      map_mul' := fun μ ν => by rw [toAdd_mul, K_mul_K] }

/-- The image of a monomial. -/
theorem cartanAlgMap_single (μ : I →₀ ℤ) (a : RatFunc k) :
    cartanAlgMap k C (single μ a) =
      a • K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) μ := by
  rw [cartanAlgMap, AddMonoidAlgebra.lift_single]
  rfl

/-- The map to the quantum group is injective. -/
theorem cartanAlgMap_injective : Function.Injective (cartanAlgMap k C) := by
  have h : ∀ e, cartanAlgMap k C e = Finsupp.linearCombination (RatFunc k)
      (K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) e.coeff := by
    intro e
    induction e using induction_linear with
    | zero => simp
    | add a b ha hb => simp only [coeff_add, map_add, ha, hb]
    | single μ a => rw [coeff_single, Finsupp.linearCombination_single, cartanAlgMap_single]
  intro a b hab
  rw [h, h] at hab
  exact coeff_injective (linearIndependent_K (RatFunc k) (genericParameter k) _ hab)

/-- Its range is the subalgebra generated by the `K_μ`. -/
theorem range_cartanAlgMap :
    (cartanAlgMap k C).range = Algebra.adjoin (RatFunc k)
      (Set.range (K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))) := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨e, rfl⟩
    change cartanAlgMap k C e ∈ _
    induction e using induction_linear with
    | zero => simp [zero_mem]
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | single μ a =>
      rw [cartanAlgMap_single]
      exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self μ)) a
  · rintro _ ⟨μ, rfl⟩
    exact ⟨single μ 1, (cartanAlgMap_single k C μ 1).trans (one_smul _ _)⟩

/-- A Cartan element passes `F_i` by a twist. -/
theorem cartanAlgMap_mul_F (c : AddMonoidAlgebra (RatFunc k) (I →₀ ℤ)) (i : I) :
    cartanAlgMap k C c * F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i =
      F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i *
        cartanAlgMap k C (cartanTwist k C (fun j => -C.cartan j i) c) := by
  induction c using induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
  | single μ a =>
    have hneg : scaledWeight C (fun j => -C.cartan j i) μ =
        -(RootDatum.rootLattice C).pairing i μ := by
      rw [rootLattice_pairing_eq_scaledWeight]
      induction μ using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, neg_add, ha, hb]
      | single j a => simp
    rw [cartanTwist_single, cartanAlgMap_single, cartanAlgMap_single, smul_mul_assoc, K_mul_F,
      smul_smul, mul_smul_comm, hneg]

/-- `E_i` passes a Cartan element by a twist. -/
theorem E_mul_cartanAlgMap (c : AddMonoidAlgebra (RatFunc k) (I →₀ ℤ)) (i : I) :
    E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i * cartanAlgMap k C c =
      cartanAlgMap k C (cartanTwist k C (fun j => -C.cartan j i) c) *
        E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i := by
  induction c using induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
  | single μ a =>
    have hneg : scaledWeight C (fun j => -C.cartan j i) μ =
        -(RootDatum.rootLattice C).pairing i μ := by
      rw [rootLattice_pairing_eq_scaledWeight]
      induction μ using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, neg_add, ha, hb]
      | single j a => simp
    rw [cartanTwist_single, cartanAlgMap_single, cartanAlgMap_single, smul_mul_assoc, K_mul_E,
      smul_smul, mul_smul_comm, hneg, mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel,
      zpow_zero, Units.val_one, mul_one]

/-- The bracket of `E_i` and `F_i` is the image of `[K_i; 0]`. -/
theorem E_mul_F_eq_cartanBracket (i : I) :
    E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i *
        F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i =
      F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i *
          E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i +
        cartanAlgMap k C (cartanBracket k C i) := by
  rw [cartanBracket, map_smul, map_sub, cartanAlgMap_single, cartanAlgMap_single, one_smul, one_smul,
    ← sub_eq_iff_eq_add', E_mul_F_sub]
  rfl

end Uq

end QuantumGroup
