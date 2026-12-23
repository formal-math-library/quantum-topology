import Canon.Lemmas.Subfactor.Haagerup.FusionSquare
import Canon.Lemmas.Subfactor.SubalgebraPairing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The bimodule induced from a subalgebra

Let `N` be a subalgebra of a complex algebra `A` with a map `E : A → N` of bimodules over `N` and
a finite dual basis `c`, `cs`. The bimodule `A ⊗_N A` over `A` carries the multiplication
`[x ⊗ y] [x' ⊗ y'] = [x ⊗ E (y x') y']` and the map `[x ⊗ y] ↦ x y` to `A`. With the element
`Ω = ∑ j, [c j ⊗ cs j]` they make it its own dual. When only the scalars commute with `N` in `A`,
the maps from `A` to `A ⊗_N A` form a line, and when `∑ j, c j * cs j = r` with `r ≠ 0, 1, 2` the
multiplication has a non-zero component on the complement of `A` in `A ⊗_N A`.

## Main definitions

* `FarTopology.Subfactor.inducedBimod N`: the bimodule `A ⊗_N A` over `A`.
* `FarTopology.Subfactor.inducedBimod.exactPairing`: it is its own dual.

## Main results

* `FarTopology.Subfactor.inducedBimod.finrank_unit_hom`
* `FarTopology.Subfactor.inducedBimod.coord_tmul_one`: the dual basis `[c j ⊗ 1]` over `A`.
* `FarTopology.Subfactor.inducedBimod.exists_complement_mul`
-/

open CategoryTheory MonoidalCategory TensorProduct MulOpposite Subfactor Module ModuleCat.Algebra

universe u

namespace FarTopology.Subfactor

variable {A : Type u} [Ring A] [Algebra ℂ A] (N : Subalgebra ℂ A)

/-- The bimodule `A ⊗_N A` over `A`, as a module over the enveloping algebra. -/
noncomputable def inducedModule : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ) :=
  bimodTensor (algBimod (AlgHom.id ℂ A) N.val) (algBimod N.val (AlgHom.id ℂ A))

/-- The bimodule `A ⊗_N A` in the tensor category of bimodules over `A`. -/
noncomputable abbrev inducedBimod : BimodCatB ℂ A :=
  inducedModule N

namespace inducedBimod

/-- The class of `x ⊗ y` in `A ⊗_N A`. -/
noncomputable def tmul (x y : A) : (inducedModule N) :=
  bimodTensor.tmul (algBimod.equiv (AlgHom.id ℂ A) N.val x)
    (algBimod.equiv N.val (AlgHom.id ℂ A) y)

/-- The class of a pure tensor is additive in the second factor. -/
theorem tmul_add (x y y' : A) : tmul N x (y + y') = tmul N x y + tmul N x y' :=
  (congrArg _ (map_add (algBimod.equiv N.val (AlgHom.id ℂ A)) y y')).trans
    (bimodTensor.tmul_add _ _ _)

/-- The class of a pure tensor is additive in the first factor. -/
theorem add_tmul (x x' y : A) : tmul N (x + x') y = tmul N x y + tmul N x' y :=
  (congrArg (fun z => bimodTensor.tmul z _)
    (map_add (algBimod.equiv (AlgHom.id ℂ A) N.val) x x')).trans (bimodTensor.add_tmul _ _ _)

/-- The class of a pure tensor commutes with finite sums in the second factor. -/
theorem tmul_sum {κ : Type*} [Fintype κ] (x : A) (y : κ → A) :
    tmul N x (∑ i, y i) = ∑ i, tmul N x (y i) :=
  map_sum (AddMonoidHom.mk' (tmul N x) (tmul_add N x)) y Finset.univ

/-- The class of a pure tensor commutes with finite sums in the first factor. -/
theorem sum_tmul {κ : Type*} [Fintype κ] (x : κ → A) (y : A) :
    tmul N (∑ i, x i) y = ∑ i, tmul N (x i) y :=
  map_sum (AddMonoidHom.mk' (fun x => tmul N x y) fun x x' => add_tmul N x x' y) x Finset.univ

/-- An element of `N` passes from the first factor to the second. -/
theorem tmul_mul_mem (x y : A) {n : A} (hn : n ∈ N) : tmul N (x * n) y = tmul N x (n * y) := by
  have h := bimodTensor.tmul_balanced (algBimod.equiv (AlgHom.id ℂ A) N.val x) (⟨n, hn⟩ : N)
    (algBimod.equiv N.val (AlgHom.id ℂ A) y)
  rw [algBimod.smul_equiv, algBimod.smul_equiv] at h
  simp only [AlgHom.id_apply, Subalgebra.coe_val, one_mul, unop_one, mul_one, unop_op] at h
  exact h

/-- The two actions on a pure tensor. -/
theorem smul_tmul (a : A) (b : Aᵐᵒᵖ) (x y : A) :
    (a ⊗ₜ[ℂ] b) • tmul N x y = tmul N (a * x) (y * b.unop) := by
  refine (bimodTensor.smul_tmul a b _ _).trans ?_
  rw [algBimod.smul_equiv, algBimod.smul_equiv]
  simp [tmul]

/-- The classes of pure tensors generate `A ⊗_N A`. -/
theorem induction {p : (inducedModule N) → Prop} (h : ∀ x y, p (tmul N x y))
    (hadd : ∀ s t, p s → p t → p (s + t)) (t : (inducedModule N)) : p t := by
  refine bimodTensor.induction (fun x y => ?_) hadd t
  obtain ⟨x, rfl⟩ := (algBimod.equiv (AlgHom.id ℂ A) N.val).surjective x
  obtain ⟨y, rfl⟩ := (algBimod.equiv N.val (AlgHom.id ℂ A)).surjective y
  exact h x y

section Lift

variable {P : Type u} [AddCommGroup P] (f : A →+ A →+ P)
  (hf : ∀ x, ∀ n ∈ N, ∀ y, f (x * n) y = f x (n * y))

/-- The biadditive map `f` on the two factors of `A ⊗_N A`. -/
noncomputable def liftAux :
    (algBimod (AlgHom.id ℂ A) N.val) →+ (algBimod N.val (AlgHom.id ℂ A)) →+ P :=
  AddMonoidHom.mk' (fun x => (f ((algBimod.equiv (AlgHom.id ℂ A) N.val).symm x)).comp
      (algBimod.equiv N.val (AlgHom.id ℂ A)).symm.toAddMonoidHom)
    fun x x' => AddMonoidHom.ext fun y => by simp

/-- `liftAux` is `f` read through the two identifications with `A`. -/
theorem liftAux_apply (x : algBimod (AlgHom.id ℂ A) N.val) (y : algBimod N.val (AlgHom.id ℂ A)) :
    liftAux N f x y = f ((algBimod.equiv (AlgHom.id ℂ A) N.val).symm x)
      ((algBimod.equiv N.val (AlgHom.id ℂ A)).symm y) := rfl

include hf in
/-- `liftAux` is balanced over `N`. -/
theorem lift_balanced (x : algBimod (AlgHom.id ℂ A) N.val) (n : N)
    (y : algBimod N.val (AlgHom.id ℂ A)) :
    liftAux N f (((1 : A) ⊗ₜ[ℂ] op n) • x) y = liftAux N f x ((n ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • y) := by
  rw [liftAux_apply, liftAux_apply, algBimod.equiv_symm_smul, algBimod.equiv_symm_smul]
  simpa using hf _ _ n.2 _

/-- The additive map out of `A ⊗_N A` induced by a biadditive map balanced over `N`. -/
noncomputable def lift : (inducedModule N) →+ P :=
  bimodTensor.liftAddHom (liftAux N f)
    (bimodTensor.base_smul_balanced (liftAux N f) (lift_balanced N f hf)) (lift_balanced N f hf)

/-- The lift of `f` takes `[x ⊗ y]` to `f x y`. -/
theorem lift_tmul (x y : A) : lift N f hf (tmul N x y) = f x y :=
  (bimodTensor.liftAddHom_tmul (liftAux N f) _ (lift_balanced N f hf) _ _).trans
    (by rw [liftAux_apply, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply])

end Lift

variable {N} {E : A →ₗ[ℂ] A} (hEN : ∀ x, E x ∈ N) (hEl : ∀ a ∈ N, ∀ x, E (a * x) = a * E x)
  (hEr : ∀ a ∈ N, ∀ x, E (x * a) = E x * a)

/-- The map `[x ⊗ y] ↦ E (a x) y` to `A`. -/
noncomputable def coord (a : A) : (inducedModule N) →+ A :=
  lift N (AddMonoidHom.mk' (fun x => AddMonoidHom.mulLeft (E (a * x))) fun x x' =>
    AddMonoidHom.ext fun y => by simp [mul_add, add_mul]) fun x n hn y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.coe_mulLeft]
      rw [← mul_assoc a, hEr n hn, mul_assoc]

/-- The value of a coordinate on a pure tensor. -/
theorem coord_tmul (a x y : A) : coord hEr a (tmul N x y) = E (a * x) * y := lift_tmul N _ _ x y

/-- The map `[x ⊗ y] ↦ [1 ⊗ E (x) y]`. -/
noncomputable def squash : (inducedModule N) →+ (inducedModule N) :=
  (AddMonoidHom.mk' (tmul N 1) (tmul_add N 1)).comp (coord hEr 1)

/-- The value of `squash` on a pure tensor. -/
theorem squash_tmul (x y : A) : squash hEr (tmul N x y) = tmul N 1 (E x * y) := by
  simp [squash, coord_tmul]

/-- `squash` commutes with the right action of `A`. -/
theorem squash_smul_right (a : A) (t : (inducedModule N)) :
    squash hEr (((1 : A) ⊗ₜ[ℂ] op a) • t) = ((1 : A) ⊗ₜ[ℂ] op a) • squash hEr t := by
  induction t using induction with
  | h x y => rw [smul_tmul, squash_tmul, squash_tmul, smul_tmul]; simp [mul_assoc]
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

include hEl in
/-- `squash` commutes with the left action of `N`. -/
theorem squash_smul_mem {n : A} (hn : n ∈ N) (t : (inducedModule N)) :
    squash hEr ((n ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • t) = (n ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • squash hEr t := by
  induction t using induction with
  | h x y =>
    rw [smul_tmul, squash_tmul, squash_tmul, smul_tmul, hEl n hn]
    simp only [unop_one, mul_one, mul_assoc]
    rw [← tmul_mul_mem N 1 _ hn, one_mul]
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

/-- The product `([x ⊗ y], t) ↦ x • squash (y • t)`. -/
noncomputable def mulAddHom :
    (inducedModule N) →+ (inducedModule N) →+
      (inducedModule N) :=
  lift N
    (AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y =>
        AddMonoidHom.mk' (fun t => (x ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) •
          squash hEr ((y ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • t))
          fun t t' => by rw [smul_add, map_add, smul_add])
        fun y y' => AddMonoidHom.ext fun t => by
          simp [TensorProduct.add_tmul, add_smul, smul_add])
      fun x x' => AddMonoidHom.ext fun y => AddMonoidHom.ext fun t => by
        simp [TensorProduct.add_tmul, add_smul])
    fun x n hn y => AddMonoidHom.ext fun t => by
      simp only [AddMonoidHom.mk'_apply]
      rw [show ((n * y) ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) = (n ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) * (y ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) by simp,
        mul_smul, squash_smul_mem hEl hEr hn, ← mul_smul]
      simp

/-- The product with a pure tensor on the left. -/
theorem mulAddHom_tmul (x y : A) (t : (inducedModule N)) :
    mulAddHom hEl hEr (tmul N x y) t =
      (x ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • squash hEr ((y ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • t) :=
  (congrArg (fun g : (inducedModule N) →+ (inducedModule N) => g t)
    (lift_tmul N _ _ x y)).trans rfl

/-- The multiplication `[x ⊗ y] ⊗ [x' ⊗ y'] ↦ [x ⊗ E (y x') y']`. -/
noncomputable def mul :
    bimodTensor (A := A) (B := A) (C := A) (inducedModule N) (inducedModule N) ⟶ inducedModule N :=
  bimodTensor.homOfBalanced (k := ℂ) (A := A) (B := A) (C := A) (X := inducedModule N)
    (Y := inducedModule N) (Z := inducedModule N) (mulAddHom hEl hEr)
    (fun s a t => by
      induction s using induction with
      | h x y =>
        rw [smul_tmul, mulAddHom_tmul, mulAddHom_tmul, ← mul_smul]
        simp
      | hadd s s' hs hs' =>
        rw [smul_add, map_add, map_add]
        exact congrArg₂ (· + ·) hs hs')
    fun a c s t => by
      induction s using induction with
      | h x y =>
        rw [smul_tmul, mulAddHom_tmul, mulAddHom_tmul, ← mul_smul]
        simp only [unop_one, mul_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [show (y ⊗ₜ[ℂ] c : A ⊗[ℂ] Aᵐᵒᵖ) = ((1 : A) ⊗ₜ[ℂ] op c.unop) * (y ⊗ₜ[ℂ] 1) by simp,
          mul_smul, squash_smul_right hEr, ← mul_smul, ← mul_smul]
        simp
      | hadd s s' hs hs' =>
        rw [smul_add, map_add, map_add]
        exact (congrArg₂ (· + ·) hs hs').trans (smul_add _ _ _).symm

/-- The multiplication on two pure tensors. -/
theorem mul_tmul (x y x' y' : A) :
    (mul hEl hEr).hom (bimodTensor.tmul (tmul N x y) (tmul N x' y')) =
      tmul N x (E (y * x') * y') :=
  (bimodTensor.homOfBalanced_tmul (k := ℂ) (A := A) (B := A) (C := A)
    (X := inducedModule N) (Y := inducedModule N) (Z := inducedModule N) _ _ _ _ _).trans (by
    rw [mulAddHom_tmul, smul_tmul, squash_tmul, smul_tmul]
    simp)

/-- The additive map `[x ⊗ y] ↦ x y`. -/
noncomputable def product : (inducedModule N) →+ A :=
  lift N AddMonoidHom.mul fun x n _ y => mul_assoc x n y

/-- `product` takes `[x ⊗ y]` to `x y`. -/
theorem product_tmul (x y : A) : product (tmul N x y) = x * y := lift_tmul N _ _ x y

/-- The map `[x ⊗ y] ↦ x y` of bimodules. -/
noncomputable def toUnit : inducedModule N ⟶ regularBimod ℂ A :=
  bimodTensor.homOfPure (k := ℂ) (A := A) (B := A) (X := inducedModule N)
    (Z := regularBimod ℂ A) ((regularBimod.equiv ℂ A).toAddMonoidHom.comp product)
    fun a b t => by
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      induction t using induction with
      | h x y =>
        rw [smul_tmul, product_tmul, product_tmul, regularBimod.smul_equiv]
        simp [mul_assoc]
      | hadd s t hs ht => simp only [smul_add, map_add, hs, ht]

/-- `toUnit` takes `[x ⊗ y]` to `x y`. -/
theorem toUnit_tmul (x y : A) :
    (toUnit (N := N)).hom (tmul N x y) = regularBimod.equiv ℂ A (x * y) :=
  congrArg (regularBimod.equiv ℂ A) (product_tmul (N := N) x y)

variable {ι : Type*} [Fintype ι] (c cs : ι → A) (hb : ∀ x, ∑ j, c j * E (cs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * c j) * cs j = x)

/-- The element `∑ j, [c j ⊗ cs j]`. -/
noncomputable def omega : (inducedModule N) := ∑ j, tmul N (c j) (cs j)

include hEN hb hbs in
/-- The two actions of `A` agree on `omega`. -/
theorem omega_central (a : A) :
    (a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • omega (N := N) c cs = ((1 : A) ⊗ₜ[ℂ] op a) • omega (N := N) c cs := by
  simp only [omega, Finset.smul_sum, smul_tmul, unop_one, unop_op, mul_one, one_mul]
  have h1 : ∀ j, tmul N (a * c j) (cs j) = ∑ l, tmul N (c l) (E (cs l * (a * c j)) * cs j) :=
    fun j => by
      conv_lhs => rw [← hb (a * c j), sum_tmul]
      exact Finset.sum_congr rfl fun l _ => tmul_mul_mem N _ _ (hEN _)
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← tmul_sum]
  congr 1
  conv_rhs => rw [← hbs (cs l * a)]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc]

/-- The map `a ↦ a Ω` from the unit bimodule. -/
noncomputable def ofUnit : regularBimod ℂ A ⟶ inducedModule N :=
  centralHom (omega (N := N) c cs) (omega_central hEN c cs hb hbs)

/-- The map from the unit bimodule takes `1` to `omega`. -/
theorem ofUnit_one :
    (ofUnit hEN c cs hb hbs).hom (regularBimod.equiv ℂ A 1) = omega (N := N) c cs :=
  centralHom_one _ _

include hEN hb in
/-- An element is the sum of its coordinates along the classes `[c j ⊗ 1]`. -/
theorem sum_coord (t : (inducedModule N)) :
    ∑ j, ((1 : A) ⊗ₜ[ℂ] op (coord hEr (cs j) t)) • tmul N (c j) 1 = t := by
  induction t using induction with
  | h x y =>
    conv_rhs => rw [← hb x, sum_tmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coord_tmul, smul_tmul, tmul_mul_mem N _ _ (hEN _)]
    simp
  | hadd s t hs ht =>
    simp only [map_add, MulOpposite.op_add, TensorProduct.tmul_add, add_smul,
      Finset.sum_add_distrib, hs, ht]

/-- A coordinate commutes with the right action of `A`. -/
theorem coord_smul_right (a b : A) (t : (inducedModule N)) :
    coord hEr a (((1 : A) ⊗ₜ[ℂ] op b) • t) = coord hEr a t * b := by
  induction t using induction with
  | h x y => rw [smul_tmul, coord_tmul, coord_tmul]; simp [mul_assoc]
  | hadd s t hs ht => simp only [smul_add, map_add, hs, ht, add_mul]

/-- The left action of `b` moves the coordinate at `a` to the coordinate at `a b`. -/
theorem coord_smul_left (a b : A) (t : (inducedModule N)) :
    coord hEr a ((b ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • t) = coord hEr (a * b) t := by
  induction t using induction with
  | h x y => rw [smul_tmul, coord_tmul, coord_tmul]; simp [mul_assoc]
  | hadd s t hs ht => simp only [smul_add, map_add, hs, ht]

omit [Fintype ι] in
/-- The value of a coordinate on a member of the dual basis. -/
theorem coord_tmul_one (i j : ι) : coord hEr (cs i) (tmul N (c j) 1) = E (cs i * c j) := by
  rw [coord_tmul, mul_one]

include hEN hEl hEr hb in
/-- An element on which the two actions of `A` agree is a multiple of `omega` when only the
scalars commute with `N`. -/
theorem eq_smul_omega (hirr : ∀ z : A, (∀ n ∈ N, n * z = z * n) → ∃ w : ℂ, z = w • 1)
    (t : (inducedModule N))
    (ht : ∀ a : A, (a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • t = ((1 : A) ⊗ₜ[ℂ] op a) • t) :
    ∃ w : ℂ, t = w • omega (N := N) c cs := by
  obtain ⟨w, hw⟩ := hirr (coord hEr 1 t) fun n hn => by
    rw [← coord_smul_right, ← ht, coord_smul_left, one_mul]
    clear ht
    induction t using induction with
    | h x y => rw [coord_tmul, coord_tmul, one_mul, hEl n hn, mul_assoc]
    | hadd s t hs ht => simp only [map_add, mul_add, hs, ht]
  refine ⟨w, ?_⟩
  conv_lhs => rw [← sum_coord hEN hEr c cs hb t]
  rw [omega, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : coord hEr (cs j) t = w • cs j := by
    rw [← one_mul (cs j), ← coord_smul_left, ht, coord_smul_right, hw, smul_mul_assoc, one_mul]
  rw [h, MulOpposite.op_smul, TensorProduct.tmul_smul, smul_assoc, smul_tmul]
  simp

include hEN hEl hEr hb hbs in
/-- **The maps from the unit bimodule form a line.** -/
theorem finrank_unit_hom (hirr : ∀ z : A, (∀ n ∈ N, n * z = z * n) → ∃ w : ℂ, z = w • 1)
    {r : ℂ} (hr : ∑ j, c j * cs j = r • 1) (hr0 : r ≠ 0) [Nontrivial A] :
    finrank ℂ (𝟙_ (BimodCatB ℂ A) ⟶ inducedBimod N) = 1 := by
  refine (finrank_eq_one_iff_of_nonzero' (ofUnit hEN c cs hb hbs) fun h => ?_).2 fun f => ?_
  · have h1 : (toUnit (N := N)).hom (omega (N := N) c cs) = 0 := by
      rw [← ofUnit_one hEN c cs hb hbs, h]
      exact map_zero (toUnit (N := N)).hom
    rw [omega] at h1
    have h2 : regularBimod.equiv ℂ A (∑ j, c j * cs j) = 0 := by
      rw [map_sum, ← h1]
      exact ((BimodCatB.hom_sum _ _ _).trans
        (Finset.sum_congr rfl fun j _ => toUnit_tmul _ _)).symm
    rw [hr, AddEquiv.map_eq_zero_iff, smul_eq_zero] at h2
    exact h2.elim hr0 one_ne_zero
  · obtain ⟨w, hw⟩ := eq_smul_omega hEN hEl hEr c cs hb hirr
      (f.hom (regularBimod.equiv ℂ A 1)) fun a => by
        rw [← map_smul f.hom, ← map_smul f.hom, regularBimod.smul_equiv, regularBimod.smul_equiv]
        simp
    refine ⟨w, ModuleCat.hom_ext (LinearMap.ext fun z => ?_)⟩
    obtain ⟨z, rfl⟩ := (regularBimod.equiv ℂ A).surjective z
    have hz : regularBimod.equiv ℂ A z =
        (z ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • regularBimod.equiv ℂ A 1 := by
      rw [regularBimod.smul_equiv]; simp
    rw [hz]
    refine (map_smul _ _ _).trans (((congrArg (_ • ·) ?_)).trans (map_smul _ _ _).symm)
    rw [hw, ← ofUnit_one hEN c cs hb hbs]
    rfl

/-- The evaluation `[x ⊗ y] ⊗ [x' ⊗ y'] ↦ x E (y x') y'`. -/
noncomputable def evaluation :
    bimodTensor (A := A) (B := A) (C := A) (inducedModule N) (inducedModule N) ⟶
      regularBimod ℂ A :=
  mul hEl hEr ≫ toUnit

/-- The evaluation on two pure tensors. -/
theorem evaluation_tmul (x y x' y' : A) :
    (evaluation hEl hEr).hom (bimodTensor.tmul (tmul N x y) (tmul N x' y')) =
      regularBimod.equiv ℂ A (x * (E (y * x') * y')) :=
  (congrArg (toUnit (N := N)).hom (mul_tmul hEl hEr x y x' y')).trans (toUnit_tmul _ _)

/-- The element `∑ j, [[c j ⊗ 1] ⊗ [1 ⊗ cs j]]`. -/
noncomputable def omegaTwo :
    bimodTensor (A := A) (B := A) (C := A) (inducedModule N) (inducedModule N) :=
  ∑ j, bimodTensor.tmul (A := A) (B := A) (C := A) (tmul N (c j) 1) (tmul N 1 (cs j))

include hEN hb hbs in
/-- The two actions of `A` agree on `omegaTwo`. -/
theorem omegaTwo_central (a : A) :
    (a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • omegaTwo (N := N) c cs =
      ((1 : A) ⊗ₜ[ℂ] op a) • omegaTwo (N := N) c cs := by
  let Φ : (inducedModule N) →+
      bimodTensor (A := A) (B := A) (C := A) (inducedModule N)
        (inducedModule N) :=
    lift N (AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
        (fun y => bimodTensor.tmul (tmul N x 1) (tmul N 1 y))
        fun y y' => by rw [tmul_add, bimodTensor.tmul_add])
      fun x x' => AddMonoidHom.ext fun y => by
        simp [add_tmul, bimodTensor.add_tmul])
      fun x n hn y => by
        simp only [AddMonoidHom.mk'_apply]
        rw [← tmul_mul_mem N 1 y hn, tmul_mul_mem N x 1 hn, one_mul, mul_one]
        have h1 : tmul N x n = ((1 : A) ⊗ₜ[ℂ] op n) • tmul N x 1 := by rw [smul_tmul]; simp
        have h2 : tmul N n y = (n ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • tmul N 1 y := by rw [smul_tmul]; simp
        rw [h1, h2, bimodTensor.tmul_balanced]
  have hΦ : ∀ x y, Φ (tmul N x y) = bimodTensor.tmul (tmul N x 1) (tmul N 1 y) := fun x y =>
    lift_tmul N _ _ x y
  have hl : (a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • omegaTwo (N := N) c cs =
      Φ ((a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) • omega (N := N) c cs) := by
    simp only [omega, omegaTwo, Finset.smul_sum, map_sum, smul_tmul, unop_one, mul_one, hΦ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bimodTensor.left_smul_tmul, smul_tmul]
    simp
  have hr : ((1 : A) ⊗ₜ[ℂ] op a) • omegaTwo (N := N) c cs =
      Φ (((1 : A) ⊗ₜ[ℂ] op a) • omega (N := N) c cs) := by
    simp only [omega, omegaTwo, Finset.smul_sum, map_sum, smul_tmul, unop_op, one_mul, hΦ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bimodTensor.right_smul_tmul, smul_tmul]
    simp
  rw [hl, hr, omega_central hEN c cs hb hbs]

/-- The coevaluation `a ↦ ∑ j, [[a c j ⊗ 1] ⊗ [1 ⊗ cs j]]`. -/
noncomputable def coevaluation :
    regularBimod ℂ A ⟶ bimodTensor (A := A) (B := A) (C := A) (inducedModule N) (inducedModule N) :=
  centralHom (omegaTwo (N := N) c cs) (omegaTwo_central hEN c cs hb hbs)

/-- The coevaluation at `a`. -/
theorem coevaluation_apply (a : A) :
    (coevaluation hEN c cs hb hbs).hom (regularBimod.equiv ℂ A a) =
      ∑ j, bimodTensor.tmul (A := A) (B := A) (C := A) (tmul N (a * c j) 1)
        (tmul N 1 (cs j)) := by
  show ((regularBimod.equiv ℂ A).symm (regularBimod.equiv ℂ A a) ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) •
    omegaTwo (N := N) c cs = _
  rw [AddEquiv.symm_apply_apply, omegaTwo, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bimodTensor.left_smul_tmul, smul_tmul]
  simp

include hEl hEr in
/-- The first triangle identity. -/
theorem evaluation_coevaluation :
    (bimodTensor.map (coevaluation hEN c cs hb hbs) (𝟙 (inducedModule N)) ≫
      bimodTensor.assocHom (inducedModule N) (inducedModule N) (inducedModule N) ≫
        bimodTensor.map (𝟙 (inducedModule N)) (evaluation hEl hEr)) ≫
      bimodTensor.rightUnitorHom (inducedModule N) =
      bimodTensor.leftUnitorHom (inducedModule N) := by
  refine bimodTensor.hom_ext (fun a x => ?_)
  obtain ⟨a, rfl⟩ := (regularBimod.equiv ℂ A).surjective a
  induction x using induction with
  | hadd s t hs ht => simp only [bimodTensor.tmul_add, map_add, hs, ht]
  | h u v =>
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, bimodTensor.map_tmul,
      coevaluation_apply, ModuleCat.hom_id, LinearMap.id_apply, bimodTensor.sum_tmul, map_sum,
      bimodTensor.assocHom_tmul, evaluation_tmul, bimodTensor.rightUnitorHom_tmul,
      bimodTensor.leftUnitorHom_tmul, AddEquiv.symm_apply_apply, smul_tmul, one_mul, unop_one,
      unop_op, mul_one]
    calc ∑ j, tmul N (a * c j) (E (cs j * u) * v)
        = ∑ j, tmul N (a * c j * E (cs j * u)) v :=
          Finset.sum_congr rfl fun j _ => (tmul_mul_mem N _ _ (hEN _)).symm
      _ = tmul N (a * u) v := by
          rw [← sum_tmul]
          simp only [mul_assoc, ← Finset.mul_sum, hb]

include hEl hEr in
/-- The second triangle identity. -/
theorem coevaluation_evaluation :
    (bimodTensor.map (𝟙 (inducedModule N)) (coevaluation hEN c cs hb hbs) ≫
      bimodTensor.assocInv (inducedModule N) (inducedModule N) (inducedModule N) ≫
        bimodTensor.map (evaluation hEl hEr) (𝟙 (inducedModule N))) ≫
      bimodTensor.leftUnitorHom (inducedModule N) =
      bimodTensor.rightUnitorHom (inducedModule N) := by
  refine bimodTensor.hom_ext (fun x a => ?_)
  obtain ⟨a, rfl⟩ := (regularBimod.equiv ℂ A).surjective a
  induction x using induction with
  | hadd s t hs ht => simp only [bimodTensor.add_tmul, map_add, hs, ht]
  | h u v =>
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, bimodTensor.map_tmul,
      coevaluation_apply, ModuleCat.hom_id, LinearMap.id_apply, bimodTensor.tmul_sum, map_sum,
      bimodTensor.assocInv_tmul, evaluation_tmul, bimodTensor.rightUnitorHom_tmul,
      bimodTensor.leftUnitorHom_tmul, AddEquiv.symm_apply_apply, smul_tmul, one_mul, unop_one,
      unop_op, mul_one]
    calc ∑ j, tmul N (u * E (v * (a * c j))) (cs j)
        = ∑ j, tmul N u (E (v * a * c j) * cs j) :=
          Finset.sum_congr rfl fun j _ => by rw [tmul_mul_mem N _ _ (hEN _), mul_assoc v a]
      _ = tmul N u (v * a) := by rw [← tmul_sum, hbs]

include hEN hEl hEr hb hbs in
/-- **`A ⊗_N A` is its own dual.** -/
@[instance_reducible]
noncomputable def exactPairing : ExactPairing (inducedBimod N) (inducedBimod N) where
  coevaluation' := coevaluation hEN c cs hb hbs
  evaluation' := evaluation hEl hEr
  coevaluation_evaluation' := by
    exact (Iso.eq_comp_inv (λ_ (inducedBimod N))).2
      (coevaluation_evaluation hEN hEl hEr c cs hb hbs)
  evaluation_coevaluation' := by
    exact (Iso.eq_comp_inv (ρ_ (inducedBimod N))).2
      (evaluation_coevaluation hEN hEl hEr c cs hb hbs)

include hEN hEl hEr hb hbs in
/-- **The multiplication has a component on the complement.** Let `i : R ⟶ A ⊗_N A` and
`p : A ⊗_N A ⟶ R` be such that `p ≫ i` is the idempotent complementary to `r⁻¹ • toUnit ≫ ofUnit`.
Then `(i ⊗ i) ≫ mul ≫ p` is not zero. -/
theorem exists_complement_mul [Nontrivial A] (hE1 : E 1 = 1) {r : ℂ}
    (hr : ∑ j, c j * cs j = r • 1) (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hr2 : r ≠ 2)
    {R : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)} (i : R ⟶ inducedModule N) (p : inducedModule N ⟶ R)
    (hpi : p ≫ i = 𝟙 _ - r⁻¹ • (toUnit ≫ ofUnit hEN c cs hb hbs)) :
    bimodTensor.map i i ≫ mul hEl hEr ≫ p ≠ 0 := by
  intro h
  let o : (inducedModule N) := tmul N 1 1
  let Ω := omega (N := N) c cs
  let q : A →+ (inducedModule N) :=
    (ofUnit hEN c cs hb hbs).hom.toAddMonoidHom.comp (regularBimod.equiv ℂ A).toAddMonoidHom
  have hq1 : q 1 = Ω := ofUnit_one hEN c cs hb hbs
  have hQ : ∀ x y, i.hom (p.hom (tmul N x y)) = tmul N x y - r⁻¹ • q (x * y) := fun x y => by
    have h1 := congrArg (fun f : inducedBimod N ⟶ inducedBimod N => f.hom (tmul N x y)) hpi
    refine h1.trans ?_
    show tmul N x y - r⁻¹ • (ofUnit hEN c cs hb hbs).hom ((toUnit (N := N)).hom (tmul N x y)) = _
    rw [toUnit_tmul]
    rfl
  have hQo : i.hom (p.hom o) = o - r⁻¹ • Ω := by rw [hQ, one_mul, hq1]
  have hQΩ : i.hom (p.hom Ω) = 0 := by
    show i.hom (p.hom (∑ j, tmul N (c j) (cs j))) = 0
    rw [map_sum, map_sum, Finset.sum_congr rfl fun j _ => hQ (c j) (cs j),
      Finset.sum_sub_distrib, ← Finset.smul_sum, ← map_sum, hr]
    have h1 : q (r • 1) = r • Ω := by
      rw [← hq1]
      show (ofUnit hEN c cs hb hbs).hom (regularBimod.equiv ℂ A (r • 1)) =
        r • (ofUnit hEN c cs hb hbs).hom (regularBimod.equiv ℂ A 1)
      have h2 : regularBimod.equiv ℂ A (r • 1) = r • regularBimod.equiv ℂ A 1 := by
        apply (regularBimod.equiv ℂ A).symm.injective
        rw [regularBimod.equiv_symm_base_smul, AddEquiv.symm_apply_apply,
          AddEquiv.symm_apply_apply]
      rw [h2, LinearMap.map_smul_of_tower]
    rw [h1, inv_smul_smul₀ hr0]
    exact sub_self Ω
  let μ := mulAddHom (N := N) hEl hEr
  have hμ : ∀ s t, (mul hEl hEr).hom (bimodTensor.tmul s t) = μ s t := fun s t =>
    bimodTensor.homOfBalanced_tmul (k := ℂ) (A := A) (B := A) (C := A)
      (X := inducedModule N) (Y := inducedModule N) (Z := inducedModule N) _ _ _ s t
  have hoo : μ o o = o := by
    show mulAddHom hEl hEr (tmul N 1 1) (tmul N 1 1) = tmul N 1 1
    rw [mulAddHom_tmul, smul_tmul, squash_tmul, smul_tmul]
    simp [hE1]
  have hoΩ : μ o Ω = o := by
    show mulAddHom hEl hEr (tmul N 1 1) (∑ j, tmul N (c j) (cs j)) = tmul N 1 1
    rw [map_sum, Finset.sum_congr rfl fun j _ => show mulAddHom hEl hEr (tmul N 1 1)
      (tmul N (c j) (cs j)) = tmul N 1 (E (1 * c j) * cs j) by
        rw [mulAddHom_tmul, smul_tmul, squash_tmul, smul_tmul]; simp, ← tmul_sum, hbs]
  have hΩo : μ Ω o = o := by
    show mulAddHom hEl hEr (∑ j, tmul N (c j) (cs j)) (tmul N 1 1) = tmul N 1 1
    rw [map_sum, AddMonoidHom.finsetSum_apply]
    rw [Finset.sum_congr rfl fun j _ => show mulAddHom hEl hEr (tmul N (c j) (cs j))
      (tmul N 1 1) = tmul N (c j * E (cs j * 1)) 1 by
        rw [mulAddHom_tmul, smul_tmul, squash_tmul, smul_tmul, tmul_mul_mem N _ _ (hEN _)]
        simp, ← sum_tmul, hb]
  have hΩΩ : μ Ω Ω = Ω := by
    show mulAddHom hEl hEr (∑ j, tmul N (c j) (cs j)) (∑ k, tmul N (c k) (cs k)) =
      ∑ j, tmul N (c j) (cs j)
    simp only [map_sum, AddMonoidHom.finsetSum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_congr rfl fun k _ => show mulAddHom hEl hEr (tmul N (c j) (cs j))
      (tmul N (c k) (cs k)) = tmul N (c j) (E (cs j * c k) * cs k) by
        rw [mulAddHom_tmul, smul_tmul, squash_tmul, smul_tmul]; simp, ← tmul_sum, hbs]
  -- the component of `o` on the complement
  let t := o - r⁻¹ • Ω
  have hμl : ∀ (z : ℂ) s s', μ (z • s) s' = z • μ s s' := fun z s s' => by
    induction s using induction with
    | h x y =>
      rw [show z • tmul N x y = tmul N (z • x) y by
        rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply, smul_tmul]
        simp [Algebra.smul_def]]
      show mulAddHom hEl hEr _ s' = z • mulAddHom hEl hEr _ s'
      rw [mulAddHom_tmul, mulAddHom_tmul, ← TensorProduct.smul_tmul', smul_assoc]
    | hadd s s'' hs hs'' => simp only [smul_add, map_add, AddMonoidHom.add_apply, hs, hs'']
  have hμr : ∀ (z : ℂ) s s', μ s (z • s') = z • μ s s' := fun z s s' => by
    rw [← hμl, ← hμ, ← hμ, ← bimodTensor.base_smul_tmul, bimodTensor.tmul_base_smul]
  have hμt : μ t t = (1 - 2 * r⁻¹) • o + (r⁻¹ * r⁻¹) • Ω := by
    simp only [t, map_sub, AddMonoidHom.sub_apply, hμl, hμr, hoo, hoΩ, hΩo, hΩΩ, smul_smul]
    module
  have hzero : i.hom (p.hom (μ t t)) = 0 := by
    have h1 := congrArg (fun f : bimodTensor R R ⟶ R => i.hom
      (f.hom (bimodTensor.tmul (p.hom o) (p.hom o)))) h
    refine Eq.trans ?_ (h1.trans (map_zero i.hom))
    show _ = i.hom (p.hom ((mul hEl hEr).hom ((bimodTensor.map i i).hom (bimodTensor.tmul _ _))))
    rw [bimodTensor.map_tmul, hμ, hQo]
  rw [hμt] at hzero
  simp only [map_add, LinearMap.map_smul_of_tower] at hzero
  rw [hQΩ, smul_zero, add_zero, hQo] at hzero
  have hne : o - r⁻¹ • Ω ≠ 0 := fun h0 => by
    have h1 := congrArg (coord (N := N) hEr 1) h0
    have hco : coord (N := N) hEr 1 o = 1 := by
      show coord hEr 1 (tmul N 1 1) = 1
      simp [coord_tmul, hE1]
    have hcΩ : coord (N := N) hEr 1 (r⁻¹ • Ω) = r⁻¹ • 1 := by
      show coord hEr 1 (r⁻¹ • ∑ j, tmul N (c j) (cs j)) = r⁻¹ • 1
      rw [Finset.smul_sum, map_sum]
      conv_rhs => rw [← hbs 1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply, smul_tmul,
        coord_tmul]
      simp only [unop_one, mul_one, one_mul, Algebra.algebraMap_eq_smul_one, smul_one_mul,
        map_smul]
      rw [smul_mul_assoc]
    rw [map_sub, hco, hcΩ, map_zero, sub_eq_zero] at h1
    have h2 : ((1 : ℂ) - r⁻¹) • (1 : A) = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact hr1 (inv_eq_one.1 (sub_eq_zero.1 h3).symm)
    · exact one_ne_zero h3
  rcases smul_eq_zero.1 hzero with h3 | h3
  · apply hr2
    field_simp at h3
    linear_combination h3
  · exact hne h3

end inducedBimod

end FarTopology.Subfactor
