/-
Tests for the Morita bicategory: its objects (the multiplication and the unit as linear maps,
Mathlib's `AlgCat`), the structure isomorphisms on pure tensors, the bimodules of homomorphisms
of algebras (which compose in the order of the homomorphisms), the 2-cells of an identity
1-cell (the centre), the endomorphism category of the ground ring (its modules, with the
tensor product over the ground ring), the Morita equivalence between the ground ring and
a matrix algebra over it (the row and the column vectors), and the comparison with Mathlib's
bicategory of monoid objects and bimodule objects of the category of modules.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Canon.Lemmas.Morita.Alg2
import Canon.Lemmas.Morita.MatrixContext
import Canon.Lemmas.Morita.ToBimod

namespace Morita.BicategorySanity

open CategoryTheory Bicategory MulOpposite Matrix Bimodule
open scoped TensorProduct

/-- The objects need not be commutative: some object has two elements that do not commute (two
matrix units of the algebra of `2 × 2` rational matrices). -/
theorem exists_mul_ne_mul : ∃ (A : Alg2 ℚ) (a b : A), a * b ≠ b * a := by
  refine ⟨Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ), !![0, 1; 0, 0], !![0, 0; 1, 0], fun h => ?_⟩
  have h₀ : (!![0, 1; 0, 0] * !![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) =
      !![0, 0; 1, 0] * !![0, 1; 0, 0] := h
  have h' := congrFun (congrFun h₀ 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h'

/-- The multiplication `μ : A ⊗ A → A` and the unit `η : k → A` of an object, as `k`-linear maps,
satisfy the associativity law `μ ∘ (μ ⊗ id) = μ ∘ (id ⊗ μ)` and the unit laws
`μ ∘ (η ⊗ id) = id = μ ∘ (id ⊗ η)`, here on the pure tensors and with `k ⊗ A` and `A ⊗ k`
identified with `A`. -/
theorem mul_assoc_unit (k : Type) [CommRing k] (A : Alg2 k) (a b c : A) (r : k) :
    LinearMap.mul' k A (LinearMap.mul' k A (a ⊗ₜ b) ⊗ₜ c) =
        LinearMap.mul' k A (a ⊗ₜ LinearMap.mul' k A (b ⊗ₜ c)) ∧
      LinearMap.mul' k A (Algebra.linearMap k A r ⊗ₜ a) = r • a ∧
        LinearMap.mul' k A (a ⊗ₜ Algebra.linearMap k A r) = r • a := by
  simp only [LinearMap.mul'_apply, Algebra.linearMap_apply]
  exact ⟨mul_assoc a b c, (Algebra.smul_def r a).symm,
    ((Algebra.commutes r a).symm.trans (Algebra.smul_def r a).symm)⟩

/-- Over a field, every vector space `V` with linear maps `μ : V ⊗ V → V` and `η : k → V` that
satisfy the associativity law and the two unit laws is an object: there is an object with
underlying vector space `V`, multiplication `μ` and unit map `η`. -/
theorem exists_of_mul_unit (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    (μ : V ⊗[k] V →ₗ[k] V) (η : k →ₗ[k] V)
    (assoc : ∀ x y z : V, μ (μ (x ⊗ₜ y) ⊗ₜ z) = μ (x ⊗ₜ μ (y ⊗ₜ z)))
    (unit : ∀ (r : k) (x : V), μ (η r ⊗ₜ x) = r • x ∧ μ (x ⊗ₜ η r) = r • x) :
    ∃ (A : Alg2 k) (e : A ≃ₗ[k] V),
      (∀ x y : A, e (x * y) = μ (e x ⊗ₜ e y)) ∧ ∀ r : k, e (algebraMap k A r) = η r := by
  let _ : Ring V :=
    { (inferInstance : AddCommGroup V) with
      mul := fun x y => μ (x ⊗ₜ y)
      one := η 1
      mul_assoc := assoc
      one_mul := fun x => ((unit 1 x).1).trans (one_smul k x)
      mul_one := fun x => ((unit 1 x).2).trans (one_smul k x)
      left_distrib := fun x y z => by
        show μ (x ⊗ₜ (y + z)) = μ (x ⊗ₜ y) + μ (x ⊗ₜ z)
        rw [TensorProduct.tmul_add, map_add]
      right_distrib := fun x y z => by
        show μ ((x + y) ⊗ₜ z) = μ (x ⊗ₜ z) + μ (y ⊗ₜ z)
        rw [TensorProduct.add_tmul, map_add]
      zero_mul := fun x => by
        show μ ((0 : V) ⊗ₜ x) = 0
        rw [TensorProduct.zero_tmul, map_zero]
      mul_zero := fun x => by
        show μ (x ⊗ₜ (0 : V)) = 0
        rw [TensorProduct.tmul_zero, map_zero] }
  let _ : Algebra k V := Algebra.ofModule
    (fun r x y => by
      show μ ((r • x) ⊗ₜ y) = r • μ (x ⊗ₜ y)
      rw [← TensorProduct.smul_tmul', map_smul])
    (fun r x y => by
      show μ (x ⊗ₜ (r • y)) = r • μ (x ⊗ₜ y)
      rw [TensorProduct.tmul_smul, map_smul])
  refine ⟨Alg2.of k V, LinearEquiv.refl k V, fun x y => rfl, fun r => ?_⟩
  show algebraMap k V r = η r
  rw [Algebra.algebraMap_eq_smul_one]
  show r • η 1 = η r
  rw [← map_smul, smul_eq_mul, mul_one]

/-- The multiplication of an object has a unit: on a nonzero object the multiplication is not
identically zero. -/
theorem not_forall_mul_eq_zero (k : Type) [CommRing k] (A : Alg2 k) [Nontrivial A] :
    ¬ ∀ x y : A, x * y = 0 := fun h =>
  one_ne_zero ((one_mul (1 : A)).symm.trans (h 1 1))

/-- The objects are those of Mathlib's category `AlgCat k` of `k`-algebras: a bijection between
the two types under which corresponding objects are the same `k`-algebra. -/
theorem exists_equiv_algCat (k : Type) [CommRing k] :
    ∃ e : Alg2.{0} k ≃ AlgCat.{0} k, ∀ A : Alg2 k, Nonempty (A ≃ₐ[k] e A) :=
  ⟨⟨fun A => AlgCat.of k A, fun B => Alg2.of k B, fun _ => rfl, fun _ => rfl⟩,
    fun _ => ⟨AlgEquiv.refl⟩⟩

/-- The left unitor is `a ⊗ x ↦ a · x`, the right unitor is `x ⊗ b ↦ x · b`. -/
theorem unitors_hom_tmul (k : Type) [CommRing k] (A B : Alg2 k) (M : A ⟶ B) (a : A) (b : B)
    (x : M.carrier) :
    (λ_ M).hom (tmul (𝟙 A : A ⟶ A).str M.str a x) = M.str.lsmul a x ∧
      (ρ_ M).hom (tmul M.str (𝟙 B : B ⟶ B).str x b) = M.str.rsmul (op b) x :=
  ⟨rfl, rfl⟩

/-- The associator is `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`. -/
theorem associator_hom_tmul (k : Type) [CommRing k] (A B C D : Alg2 k) (M : A ⟶ B) (N : B ⟶ C)
    (P : C ⟶ D) (x : M.carrier) (y : N.carrier) (z : P.carrier) :
    (α_ M N P).hom (tmul (M ≫ N).str P.str (tmul M.str N.str x y) z) =
      tmul M.str (N ≫ P).str x (tmul N.str P.str y z) :=
  rfl

/-- The whiskerings act on the pure tensors through the whiskered 2-cell. -/
theorem whisker_tmul (k : Type) [CommRing k] (A B C : Alg2 k) (M M' : A ⟶ B) (N N' : B ⟶ C)
    (f : M ⟶ M') (g : N ⟶ N') (x : M.carrier) (y : N.carrier) :
    (M ◁ g) (tmul M.str N.str x y) = tmul M.str N'.str x (g y) ∧
      (f ▷ N) (tmul M.str N.str x y) = tmul M'.str N.str (f x) y :=
  ⟨rfl, rfl⟩

/-- In the composite of two 1-cells the middle algebra moves across the tensor sign, and the
outer algebras act on the outer factors. -/
theorem comp_tmul (k : Type) [CommRing k] (A B C : Alg2 k) (M : A ⟶ B) (N : B ⟶ C) (a : A)
    (b : B) (c : C) (x : M.carrier) (y : N.carrier) :
    tmul M.str N.str (M.str.rsmul (op b) x) y = tmul M.str N.str x (N.str.lsmul b y) ∧
      (M ≫ N).str.lsmul a ((M ≫ N).str.rsmul (op c) (tmul M.str N.str x y)) =
        tmul M.str N.str (M.str.lsmul a x) (N.str.rsmul (op c) y) :=
  ⟨tmul_rsmul b x y, rfl⟩

/-- The identity 1-cell of `A` is `A` with left and right multiplication. -/
theorem id_lsmul_rsmul (k : Type) [CommRing k] (A : Alg2 k) (a b x : A) :
    (𝟙 A : A ⟶ A).str.lsmul a ((𝟙 A : A ⟶ A).str.rsmul (op b) x) = a * x * b :=
  (mul_assoc a x b).symm

/-- The bimodule of a homomorphism `h : A → B` of algebras, a 1-cell from `A` to `B`: the
algebra `B`, on which `A` acts on the left through `h` and `B` acts on the right by
multiplication. -/
abbrev ofAlgHom {k A B : Type} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (h : A →ₐ[k] B) : Alg2.of k A ⟶ Alg2.of k B :=
  BimoduleCat.of (X := B)
    { lsmul := (Algebra.lsmul k k B).comp h
      rsmul := (regular k B).rsmul
      lsmul_rsmul := fun a b x => (regular k B).lsmul_rsmul (h a) b x }

/-- In the bimodule of a homomorphism `h : A → B`, `a · x · b = h a * x * b`. -/
theorem ofAlgHom_lsmul_rsmul (k A B : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (h : A →ₐ[k] B) (a : A) (b x : B) :
    (ofAlgHom h).str.lsmul a ((ofAlgHom h).str.rsmul (op b) x) = h a * x * b :=
  (mul_assoc (h a) x b).symm

/-- The bimodule of the identity homomorphism of `A` is the identity 1-cell of `A`. -/
theorem ofAlgHom_id (k A : Type) [CommRing k] [Ring A] [Algebra k A] :
    ofAlgHom (AlgHom.id k A) = 𝟙 (Alg2.of k A) :=
  rfl

/-- The bimodules of two composable homomorphisms `h : A → B` and `g : B → C` of algebras
compose to the bimodule of `g ∘ h`: the composite 1-cell `B ⊗_B C` is isomorphic to the bimodule
of `g ∘ h` by `x ⊗ y ↦ g x * y`. -/
theorem ofAlgHom_comp (k A B C : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [Ring C] [Algebra k C] (h : A →ₐ[k] B) (g : B →ₐ[k] C) :
    ∃ e : ofAlgHom h ≫ ofAlgHom g ≅ ofAlgHom (g.comp h),
      ∀ (x : B) (y : C), e.hom (tmul (ofAlgHom h).str (ofAlgHom g).str x y) = g x * y := by
  have hbal : ∀ (b x : B) (y : C),
      ((LinearMap.mul k C).comp g.toLinearMap) ((ofAlgHom h).str.rsmul (op b) x) y =
        ((LinearMap.mul k C).comp g.toLinearMap) x ((ofAlgHom g).str.lsmul b y) := fun b x y =>
    show g (x * b) * y = g x * (g b * y) by rw [map_mul, mul_assoc]
  let e : (ofAlgHom h ≫ ofAlgHom g).carrier ≃ₗ[k] C :=
    LinearEquiv.ofLinearMap (Tensor.lift _ hbal) (tmul (ofAlgHom h).str (ofAlgHom g).str (1 : B))
      (by
        ext y
        show g 1 * y = y
        rw [map_one, one_mul])
      (by
        ext x y
        have h₁ := tmul_rsmul (s := (ofAlgHom h).str) (t := (ofAlgHom g).str) x (1 : B) y
        show tmul (ofAlgHom h).str (ofAlgHom g).str (1 : B) ((g x * y : C)) =
          tmul (ofAlgHom h).str (ofAlgHom g).str x y
        refine h₁.symm.trans ?_
        show tmul (ofAlgHom h).str (ofAlgHom g).str ((1 * x : B)) y = _
        rw [one_mul])
  refine ⟨BimoduleCat.isoMk e ⟨fun a w => ?_, fun c w => ?_⟩, fun x y => rfl⟩
  · induction w using Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      show (g (h a * x) * y : C) = g (h a) * (g x * y)
      rw [map_mul, mul_assoc]
    | add w w' hw hw' => simp only [map_add, hw, hw']
  · induction w using Tensor.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      show (g x * (y * c.unop) : C) = g x * y * c.unop
      rw [mul_assoc]
    | add w w' hw hw' => simp only [map_add, hw, hw']

/-- For two endomorphisms `θ` and `ψ` of an algebra, the composite of the bimodule of `θ` with
the bimodule of `ψ` is the bimodule of `ψ ∘ θ`, the endomorphism `θ` applied first. -/
theorem ofAlgHom_comp_self (k A : Type) [CommRing k] [Ring A] [Algebra k A] (θ ψ : A →ₐ[k] A) :
    Nonempty (ofAlgHom θ ≫ ofAlgHom ψ ≅ ofAlgHom (ψ.comp θ)) :=
  (ofAlgHom_comp k A A A θ ψ).elim fun e _ => ⟨e⟩

/-- The `k`-linear endomorphism of `A` underlying a 2-cell from the identity 1-cell of `A` to
itself. -/
def endLinearMap {k : Type} [CommRing k] (A : Alg2 k) (f : (𝟙 A : A ⟶ A) ⟶ 𝟙 A) : A →ₗ[k] A :=
  BimoduleCat.Hom.toLinearMap f

/-- A 2-cell `f` from the identity 1-cell of `A` to itself is the multiplication by `f 1`, and
`f 1` is central: the 2-cells of the identity 1-cell are the centre of `A`. -/
theorem end_id (k : Type) [CommRing k] (A : Alg2 k) (f : (𝟙 A : A ⟶ A) ⟶ 𝟙 A) :
    endLinearMap A f 1 ∈ Subalgebra.center k A ∧
      ∀ x : A, endLinearMap A f x = endLinearMap A f 1 * x := by
  have hl : ∀ a x : A, endLinearMap A f (a * x) = a * endLinearMap A f x := fun a x =>
    Alg2.map_lsmul f a x
  have hr : ∀ b x : A, endLinearMap A f (x * b) = endLinearMap A f x * b := fun b x =>
    Alg2.map_rsmul f (op b) x
  refine ⟨Subalgebra.mem_center_iff.2 fun b => ?_, fun x => ?_⟩
  · rw [← hl, ← hr, mul_one, one_mul]
  · rw [← hr, one_mul]

/-- Every central element `z` of `A` is the value at `1` of a 2-cell from the identity 1-cell
of `A` to itself. -/
theorem exists_end_id (k : Type) [CommRing k] (A : Alg2 k) (z : A)
    (hz : z ∈ Subalgebra.center k A) :
    ∃ f : (𝟙 A : A ⟶ A) ⟶ 𝟙 A, endLinearMap A f 1 = z := by
  rw [Subalgebra.mem_center_iff] at hz
  refine ⟨BimoduleCat.Hom.mk' (LinearMap.mulLeft k z) ⟨fun a x => ?_, fun b x => ?_⟩,
    mul_one z⟩
  · simp only [Alg2.id_lsmul_apply, LinearMap.mulLeft_apply, ← mul_assoc, hz a]
  · simp only [Alg2.id_rsmul_apply, LinearMap.mulLeft_apply, mul_assoc]

/-- No 2-cell of the identity 1-cell of the `2 × 2` rational matrices sends the unit matrix to
a matrix unit. -/
theorem not_exists_end_id_matrix :
    ¬ ∃ f : (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
        Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ) ⟶ Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ⟶ 𝟙 _,
      endLinearMap (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) f 1 = !![0, 1; 0, 0] := by
  rintro ⟨f, hf⟩
  have h := Subalgebra.mem_center_iff.1
    (end_id ℚ (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) f).1 !![0, 0; 1, 0]
  rw [hf] at h
  have h' := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h'

/-- On a 1-cell from the ground ring to itself, the two actions are the scalar
multiplication: such a 1-cell is a `k`-module. -/
theorem end_unit_lsmul_rsmul (k : Type) [CommRing k] (M : Alg2.of k k ⟶ Alg2.of k k) (r : k)
    (x : M.carrier) : M.str.lsmul r x = r • x ∧ M.str.rsmul (op r) x = r • x := by
  have h₁ := AlgHom.commutes M.str.lsmul r
  have h₂ := AlgHom.commutes M.str.rsmul r
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h₁
  refine ⟨by rw [h₁]; rfl, ?_⟩
  rw [show (op r : kᵐᵒᵖ) = algebraMap k kᵐᵒᵖ r from rfl, h₂]
  rfl

/-- Between two 1-cells from the ground ring to itself, every `k`-linear map is a 2-cell. -/
theorem end_unit_hom (k : Type) [CommRing k] (M N : Alg2.of k k ⟶ Alg2.of k k)
    (f : M.carrier →ₗ[k] N.carrier) : ∃ g : M ⟶ N, ∀ x, g x = f x := by
  refine ⟨BimoduleCat.Hom.mk' f ⟨fun r x => ?_, fun r x => ?_⟩, fun x => rfl⟩
  · rw [(end_unit_lsmul_rsmul k M r x).1, (end_unit_lsmul_rsmul k N r (f x)).1, map_smul]
  · obtain ⟨r, rfl⟩ := op_surjective r
    rw [(end_unit_lsmul_rsmul k M r x).2, (end_unit_lsmul_rsmul k N r (f x)).2, map_smul]

/-- The composite of two 1-cells from the ground ring to itself is their tensor product over
the ground ring. -/
theorem end_unit_comp (k : Type) [CommRing k] (M N : Alg2.of k k ⟶ Alg2.of k k) :
    ∃ e : (M ≫ N).carrier ≃ₗ[k] M.carrier ⊗[k] N.carrier,
      ∀ x y, e (tmul M.str N.str x y) = x ⊗ₜ[k] y := by
  have hbal : ∀ (r : k) (x : M.carrier) (y : N.carrier),
      TensorProduct.mk k M.carrier N.carrier (M.str.rsmul (op r) x) y =
        TensorProduct.mk k M.carrier N.carrier x (N.str.lsmul r y) := by
    intro r x y
    rw [(end_unit_lsmul_rsmul k M r x).2, (end_unit_lsmul_rsmul k N r y).1,
      TensorProduct.mk_apply, TensorProduct.mk_apply, TensorProduct.smul_tmul]
  refine ⟨LinearEquiv.ofLinearMap (Tensor.lift _ hbal) (TensorProduct.lift (tmul M.str N.str))
    ?_ ?_, fun x y => rfl⟩
  · ext x y
    rfl
  · ext x y
    rfl

/-- The ground ring `k` and the algebra of `n × n` matrices over it (`n ≥ 1`) are equivalent
objects (Morita equivalent algebras): the row vectors `R : k ⟶ M_n(k)` and the column vectors
`C : M_n(k) ⟶ k` are inverse to each other up to isomorphism, `R ≫ C ≅ 𝟙` by the product
`v ⊗ w ↦ v ⬝ᵥ w` of a row and a column, and `C ≫ R ≅ 𝟙` by the product `w ⊗ v ↦ w vᵀ` of a
column and a row, the matrix with entries `w i * v j`. -/
theorem exists_iso_row_column (k : Type) [CommRing k] (n : ℕ) :
    ∃ (ε : Context.rowCell k (Fin (n + 1)) ≫ Context.columnCell k (Fin (n + 1)) ≅
        𝟙 (Alg2.of k k))
      (η : Context.columnCell k (Fin (n + 1)) ≫ Context.rowCell k (Fin (n + 1)) ≅
        𝟙 (Alg2.of k (Matrix (Fin (n + 1)) (Fin (n + 1)) k))),
      (∀ v w : Fin (n + 1) → k,
          ε.hom (tmul (row k (Fin (n + 1))) (column k (Fin (n + 1))) v w) = v ⬝ᵥ w) ∧
        ∀ (w v : Fin (n + 1) → k) (i j : Fin (n + 1)),
          η.hom (tmul (column k (Fin (n + 1))) (row k (Fin (n + 1))) w v) i j = w i * v j :=
  ⟨Context.matrixCounit k (Fin (n + 1)), Context.matrixUnitInv k (Fin (n + 1)),
    fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- On the row vectors, as a 1-cell from `k` to the matrix algebra, a scalar acts on the left
and a matrix on the right, `c · v · X = (c • v) ᵥ* X`; on the column vectors, a matrix acts on
the left and a scalar on the right, `X · w · c = X *ᵥ (c • w)`. -/
theorem row_column_lsmul_rsmul (k : Type) [CommRing k] (n : ℕ) (c : k)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (v : Fin (n + 1) → k) :
    (Context.rowCell k (Fin (n + 1))).str.lsmul c
        ((Context.rowCell k (Fin (n + 1))).str.rsmul (op X) v) = c • v ᵥ* X ∧
      (Context.columnCell k (Fin (n + 1))).str.lsmul X
        ((Context.columnCell k (Fin (n + 1))).str.rsmul (op c) v) = X *ᵥ (c • v) :=
  ⟨rfl, rfl⟩

/-- Equivalent objects need not be isomorphic algebras: the rational numbers and the `2 × 2`
rational matrices, equivalent by `exists_iso_row_column`, are not isomorphic as modules over
the rational numbers. -/
theorem isEmpty_linearEquiv_matrix : IsEmpty (ℚ ≃ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨fun e => ?_⟩
  have h := e.finrank_eq
  rw [Module.finrank_self, Module.finrank_matrix, Module.finrank_self] at h
  simp at h

section MonBicategory

attribute [local instance] Bimod.monBicategory

/-- **Link with Mathlib's bicategory of monoid objects and bimodule objects**
(`Bimod.monBicategory`, here on the monoid objects of the monoidal category of `k`-modules,
where the composition is a coequalizer). Under the passage from algebras to monoid objects and
from bimodules to bimodule objects, the identity 1-cell of an object goes to the identity
1-cell there, and the composite of two 1-cells to the composite there: there are isomorphisms
of bimodule objects, the second one sending the class of `m ⊗ n` to the pure tensor `m ⊗ n`. -/
theorem exists_iso_toBimod_id_comp (k : Type) [CommRing k] (A B C : Alg2 k) (M : A ⟶ B)
    (N : B ⟶ C) :
    Nonempty ((𝟙 A.toMon : A.toMon ⟶ A.toMon) ≅ BimoduleCat.toBimod (𝟙 A)) ∧
      ∃ e : (BimoduleCat.toBimod M ≫ BimoduleCat.toBimod N : A.toMon ⟶ C.toMon) ≅
          BimoduleCat.toBimod (M ≫ N),
        ∀ (m : M.carrier) (n : N.carrier),
          e.hom.hom (bimodπ (BimoduleCat.toBimod M) (BimoduleCat.toBimod N) (m ⊗ₜ[k] n)) =
            tmul M.str N.str m n :=
  ⟨⟨BimoduleCat.regularIso A⟩, BimoduleCat.tensorIso M N,
    BimoduleCat.tensorIso_hom_bimodπ M N⟩

end MonBicategory

end Morita.BicategorySanity
