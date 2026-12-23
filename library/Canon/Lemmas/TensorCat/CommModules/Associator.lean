/-
The associativity of the tensor product of algebras over two commutative rings, and the
associator of the composition of bimodule categories of modules.
-/
import Canon.Lemmas.TensorCat.CommModules.Coherence
import Canon.Lemmas.TensorCat.CommModules.Composite
import Canon.Lemmas.TensorCat.CommModules.CompositeEquiv
import Canon.Lemmas.TensorCat.CommModules.Product

/-!
# The associator of the composition of bimodule categories of modules

Let `W` and `V` be commutative rings, `A₁` an algebra over `W`, `A₂` an algebra over `W` and
over `V`, and `A₃` an algebra over `V`. The two iterated tensor products are isomorphic
algebras,

`(A₁ ⊗[W] A₂) ⊗[V] A₃ ≃ A₁ ⊗[W] (A₂ ⊗[V] A₃)`, `(a ⊗ b) ⊗ c ↦ a ⊗ (b ⊗ c)`

(`relAssocEquiv`; there is no homomorphism between `W` and `V`, so this is not an instance
of the associativity of the tensor product over a tower of rings), and for modules `p`, `q`
and `m` over the three algebras the two iterated tensor products of modules are isomorphic
modules over `A₁ ⊗[W] (A₂ ⊗[V] A₃)` (`relAssocObjIso`).

Over a field `k`, with `S`, `W`, `V`, `T` commutative semisimple, `A₁` an algebra over `S`
and `A₃` an algebra over `T`, everything finite-dimensional, this gives the associativity of
the composition of the 1-morphisms `commBimod k S W A₁`, `commBimod k W V A₂` and
`commBimod k V T A₃` of the 3-category of finite tensor categories:

* `relAssocBimod k S W V T A₁ A₂ A₃`: the bimodule category of modules over
  `A₁ ⊗[W] (A₂ ⊗[V] A₃)`, from `commAlg k S` to `commAlg k T`;
* `relAssocComposite`: it is the composite of the modules over `A₁ ⊗[W] A₂` and the modules
  over `A₃`, through the isomorphism of algebras;
* `relAssocCompositeRight`: it is the composite of the modules over `A₁` and the modules over
  `A₂ ⊗[V] A₃`;
* `isAssociator_relAssocComposite`: for these two presentations the associativity
  equivalence of the composition is the identity 2-morphism.

All rings and algebras are variables in general position, so that the algebra structures of
the tensor products over the outer rings are found without ambiguity; the statements can
then be used with some of the rings or algebras equal.
-/

open CategoryTheory TensorProduct

open TensorCat.FiniteModules (tensorModule isScalarTower_tensor)

universe w

namespace TensorCat.CommModules

attribute [local instance] moduleOfAlgebraModule isScalarTower_of_algebraModule
  smulCommClass_of_algebraModule

section AssocEquiv

variable (k : Type w) [Field k] (W V : Type w) [CommRing W] [CommRing V] [Algebra k W]
  [Algebra k V] (A₁ A₂ A₃ : Type w) [Ring A₁] [Ring A₂] [Ring A₃] [Algebra k A₁]
  [Algebra k A₂] [Algebra k A₃] [Algebra W A₁] [Algebra W A₂] [Algebra V A₂] [Algebra V A₃]
  [IsScalarTower k W A₁] [IsScalarTower k W A₂] [IsScalarTower k V A₂] [IsScalarTower k V A₃]

attribute [local instance 10] relAlgebraRight

attribute [local instance] isScalarTower_relAlgebraRight

/-- The homomorphism `b ↦ 1 ⊗ (b ⊗ 1)` from the middle factor to `A₁ ⊗[W] (A₂ ⊗[V] A₃)`. -/
noncomputable def relAssocMiddle : A₂ →ₐ[k] A₁ ⊗[W] (A₂ ⊗[V] A₃) :=
  ((Algebra.TensorProduct.includeRight (R := W) (A := A₁)
    (B := A₂ ⊗[V] A₃)).restrictScalars k).comp
      (Algebra.TensorProduct.includeLeft (R := V) (S := k) (A := A₂) (B := A₃))

/-- The homomorphism `c ↦ 1 ⊗ (1 ⊗ c)` from the last factor to `A₁ ⊗[W] (A₂ ⊗[V] A₃)`. -/
noncomputable def relAssocLast : A₃ →ₐ[k] A₁ ⊗[W] (A₂ ⊗[V] A₃) :=
  ((Algebra.TensorProduct.includeRight (R := W) (A := A₁)
    (B := A₂ ⊗[V] A₃)).restrictScalars k).comp
      ((Algebra.TensorProduct.includeRight (R := V) (A := A₂) (B := A₃)).restrictScalars k)

/-- The homomorphism `b ↦ (1 ⊗ b) ⊗ 1` from the middle factor to `(A₁ ⊗[W] A₂) ⊗[V] A₃`. -/
noncomputable def relAssocMiddle' : A₂ →ₐ[k] (A₁ ⊗[W] A₂) ⊗[V] A₃ :=
  (Algebra.TensorProduct.includeLeft (R := V) (S := k) (A := A₁ ⊗[W] A₂) (B := A₃)).comp
    ((Algebra.TensorProduct.includeRight (R := W) (A := A₁) (B := A₂)).restrictScalars k)

/-- The homomorphism `c ↦ (1 ⊗ 1) ⊗ c` from the last factor to `(A₁ ⊗[W] A₂) ⊗[V] A₃`. -/
noncomputable def relAssocLast' : A₃ →ₐ[k] (A₁ ⊗[W] A₂) ⊗[V] A₃ :=
  (Algebra.TensorProduct.includeRight (R := V) (A := A₁ ⊗[W] A₂) (B := A₃)).restrictScalars k

/-- The homomorphism `a ⊗ b ↦ a ⊗ (b ⊗ 1)` from `A₁ ⊗[W] A₂` to `A₁ ⊗[W] (A₂ ⊗[V] A₃)`. -/
noncomputable def relAssocFirstTwo : A₁ ⊗[W] A₂ →ₐ[k] A₁ ⊗[W] (A₂ ⊗[V] A₃) :=
  liftOfBalanced (S := W)
    (Algebra.TensorProduct.includeLeft (R := W) (S := k) (A := A₁) (B := A₂ ⊗[V] A₃))
    (relAssocMiddle k W V A₁ A₂ A₃)
    (fun a b => by
      change (a ⊗ₜ[W] (1 : A₂ ⊗[V] A₃)) * ((1 : A₁) ⊗ₜ[W] (b ⊗ₜ[V] (1 : A₃))) =
        ((1 : A₁) ⊗ₜ[W] (b ⊗ₜ[V] (1 : A₃))) * (a ⊗ₜ[W] (1 : A₂ ⊗[V] A₃))
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul, mul_one, one_mul])
    (fun c => by
      change (algebraMap W A₁ c) ⊗ₜ[W] (1 : A₂ ⊗[V] A₃) =
        (1 : A₁) ⊗ₜ[W] (algebraMap W A₂ c ⊗ₜ[V] (1 : A₃))
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
        Algebra.algebraMap_eq_smul_one]
      rfl)

omit [Algebra k A₃] [IsScalarTower k V A₃] in
/-- The homomorphism `relAssocFirstTwo` on a pure tensor. -/
theorem relAssocFirstTwo_tmul (a : A₁) (b : A₂) :
    relAssocFirstTwo k W V A₁ A₂ A₃ (a ⊗ₜ[W] b) = a ⊗ₜ[W] (b ⊗ₜ[V] (1 : A₃)) := by
  change (a ⊗ₜ[W] (1 : A₂ ⊗[V] A₃)) * ((1 : A₁) ⊗ₜ[W] (b ⊗ₜ[V] (1 : A₃))) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The homomorphism `(a ⊗ b) ⊗ c ↦ a ⊗ (b ⊗ c)`. -/
noncomputable def relAssocHom : (A₁ ⊗[W] A₂) ⊗[V] A₃ →ₐ[k] A₁ ⊗[W] (A₂ ⊗[V] A₃) :=
  liftOfBalanced (S := V) (relAssocFirstTwo k W V A₁ A₂ A₃) (relAssocLast k W V A₁ A₂ A₃)
    (fun x c => by
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact Commute.zero_left _
      | tmul a b =>
        rw [relAssocFirstTwo_tmul]
        change (a ⊗ₜ[W] (b ⊗ₜ[V] (1 : A₃))) * ((1 : A₁) ⊗ₜ[W] ((1 : A₂) ⊗ₜ[V] c)) =
          ((1 : A₁) ⊗ₜ[W] ((1 : A₂) ⊗ₜ[V] c)) * (a ⊗ₜ[W] (b ⊗ₜ[V] (1 : A₃)))
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, mul_one, one_mul, mul_one, one_mul]
      | add x y hx hy => rw [map_add]; exact hx.add_left hy)
    (fun v => by
      change relAssocFirstTwo k W V A₁ A₂ A₃ ((1 : A₁) ⊗ₜ[W] algebraMap V A₂ v) =
        (1 : A₁) ⊗ₜ[W] ((1 : A₂) ⊗ₜ[V] algebraMap V A₃ v)
      rw [relAssocFirstTwo_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
        Algebra.algebraMap_eq_smul_one])

/-- The homomorphism `relAssocHom` on a pure tensor. -/
theorem relAssocHom_tmul (a : A₁) (b : A₂) (c : A₃) :
    relAssocHom k W V A₁ A₂ A₃ ((a ⊗ₜ[W] b) ⊗ₜ[V] c) = a ⊗ₜ[W] (b ⊗ₜ[V] c) := by
  change relAssocFirstTwo k W V A₁ A₂ A₃ (a ⊗ₜ[W] b) *
    ((1 : A₁) ⊗ₜ[W] ((1 : A₂) ⊗ₜ[V] c)) = _
  rw [relAssocFirstTwo_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, one_mul]

/-- The homomorphism `b ⊗ c ↦ (1 ⊗ b) ⊗ c` from `A₂ ⊗[V] A₃` to `(A₁ ⊗[W] A₂) ⊗[V] A₃`. -/
noncomputable def relAssocLastTwo : A₂ ⊗[V] A₃ →ₐ[k] (A₁ ⊗[W] A₂) ⊗[V] A₃ :=
  liftOfBalanced (S := V) (relAssocMiddle' k W V A₁ A₂ A₃) (relAssocLast' k W V A₁ A₂ A₃)
    (fun b c => by
      change (((1 : A₁) ⊗ₜ[W] b) ⊗ₜ[V] (1 : A₃)) * (((1 : A₁) ⊗ₜ[W] (1 : A₂)) ⊗ₜ[V] c) =
        (((1 : A₁) ⊗ₜ[W] (1 : A₂)) ⊗ₜ[V] c) * (((1 : A₁) ⊗ₜ[W] b) ⊗ₜ[V] (1 : A₃))
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul, mul_one, one_mul, mul_one])
    (fun v => by
      change ((1 : A₁) ⊗ₜ[W] algebraMap V A₂ v) ⊗ₜ[V] (1 : A₃) =
        ((1 : A₁) ⊗ₜ[W] (1 : A₂)) ⊗ₜ[V] algebraMap V A₃ v
      rw [Algebra.algebraMap_eq_smul_one (A := A₃), ← TensorProduct.smul_tmul,
        Algebra.smul_def v ((1 : A₁) ⊗ₜ[W] (1 : A₂)), relAlgebraRight_algebraMap,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one])

/-- The homomorphism `relAssocLastTwo` on a pure tensor. -/
theorem relAssocLastTwo_tmul (b : A₂) (c : A₃) :
    relAssocLastTwo k W V A₁ A₂ A₃ (b ⊗ₜ[V] c) = ((1 : A₁) ⊗ₜ[W] b) ⊗ₜ[V] c := by
  change (((1 : A₁) ⊗ₜ[W] b) ⊗ₜ[V] (1 : A₃)) * (((1 : A₁) ⊗ₜ[W] (1 : A₂)) ⊗ₜ[V] c) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    mul_one, one_mul]

/-- The homomorphism `a ⊗ (b ⊗ c) ↦ (a ⊗ b) ⊗ c`. -/
noncomputable def relAssocInv : A₁ ⊗[W] (A₂ ⊗[V] A₃) →ₐ[k] (A₁ ⊗[W] A₂) ⊗[V] A₃ :=
  liftOfBalanced (S := W)
    ((Algebra.TensorProduct.includeLeft (R := V) (S := k) (A := A₁ ⊗[W] A₂) (B := A₃)).comp
      (Algebra.TensorProduct.includeLeft (R := W) (S := k) (A := A₁) (B := A₂)))
    (relAssocLastTwo k W V A₁ A₂ A₃)
    (fun a y => by
      induction y using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact Commute.zero_right _
      | tmul b c =>
        rw [relAssocLastTwo_tmul]
        change ((a ⊗ₜ[W] (1 : A₂)) ⊗ₜ[V] (1 : A₃)) * (((1 : A₁) ⊗ₜ[W] b) ⊗ₜ[V] c) =
          (((1 : A₁) ⊗ₜ[W] b) ⊗ₜ[V] c) * ((a ⊗ₜ[W] (1 : A₂)) ⊗ₜ[V] (1 : A₃))
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, mul_one, one_mul, mul_one, one_mul]
      | add x y hx hy => rw [map_add]; exact hx.add_right hy)
    (fun c => by
      change (algebraMap W A₁ c ⊗ₜ[W] (1 : A₂)) ⊗ₜ[V] (1 : A₃) =
        relAssocLastTwo k W V A₁ A₂ A₃ (algebraMap W A₂ c ⊗ₜ[V] (1 : A₃))
      rw [relAssocLastTwo_tmul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
        Algebra.algebraMap_eq_smul_one])

/-- The homomorphism `relAssocInv` on a pure tensor. -/
theorem relAssocInv_tmul (a : A₁) (b : A₂) (c : A₃) :
    relAssocInv k W V A₁ A₂ A₃ (a ⊗ₜ[W] (b ⊗ₜ[V] c)) = (a ⊗ₜ[W] b) ⊗ₜ[V] c := by
  change ((a ⊗ₜ[W] (1 : A₂)) ⊗ₜ[V] (1 : A₃)) *
    relAssocLastTwo k W V A₁ A₂ A₃ (b ⊗ₜ[V] c) = _
  rw [relAssocLastTwo_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, one_mul]

/-- The associativity isomorphism `(A₁ ⊗[W] A₂) ⊗[V] A₃ ≃ A₁ ⊗[W] (A₂ ⊗[V] A₃)` of the
tensor products of algebras over two commutative rings `W` and `V`, the middle factor being
an algebra over both. -/
noncomputable def relAssocEquiv : (A₁ ⊗[W] A₂) ⊗[V] A₃ ≃ₐ[k] A₁ ⊗[W] (A₂ ⊗[V] A₃) :=
  AlgEquiv.ofAlgHom (relAssocHom k W V A₁ A₂ A₃) (relAssocInv k W V A₁ A₂ A₃)
    (by
      apply AlgHom.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul a y =>
        induction y using TensorProduct.induction_on with
        | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
        | tmul b c =>
          rw [AlgHom.comp_apply, relAssocInv_tmul, relAssocHom_tmul, AlgHom.id_apply]
        | add y y' hy hy' => rw [TensorProduct.tmul_add, map_add, map_add, hy, hy']
      | add x y hx hy => rw [map_add, map_add, hx, hy])
    (by
      apply AlgHom.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul y c =>
        induction y using TensorProduct.induction_on with
        | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
        | tmul a b =>
          rw [AlgHom.comp_apply, relAssocHom_tmul, relAssocInv_tmul, AlgHom.id_apply]
        | add y y' hy hy' => rw [TensorProduct.add_tmul, map_add, map_add, hy, hy']
      | add x y hx hy => rw [map_add, map_add, hx, hy])

/-- The associativity isomorphism on a pure tensor. -/
theorem relAssocEquiv_tmul (a : A₁) (b : A₂) (c : A₃) :
    relAssocEquiv k W V A₁ A₂ A₃ ((a ⊗ₜ[W] b) ⊗ₜ[V] c) = a ⊗ₜ[W] (b ⊗ₜ[V] c) :=
  relAssocHom_tmul k W V A₁ A₂ A₃ a b c

/-- The inverse of the associativity isomorphism on a pure tensor. -/
theorem relAssocEquiv_symm_tmul (a : A₁) (b : A₂) (c : A₃) :
    (relAssocEquiv k W V A₁ A₂ A₃).symm (a ⊗ₜ[W] (b ⊗ₜ[V] c)) = (a ⊗ₜ[W] b) ⊗ₜ[V] c :=
  relAssocInv_tmul k W V A₁ A₂ A₃ a b c

variable {A₁ A₂ A₃} in
omit [Algebra k W] [Algebra k V] [Algebra k A₁] [Algebra k A₂] [Algebra k A₃]
  [IsScalarTower k W A₁] [IsScalarTower k W A₂] [IsScalarTower k V A₂]
  [IsScalarTower k V A₃] in
/-- An additive map between modules over `A₁ ⊗[W] (A₂ ⊗[V] A₃)` is linear as soon as it
commutes with the action of the pure tensors `a ⊗ (b ⊗ c)` on a set of elements whose sums
exhaust the source. -/
theorem map_smul_of_tmul_tmul {P Q : Type*} [AddCommMonoid P] [AddCommMonoid Q]
    [Module (A₁ ⊗[W] (A₂ ⊗[V] A₃)) P] [Module (A₁ ⊗[W] (A₂ ⊗[V] A₃)) Q] (f : P →+ Q)
    {s : Set P} (hs : AddSubmonoid.closure s = ⊤)
    (h : ∀ (a : A₁) (b : A₂) (c : A₃), ∀ u ∈ s,
      f ((a ⊗ₜ[W] (b ⊗ₜ[V] c)) • u) = (a ⊗ₜ[W] (b ⊗ₜ[V] c)) • f u)
    (r : A₁ ⊗[W] (A₂ ⊗[V] A₃)) (u : P) : f (r • u) = r • f u := by
  have h0 : f ((0 : A₁ ⊗[W] (A₂ ⊗[V] A₃)) • u) = (0 : A₁ ⊗[W] (A₂ ⊗[V] A₃)) • f u :=
    (congrArg f (zero_smul (A₁ ⊗[W] (A₂ ⊗[V] A₃)) u)).trans
      ((map_zero f).trans (zero_smul (A₁ ⊗[W] (A₂ ⊗[V] A₃)) (f u)).symm)
  induction r using TensorProduct.induction_on with
  | zero => exact h0
  | tmul a y =>
    induction y using TensorProduct.induction_on with
    | zero =>
      rw [TensorProduct.tmul_zero]
      exact h0
    | tmul b c =>
      have hab : f.comp (DistribSMul.toAddMonoidHom P (a ⊗ₜ[W] (b ⊗ₜ[V] c))) =
          (DistribSMul.toAddMonoidHom Q (a ⊗ₜ[W] (b ⊗ₜ[V] c))).comp f :=
        AddMonoidHom.eq_of_eqOn_denseM hs (h a b c)
      exact DFunLike.congr_fun hab u
    | add y y' hy hy' => rw [TensorProduct.tmul_add, add_smul, add_smul, map_add, hy, hy']
  | add r r' hr hr' => rw [add_smul, add_smul, map_add, hr, hr']

end AssocEquiv

section Scalars

variable (k : Type w) [Field k] (S W V T : Type w) [CommRing S] [CommRing W] [CommRing V]
  [CommRing T] [Algebra k W] [Algebra k V] (A₁ A₂ A₃ : Type w) [Ring A₁] [Ring A₂] [Ring A₃]
  [Algebra k A₁] [Algebra k A₂] [Algebra k A₃] [Algebra W A₁] [Algebra W A₂] [Algebra V A₂]
  [Algebra V A₃] [IsScalarTower k W A₁] [IsScalarTower k W A₂] [IsScalarTower k V A₂]
  [IsScalarTower k V A₃] [Algebra S A₁] [Algebra T A₃]

attribute [local instance 10] relAlgebraRight

attribute [local instance] isScalarTower_relAlgebraRight

omit [Algebra T A₃] in
/-- The associativity isomorphism respects the scalars of a commutative ring `S` over which
the first factor is an algebra. -/
theorem relAssocEquiv_algebraMap_left (s : S) :
    relAssocEquiv k W V A₁ A₂ A₃ (algebraMap S (A₁ ⊗[W] A₂) s ⊗ₜ[V] (1 : A₃)) =
      algebraMap S (A₁ ⊗[W] (A₂ ⊗[V] A₃)) s :=
  relAssocEquiv_tmul k W V A₁ A₂ A₃ (algebraMap S A₁ s) 1 1

omit [Algebra S A₁] in
/-- The associativity isomorphism respects the scalars of a commutative ring `T` over which
the last factor is an algebra. -/
theorem relAssocEquiv_algebraMap_right (t : T) :
    relAssocEquiv k W V A₁ A₂ A₃ ((1 : A₁ ⊗[W] A₂) ⊗ₜ[V] algebraMap T A₃ t) =
      algebraMap T (A₁ ⊗[W] (A₂ ⊗[V] A₃)) t :=
  relAssocEquiv_tmul k W V A₁ A₂ A₃ 1 1 (algebraMap T A₃ t)

end Scalars

section Composite

variable (k : Type w) [Field k] (S W V T : Type w) [CommRing S] [Algebra k S]
  [Module.Finite k S] [IsSemisimpleRing S] [CommRing W] [Algebra k W] [Module.Finite k W]
  [IsSemisimpleRing W] [CommRing V] [Algebra k V] [Module.Finite k V] [IsSemisimpleRing V]
  [CommRing T] [Algebra k T] [Module.Finite k T] [IsSemisimpleRing T] (A₁ A₂ A₃ : Type w)
  [Ring A₁] [Ring A₂] [Ring A₃] [Algebra k A₁] [Algebra k A₂] [Algebra k A₃]
  [Module.Finite k A₁] [Module.Finite k A₂] [Module.Finite k A₃] [Algebra S A₁]
  [IsScalarTower k S A₁] [Algebra W A₁] [IsScalarTower k W A₁] [Algebra W A₂]
  [IsScalarTower k W A₂] [Algebra V A₂] [IsScalarTower k V A₂] [Algebra V A₃]
  [IsScalarTower k V A₃] [Algebra T A₃] [IsScalarTower k T A₃]

attribute [local instance 10] relAlgebraRight

attribute [local instance] isScalarTower_relAlgebraRight finite_relTensorRing

/-- The finitely generated modules over `A₁ ⊗[W] (A₂ ⊗[V] A₃)`, as a finite bimodule
category from `commAlg k S` to `commAlg k T`: the `S`-modules act through the first factor
and the `T`-modules through the last factor. -/
noncomputable def relAssocBimod : FinBimodCat k (commAlg k S) (commAlg k T) :=
  relBimod k S W T A₁ (A₂ ⊗[V] A₃)

omit [Module.Finite k W] [IsSemisimpleRing W] [Module.Finite k V] [IsSemisimpleRing V] in
/-- The objects of `relAssocBimod k S W V T A₁ A₂ A₃` are the finitely generated modules over
`A₁ ⊗[W] (A₂ ⊗[V] A₃)`. -/
theorem relAssocBimod_carrier :
    (relAssocBimod k S W V T A₁ A₂ A₃).carrier = FGModuleCat.{w} (A₁ ⊗[W] (A₂ ⊗[V] A₃)) :=
  rfl

/-- The bimodule category of modules over `A₁ ⊗[W] (A₂ ⊗[V] A₃)` is the composite of the
bimodule category of modules over `A₁ ⊗[W] A₂` and that of modules over `A₃`, through the
associativity isomorphism `(A₁ ⊗[W] A₂) ⊗[V] A₃ ≃ A₁ ⊗[W] (A₂ ⊗[V] A₃)`. -/
noncomputable def relAssocComposite :
    FinBimodCat.Composite (relBimod k S W V A₁ A₂) (commBimod k V T A₃)
      (relAssocBimod k S W V T A₁ A₂ A₃) :=
  commComposite k (relAssocEquiv k W V A₁ A₂ A₃)
    (relAssocEquiv_algebraMap_left k S W V A₁ A₂ A₃)
    (relAssocEquiv_algebraMap_right k W V T A₁ A₂ A₃)

/-- The bimodule category of modules over `A₁ ⊗[W] (A₂ ⊗[V] A₃)` is the composite of the
bimodule category of modules over `A₁` and that of modules over `A₂ ⊗[V] A₃`, through the
tensor product of modules over `W`. -/
noncomputable def relAssocCompositeRight :
    FinBimodCat.Composite (commBimod k S W A₁) (relBimod k W V T A₂ A₃)
      (relAssocBimod k S W V T A₁ A₂ A₃) :=
  composite k S W T A₁ (A₂ ⊗[V] A₃)

end Composite

section Modules

variable (k : Type w) [Field k] (W V : Type w) [CommRing W] [CommRing V] [Algebra k W]
  [Algebra k V] {A₁ A₂ A₃ : Type w} [Ring A₁] [Ring A₂] [Ring A₃] [Algebra k A₁] [Algebra k A₂]
  [Algebra k A₃] [Module.Finite k A₁] [Module.Finite k A₂] [Module.Finite k A₃] [Algebra W A₁]
  [Algebra W A₂] [Algebra V A₂] [Algebra V A₃] [IsScalarTower k W A₁] [IsScalarTower k W A₂]
  [IsScalarTower k V A₂] [IsScalarTower k V A₃]

attribute [local instance 10] relAlgebraRight

attribute [local instance] isScalarTower_relAlgebraRight finite_relTensorRing

attribute [local instance] tensorModule isScalarTower_tensor

/-- A scalar of `V` acts on a pure tensor of `p ⊗[W] q`, a module over `A₁ ⊗[W] A₂`, through
the second factor. -/
theorem smul_relTensorObj_tmul_right {p : FGModuleCat.{w} A₁} {q : FGModuleCat.{w} A₂} (v : V)
    (x : p) (y : q) : v • relTensorObj.tmul W x y = relTensorObj.tmul W x (v • y) := by
  change ((1 : A₁) ⊗ₜ[W] algebraMap V A₂ v) • (x ⊗ₜ[W] y) = x ⊗ₜ[W] (algebraMap V A₂ v • y)
  rw [FiniteModules.tmul_smul_tmul, one_smul]

/-- A scalar of `W` acts on a pure tensor of `q ⊗[V] m`, a module over `A₂ ⊗[V] A₃`, through
the first factor. -/
theorem smul_relTensorObj_tmul_left {q : FGModuleCat.{w} A₂} {m : FGModuleCat.{w} A₃} (c : W)
    (y : q) (z : m) : c • relTensorObj.tmul V y z = relTensorObj.tmul V (c • y) z := by
  change (algebraMap W A₂ c ⊗ₜ[V] (1 : A₃)) • (y ⊗ₜ[V] z) = (algebraMap W A₂ c • y) ⊗ₜ[V] z
  rw [FiniteModules.tmul_smul_tmul, one_smul]

omit [Algebra k W] [Algebra k A₁] [Algebra k A₂] [Module.Finite k A₁] [Module.Finite k A₂]
  [IsScalarTower k W A₁] [IsScalarTower k W A₂] in
/-- A property of the elements of a tensor product object that holds for zero and for the
pure tensors, and is preserved by sums, holds for every element. -/
theorem relTensorObj_induction {p : FGModuleCat.{w} A₁} {q : FGModuleCat.{w} A₂}
    {motive : relTensorObj W p q → Prop} (u : relTensorObj W p q) (zero : motive 0)
    (tmul : ∀ (x : p) (y : q), motive (relTensorObj.tmul W x y))
    (add : ∀ u u', motive u → motive u' → motive (u + u')) : motive u := by
  obtain ⟨u', rfl⟩ : ∃ u' : p ⊗[W] q, u' = u := ⟨u, rfl⟩
  induction u' using TensorProduct.induction_on with
  | zero => exact zero
  | tmul x y => exact tmul x y
  | add u u' hu hu' => exact add _ _ hu hu'

variable (p : FGModuleCat.{w} A₁) (q : FGModuleCat.{w} A₂) (m : FGModuleCat.{w} A₃)

/-- The additive map `x ⊗ y ↦ x ⊗ (y ⊗ z)`, for a fixed `z`. -/
noncomputable def relAssocObjAux (z : m) :
    relTensorObj W p q →+ relTensorObj W p (relTensorObj V q m) :=
  liftAddHom₂ (R := W) (fun x y => relTensorObj.tmul W x (relTensorObj.tmul V y z))
    (fun x x' y => TensorProduct.add_tmul x x' _)
    (fun x y y' => (congrArg (fun t : relTensorObj V q m => relTensorObj.tmul W x t)
      (TensorProduct.add_tmul y y' z)).trans (TensorProduct.tmul_add x _ _))
    (fun c x y => by
      rw [← smul_relTensorObj_tmul_left W V c y z]
      exact TensorProduct.smul_tmul (R := W) (R' := W) (M := p) (N := relTensorObj V q m) c x
        (relTensorObj.tmul V y z))

/-- The additive map `(x ⊗ y) ⊗ z ↦ x ⊗ (y ⊗ z)`. -/
noncomputable def relAssocObjAddHom :
    compObj k (relAssocEquiv k W V A₁ A₂ A₃) (relTensorObj W p q) m →+
      relTensorObj W p (relTensorObj V q m) :=
  liftAddHom₂ (R := V) (fun u z => relAssocObjAux W V p q m z u)
    (fun u u' z => map_add _ u u')
    (fun u z z' => by
      have h : relAssocObjAux W V p q m (z + z') =
          relAssocObjAux W V p q m z + relAssocObjAux W V p q m z' :=
        addMonoidHom_tensor_ext fun x y =>
          (congrArg (fun t : relTensorObj V q m => relTensorObj.tmul W x t)
            (TensorProduct.tmul_add y z z')).trans (TensorProduct.tmul_add x _ _)
      exact DFunLike.congr_fun h u)
    (fun v u z => by
      induction u using relTensorObj_induction W with
      | zero => rw [smul_zero, map_zero, map_zero]
      | add u u' hu hu' => rw [smul_add, map_add, map_add, hu, hu']
      | tmul x y =>
        rw [smul_relTensorObj_tmul_right]
        change relTensorObj.tmul W x (relTensorObj.tmul V (v • y) z) =
          relTensorObj.tmul W x (relTensorObj.tmul V y (v • z))
        rw [show relTensorObj.tmul V (v • y) z = relTensorObj.tmul V y (v • z) from
          TensorProduct.smul_tmul v y z])

/-- The map `relAssocObjAddHom` on a pure tensor. -/
theorem relAssocObjAddHom_tmul (x : p) (y : q) (z : m) :
    relAssocObjAddHom k W V p q m
        (compObj.tmul k (relAssocEquiv k W V A₁ A₂ A₃) (relTensorObj.tmul W x y) z) =
      relTensorObj.tmul W x (relTensorObj.tmul V y z) :=
  rfl

/-- The additive map `y ⊗ z ↦ (x ⊗ y) ⊗ z`, for a fixed `x`. -/
noncomputable def relAssocObjInvAux (x : p) :
    relTensorObj V q m →+ compObj k (relAssocEquiv k W V A₁ A₂ A₃) (relTensorObj W p q) m :=
  liftAddHom₂ (R := V)
    (fun y z => compObj.tmul k (relAssocEquiv k W V A₁ A₂ A₃) (relTensorObj.tmul W x y) z)
    (fun y y' z => (congrArg (fun t : relTensorObj W p q =>
      compObj.tmul k (relAssocEquiv k W V A₁ A₂ A₃) t z)
      (TensorProduct.tmul_add x y y')).trans (TensorProduct.add_tmul _ _ z))
    (fun y z z' => TensorProduct.tmul_add _ z z')
    (fun v y z => by
      rw [← smul_relTensorObj_tmul_right W V v x y]
      exact TensorProduct.smul_tmul (R := V) (R' := V) (M := relTensorObj W p q) (N := m) v
        (relTensorObj.tmul W x y) z)

/-- The additive map `x ⊗ (y ⊗ z) ↦ (x ⊗ y) ⊗ z`. -/
noncomputable def relAssocObjInvAddHom :
    relTensorObj W p (relTensorObj V q m) →+
      compObj k (relAssocEquiv k W V A₁ A₂ A₃) (relTensorObj W p q) m :=
  liftAddHom₂ (R := W) (fun x u => relAssocObjInvAux k W V p q m x u)
    (fun x x' u => by
      have h : relAssocObjInvAux k W V p q m (x + x') =
          relAssocObjInvAux k W V p q m x + relAssocObjInvAux k W V p q m x' :=
        addMonoidHom_tensor_ext fun y z =>
          (congrArg (fun t : relTensorObj W p q =>
            compObj.tmul k (relAssocEquiv k W V A₁ A₂ A₃) t z)
            (TensorProduct.add_tmul x x' y)).trans (TensorProduct.add_tmul _ _ z)
      exact DFunLike.congr_fun h u)
    (fun x u u' => map_add _ u u')
    (fun c x u => by
      induction u using relTensorObj_induction V with
      | zero => rw [smul_zero, map_zero, map_zero]
      | add u u' hu hu' => rw [smul_add, map_add, map_add, hu, hu']
      | tmul y z =>
        rw [smul_relTensorObj_tmul_left]
        change
          compObj.tmul k (relAssocEquiv k W V A₁ A₂ A₃) (relTensorObj.tmul W (c • x) y) z =
            compObj.tmul k (relAssocEquiv k W V A₁ A₂ A₃) (relTensorObj.tmul W x (c • y)) z
        rw [show relTensorObj.tmul W (c • x) y = relTensorObj.tmul W x (c • y) from
          TensorProduct.smul_tmul c x y])

/-- The map `relAssocObjInvAddHom` on a pure tensor. -/
theorem relAssocObjInvAddHom_tmul (x : p) (y : q) (z : m) :
    relAssocObjInvAddHom k W V p q m (relTensorObj.tmul W x (relTensorObj.tmul V y z)) =
      compObj.tmul k (relAssocEquiv k W V A₁ A₂ A₃) (relTensorObj.tmul W x y) z :=
  rfl

/-- The sums of the elements `(x ⊗ y) ⊗ z` exhaust `(p ⊗[W] q) ⊗[V] m`. -/
theorem closure_compObj_tmul_tmul :
    AddSubmonoid.closure (Set.image2
      (fun (u : relTensorObj W p q) (z : m) =>
        compObj.tmul k (relAssocEquiv k W V A₁ A₂ A₃) u z)
      (Set.image2 (fun x y => relTensorObj.tmul W x y) Set.univ Set.univ) Set.univ) = ⊤ :=
  FiniteModules.closure_image2_tmul V
    (FiniteModules.closure_image2_tmul W (S := (Set.univ : Set p)) (T := (Set.univ : Set q))
      AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
    (T := (Set.univ : Set m)) AddSubmonoid.closure_univ

/-- The sums of the elements `x ⊗ (y ⊗ z)` exhaust `p ⊗[W] (q ⊗[V] m)`. -/
theorem closure_relTensorObj_tmul_tmul :
    AddSubmonoid.closure (Set.image2
      (fun (x : p) (u : relTensorObj V q m) => relTensorObj.tmul W x u) Set.univ
      (Set.image2 (fun y z => relTensorObj.tmul V y z) Set.univ Set.univ)) = ⊤ :=
  FiniteModules.closure_image2_tmul W (S := (Set.univ : Set p)) AddSubmonoid.closure_univ
    (FiniteModules.closure_image2_tmul V (S := (Set.univ : Set q)) (T := (Set.univ : Set m))
      AddSubmonoid.closure_univ AddSubmonoid.closure_univ)

/-- The additive equivalence `(p ⊗[W] q) ⊗[V] m ≃ p ⊗[W] (q ⊗[V] m)`. -/
noncomputable def relAssocObjAddEquiv :
    compObj k (relAssocEquiv k W V A₁ A₂ A₃) (relTensorObj W p q) m ≃+
      relTensorObj W p (relTensorObj V q m) :=
  { relAssocObjAddHom k W V p q m with
    invFun := relAssocObjInvAddHom k W V p q m
    left_inv := fun u => by
      have h : (relAssocObjInvAddHom k W V p q m).comp (relAssocObjAddHom k W V p q m) =
          AddMonoidHom.id _ := by
        refine AddMonoidHom.eq_of_eqOn_denseM (closure_compObj_tmul_tmul k W V p q m) ?_
        rintro _ ⟨_, ⟨x, -, y, -, rfl⟩, z, -, rfl⟩
        rfl
      exact DFunLike.congr_fun h u
    right_inv := fun u => by
      have h : (relAssocObjAddHom k W V p q m).comp (relAssocObjInvAddHom k W V p q m) =
          AddMonoidHom.id _ := by
        refine AddMonoidHom.eq_of_eqOn_denseM (closure_relTensorObj_tmul_tmul W V p q m) ?_
        rintro _ ⟨x, -, _, ⟨y, -, z, -, rfl⟩, rfl⟩
        rfl
      exact DFunLike.congr_fun h u }

/-- The linear equivalence `(p ⊗[W] q) ⊗[V] m ≃ p ⊗[W] (q ⊗[V] m)` over
`A₁ ⊗[W] (A₂ ⊗[V] A₃)`, which acts on the source through the associativity isomorphism. -/
noncomputable def relAssocObjEquiv :
    compObj k (relAssocEquiv k W V A₁ A₂ A₃) (relTensorObj W p q) m
      ≃ₗ[A₁ ⊗[W] (A₂ ⊗[V] A₃)] relTensorObj W p (relTensorObj V q m) :=
  { relAssocObjAddEquiv k W V p q m with
    map_smul' := fun r u => by
      refine map_smul_of_tmul_tmul W V (relAssocObjAddHom k W V p q m)
        (closure_compObj_tmul_tmul k W V p q m) ?_ r u
      rintro a b c _ ⟨_, ⟨x, -, y, -, rfl⟩, z, -, rfl⟩
      rw [← relAssocEquiv_tmul k W V A₁ A₂ A₃ a b c, map_tmul_smul_compObj_tmul,
        relAssocEquiv_tmul k W V A₁ A₂ A₃ a b c]
      rfl }

/-- The isomorphism `(p ⊗[W] q) ⊗[V] m ≅ p ⊗[W] (q ⊗[V] m)` of modules over
`A₁ ⊗[W] (A₂ ⊗[V] A₃)`. -/
noncomputable def relAssocObjIso :
    compObj k (relAssocEquiv k W V A₁ A₂ A₃) (relTensorObj W p q) m ≅
      relTensorObj W p (relTensorObj V q m) :=
  isoOfLinearEquiv (relAssocObjEquiv k W V p q m)

/-- The isomorphism `relAssocObjIso` on a pure tensor. -/
theorem relAssocObjIso_hom_tmul (x : p) (y : q) (z : m) :
    (relAssocObjIso k W V p q m).hom.hom.hom
        (compObj.tmul k (relAssocEquiv k W V A₁ A₂ A₃) (relTensorObj.tmul W x y) z) =
      relTensorObj.tmul W x (relTensorObj.tmul V y z) :=
  rfl

/-- The inverse of the isomorphism `relAssocObjIso` on a pure tensor. -/
theorem relAssocObjIso_inv_tmul (x : p) (y : q) (z : m) :
    (relAssocObjIso k W V p q m).inv.hom.hom
        (relTensorObj.tmul W x (relTensorObj.tmul V y z)) =
      compObj.tmul k (relAssocEquiv k W V A₁ A₂ A₃) (relTensorObj.tmul W x y) z :=
  rfl

variable {p q m}

/-- Two morphisms out of `(p ⊗[W] q) ⊗[V] m` agree when they agree on pure tensors. -/
theorem relAssocObj_hom_ext {Z : FGModuleCat.{w} (A₁ ⊗[W] (A₂ ⊗[V] A₃))}
    {φ ψ : compObj k (relAssocEquiv k W V A₁ A₂ A₃) (relTensorObj W p q) m ⟶ Z}
    (h : ∀ (x : p) (y : q) (z : m),
      φ.hom.hom
          (compObj.tmul k (relAssocEquiv k W V A₁ A₂ A₃) (relTensorObj.tmul W x y) z) =
        ψ.hom.hom
          (compObj.tmul k (relAssocEquiv k W V A₁ A₂ A₃) (relTensorObj.tmul W x y) z)) :
    φ = ψ :=
  FiniteModules.hom_ext_of_closure (closure_compObj_tmul_tmul k W V p q m) (by
    rintro _ ⟨_, ⟨x, -, y, -, rfl⟩, z, -, rfl⟩
    exact h x y z)

end Modules

section Associator

variable (k : Type w) [Field k] (S W V T : Type w) [CommRing S] [Algebra k S]
  [Module.Finite k S] [IsSemisimpleRing S] [CommRing W] [Algebra k W] [Module.Finite k W]
  [IsSemisimpleRing W] [CommRing V] [Algebra k V] [Module.Finite k V] [IsSemisimpleRing V]
  [CommRing T] [Algebra k T] [Module.Finite k T] [IsSemisimpleRing T] (A₁ A₂ A₃ : Type w)
  [Ring A₁] [Ring A₂] [Ring A₃] [Algebra k A₁] [Algebra k A₂] [Algebra k A₃]
  [Module.Finite k A₁] [Module.Finite k A₂] [Module.Finite k A₃] [Algebra S A₁]
  [IsScalarTower k S A₁] [Algebra W A₁] [IsScalarTower k W A₁] [Algebra W A₂]
  [IsScalarTower k W A₂] [Algebra V A₂] [IsScalarTower k V A₂] [Algebra V A₃]
  [IsScalarTower k V A₃] [Algebra T A₃] [IsScalarTower k T A₃]

attribute [local instance 10] relAlgebraRight

attribute [local instance] isScalarTower_relAlgebraRight finite_relTensorRing

/-- The associativity of the composition of bimodule categories of modules. The modules
over `A₁ ⊗[W] (A₂ ⊗[V] A₃)` present both `(A₁ ⊠ A₂) ⊠ A₃`, through the associativity
isomorphism of algebras and the tensor product of modules over `V`, and `A₁ ⊠ (A₂ ⊠ A₃)`,
through the tensor product of modules over `W`; for these presentations the associativity
equivalence is the identity 2-morphism, by the isomorphisms
`(p ⊗[W] q) ⊗[V] m ≅ p ⊗[W] (q ⊗[V] m)` of modules. -/
theorem isAssociator_relAssocComposite :
    FinBimodCat.Composite.IsAssociator (composite k S W V A₁ A₂)
      (relAssocComposite k S W V T A₁ A₂ A₃) (composite k W V T A₂ A₃)
      (relAssocCompositeRight k S W V T A₁ A₂ A₃)
      (𝟙 (relAssocBimod k S W V T A₁ A₂ A₃)) := by
  refine isAssociator_of_commAlg k _ _ _ _ _ (fun p q m => relAssocObjIso k W V p q m) ?_
  intro p p' q q' m m' f g h
  exact relAssocObj_hom_ext k W V fun _ _ _ => rfl

end Associator

end TensorCat.CommModules
