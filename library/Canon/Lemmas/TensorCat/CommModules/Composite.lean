/-
The tensor product over a commutative algebra of modules over two algebras commutes with the
outer actions: composites of bimodule categories of modules.
-/
import Canon.Lemmas.TensorCat.CommModules.Cells
import Canon.Lemmas.TensorCat.CommModules.Relative
import Canon.Lemmas.TensorCat.FiniteModules.TensorBalanced
import Canon.Lemmas.TensorCat.Lineators
import Canon.TensorCat.TC.Composite

/-!
# Composites of bimodule categories of modules over commutative algebras

Let `W` be a commutative ring, `A` and `B` algebras over `W`, and let `A` be an algebra over
a commutative ring `S` and `B` an algebra over a commutative ring `T`. Then `A ⊗[W] B` is an
algebra over `S` through its first factor and over `T` through its second factor
(`relAlgebraRight`), and the tensor product over `W` of modules,
`FGModuleCat A × FGModuleCat B → FGModuleCat (A ⊗[W] B)`, which is balanced over the
`W`-modules (`relTensorBalanced`), commutes with the outer actions of the `S`-modules and of
the `T`-modules, by the isomorphisms

`(M ⊗[S] X) ⊗[W] N ≅ (M ⊗[W] N) ⊗[S] X` and `M ⊗[W] (N ⊗[T] Y) ≅ (M ⊗[W] N) ⊗[T] Y`

(`relLeftLineatorIso`, `relRightLineatorIso`, assembled in `relTensorLineators`).

Over a field `k`, with `S`, `W`, `T` commutative semisimple and everything
finite-dimensional, this presents the bimodule category `commBimod k S T (A ⊗[W] B)` as the
composite of the 1-morphisms `commBimod k S W A` and `commBimod k W T B` of the 3-category
of finite tensor categories: `composite k S W T A B`, with the universal property of
`Canon.Lemmas.TensorCat.CommModules.Relative`. For `S = W = T = k` this is the composite of
`Canon.TensorCat.TC.Composite.Sanity` over vector spaces.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open TensorCat.FiniteModules (hom_ext_of_closure closure_image2_tmul map_smul_of_tmul
  tensorModule isScalarTower_tensor)

universe w

namespace TensorCat.CommModules

attribute [local instance] moduleOfAlgebraModule isScalarTower_of_algebraModule
  smulCommClass_of_algebraModule

section RightAlgebra

variable (T W : Type w) [CommRing T] [CommRing W] (A B : Type w) [Ring A] [Ring B]
  [Algebra W A] [Algebra W B] [Algebra T B]

/-- The elements `1 ⊗ b`, for `b` in the image of a commutative ring over which `B` is an
algebra, are central in `A ⊗[W] B`. -/
theorem one_tmul_algebraMap_mul (t : T) (x : A ⊗[W] B) :
    ((1 : A) ⊗ₜ[W] algebraMap T B t) * x = x * ((1 : A) ⊗ₜ[W] algebraMap T B t) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [mul_zero, zero_mul]
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, Algebra.commutes]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]

/-- The tensor product `A ⊗[W] B` as an algebra over a commutative ring `T` over which the
second factor `B` is an algebra: `t` acts as multiplication by `1 ⊗ t`. -/
@[reducible]
noncomputable def relAlgebraRight : Algebra T (A ⊗[W] B) :=
  RingHom.toAlgebra'
    ((Algebra.TensorProduct.includeRight (R := W) (A := A) (B := B)).toRingHom.comp
      (algebraMap T B))
    (one_tmul_algebraMap_mul T W A B)

attribute [local instance 10] relAlgebraRight

/-- The structure map of `A ⊗[W] B` as an algebra over `T` through its second factor. -/
theorem relAlgebraRight_algebraMap (t : T) :
    algebraMap T (A ⊗[W] B) t = (1 : A) ⊗ₜ[W] algebraMap T B t := rfl

/-- The algebra structure of `A ⊗[W] B` over `T` through its second factor is compatible
with the scalars of a field `k` over which `T`, `W`, `A` and `B` are compatible algebras. -/
theorem isScalarTower_relAlgebraRight (k : Type w) [Field k] [Algebra k T] [Algebra k W]
    [Algebra k A] [Algebra k B] [IsScalarTower k W A] [IsScalarTower k W B]
    [IsScalarTower k T B] : IsScalarTower k T (A ⊗[W] B) where
  smul_assoc c t x := by
    change ((1 : A) ⊗ₜ[W] algebraMap T B (c • t)) * x =
      c • (((1 : A) ⊗ₜ[W] algebraMap T B t) * x)
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, ← Algebra.algebraMap_eq_smul_one,
      TensorProduct.tmul_smul, smul_mul_assoc]

end RightAlgebra

section PureTensors

variable (S W : Type w) [CommRing S] [CommRing W] {A B : Type w} [Ring A] [Ring B]
  [Algebra W A] [Algebra W B] [Algebra S A]

/-- Two morphisms out of `(M ⊗[S] X) ⊗[W] N` agree when they agree on pure tensors. -/
theorem relTensorObj_actObj_left_hom_ext {M : FGModuleCat.{w} A} {X : FGModuleCat.{w} S}
    {N : FGModuleCat.{w} B} {Z : FGModuleCat.{w} (A ⊗[W] B)}
    {φ ψ : relTensorObj W (actObj S M X) N ⟶ Z}
    (h : ∀ (x : M) (v : X) (y : N),
      φ.hom.hom (relTensorObj.tmul W (actObj.tmul S x v) y) =
        ψ.hom.hom (relTensorObj.tmul W (actObj.tmul S x v) y)) : φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul W (closure_image2_tmul S (S := (Set.univ : Set M))
      (T := (Set.univ : Set X)) AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
      (T := (Set.univ : Set N)) AddSubmonoid.closure_univ) ?_
  rintro _ ⟨_, ⟨x, -, v, -, rfl⟩, y, -, rfl⟩
  exact h x v y

/-- Two morphisms out of `(M ⊗[S] (X ⊗ X')) ⊗[W] N` agree when they agree on pure
tensors. -/
theorem relTensorObj_actObj_left_tensor_hom_ext {M : FGModuleCat.{w} A} {X X' : FGModuleCat.{w} S}
    {N : FGModuleCat.{w} B} {Z : FGModuleCat.{w} (A ⊗[W] B)}
    {φ ψ : relTensorObj W (actObj S M (X ⊗ X')) N ⟶ Z}
    (h : ∀ (x : M) (v : X) (v' : X') (y : N),
      φ.hom.hom (relTensorObj.tmul W (actObj.tmul S (X := X ⊗ X') x (v ⊗ₜ[S] v')) y) =
        ψ.hom.hom (relTensorObj.tmul W (actObj.tmul S (X := X ⊗ X') x (v ⊗ₜ[S] v')) y)) :
    φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul W (closure_image2_tmul S (S := (Set.univ : Set M))
      AddSubmonoid.closure_univ (closure_image2_tmul S (S := (Set.univ : Set X))
        (T := (Set.univ : Set X')) AddSubmonoid.closure_univ AddSubmonoid.closure_univ))
      (T := (Set.univ : Set N)) AddSubmonoid.closure_univ) ?_
  rintro _ ⟨_, ⟨x, -, _, ⟨v, -, v', -, rfl⟩, rfl⟩, y, -, rfl⟩
  exact h x v v' y

end PureTensors

section Lineators

variable (S T W : Type w) [CommRing S] [CommRing T] [CommRing W] {A B : Type w} [Ring A]
  [Ring B] [Algebra W A] [Algebra W B] [Algebra S A] [Algebra T B]

/-- Two morphisms out of `M ⊗[W] (N ⊗[T] Y)` agree when they agree on pure tensors. -/
theorem relTensorObj_actObj_right_hom_ext {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B}
    {Y : FGModuleCat.{w} T} {Z : FGModuleCat.{w} (A ⊗[W] B)}
    {φ ψ : relTensorObj W M (actObj T N Y) ⟶ Z}
    (h : ∀ (x : M) (y : N) (v : Y),
      φ.hom.hom (relTensorObj.tmul W x (actObj.tmul T y v)) =
        ψ.hom.hom (relTensorObj.tmul W x (actObj.tmul T y v))) : φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul W (S := (Set.univ : Set M)) AddSubmonoid.closure_univ
      (closure_image2_tmul T (S := (Set.univ : Set N)) (T := (Set.univ : Set Y))
        AddSubmonoid.closure_univ AddSubmonoid.closure_univ)) ?_
  rintro _ ⟨x, -, _, ⟨y, -, v, -, rfl⟩, rfl⟩
  exact h x y v

/-- Two morphisms out of `M ⊗[W] (N ⊗[T] (Y ⊗ Y'))` agree when they agree on pure
tensors. -/
theorem relTensorObj_actObj_right_tensor_hom_ext {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B}
    {Y Y' : FGModuleCat.{w} T} {Z : FGModuleCat.{w} (A ⊗[W] B)}
    {φ ψ : relTensorObj W M (actObj T N (Y ⊗ Y')) ⟶ Z}
    (h : ∀ (x : M) (y : N) (v : Y) (v' : Y'),
      φ.hom.hom (relTensorObj.tmul W x (actObj.tmul T (X := Y ⊗ Y') y (v ⊗ₜ[T] v'))) =
        ψ.hom.hom (relTensorObj.tmul W x (actObj.tmul T (X := Y ⊗ Y') y (v ⊗ₜ[T] v')))) :
    φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul W (S := (Set.univ : Set M)) AddSubmonoid.closure_univ
      (closure_image2_tmul T (S := (Set.univ : Set N)) AddSubmonoid.closure_univ
        (closure_image2_tmul T (S := (Set.univ : Set Y)) (T := (Set.univ : Set Y'))
          AddSubmonoid.closure_univ AddSubmonoid.closure_univ))) ?_
  rintro _ ⟨x, -, _, ⟨y, -, _, ⟨v, -, v', -, rfl⟩, rfl⟩, rfl⟩
  exact h x y v v'

/-- Two morphisms out of `(M ⊗[S] X) ⊗[W] (N ⊗[T] Y)` agree when they agree on pure
tensors. -/
theorem relTensorObj_actObj_actObj_hom_ext {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B}
    {X : FGModuleCat.{w} S} {Y : FGModuleCat.{w} T} {Z : FGModuleCat.{w} (A ⊗[W] B)}
    {φ ψ : relTensorObj W (actObj S M X) (actObj T N Y) ⟶ Z}
    (h : ∀ (x : M) (u : X) (y : N) (v : Y),
      φ.hom.hom (relTensorObj.tmul W (actObj.tmul S x u) (actObj.tmul T y v)) =
        ψ.hom.hom (relTensorObj.tmul W (actObj.tmul S x u) (actObj.tmul T y v))) : φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul W
      (closure_image2_tmul S (S := (Set.univ : Set M)) (T := (Set.univ : Set X))
        AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
      (closure_image2_tmul T (S := (Set.univ : Set N)) (T := (Set.univ : Set Y))
        AddSubmonoid.closure_univ AddSubmonoid.closure_univ)) ?_
  rintro _ ⟨_, ⟨x, -, u, -, rfl⟩, _, ⟨y, -, v, -, rfl⟩, rfl⟩
  exact h x u y v

/-- Two morphisms out of `((M ⊗[S] X) ⊗[W] V) ⊗[W] N` agree when they agree on pure
tensors. -/
theorem relTensorObj_actObj₂_hom_ext {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B}
    {X : FGModuleCat.{w} S} {V : FGModuleCat.{w} W} {Z : FGModuleCat.{w} (A ⊗[W] B)}
    {φ ψ : relTensorObj W (actObj W (actObj S M X) V) N ⟶ Z}
    (h : ∀ (x : M) (u : X) (v : V) (y : N),
      φ.hom.hom (relTensorObj.tmul W (actObj.tmul W (actObj.tmul S x u) v) y) =
        ψ.hom.hom (relTensorObj.tmul W (actObj.tmul W (actObj.tmul S x u) v) y)) : φ = ψ := by
  refine hom_ext_of_closure
    (closure_image2_tmul W
      (closure_image2_tmul W
        (closure_image2_tmul S (S := (Set.univ : Set M)) (T := (Set.univ : Set X))
          AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
        (T := (Set.univ : Set V)) AddSubmonoid.closure_univ)
      (T := (Set.univ : Set N)) AddSubmonoid.closure_univ) ?_
  rintro _ ⟨_, ⟨_, ⟨x, -, u, -, rfl⟩, v, -, rfl⟩, y, -, rfl⟩
  exact h x u v y

attribute [local instance 10] relAlgebraRight

section

attribute [local instance] tensorModule isScalarTower_tensor

omit [Algebra T B] in
/-- On `M ⊗[W] N`, the element `s ⊗ 1` of `A ⊗[W] B` acts as the scalar `s` of a
commutative ring `S` over which `A` is an algebra acts on the first factor. -/
theorem algebraMap_tmul_one_smul (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) (s : S)
    (z : M ⊗[W] N) : (algebraMap S A s ⊗ₜ[W] (1 : B)) • z = s • z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero, smul_zero]
  | tmul x y =>
    change (algebraMap S A s • x) ⊗ₜ[W] ((1 : B) • y) = (algebraMap S A s • x) ⊗ₜ[W] y
    rw [one_smul]
  | add z z' hz hz' => rw [smul_add, smul_add, hz, hz']

omit [Algebra S A] in
/-- On `M ⊗[W] N`, the element `1 ⊗ t` of `A ⊗[W] B` acts as the scalar `t` of a
commutative ring `T` over which `B` is an algebra acts on the second factor. -/
theorem one_tmul_algebraMap_smul (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) (t : T)
    (z : N ⊗[W] M) :
    ((1 : A) ⊗ₜ[W] algebraMap T B t) • TensorProduct.comm W N M z =
      TensorProduct.comm W N M (t • z) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | tmul y x =>
    change ((1 : A) • x) ⊗ₜ[W] (algebraMap T B t • y) = x ⊗ₜ[W] (algebraMap T B t • y)
    rw [one_smul]
  | add z z' hz hz' => rw [smul_add, map_add, map_add, smul_add, hz, hz']

/-- The identity of `M ⊗[W] N`, as an `S`-linear equivalence onto the relative tensor
product object, whose scalar multiplication by `S` comes from that of `A ⊗[W] B`. -/
noncomputable def relTensorObjEquivLeft (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) :
    M ⊗[W] N ≃ₗ[S] relTensorObj W M N where
  toFun := fun z => z
  invFun := fun z => z
  map_add' := fun _ _ => rfl
  map_smul' := fun s z => (algebraMap_tmul_one_smul S W M N s z).symm
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The exchange of the factors of `N ⊗[W] M`, as a `T`-linear equivalence onto the relative
tensor product object, whose scalar multiplication by `T` comes from that of `A ⊗[W] B`. -/
noncomputable def relTensorObjEquivRight (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) :
    N ⊗[W] M ≃ₗ[T] relTensorObj W M N where
  toFun := fun z => TensorProduct.comm W N M z
  invFun := fun z => (TensorProduct.comm W N M).symm z
  map_add' := fun z z' => map_add (TensorProduct.comm W N M) z z'
  map_smul' := fun t z => (one_tmul_algebraMap_smul T W M N t z).symm
  left_inv := fun z => (TensorProduct.comm W N M).symm_apply_apply z
  right_inv := fun z => (TensorProduct.comm W N M).apply_symm_apply z

/-- The additive equivalence `(M ⊗[S] X) ⊗[W] N ≃ (M ⊗[W] N) ⊗[S] X` exchanging the last two
factors. -/
noncomputable def relLeftLineatorAux (X : FGModuleCat.{w} S) (M : FGModuleCat.{w} A)
    (N : FGModuleCat.{w} B) : (M ⊗[S] X) ⊗[W] N ≃+ relTensorObj W M N ⊗[S] X :=
  (TensorProduct.AlgebraTensorModule.rightComm W S A M X N).toAddEquiv.trans
    (TensorProduct.congr (relTensorObjEquivLeft S W M N) (LinearEquiv.refl S X)).toAddEquiv

/-- The linear equivalence `(M ⊗[S] X) ⊗[W] N ≃ (M ⊗[W] N) ⊗[S] X` over `A ⊗[W] B`. -/
noncomputable def relLeftLineatorEquiv (X : FGModuleCat.{w} S) (M : FGModuleCat.{w} A)
    (N : FGModuleCat.{w} B) :
    relTensorObj W (actObj S M X) N ≃ₗ[A ⊗[W] B] actObj S (relTensorObj W M N) X where
  toFun := fun z => relLeftLineatorAux S W X M N z
  invFun := fun z => (relLeftLineatorAux S W X M N).symm z
  map_add' := fun z z' => map_add (relLeftLineatorAux S W X M N) z z'
  map_smul' := fun r z => by
    refine map_smul_of_tmul W (P := relTensorObj W (actObj S M X) N)
      (Q := actObj S (relTensorObj W M N) X) (relLeftLineatorAux S W X M N).toAddMonoidHom
      (closure_image2_tmul W (closure_image2_tmul S (S := (Set.univ : Set M))
        (T := (Set.univ : Set X)) AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
        (T := (Set.univ : Set N)) AddSubmonoid.closure_univ) ?_ r z
    rintro a b _ ⟨_, ⟨x, -, v, -, rfl⟩, y, -, rfl⟩
    rfl
  left_inv := fun z => (relLeftLineatorAux S W X M N).symm_apply_apply z
  right_inv := fun z => (relLeftLineatorAux S W X M N).apply_symm_apply z

/-- The additive equivalence `M ⊗[W] (N ⊗[T] Y) ≃ (M ⊗[W] N) ⊗[T] Y`. -/
noncomputable def relRightLineatorAux (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B)
    (Y : FGModuleCat.{w} T) : M ⊗[W] (N ⊗[T] Y) ≃+ relTensorObj W M N ⊗[T] Y :=
  ((TensorProduct.comm W M (N ⊗[T] Y)).toAddEquiv.trans
    (TensorProduct.AlgebraTensorModule.rightComm W T B N Y M).toAddEquiv).trans
    (TensorProduct.congr (relTensorObjEquivRight T W M N) (LinearEquiv.refl T Y)).toAddEquiv

/-- The linear equivalence `M ⊗[W] (N ⊗[T] Y) ≃ (M ⊗[W] N) ⊗[T] Y` over `A ⊗[W] B`. -/
noncomputable def relRightLineatorEquiv (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B)
    (Y : FGModuleCat.{w} T) :
    relTensorObj W M (actObj T N Y) ≃ₗ[A ⊗[W] B] actObj T (relTensorObj W M N) Y where
  toFun := fun z => relRightLineatorAux T W M N Y z
  invFun := fun z => (relRightLineatorAux T W M N Y).symm z
  map_add' := fun z z' => map_add (relRightLineatorAux T W M N Y) z z'
  map_smul' := fun r z => by
    refine map_smul_of_tmul W (P := relTensorObj W M (actObj T N Y))
      (Q := actObj T (relTensorObj W M N) Y) (relRightLineatorAux T W M N Y).toAddMonoidHom
      (closure_image2_tmul W (S := (Set.univ : Set M)) AddSubmonoid.closure_univ
        (closure_image2_tmul T (S := (Set.univ : Set N)) (T := (Set.univ : Set Y))
          AddSubmonoid.closure_univ AddSubmonoid.closure_univ)) ?_ r z
    rintro a b _ ⟨x, -, _, ⟨y, -, v, -, rfl⟩, rfl⟩
    rfl
  left_inv := fun z => (relRightLineatorAux T W M N Y).symm_apply_apply z
  right_inv := fun z => (relRightLineatorAux T W M N Y).apply_symm_apply z

end

/-- The isomorphism `(M ⊗[S] X) ⊗[W] N ≅ (M ⊗[W] N) ⊗[S] X` of modules over `A ⊗[W] B`. -/
noncomputable def relLeftLineatorIso (X : FGModuleCat.{w} S) (M : FGModuleCat.{w} A)
    (N : FGModuleCat.{w} B) :
    relTensorObj W (actObj S M X) N ≅ actObj S (relTensorObj W M N) X :=
  let i := LinearEquiv.toFGModuleCatIso (relLeftLineatorEquiv S W X M N)
  i

/-- The left lineator on a pure tensor. -/
theorem relLeftLineatorIso_hom_tmul (X : FGModuleCat.{w} S) (M : FGModuleCat.{w} A)
    (N : FGModuleCat.{w} B) (x : M) (v : X) (y : N) :
    (relLeftLineatorIso S W X M N).hom.hom.hom (relTensorObj.tmul W (actObj.tmul S x v) y) =
      actObj.tmul S (relTensorObj.tmul W x y) v := rfl

/-- The isomorphism `M ⊗[W] (N ⊗[T] Y) ≅ (M ⊗[W] N) ⊗[T] Y` of modules over `A ⊗[W] B`. -/
noncomputable def relRightLineatorIso (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B)
    (Y : FGModuleCat.{w} T) :
    relTensorObj W M (actObj T N Y) ≅ actObj T (relTensorObj W M N) Y :=
  let i := LinearEquiv.toFGModuleCatIso (relRightLineatorEquiv T W M N Y)
  i

/-- The right lineator on a pure tensor. -/
theorem relRightLineatorIso_hom_tmul (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B)
    (Y : FGModuleCat.{w} T) (x : M) (y : N) (v : Y) :
    (relRightLineatorIso T W M N Y).hom.hom.hom (relTensorObj.tmul W x (actObj.tmul T y v)) =
      actObj.tmul T (relTensorObj.tmul W x y) v := rfl

end Lineators

section BimoduleBalanced

variable (k : Type w) [Field k] (S W T : Type w) [CommRing S] [CommRing W] [CommRing T]
  [Algebra k W] (A B : Type w) [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  [Module.Finite k A] [Module.Finite k B] [Algebra W A] [Algebra W B] [IsScalarTower k W A]
  [IsScalarTower k W B] [Algebra S A] [Algebra T B]

attribute [local instance] rightAction leftAction bimoduleCategory

attribute [local instance 10] relAlgebraRight

/-- The lineators of the tensor product over `W` of modules
`FGModuleCat A × FGModuleCat B → FGModuleCat (A ⊗[W] B)`, a balanced functor between
bimodule categories, for an algebra `A` over commutative rings `S` and `W` and an algebra
`B` over commutative rings `W` and `T`: it commutes with the outer actions of the
`S`-modules and of the `T`-modules by `(M ⊗[S] X) ⊗[W] N ≅ (M ⊗[W] N) ⊗[S] X` and
`M ⊗[W] (N ⊗[T] Y) ≅ (M ⊗[W] N) ⊗[T] Y`. -/
noncomputable def relTensorLineators :
    (relTensorBalanced k W A B).Lineators (FGModuleCat.{w} S) (FGModuleCat.{w} T) where
  leftLineator X M N := relLeftLineatorIso S W X M N
  leftLineator_naturality _ _ _ := relTensorObj_actObj_left_hom_ext S W fun _ _ _ => rfl
  leftLineator_assoc _ _ _ _ := relTensorObj_actObj_left_tensor_hom_ext S W fun _ _ _ _ => rfl
  leftLineator_unit _ N := relTensorObj_actObj_left_hom_ext S W fun x c y =>
    congrArg (fun t : N => (algebraMap S A c • x) ⊗ₜ[W] t) (one_smul B y)
  rightLineator M N Y := relRightLineatorIso T W M N Y
  rightLineator_naturality _ _ _ := relTensorObj_actObj_right_hom_ext T W fun _ _ _ => rfl
  rightLineator_assoc _ _ _ _ := relTensorObj_actObj_right_tensor_hom_ext T W fun _ _ _ _ => rfl
  rightLineator_unit M _ := relTensorObj_actObj_right_hom_ext T W fun x y c =>
    congrArg (fun t : M => t ⊗ₜ[W] (algebraMap T B c • y)) (one_smul A x)
  middle _ _ _ _ := relTensorObj_actObj_actObj_hom_ext S T W fun _ _ _ _ => rfl
  leftLineator_balancing _ _ _ _ := relTensorObj_actObj₂_hom_ext S W fun _ _ _ _ => rfl
  rightLineator_balancing _ _ _ _ := relTensorObj_actObj_actObj_hom_ext W T W fun _ _ _ _ => rfl

end BimoduleBalanced

section Composite

variable (k : Type w) [Field k] (S W T : Type w) [CommRing S] [CommRing W] [CommRing T]
  [Algebra k S] [Algebra k W] [Algebra k T] [Module.Finite k S] [Module.Finite k W]
  [Module.Finite k T] [IsSemisimpleRing S] [IsSemisimpleRing W] [IsSemisimpleRing T]
  (A B : Type w) [Ring A] [Ring B] [Algebra k A] [Algebra k B] [Module.Finite k A]
  [Module.Finite k B] [Algebra S A] [IsScalarTower k S A] [Algebra W A] [IsScalarTower k W A]
  [Algebra W B] [IsScalarTower k W B] [Algebra T B] [IsScalarTower k T B]

/-- The finitely generated modules over `A ⊗[W] B`, as a finite bimodule category from
`commAlg k S` to `commAlg k T`, for an algebra `A` over `S` and `W` and an algebra `B` over
`W` and `T`: the `S`-modules act through the first factor and the `T`-modules through the
second factor. -/
noncomputable def relBimod : FinBimodCat k (commAlg k S) (commAlg k T) :=
  letI : Algebra T (A ⊗[W] B) := relAlgebraRight T W A B
  haveI : IsScalarTower k T (A ⊗[W] B) := isScalarTower_relAlgebraRight T W A B k
  haveI : Module.Finite k (A ⊗[W] B) := finite_relTensorRing k W
  commBimod k S T (A ⊗[W] B)

omit [Module.Finite k W] [IsSemisimpleRing W] in
/-- The objects of `relBimod k S W T A B` are the finitely generated modules over
`A ⊗[W] B`. -/
theorem relBimod_carrier : (relBimod k S W T A B).carrier = FGModuleCat.{w} (A ⊗[W] B) :=
  rfl

attribute [local instance] rightAction leftAction bimoduleCategory

attribute [local instance 10] relAlgebraRight

/-- The composite of the 1-morphisms `commBimod k S W A` and `commBimod k W T B` of the
3-category of finite tensor categories is the bimodule category of modules over `A ⊗[W] B`,
through the tensor product of modules over `W`. -/
noncomputable def composite :
    FinBimodCat.Composite (commBimod k S W A) (commBimod k W T B) (relBimod k S W T A B) where
  functor := relTensorBalanced k W A B
  leftLinear := (relTensorLineators k S W T A B).leftLinear
  rightLinear := (relTensorLineators k S W T A B).rightLinear
  isBimoduleBalanced := (relTensorLineators k S W T A B).isBimoduleBalanced
  isRelativeDeligneProduct := isRelativeDeligneProduct_relTensorBalanced k W A B

/-- The universal functor of the composite of bimodule categories of modules is the tensor
product of modules over the middle algebra. -/
theorem composite_functor :
    (composite k S W T A B).functor.functor = relTensorFunctor W :=
  rfl

end Composite

end TensorCat.CommModules
