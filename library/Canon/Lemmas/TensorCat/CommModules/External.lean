/-
The tensor product over the ground field of modules over two algebras, as an external
product of bimodule categories over modules over commutative algebras.
-/
import Canon.Lemmas.TensorCat.CommModules.Product

/-!
# External products of categories of modules

Let `A` and `B` be finite-dimensional algebras over a field `k`, and `C` an algebra with an
isomorphism `eC : A ⊗[k] B ≃ₐ[k] C`. Let `A` be an algebra over commutative algebras `S₁`
and `T₁`, and `B` over `S₂` and `T₂`, so that the modules over `A` and over `B` are
bimodule categories (`commBimod`), and let `C` be an algebra over `S₃ ≃ S₁ ⊗[k] S₂` and
over `T₃ ≃ T₁ ⊗[k] T₂`, compatibly with `eC`. Then the functor `(M, N) ↦ M ⊗[k] N` of
`Canon.Lemmas.TensorCat.CommModules.Product` presents the bimodule category of modules over
`C` as the external product of those of modules over `A` and over `B` (`commExternal`).

The comparison isomorphisms are
`(M ⊗[S₁] X) ⊗[k] (N ⊗[S₂] Y) ≅ (M ⊗[k] N) ⊗[S₃] (X ⊗[k] Y)` (`actProdIso`),
`(m ⊗ x) ⊗ (n ⊗ y) ↦ (m ⊗ n) ⊗ (x ⊗ y)` on pure tensors, for the left actions and, with
`T` in place of `S`, for the right actions. All laws are checked on pure tensors.
-/

open CategoryTheory MonoidalCategory TensorProduct

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace TensorCat.CommModules

open FiniteModules

attribute [local instance] moduleOfAlgebraModule isScalarTower_of_algebraModule
  smulCommClass_of_algebraModule

section Balanced

/-- A biadditive map that exchanges two additive endomorphisms of its two variables on
elements of two sets whose sums exhaust the two groups exchanges them everywhere. -/
theorem map_comm_of_closure {P Q Z : Type*} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup Z]
    (f : P →+ Q →+ Z) (σ : P →+ P) (τ : Q →+ Q) {SP : Set P} {SQ : Set Q}
    (hP : AddSubmonoid.closure SP = ⊤) (hQ : AddSubmonoid.closure SQ = ⊤)
    (h : ∀ p ∈ SP, ∀ q ∈ SQ, f (σ p) q = f p (τ q)) (p : P) (q : Q) :
    f (σ p) q = f p (τ q) := by
  have h1 : ∀ q ∈ SQ, ∀ p : P, f (σ p) q = f p (τ q) := fun q hq p =>
    DFunLike.congr_fun (AddMonoidHom.eq_of_eqOn_denseM hP
      (f := (AddMonoidHom.eval q).comp (f.comp σ)) (g := (AddMonoidHom.eval (τ q)).comp f)
      fun p hp => h p hp q hq) p
  exact DFunLike.congr_fun (AddMonoidHom.eq_of_eqOn_denseM hQ
    (f := f (σ p)) (g := (f p).comp τ) fun q hq => h1 q hq p) q

end Balanced

section Induction

variable (S : Type w) [CommRing S] {A : Type w} [Ring A] [Algebra S A]

/-- A property of the elements of `M ⊗[S] X` that holds for zero and for the pure tensors,
and is preserved by sums, holds for every element. -/
theorem actObj_induction {M : FGModuleCat.{w} A} {X : FGModuleCat.{w} S}
    {p : actObj S M X → Prop} (z : actObj S M X) (zero : p 0)
    (tmul : ∀ (m : M) (x : X), p (actObj.tmul S m x))
    (add : ∀ z z', p z → p z' → p (z + z')) : p z := by
  obtain ⟨z', rfl⟩ : ∃ z' : M ⊗[S] X, z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero => exact zero
  | tmul m x => exact tmul m x
  | add z z' hz hz' => exact add _ _ hz hz'

/-- The sums of pure tensors exhaust `M ⊗[S] X`. -/
theorem closure_actObj_tmul (M : FGModuleCat.{w} A) (X : FGModuleCat.{w} S) :
    AddSubmonoid.closure (Set.image2 (fun m x => actObj.tmul S m x)
      (Set.univ : Set M) (Set.univ : Set X)) = ⊤ :=
  closure_image2_tmul S AddSubmonoid.closure_univ AddSubmonoid.closure_univ

open ModuleCat in
/-- A scalar of the ground field acts on `M ⊗[S] X` through either factor. -/
theorem smul_actObj_tmul (k : Type w) [Field k] [Algebra k S] [Algebra k A]
    [IsScalarTower k S A] {M : FGModuleCat.{w} A} {X : FGModuleCat.{w} S} (c : k) (m : M)
    (x : X) : c • actObj.tmul S m x = actObj.tmul S m (c • x) := by
  change algebraMap k A c • (m ⊗ₜ[S] x) = m ⊗ₜ[S] (algebraMap k S c • x)
  rw [← TensorProduct.smul_tmul, ← algebraMap_smul A (algebraMap k S c) m,
    ← IsScalarTower.algebraMap_apply k S A]
  rfl

end Induction

section ActProd

open ModuleCat

variable {k : Type w} [Field k] {S₁ S₂ S₃ : Type w} [CommRing S₁] [CommRing S₂] [CommRing S₃]
variable [Algebra k S₁] [Algebra k S₂] [Algebra k S₃]
variable [Module.Finite k S₁] [Module.Finite k S₂]
variable {A B C : Type w} [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra k B] [Algebra k C]
variable [Module.Finite k A] [Module.Finite k B]
variable [Algebra S₁ A] [Algebra S₂ B] [Algebra S₃ C]
variable (eS : S₁ ⊗[k] S₂ ≃ₐ[k] S₃) (eC : A ⊗[k] B ≃ₐ[k] C)
variable (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B)
variable (X : FGModuleCat.{w} S₁) (Y : FGModuleCat.{w} S₂)

variable (hS : ∀ (s₁ : S₁) (s₂ : S₂),
  algebraMap S₃ C (eS (s₁ ⊗ₜ[k] s₂)) = eC (algebraMap S₁ A s₁ ⊗ₜ[k] algebraMap S₂ B s₂))

omit [Module.Finite k S₁] [Module.Finite k S₂] in
include hS in
/-- On a product of modules over algebras `A` and `B` over `S₁` and `S₂`, the image of a pure
tensor `s₁ ⊗ s₂` in `S₃` acts factor by factor, when `S₃` acts through the algebra `C`
compatibly with the identifications. -/
theorem map_tmul_smul_prodObj_tmul_of_algebraMap (s₁ : S₁) (s₂ : S₂) (m : M) (n : N) :
    eS (s₁ ⊗ₜ[k] s₂) • prodObj.tmul eC m n = prodObj.tmul eC (s₁ • m) (s₂ • n) := by
  change algebraMap S₃ C (eS (s₁ ⊗ₜ[k] s₂)) • prodObj.tmul eC m n = _
  rw [hS, map_tmul_smul_prodObj_tmul]
  rfl

/-- The additive map `n ⊗ y ↦ (m ⊗ n) ⊗ (x ⊗ y)`, for fixed `m` and `x`. -/
noncomputable def actProdAux₂ (m : M) (x : X) :
    actObj S₂ N Y →+ actObj S₃ (prodObj eC M N) (prodObj eS X Y) :=
  liftAddHom₂ (fun n y => actObj.tmul S₃ (prodObj.tmul eC m n) (prodObj.tmul eS x y))
    (fun n n' y => (congrArg (fun t : prodObj eC M N => actObj.tmul S₃ t (prodObj.tmul eS x y))
      (TensorProduct.tmul_add m n n')).trans (TensorProduct.add_tmul _ _ _))
    (fun n y y' => (congrArg (fun t : prodObj eS X Y => actObj.tmul S₃ (prodObj.tmul eC m n) t)
      (TensorProduct.tmul_add x y y')).trans (TensorProduct.tmul_add _ _ _))
    (fun s n y => by
      have h1 : prodObj.tmul eC m (s • n) = eS (1 ⊗ₜ[k] s) • prodObj.tmul eC m n := by
        rw [map_tmul_smul_prodObj_tmul_of_algebraMap eS eC M N hS, one_smul]
      have h2 : prodObj.tmul eS x (s • y) = eS (1 ⊗ₜ[k] s) • prodObj.tmul eS x y := by
        rw [map_tmul_smul_prodObj_tmul, one_smul]
      change actObj.tmul S₃ (prodObj.tmul eC m (s • n)) (prodObj.tmul eS x y) =
        actObj.tmul S₃ (prodObj.tmul eC m n) (prodObj.tmul eS x (s • y))
      rw [h1, h2]
      exact TensorProduct.smul_tmul _ _ _)

/-- The biadditive map `(m ⊗ x, n ⊗ y) ↦ (m ⊗ n) ⊗ (x ⊗ y)`. -/
noncomputable def actProdAux₁ :
    actObj S₁ M X →+ actObj S₂ N Y →+ actObj S₃ (prodObj eC M N) (prodObj eS X Y) :=
  liftAddHom₂ (fun m x => actProdAux₂ eS eC M N X Y hS m x)
    (fun m m' x => addMonoidHom_tensor_ext fun n y =>
      (congrArg (fun t : prodObj eC M N => actObj.tmul S₃ t (prodObj.tmul eS x y))
        (TensorProduct.add_tmul m m' n)).trans (TensorProduct.add_tmul _ _ _))
    (fun m x x' => addMonoidHom_tensor_ext fun n y =>
      (congrArg (fun t : prodObj eS X Y => actObj.tmul S₃ (prodObj.tmul eC m n) t)
        (TensorProduct.add_tmul x x' y)).trans (TensorProduct.tmul_add _ _ _))
    (fun s m x => addMonoidHom_tensor_ext fun n y => by
      have h1 : prodObj.tmul eC (s • m) n = eS (s ⊗ₜ[k] 1) • prodObj.tmul eC m n := by
        rw [map_tmul_smul_prodObj_tmul_of_algebraMap eS eC M N hS, one_smul]
      have h2 : prodObj.tmul eS (s • x) y = eS (s ⊗ₜ[k] 1) • prodObj.tmul eS x y := by
        rw [map_tmul_smul_prodObj_tmul, one_smul]
      change actObj.tmul S₃ (prodObj.tmul eC (s • m) n) (prodObj.tmul eS x y) =
        actObj.tmul S₃ (prodObj.tmul eC m n) (prodObj.tmul eS (s • x) y)
      rw [h1, h2]
      exact TensorProduct.smul_tmul _ _ _)

/-- The additive map `(m ⊗ x) ⊗ (n ⊗ y) ↦ (m ⊗ n) ⊗ (x ⊗ y)`. -/
noncomputable def actProdAddHom :
    prodObj eC (actObj S₁ M X) (actObj S₂ N Y) →+
      actObj S₃ (prodObj eC M N) (prodObj eS X Y) :=
  liftAddHom₂ (fun u v => actProdAux₁ eS eC M N X Y hS u v)
    (fun u u' v => by rw [map_add]; rfl) (fun u v v' => map_add _ v v')
    (fun c u v => by
      induction u using actObj_induction S₁ with
      | zero => rw [smul_zero, map_zero]; rfl
      | add u u' hu hu' =>
        rw [smul_add, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, hu, hu']
      | tmul m x =>
        induction v using actObj_induction S₂ with
        | zero => rw [smul_zero, map_zero, map_zero]
        | add v v' hv hv' => rw [smul_add, map_add, map_add, hv, hv']
        | tmul n y =>
          change actObj.tmul S₃ (prodObj.tmul eC (c • m) n) (prodObj.tmul eS x y) =
            actObj.tmul S₃ (prodObj.tmul eC m (c • n)) (prodObj.tmul eS x y)
          rw [show prodObj.tmul eC (c • m) n = prodObj.tmul eC m (c • n) from
            TensorProduct.smul_tmul c m n])

include hS in
/-- The map `(m ⊗ x) ⊗ (n ⊗ y) ↦ (m ⊗ n) ⊗ (x ⊗ y)` is linear over `C`. -/
theorem actProdAddHom_smul (c : C) (z : prodObj eC (actObj S₁ M X) (actObj S₂ N Y)) :
    actProdAddHom eS eC M N X Y hS (c • z) = c • actProdAddHom eS eC M N X Y hS z := by
  refine map_smul_of_closure eC _ (closure_actObj_tmul S₁ M X) (closure_actObj_tmul S₂ N Y)
    ?_ c z
  rintro a b _ ⟨m, -, x, -, rfl⟩ _ ⟨n, -, y, -, rfl⟩
  change actObj.tmul S₃ (prodObj.tmul eC (a • m) (b • n)) (prodObj.tmul eS x y) =
    eC (a ⊗ₜ[k] b) • actObj.tmul S₃ (prodObj.tmul eC m n) (prodObj.tmul eS x y)
  rw [← map_tmul_smul_prodObj_tmul]
  rfl

variable [IsScalarTower k S₁ A] [IsScalarTower k S₂ B]

/-- The additive map `x ⊗ y ↦ (m ⊗ x) ⊗ (n ⊗ y)`, for fixed `m` and `n`. -/
noncomputable def actProdInvAux₂ (m : M) (n : N) :
    prodObj eS X Y →+ prodObj eC (actObj S₁ M X) (actObj S₂ N Y) :=
  liftAddHom₂ (fun x y => prodObj.tmul eC (actObj.tmul S₁ m x) (actObj.tmul S₂ n y))
    (fun x x' y => (congrArg (fun t : actObj S₁ M X => prodObj.tmul eC t (actObj.tmul S₂ n y))
      (TensorProduct.tmul_add m x x')).trans (TensorProduct.add_tmul _ _ _))
    (fun x y y' => (congrArg (fun t : actObj S₂ N Y => prodObj.tmul eC (actObj.tmul S₁ m x) t)
      (TensorProduct.tmul_add n y y')).trans (TensorProduct.tmul_add _ _ _))
    (fun c x y => by
      change prodObj.tmul eC (actObj.tmul S₁ m (c • x)) (actObj.tmul S₂ n y) =
        prodObj.tmul eC (actObj.tmul S₁ m x) (actObj.tmul S₂ n (c • y))
      rw [← smul_actObj_tmul S₁ k c m x, ← smul_actObj_tmul S₂ k c n y]
      exact TensorProduct.smul_tmul c _ _)

/-- The biadditive map `(m ⊗ n, x ⊗ y) ↦ (m ⊗ x) ⊗ (n ⊗ y)`. -/
noncomputable def actProdInvAux₁ :
    prodObj eC M N →+ prodObj eS X Y →+ prodObj eC (actObj S₁ M X) (actObj S₂ N Y) :=
  liftAddHom₂ (fun m n => actProdInvAux₂ eS eC M N X Y m n)
    (fun m m' n => addMonoidHom_tensor_ext fun x y =>
      (congrArg (fun t : actObj S₁ M X => prodObj.tmul eC t (actObj.tmul S₂ n y))
        (TensorProduct.add_tmul m m' x)).trans (TensorProduct.add_tmul _ _ _))
    (fun m n n' => addMonoidHom_tensor_ext fun x y =>
      (congrArg (fun t : actObj S₂ N Y => prodObj.tmul eC (actObj.tmul S₁ m x) t)
        (TensorProduct.add_tmul n n' y)).trans (TensorProduct.tmul_add _ _ _))
    (fun c m n => addMonoidHom_tensor_ext fun x y =>
      TensorProduct.smul_tmul c (actObj.tmul S₁ m x) (actObj.tmul S₂ n y))

include hS in
/-- The map `actProdInvAux₁` is balanced over `S₃`. -/
theorem actProdInvAux₁_smul (s : S₃) (p : prodObj eC M N) (q : prodObj eS X Y) :
    actProdInvAux₁ eS eC M N X Y (s • p) q = actProdInvAux₁ eS eC M N X Y p (s • q) := by
  induction s using induction_on_map_tmul eS with
  | zero => rw [zero_smul, zero_smul, map_zero, map_zero]; rfl
  | add s s' hs hs' =>
    rw [add_smul, add_smul, map_add, map_add, AddMonoidHom.add_apply, hs, hs']
  | tmul s₁ s₂ =>
    refine map_comm_of_closure (actProdInvAux₁ eS eC M N X Y)
      (DistribSMul.toAddMonoidHom (prodObj eC M N) (eS (s₁ ⊗ₜ[k] s₂)))
      (DistribSMul.toAddMonoidHom (prodObj eS X Y) (eS (s₁ ⊗ₜ[k] s₂)))
      (closure_prodObj_tmul eC M N) (closure_prodObj_tmul eS X Y) ?_ p q
    rintro _ ⟨m, -, n, -, rfl⟩ _ ⟨x, -, y, -, rfl⟩
    change actProdInvAux₁ eS eC M N X Y (eS (s₁ ⊗ₜ[k] s₂) • prodObj.tmul eC m n)
        (prodObj.tmul eS x y) =
      actProdInvAux₁ eS eC M N X Y (prodObj.tmul eC m n)
        (eS (s₁ ⊗ₜ[k] s₂) • prodObj.tmul eS x y)
    rw [map_tmul_smul_prodObj_tmul_of_algebraMap eS eC M N hS, map_tmul_smul_prodObj_tmul]
    change prodObj.tmul eC (actObj.tmul S₁ (s₁ • m) x) (actObj.tmul S₂ (s₂ • n) y) =
      prodObj.tmul eC (actObj.tmul S₁ m (s₁ • x)) (actObj.tmul S₂ n (s₂ • y))
    rw [show actObj.tmul S₁ (s₁ • m) x = actObj.tmul S₁ m (s₁ • x) from
      TensorProduct.smul_tmul s₁ m x, show actObj.tmul S₂ (s₂ • n) y =
        actObj.tmul S₂ n (s₂ • y) from TensorProduct.smul_tmul s₂ n y]

/-- The additive map `(m ⊗ n) ⊗ (x ⊗ y) ↦ (m ⊗ x) ⊗ (n ⊗ y)`. -/
noncomputable def actProdInvAddHom :
    actObj S₃ (prodObj eC M N) (prodObj eS X Y) →+
      prodObj eC (actObj S₁ M X) (actObj S₂ N Y) :=
  liftAddHom₂ (fun p q => actProdInvAux₁ eS eC M N X Y p q)
    (fun p p' q => by rw [map_add]; rfl) (fun p q q' => map_add _ q q')
    (actProdInvAux₁_smul eS eC M N X Y hS)

/-- The linear equivalence `(M ⊗[S₁] X) ⊗[k] (N ⊗[S₂] Y) ≃ (M ⊗[k] N) ⊗[S₃] (X ⊗[k] Y)` of
modules over `C`, `(m ⊗ x) ⊗ (n ⊗ y) ↦ (m ⊗ n) ⊗ (x ⊗ y)`. -/
noncomputable def actProdEquiv :
    prodObj eC (actObj S₁ M X) (actObj S₂ N Y) ≃ₗ[C]
      actObj S₃ (prodObj eC M N) (prodObj eS X Y) :=
  { toFun := actProdAddHom eS eC M N X Y hS
    map_add' := map_add _
    map_smul' := actProdAddHom_smul eS eC M N X Y hS
    invFun := actProdInvAddHom eS eC M N X Y hS
    left_inv := fun z => by
      have h : (actProdInvAddHom eS eC M N X Y hS).comp (actProdAddHom eS eC M N X Y hS) =
          AddMonoidHom.id _ := by
        refine AddMonoidHom.eq_of_eqOn_denseM (closure_image2_tmul k
          (closure_actObj_tmul S₁ M X) (closure_actObj_tmul S₂ N Y)) ?_
        rintro _ ⟨_, ⟨m, -, x, -, rfl⟩, _, ⟨n, -, y, -, rfl⟩, rfl⟩
        rfl
      exact DFunLike.congr_fun h z
    right_inv := fun z => by
      have h : (actProdAddHom eS eC M N X Y hS).comp (actProdInvAddHom eS eC M N X Y hS) =
          AddMonoidHom.id _ := by
        refine AddMonoidHom.eq_of_eqOn_denseM (closure_image2_tmul S₃
          (closure_prodObj_tmul eC M N) (closure_prodObj_tmul eS X Y)) ?_
        rintro _ ⟨_, ⟨m, -, n, -, rfl⟩, _, ⟨x, -, y, -, rfl⟩, rfl⟩
        rfl
      exact DFunLike.congr_fun h z }

/-- The isomorphism `(M ⊗[S₁] X) ⊗[k] (N ⊗[S₂] Y) ≅ (M ⊗[k] N) ⊗[S₃] (X ⊗[k] Y)` of modules
over `C`: the product of two modules acted on by modules over `S₁` and over `S₂` is the
product of the modules acted on by the product of the acting modules. -/
noncomputable def actProdIso :
    prodObj eC (actObj S₁ M X) (actObj S₂ N Y) ≅ actObj S₃ (prodObj eC M N) (prodObj eS X Y) :=
  isoOfLinearEquiv (actProdEquiv eS eC M N X Y hS)

/-- The isomorphism `actProdIso` on a pure tensor. -/
theorem actProdIso_hom_tmul (m : M) (x : X) (n : N) (y : Y) :
    (actProdIso eS eC M N X Y hS).hom.hom.hom
        (prodObj.tmul eC (actObj.tmul S₁ m x) (actObj.tmul S₂ n y)) =
      actObj.tmul S₃ (prodObj.tmul eC m n) (prodObj.tmul eS x y) :=
  rfl

/-- The inverse of the isomorphism `actProdIso` on a pure tensor. -/
theorem actProdIso_inv_tmul (m : M) (x : X) (n : N) (y : Y) :
    (actProdIso eS eC M N X Y hS).inv.hom.hom
        (actObj.tmul S₃ (prodObj.tmul eC m n) (prodObj.tmul eS x y)) =
      prodObj.tmul eC (actObj.tmul S₁ m x) (actObj.tmul S₂ n y) :=
  rfl

end ActProd

section Ext

open ModuleCat

variable {k : Type w} [Field k] {S₁ S₂ T₁ T₂ : Type w} [CommRing S₁] [CommRing S₂]
variable [CommRing T₁] [CommRing T₂]
variable {A B C : Type w} [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra k B] [Algebra k C]
variable [Module.Finite k A] [Module.Finite k B]
variable [Algebra S₁ A] [Algebra S₂ B] [Algebra T₁ A] [Algebra T₂ B]
variable (eC : A ⊗[k] B ≃ₐ[k] C)
variable {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B}
variable {X X' : FGModuleCat.{w} S₁} {Y Y' : FGModuleCat.{w} S₂}

/-- Two morphisms out of `(M ⊗[S₁] X) ⊗[k] (N ⊗[S₂] Y)` agree when they agree on pure
tensors. -/
theorem prodObj_actObj_hom_ext {V : FGModuleCat.{w} C}
    {φ ψ : prodObj eC (actObj S₁ M X) (actObj S₂ N Y) ⟶ V}
    (h : ∀ (m : M) (x : X) (n : N) (y : Y),
      φ.hom.hom (prodObj.tmul eC (actObj.tmul S₁ m x) (actObj.tmul S₂ n y)) =
        ψ.hom.hom (prodObj.tmul eC (actObj.tmul S₁ m x) (actObj.tmul S₂ n y))) : φ = ψ := by
  refine hom_ext_of_closure (closure_image2_tmul k (closure_actObj_tmul S₁ M X)
    (closure_actObj_tmul S₂ N Y)) ?_
  rintro _ ⟨_, ⟨m, -, x, -, rfl⟩, _, ⟨n, -, y, -, rfl⟩, rfl⟩
  exact h m x n y

/-- Two morphisms out of `(M ⊗[S₁] (X ⊗ X')) ⊗[k] (N ⊗[S₂] (Y ⊗ Y'))` agree when they agree
on pure tensors. -/
theorem prodObj_actObj_tensor_hom_ext {V : FGModuleCat.{w} C}
    {φ ψ : prodObj eC (actObj S₁ M (X ⊗ X')) (actObj S₂ N (Y ⊗ Y')) ⟶ V}
    (h : ∀ (m : M) (x : X) (x' : X') (n : N) (y : Y) (y' : Y'),
      φ.hom.hom (prodObj.tmul eC (actObj.tmul S₁ (X := X ⊗ X') m (x ⊗ₜ[S₁] x'))
          (actObj.tmul S₂ (X := Y ⊗ Y') n (y ⊗ₜ[S₂] y'))) =
        ψ.hom.hom (prodObj.tmul eC (actObj.tmul S₁ (X := X ⊗ X') m (x ⊗ₜ[S₁] x'))
          (actObj.tmul S₂ (X := Y ⊗ Y') n (y ⊗ₜ[S₂] y')))) : φ = ψ := by
  refine hom_ext_of_closure (closure_image2_tmul k
    (closure_image2_tmul S₁ (S := (Set.univ : Set M)) AddSubmonoid.closure_univ
      (closure_image2_tmul S₁ (S := (Set.univ : Set X)) (T := (Set.univ : Set X'))
        AddSubmonoid.closure_univ AddSubmonoid.closure_univ))
    (closure_image2_tmul S₂ (S := (Set.univ : Set N)) AddSubmonoid.closure_univ
      (closure_image2_tmul S₂ (S := (Set.univ : Set Y)) (T := (Set.univ : Set Y'))
        AddSubmonoid.closure_univ AddSubmonoid.closure_univ))) ?_
  rintro _ ⟨_, ⟨m, -, _, ⟨x, -, x', -, rfl⟩, rfl⟩, _, ⟨n, -, _, ⟨y, -, y', -, rfl⟩, rfl⟩, rfl⟩
  exact h m x x' n y y'

/-- Two morphisms out of `((M ⊗[S₁] X) ⊗[T₁] U) ⊗[k] ((N ⊗[S₂] Y) ⊗[T₂] U')` agree when
they agree on pure tensors. -/
theorem prodObj_actObj₂_hom_ext {U : FGModuleCat.{w} T₁} {U' : FGModuleCat.{w} T₂}
    {V : FGModuleCat.{w} C}
    {φ ψ : prodObj eC (actObj T₁ (actObj S₁ M X) U) (actObj T₂ (actObj S₂ N Y) U') ⟶ V}
    (h : ∀ (m : M) (x : X) (u : U) (n : N) (y : Y) (u' : U'),
      φ.hom.hom (prodObj.tmul eC (actObj.tmul T₁ (actObj.tmul S₁ m x) u)
          (actObj.tmul T₂ (actObj.tmul S₂ n y) u')) =
        ψ.hom.hom (prodObj.tmul eC (actObj.tmul T₁ (actObj.tmul S₁ m x) u)
          (actObj.tmul T₂ (actObj.tmul S₂ n y) u'))) : φ = ψ := by
  refine hom_ext_of_closure (closure_image2_tmul k
    (closure_image2_tmul T₁ (closure_actObj_tmul S₁ M X) (T := (Set.univ : Set U))
      AddSubmonoid.closure_univ)
    (closure_image2_tmul T₂ (closure_actObj_tmul S₂ N Y) (T := (Set.univ : Set U'))
      AddSubmonoid.closure_univ)) ?_
  rintro _ ⟨_, ⟨_, ⟨m, -, x, -, rfl⟩, u, -, rfl⟩, _, ⟨_, ⟨n, -, y, -, rfl⟩, u', -, rfl⟩, rfl⟩
  exact h m x u n y u'

end Ext

section External

open ModuleCat FinTensorCat FinBimodCat

variable {k : Type w} [Field k]
variable {S₁ S₂ S₃ T₁ T₂ T₃ : Type w} [CommRing S₁] [CommRing S₂] [CommRing S₃]
variable [CommRing T₁] [CommRing T₂] [CommRing T₃]
variable [Algebra k S₁] [Algebra k S₂] [Algebra k S₃] [Algebra k T₁] [Algebra k T₂]
variable [Algebra k T₃]
variable [Module.Finite k S₁] [Module.Finite k S₂] [Module.Finite k S₃] [Module.Finite k T₁]
variable [Module.Finite k T₂] [Module.Finite k T₃]
variable [IsSemisimpleRing S₁] [IsSemisimpleRing S₂] [IsSemisimpleRing S₃]
variable [IsSemisimpleRing T₁] [IsSemisimpleRing T₂] [IsSemisimpleRing T₃]
variable {A B C : Type w} [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra k B] [Algebra k C]
variable [Module.Finite k A] [Module.Finite k B] [Module.Finite k C]
variable [Algebra S₁ A] [IsScalarTower k S₁ A] [Algebra T₁ A] [IsScalarTower k T₁ A]
variable [Algebra S₂ B] [IsScalarTower k S₂ B] [Algebra T₂ B] [IsScalarTower k T₂ B]
variable [Algebra S₃ C] [IsScalarTower k S₃ C] [Algebra T₃ C] [IsScalarTower k T₃ C]
variable (eS : S₁ ⊗[k] S₂ ≃ₐ[k] S₃) (eT : T₁ ⊗[k] T₂ ≃ₐ[k] T₃) (eC : A ⊗[k] B ≃ₐ[k] C)
variable (hS : ∀ (s₁ : S₁) (s₂ : S₂),
  algebraMap S₃ C (eS (s₁ ⊗ₜ[k] s₂)) = eC (algebraMap S₁ A s₁ ⊗ₜ[k] algebraMap S₂ B s₂))
variable (hT : ∀ (t₁ : T₁) (t₂ : T₂),
  algebraMap T₃ C (eT (t₁ ⊗ₜ[k] t₂)) = eC (algebraMap T₁ A t₁ ⊗ₜ[k] algebraMap T₂ B t₂))

/-- The tensor product over `k` presents the modules over `C ≃ A ⊗[k] B` as the external
product of the bimodule categories of modules over `A` and over `B`: for algebras `A` over
`S₁` and `T₁`, `B` over `S₂` and `T₂`, and `C` over `S₃ ≃ S₁ ⊗[k] S₂` and `T₃ ≃ T₁ ⊗[k] T₂`
compatibly with the identification of `C`, the comparison isomorphisms are
`(m ⊗ x) ⊗ (n ⊗ y) ↦ (m ⊗ n) ⊗ (x ⊗ y)`. -/
noncomputable def commExternal :
    ExternalProduct (commBimod k S₁ T₁ A) (commBimod k S₂ T₂ B) (commProduct eS)
      (commProduct eT) (commBimod k S₃ T₃ C) where
  functor := Functor.curry.obj (prodFunctor eC)
  isDeligneTensorProduct := isDeligneTensorProduct_curry_prodFunctor eC
  leftIso a₁ a₂ m n := actProdIso eS eC m n a₁ a₂ hS
  rightIso m n b₁ b₂ := actProdIso eT eC m n b₁ b₂ hT
  leftIso_naturality _ _ _ _ := prodObj_actObj_hom_ext eC fun _ _ _ _ => rfl
  rightIso_naturality _ _ _ _ := prodObj_actObj_hom_ext eC fun _ _ _ _ => rfl
  leftIso_associativity _ _ _ _ _ _ := prodObj_actObj_tensor_hom_ext eC fun _ _ _ _ _ _ => rfl
  leftIso_unitality m n := prodObj_actObj_hom_ext eC fun x s₁ y s₂ => by
    obtain ⟨r₁, rfl⟩ : ∃ r₁ : S₁, r₁ = s₁ := ⟨s₁, rfl⟩
    obtain ⟨r₂, rfl⟩ : ∃ r₂ : S₂, r₂ = s₂ := ⟨s₂, rfl⟩
    exact map_tmul_smul_prodObj_tmul_of_algebraMap eS eC m n hS r₁ r₂ x y
  rightIso_associativity _ _ _ _ _ _ := prodObj_actObj_tensor_hom_ext eC fun _ _ _ _ _ _ => rfl
  rightIso_unitality m n := prodObj_actObj_hom_ext eC fun x t₁ y t₂ => by
    obtain ⟨r₁, rfl⟩ : ∃ r₁ : T₁, r₁ = t₁ := ⟨t₁, rfl⟩
    obtain ⟨r₂, rfl⟩ : ∃ r₂ : T₂, r₂ = t₂ := ⟨t₂, rfl⟩
    exact map_tmul_smul_prodObj_tmul_of_algebraMap eT eC m n hT r₁ r₂ x y
  middle _ _ _ _ _ _ := prodObj_actObj₂_hom_ext eC fun _ _ _ _ _ _ => rfl

end External

end TensorCat.CommModules
