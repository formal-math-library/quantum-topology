/-
The tensor product over a commutative algebra of modules over two algebras is a relative
Deligne tensor product over the modules over the commutative algebra.
-/
import Canon.Lemmas.TensorCat.CommModules.TensorFunctor
import Canon.Lemmas.TensorCat.FiniteModules.Universal
import Canon.Lemmas.TensorCat.FiniteModules.VectBalanced
import Canon.TensorCat.BalancedCategory
import Canon.TensorCat.RelativeDeligne

/-!
# The relative Deligne tensor product over modules over a commutative algebra

Let `k` be a field, `S` a finite-dimensional commutative `k`-algebra and `A`, `B`
finite-dimensional `k`-algebras that are algebras over `S`. The finitely generated
`S`-modules act on the finitely generated `A`-modules from the right and on the finitely
generated `B`-modules from the left, by the tensor product over `S`
(`Canon.Lemmas.TensorCat.CommModules.Action`). This file shows that the tensor product over
`S`,

`FGModuleCat A × FGModuleCat B → FGModuleCat (A ⊗[S] B)`,

is the relative Deligne tensor product of these module categories over `FGModuleCat S`:
`isRelativeDeligneProduct_relTensorBalanced`. For `S = k` this is the statement of
`Canon.Lemmas.TensorCat.FiniteModules.RelativeDeligne` over vector spaces.

The steps:

* `liftOfBalanced`: two homomorphisms of `k`-algebras out of `A` and `B` with commuting
  images that agree on `S` induce a homomorphism out of `A ⊗[S] B`;
* `exists_natTrans_of_whiskerLeft_of_tensorEquiv`,
  `exists_functor_of_bilinear_of_balanced`, `map_mulRight_algebraMap_of_iso`: the universal
  property, among right exact bilinear functors, of a right exact bilinear functor `T` to
  the modules over an algebra `R` with `T (A, B) ≅ R` compatibly with an isomorphism
  `A ⊗[S] B ≃ R`, such as the tensor product over `S`. Composition with `T` is fully
  faithful on right exact linear functors out of `FGModuleCat R`, and a right exact bilinear
  functor `F` is such a composite exactly when the two right multiplications by each scalar
  of `S`, on the module `A` and on the module `B`, have the same image on `F (A, B)`. This
  is the universal property of `Canon.Lemmas.TensorCat.FiniteModules.Universal` for the
  quotient map `A ⊗[k] B → A ⊗[S] B`;
* `relTensorBalanced`: the tensor product over `S` with its balancing
  `(M ⊗ X) ⊗ N ≅ M ⊗ (N ⊗ X)`;
* `map_mulRight_algebraMap_of_balancing`: a balanced functor does not distinguish the two
  actions of a scalar of `S`, by naturality of its balancing along multiplication by the
  scalar on the module `S` and the triangle law;
* `isRelativeDeligneProduct_of_tensorEquiv`: hence every balanced functor `P` to the modules
  over `R` with `P (A, B) ≅ R` compatibly with an isomorphism `A ⊗[S] B ≃ R` is a relative
  Deligne tensor product.

Over `FGModuleCat S` every natural transformation between balanced functors is balanced
(`FiniteModules.balancing_comm_of_natTrans`), so the balancings play no further role.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace TensorCat.CommModules

open FiniteModules (tensorModule isScalarTower_tensor mulRight functorAction)

attribute [local instance] moduleOfAlgebraModule isScalarTower_of_algebraModule
  smulCommClass_of_algebraModule

section LiftBalanced

variable {k S A B E : Type*} [CommRing k] [CommRing S] [Ring A] [Ring B] [Ring E] [Algebra k A]
  [Algebra k B] [Algebra k E] [Algebra S A] [Algebra S B] [SMulCommClass S k A]

/-- The additive map `A ⊗[S] B → E` sending `a ⊗ b` to `f a * g b`, for two ring
homomorphisms `f : A → E` and `g : B → E` out of algebras over a commutative ring `S` that
agree on the scalars of `S`. -/
noncomputable def liftAddHomOfBalanced (f : A →+* E) (g : B →+* E)
    (hS : ∀ s : S, f (algebraMap S A s) = g (algebraMap S B s)) : A ⊗[S] B →+ E :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => (AddMonoidHom.mulLeft (f a)).comp g.toAddMonoidHom)
      fun a a' => by
        ext b
        change f (a + a') * g b = f a * g b + f a' * g b
        rw [map_add, add_mul])
    fun s a b => by
      change f (s • a) * g (b) = f a * g (s • b)
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.commutes s a, map_mul, map_mul, hS,
        mul_assoc]

/-- The additive map `liftAddHomOfBalanced f g` sends `a ⊗ b` to `f a * g b`. -/
theorem liftAddHomOfBalanced_tmul (f : A →+* E) (g : B →+* E)
    (hS : ∀ s : S, f (algebraMap S A s) = g (algebraMap S B s)) (a : A) (b : B) :
    liftAddHomOfBalanced f g hS (a ⊗ₜ[S] b) = f a * g b :=
  rfl

/-- Two homomorphisms of `k`-algebras `f : A → E` and `g : B → E` with commuting images,
out of algebras `A` and `B` over a commutative ring `S`, that agree on the scalars of `S`
induce a homomorphism of `k`-algebras `A ⊗[S] B → E`, sending `a ⊗ b` to `f a * g b`. -/
noncomputable def liftOfBalanced (f : A →ₐ[k] E) (g : B →ₐ[k] E)
    (hfg : ∀ (a : A) (b : B), Commute (f a) (g b))
    (hS : ∀ s : S, f (algebraMap S A s) = g (algebraMap S B s)) : A ⊗[S] B →ₐ[k] E :=
  AlgHom.ofLinearMap
    { toFun := liftAddHomOfBalanced f.toRingHom g.toRingHom hS
      map_add' := map_add (liftAddHomOfBalanced f.toRingHom g.toRingHom hS)
      map_smul' := fun c x => by
        induction x using TensorProduct.induction_on with
        | zero => rw [smul_zero, map_zero, smul_zero]
        | tmul a b =>
          rw [TensorProduct.smul_tmul', liftAddHomOfBalanced_tmul, liftAddHomOfBalanced_tmul]
          change f (c • a) * g b = c • (f a * g b)
          rw [map_smul, smul_mul_assoc]
        | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy] }
    (by
      change liftAddHomOfBalanced f.toRingHom g.toRingHom hS ((1 : A) ⊗ₜ[S] (1 : B)) = 1
      rw [liftAddHomOfBalanced_tmul, map_one, map_one, mul_one])
    (fun x y => by
      change liftAddHomOfBalanced f.toRingHom g.toRingHom hS (x * y) =
        liftAddHomOfBalanced f.toRingHom g.toRingHom hS x *
          liftAddHomOfBalanced f.toRingHom g.toRingHom hS y
      induction x using TensorProduct.induction_on with
      | zero => rw [zero_mul, map_zero, zero_mul]
      | tmul a b =>
        induction y using TensorProduct.induction_on with
        | zero => rw [mul_zero, map_zero, mul_zero]
        | tmul a' b' =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, liftAddHomOfBalanced_tmul,
            liftAddHomOfBalanced_tmul, liftAddHomOfBalanced_tmul]
          change f (a * a') * g (b * b') = (f a * g b) * (f a' * g b')
          rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (f a') (g b) (g b'),
            (hfg a' b).eq, mul_assoc]
        | add y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
      | add x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx'])

/-- The homomorphism `liftOfBalanced f g` sends `a ⊗ b` to `f a * g b`. -/
@[simp]
theorem liftOfBalanced_tmul (f : A →ₐ[k] E) (g : B →ₐ[k] E)
    (hfg : ∀ (a : A) (b : B), Commute (f a) (g b))
    (hS : ∀ s : S, f (algebraMap S A s) = g (algebraMap S B s)) (a : A) (b : B) :
    liftOfBalanced f g hfg hS (a ⊗ₜ[S] b) = f a * g b :=
  rfl

end LiftBalanced

section Universal

variable (k : Type w) [Field k] {S : Type w} [CommRing S] [Algebra k S] {A B R : Type w}
  [Ring A] [Ring B] [Ring R] [Algebra k A] [Algebra k B] [Algebra k R] [Algebra S A]
  [Algebra S B] [IsScalarTower k S A] [IsScalarTower k S B] [Module.Finite k A]
  [Module.Finite k B] [Module.Finite k R]
  {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]
  {T : FGModuleCat.{w} A ⥤ FGModuleCat.{w} B ⥤ FGModuleCat.{w} R}
  (i : (T.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B) ≅ FGModuleCat.of R R)
  (e : A ⊗[S] B ≃ₐ[k] R)

include i e in
/-- Let `T` be a right exact bilinear functor from finitely generated modules over two
algebras `A` and `B` over a commutative `k`-algebra `S` to finitely generated modules over
`R`, with `T (A, B) ≅ R` compatibly with the right multiplications through an isomorphism
`A ⊗[S] B ≃ R`. Every natural transformation between the composites of `T` with two right
exact linear functors `G` and `G'` comes from a natural transformation `G ⟶ G'`. -/
theorem exists_natTrans_of_whiskerLeft_of_tensorEquiv (hT : IsRightExactBilinear k T)
    (hA : ∀ a : A, (T.map (mulRight a)).app (FGModuleCat.of B B) ≫ i.hom =
      i.hom ≫ mulRight (e (a ⊗ₜ[S] (1 : B))))
    (hB : ∀ b : B, (T.obj (FGModuleCat.of A A)).map (mulRight b) ≫ i.hom =
      i.hom ≫ mulRight (e ((1 : A) ⊗ₜ[S] b)))
    {G G' : FGModuleCat.{w} R ⥤ L} (hG : IsRightExactLinear k G) (hG' : G'.Additive)
    (η : T ⋙ (Functor.whiskeringRight _ _ L).obj G ⟶
      T ⋙ (Functor.whiskeringRight _ _ L).obj G') :
    ∃ θ : G ⟶ G', Functor.whiskerLeft T ((Functor.whiskeringRight _ _ L).map θ) = η :=
  FiniteModules.exists_natTrans_of_whiskerLeft k i
    (e.toAlgHom.comp (Algebra.TensorProduct.mapOfCompatibleSMul S k k A B))
    (e.surjective.comp (Algebra.TensorProduct.mapOfCompatibleSMul_surjective S k k A B))
    hT hA hB hG hG' η

omit [Field k] [Algebra k S] [Algebra k A] [Algebra k B] [Algebra k R] [IsScalarTower k S A]
  [IsScalarTower k S B] [Module.Finite k A] [Module.Finite k B] [Module.Finite k R]
  [Preadditive L] [Linear k L] in
include i in
/-- Let `T` be a functor of two variables with `T (A, B) ≅ R` compatibly with the right
multiplications through a map `A ⊗[S] B → R`. A functor of two variables that is a composite
of `T` with a functor on the modules over `R` does not distinguish the two actions of a
scalar of `S` on the pair of modules `(A, B)`. -/
theorem map_mulRight_algebraMap_of_iso (e : A ⊗[S] B → R)
    (hA : ∀ a : A, (T.map (mulRight a)).app (FGModuleCat.of B B) ≫ i.hom =
      i.hom ≫ mulRight (e (a ⊗ₜ[S] (1 : B))))
    (hB : ∀ b : B, (T.obj (FGModuleCat.of A A)).map (mulRight b) ≫ i.hom =
      i.hom ≫ mulRight (e ((1 : A) ⊗ₜ[S] b)))
    {F : FGModuleCat.{w} A ⥤ FGModuleCat.{w} B ⥤ L} {G : FGModuleCat.{w} R ⥤ L}
    (ε : T ⋙ (Functor.whiskeringRight _ _ L).obj G ≅ F) (s : S) :
    (F.map (mulRight (algebraMap S A s))).app (FGModuleCat.of B B) =
      (F.obj (FGModuleCat.of A A)).map (mulRight (algebraMap S B s)) := by
  have hT : (T.map (mulRight (algebraMap S A s))).app (FGModuleCat.of B B) =
      (T.obj (FGModuleCat.of A A)).map (mulRight (algebraMap S B s)) := by
    have h : algebraMap S A s ⊗ₜ[S] (1 : B) = (1 : A) ⊗ₜ[S] algebraMap S B s := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact TensorProduct.smul_tmul s 1 1
    rw [← cancel_mono i.hom, hA, hB, h]
  have h1 : G.map ((T.map (mulRight (algebraMap S A s))).app (FGModuleCat.of B B)) ≫
        (ε.hom.app (FGModuleCat.of A A)).app (FGModuleCat.of B B) =
      (ε.hom.app (FGModuleCat.of A A)).app (FGModuleCat.of B B) ≫
        (F.map (mulRight (algebraMap S A s))).app (FGModuleCat.of B B) :=
    congrArg (fun t => t.app (FGModuleCat.of B B)) (ε.hom.naturality (mulRight (algebraMap S A s)))
  have h2 : G.map ((T.obj (FGModuleCat.of A A)).map (mulRight (algebraMap S B s))) ≫
        (ε.hom.app (FGModuleCat.of A A)).app (FGModuleCat.of B B) =
      (ε.hom.app (FGModuleCat.of A A)).app (FGModuleCat.of B B) ≫
        (F.obj (FGModuleCat.of A A)).map (mulRight (algebraMap S B s)) :=
    (ε.hom.app (FGModuleCat.of A A)).naturality (mulRight (algebraMap S B s))
  have hiso : IsIso ((ε.hom.app (FGModuleCat.of A A)).app (FGModuleCat.of B B)) :=
    inferInstanceAs (IsIso (((ε.app (FGModuleCat.of A A)).app (FGModuleCat.of B B)).hom))
  rw [← cancel_epi ((ε.hom.app (FGModuleCat.of A A)).app (FGModuleCat.of B B)), ← h1, ← h2, hT]

include i e in
/-- Let `A` and `B` be finite-dimensional algebras over a field `k` that are algebras over a
commutative `k`-algebra `S`, let `T` be a right exact bilinear functor from finitely
generated `A`-modules and `B`-modules to finitely generated `R`-modules with `T (A, B) ≅ R`
compatibly with the right multiplications through an isomorphism `A ⊗[S] B ≃ R`, and let `L`
be a `k`-linear category with finite colimits. A right exact bilinear functor `F` from
finitely generated `A`-modules and `B`-modules to `L` that does not distinguish the two
actions of the scalars of `S` on the pair of modules `(A, B)` is isomorphic to the composite
of `T` with a right exact linear functor on finitely generated modules over `R`. -/
theorem exists_functor_of_bilinear_of_balanced [HasFiniteColimits L]
    (hT : IsRightExactBilinear k T)
    (hA : ∀ a : A, (T.map (mulRight a)).app (FGModuleCat.of B B) ≫ i.hom =
      i.hom ≫ mulRight (e (a ⊗ₜ[S] (1 : B))))
    (hB : ∀ b : B, (T.obj (FGModuleCat.of A A)).map (mulRight b) ≫ i.hom =
      i.hom ≫ mulRight (e ((1 : A) ⊗ₜ[S] b)))
    {F : FGModuleCat.{w} A ⥤ FGModuleCat.{w} B ⥤ L} (hF : IsRightExactBilinear k F)
    (hbal : ∀ s : S, (F.map (mulRight (algebraMap S A s))).app (FGModuleCat.of B B) =
      (F.obj (FGModuleCat.of A A)).map (mulRight (algebraMap S B s))) :
    ∃ G : FGModuleCat.{w} R ⥤ L, IsRightExactLinear k G ∧
      Nonempty (T ⋙ (Functor.whiskeringRight _ _ L).obj G ≅ F) := by
  have hH1 : (F.flip.obj (FGModuleCat.of B B)).Additive := (hF.2 _).1
  have hH1' : (F.flip.obj (FGModuleCat.of B B)).Linear k := (hF.2 _).2.1
  have hH2 : (F.obj (FGModuleCat.of A A)).Additive := (hF.1 _).1
  have hH2' : (F.obj (FGModuleCat.of A A)).Linear k := (hF.1 _).2.1
  let Z : L := (F.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B)
  let fA : A →ₐ[k] (End Z)ᵐᵒᵖ := functorAction k (F.flip.obj (FGModuleCat.of B B))
  let fB : B →ₐ[k] (End Z)ᵐᵒᵖ := functorAction k (F.obj (FGModuleCat.of A A))
  have hcomm : ∀ (a : A) (b : B), Commute (fA a) (fB b) := fun a b =>
    congrArg MulOpposite.op ((F.map (mulRight a)).naturality (mulRight b)).symm
  have hS : ∀ s : S, fA (algebraMap S A s) = fB (algebraMap S B s) := fun s =>
    congrArg MulOpposite.op (hbal s)
  let act : R →ₐ[k] (End Z)ᵐᵒᵖ := (liftOfBalanced fA fB hcomm hS).comp e.symm.toAlgHom
  refine FiniteModules.exists_functor_of_bilinear_of_action k i
    (e.toAlgHom.comp (Algebra.TensorProduct.mapOfCompatibleSMul S k k A B)) hT hA hB hF act
    (fun a => ?_) fun b => ?_
  · have h : act (e (a ⊗ₜ[S] (1 : B))) = fA a := by
      change liftOfBalanced fA fB hcomm hS (e.symm (e (a ⊗ₜ[S] (1 : B)))) = fA a
      rw [e.symm_apply_apply, liftOfBalanced_tmul, map_one, mul_one]
    exact congrArg MulOpposite.unop h
  · have h : act (e ((1 : A) ⊗ₜ[S] b)) = fB b := by
      change liftOfBalanced fA fB hcomm hS (e.symm (e ((1 : A) ⊗ₜ[S] b))) = fB b
      rw [e.symm_apply_apply, liftOfBalanced_tmul, map_one, one_mul]
    exact congrArg MulOpposite.unop h

end Universal

section Balancing

variable (S : Type w) [CommRing S] {A B : Type w} [Ring A] [Ring B] [Algebra S A] [Algebra S B]

/-- Two morphisms out of `(M ⊗ X) ⊗ N` agree when they agree on pure tensors. -/
theorem relTensorObj_actObj_hom_ext {M : FGModuleCat.{w} A} {X : FGModuleCat.{w} S}
    {N : FGModuleCat.{w} B} {W : FGModuleCat.{w} (A ⊗[S] B)}
    {φ ψ : relTensorObj S (actObj S M X) N ⟶ W}
    (h : ∀ (m : M) (x : X) (n : N),
      φ.hom.hom (relTensorObj.tmul S (actObj.tmul S m x) n) =
        ψ.hom.hom (relTensorObj.tmul S (actObj.tmul S m x) n)) : φ = ψ := by
  refine FiniteModules.hom_ext_of_closure
    (FiniteModules.closure_image2_tmul S (FiniteModules.closure_image2_tmul S
      (S := (Set.univ : Set M)) (T := (Set.univ : Set X)) AddSubmonoid.closure_univ
      AddSubmonoid.closure_univ) (T := (Set.univ : Set N)) AddSubmonoid.closure_univ) ?_
  rintro _ ⟨_, ⟨m, -, x, -, rfl⟩, n, -, rfl⟩
  exact h m x n

/-- Two morphisms out of `(M ⊗ (X ⊗ Y)) ⊗ N` agree when they agree on pure tensors. -/
theorem relTensorObj_actObj_tensor_hom_ext {M : FGModuleCat.{w} A} {X Y : FGModuleCat.{w} S}
    {N : FGModuleCat.{w} B} {W : FGModuleCat.{w} (A ⊗[S] B)}
    {φ ψ : relTensorObj S (actObj S M (X ⊗ Y)) N ⟶ W}
    (h : ∀ (m : M) (x : X) (y : Y) (n : N),
      φ.hom.hom (relTensorObj.tmul S (actObj.tmul S (X := X ⊗ Y) m (x ⊗ₜ[S] y)) n) =
        ψ.hom.hom (relTensorObj.tmul S (actObj.tmul S (X := X ⊗ Y) m (x ⊗ₜ[S] y)) n)) :
    φ = ψ := by
  refine FiniteModules.hom_ext_of_closure
    (FiniteModules.closure_image2_tmul S (FiniteModules.closure_image2_tmul S
      (S := (Set.univ : Set M)) AddSubmonoid.closure_univ
      (FiniteModules.closure_image2_tmul S (S := (Set.univ : Set X)) (T := (Set.univ : Set Y))
        AddSubmonoid.closure_univ AddSubmonoid.closure_univ))
      (T := (Set.univ : Set N)) AddSubmonoid.closure_univ) ?_
  rintro _ ⟨_, ⟨m, -, _, ⟨x, -, y, -, rfl⟩, rfl⟩, n, -, rfl⟩
  exact h m x y n

section

attribute [local instance] tensorModule isScalarTower_tensor

/-- The linear equivalence `(M ⊗ X) ⊗ N ≃ M ⊗ (N ⊗ X)` over `A ⊗[S] B` that moves a module
over `S` from the first factor to the second. -/
noncomputable def relBalancingEquiv (M : FGModuleCat.{w} A) (X : FGModuleCat.{w} S)
    (N : FGModuleCat.{w} B) :
    relTensorObj S (actObj S M X) N ≃ₗ[A ⊗[S] B] relTensorObj S M (actObj S N X) where
  toFun := fun z => (TensorProduct.assoc S M X N).trans
    (TensorProduct.congr (LinearEquiv.refl S M) (TensorProduct.comm S X N)) z
  invFun := fun z => ((TensorProduct.assoc S M X N).trans
    (TensorProduct.congr (LinearEquiv.refl S M) (TensorProduct.comm S X N))).symm z
  map_add' := fun z z' => map_add ((TensorProduct.assoc S M X N).trans
    (TensorProduct.congr (LinearEquiv.refl S M) (TensorProduct.comm S X N))) z z'
  map_smul' := fun r z => by
    refine FiniteModules.map_smul_of_tmul S (P := relTensorObj S (actObj S M X) N)
      (Q := relTensorObj S M (actObj S N X))
      (((TensorProduct.assoc S M X N).trans
        (TensorProduct.congr (LinearEquiv.refl S M)
          (TensorProduct.comm S X N))).toLinearMap.toAddMonoidHom)
      (FiniteModules.closure_image2_tmul S (FiniteModules.closure_image2_tmul S
        (S := (Set.univ : Set M)) (T := (Set.univ : Set X)) AddSubmonoid.closure_univ
        AddSubmonoid.closure_univ) (T := (Set.univ : Set N)) AddSubmonoid.closure_univ) ?_ r z
    rintro a b _ ⟨_, ⟨m, -, x, -, rfl⟩, n, -, rfl⟩
    rfl
  left_inv := fun z => ((TensorProduct.assoc S M X N).trans
    (TensorProduct.congr (LinearEquiv.refl S M) (TensorProduct.comm S X N))).symm_apply_apply z
  right_inv := fun z => ((TensorProduct.assoc S M X N).trans
    (TensorProduct.congr (LinearEquiv.refl S M) (TensorProduct.comm S X N))).apply_symm_apply z

end

/-- The balancing isomorphism `(M ⊗ X) ⊗ N ≅ M ⊗ (N ⊗ X)` of modules over `A ⊗[S] B`. -/
noncomputable def relBalancingIso (M : FGModuleCat.{w} A) (X : FGModuleCat.{w} S)
    (N : FGModuleCat.{w} B) :
    relTensorObj S (actObj S M X) N ≅ relTensorObj S M (actObj S N X) :=
  let i := LinearEquiv.toFGModuleCatIso (relBalancingEquiv S M X N)
  i

end Balancing

section Balanced

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] (A B : Type w) [Ring A]
  [Ring B] [Algebra k A] [Algebra k B] [Algebra S A] [Algebra S B] [IsScalarTower k S A]
  [IsScalarTower k S B] [Module.Finite k A] [Module.Finite k B]

attribute [local instance] rightAction leftAction

/-- The tensor product over `S` of modules,
`FGModuleCat A × FGModuleCat B → FGModuleCat (A ⊗[S] B)`, is balanced over the finitely
generated modules over `S`, which act on the `A`-modules from the right and on the
`B`-modules from the left: the balancing `(M ⊗ X) ⊗ N ≅ M ⊗ (N ⊗ X)` moves the module over
`S` from one factor to the other. -/
noncomputable def relTensorBalanced :
    BalancedFunctor k (FGModuleCat.{w} S) (FGModuleCat.{w} A) (FGModuleCat.{w} B)
      (FGModuleCat.{w} (A ⊗[S] B)) where
  functor := relTensorFunctor S
  isRightExactBilinear := isRightExactBilinear_relTensorFunctor k S
  balancing M X N := relBalancingIso S M X N
  balancing_naturality _ _ _ := relTensorObj_actObj_hom_ext S fun _ _ _ => rfl
  pentagon _ _ _ _ := relTensorObj_actObj_tensor_hom_ext S fun _ _ _ _ => rfl
  triangle _ _ := relTensorObj_actObj_hom_ext S fun m c n => (TensorProduct.smul_tmul c m n).symm

end Balanced

section Scalar

variable (S : Type w) [CommRing S] (A : Type w) [Ring A] [Algebra S A]

attribute [local instance] rightAction leftAction

/-- Under the unit isomorphism `A ⊗[S] S ≅ A` of the right action, multiplication by a scalar
`s` on the factor `S` is right multiplication by `s` on `A`. -/
theorem actionHomRight_mulRight_comp_unitIso (s : S) :
    (FGModuleCat.of A A : FGModuleCat.{w} A) ⊴ᵣ
        (mulRight s : 𝟙_ (FGModuleCat.{w} S) ⟶ 𝟙_ (FGModuleCat.{w} S)) ≫
        (ρᵣ[FGModuleCat.{w} S] (FGModuleCat.of A A : FGModuleCat.{w} A)).hom =
      (ρᵣ[FGModuleCat.{w} S] (FGModuleCat.of A A : FGModuleCat.{w} A)).hom ≫
        mulRight (algebraMap S A s) := by
  refine actObj_hom_ext S fun a c => ?_
  obtain ⟨a', rfl⟩ : ∃ a' : A, a' = a := ⟨a, rfl⟩
  obtain ⟨c', rfl⟩ : ∃ c' : S, c' = c := ⟨c, rfl⟩
  change algebraMap S A (c' * s) * a' = (algebraMap S A c' * a') * algebraMap S A s
  rw [map_mul, mul_assoc, mul_assoc, Algebra.commutes s a']

/-- Under the unit isomorphism `A ⊗[S] S ≅ A` of the left action, multiplication by a scalar
`s` on the factor `S` is right multiplication by `s` on `A`. -/
theorem actionHomLeft_mulRight_comp_unitIso (s : S) :
    (mulRight s : 𝟙_ (FGModuleCat.{w} S) ⟶ 𝟙_ (FGModuleCat.{w} S)) ⊵ₗ
        (FGModuleCat.of A A : FGModuleCat.{w} A) ≫
        (λₗ[FGModuleCat.{w} S] (FGModuleCat.of A A : FGModuleCat.{w} A)).hom =
      (λₗ[FGModuleCat.{w} S] (FGModuleCat.of A A : FGModuleCat.{w} A)).hom ≫
        mulRight (algebraMap S A s) :=
  actionHomRight_mulRight_comp_unitIso S A s

end Scalar

section Relative

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] (A B : Type w) [Ring A]
  [Ring B] [Algebra k A] [Algebra k B] [Algebra S A] [Algebra S B]
  {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]

attribute [local instance] rightAction leftAction

omit [Algebra k S] in
variable {k S A B} in
/-- A functor of two variables on modules over two `S`-algebras `A` and `B` that is balanced
over the modules over `S` does not distinguish the two actions of a scalar of `S` on the
pair of modules `(A, B)`. -/
theorem map_mulRight_algebraMap_of_balancing
    (F : BalancedFunctor k (FGModuleCat.{w} S) (FGModuleCat.{w} A) (FGModuleCat.{w} B) L)
    (s : S) :
    (F.functor.map (mulRight (algebraMap S A s))).app (FGModuleCat.of B B) =
      (F.functor.obj (FGModuleCat.of A A)).map (mulRight (algebraMap S B s)) := by
  let A' : FGModuleCat.{w} A := FGModuleCat.of A A
  let B' : FGModuleCat.{w} B := FGModuleCat.of B B
  let μ : 𝟙_ (FGModuleCat.{w} S) ⟶ 𝟙_ (FGModuleCat.{w} S) := mulRight s
  -- naturality of the balancing in the acting module, along multiplication by `s`
  have hnat : (F.functor.map (A' ⊴ᵣ μ)).app B' ≫ (F.balancing A' (𝟙_ _) B').hom =
      (F.balancing A' (𝟙_ _) B').hom ≫ (F.functor.obj A').map (μ ⊵ₗ B') := by
    have h := F.balancing_naturality (𝟙 A') μ (𝟙 B')
    rw [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp, Category.id_comp] at h
    exact h
  have htri := F.triangle A' B'
  have e1 : (F.functor.map (A' ⊴ᵣ μ)).app B' ≫
        (F.functor.map (ρᵣ[FGModuleCat.{w} S] A').hom).app B' =
      (F.functor.map (ρᵣ[FGModuleCat.{w} S] A').hom).app B' ≫
        (F.functor.map (mulRight (algebraMap S A s))).app B' := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← F.functor.map_comp, ← F.functor.map_comp,
      actionHomRight_mulRight_comp_unitIso S A s]
  have e2 : (F.functor.obj A').map (μ ⊵ₗ B') ≫
        (F.functor.obj A').map (λₗ[FGModuleCat.{w} S] B').hom =
      (F.functor.obj A').map (λₗ[FGModuleCat.{w} S] B').hom ≫
        (F.functor.obj A').map (mulRight (algebraMap S B s)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, actionHomLeft_mulRight_comp_unitIso S B s]
  have hiso : IsIso ((F.functor.map (ρᵣ[FGModuleCat.{w} S] A').hom).app B') :=
    inferInstanceAs (IsIso (((F.functor.mapIso (ρᵣ[FGModuleCat.{w} S] A')).app B').hom))
  rw [← cancel_epi ((F.functor.map (ρᵣ[FGModuleCat.{w} S] A').hom).app B'), ← e1, ← htri,
    reassoc_of% hnat, e2]
  exact (Category.assoc _ _ _).symm

variable [IsScalarTower k S A] [IsScalarTower k S B] [Module.Finite k S] [Module.Finite k A]
  [Module.Finite k B]

variable {S A B} in
/-- Let `A` and `B` be finite-dimensional algebras over a field `k` that are algebras over a
finite-dimensional commutative `k`-algebra `S`, and let `P` be a functor from finitely
generated `A`-modules and `B`-modules to finitely generated modules over a finite-dimensional
algebra `R`, balanced over the finitely generated modules over `S`. If `P (A, B) ≅ R` as
`R`-modules and `A ⊗[S] B ≃ R` as algebras, so that the right multiplications by `a` and `b`
in the two variables become the right multiplications by the images of `a ⊗ 1` and `1 ⊗ b`,
then `P` exhibits `FGModuleCat R` as the relative Deligne tensor product of `FGModuleCat A`
and `FGModuleCat B` over `FGModuleCat S`. -/
theorem isRelativeDeligneProduct_of_tensorEquiv {R : Type w} [Ring R] [Algebra k R]
    [Module.Finite k R]
    (P : BalancedFunctor k (FGModuleCat.{w} S) (FGModuleCat.{w} A) (FGModuleCat.{w} B)
      (FGModuleCat.{w} R))
    (i : (P.functor.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B) ≅ FGModuleCat.of R R)
    (e : A ⊗[S] B ≃ₐ[k] R)
    (hA : ∀ a : A, (P.functor.map (mulRight a)).app (FGModuleCat.of B B) ≫ i.hom =
      i.hom ≫ mulRight (e (a ⊗ₜ[S] (1 : B))))
    (hB : ∀ b : B, (P.functor.obj (FGModuleCat.of A A)).map (mulRight b) ≫ i.hom =
      i.hom ≫ mulRight (e ((1 : A) ⊗ₜ[S] b))) :
    IsRelativeDeligneProduct k P := by
  have hR : IsNoetherianRing R := IsNoetherianRing.of_finite k R
  have hS : IsNoetherianRing S := IsNoetherianRing.of_finite k S
  refine ⟨⟨inferInstance, rfl⟩, fun L _ _ _ => ?_⟩
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro G G' θ θ' h
    obtain ⟨hadd, -, hcolim⟩ := G.property
    apply ObjectProperty.hom_ext
    exact FiniteModules.natTrans_ext_of_whiskerLeft i (congrArg (fun t => t.natTrans) h)
  · intro G G' η
    obtain ⟨θ, hθ⟩ := exists_natTrans_of_whiskerLeft_of_tensorEquiv k i e
      P.isRightExactBilinear hA hB G.property G'.property.1 η.natTrans
    exact ⟨ObjectProperty.homMk θ, BalancedFunctor.Hom.ext hθ⟩
  · intro F
    obtain ⟨G, hG, ⟨ε⟩⟩ := exists_functor_of_bilinear_of_balanced k i e P.isRightExactBilinear
      hA hB F.isRightExactBilinear (map_mulRight_algebraMap_of_balancing F)
    exact ⟨⟨G, hG⟩, ⟨BalancedFunctor.isoMk ε fun m c n =>
      FiniteModules.balancing_comm_of_natTrans (isRightExactBilinear_rightAction k S A)
        ((P.postcompFunctor L).obj ⟨G, hG⟩) F ε.hom m c n⟩⟩

/-- For finite-dimensional algebras `A` and `B` over a field `k` that are algebras over a
finite-dimensional commutative `k`-algebra `S`, the tensor product over `S`,
`FGModuleCat A × FGModuleCat B → FGModuleCat (A ⊗[S] B)`, balanced over the finitely
generated modules over `S`, exhibits the finitely generated modules over `A ⊗[S] B` as the
relative Deligne tensor product over `FGModuleCat S` of those over `A` and those over `B`. -/
theorem isRelativeDeligneProduct_relTensorBalanced :
    IsRelativeDeligneProduct k (relTensorBalanced k S A B) :=
  haveI : Module.Finite k (A ⊗[S] B) := finite_relTensorRing k S
  isRelativeDeligneProduct_of_tensorEquiv k (relTensorBalanced k S A B)
    (relTensorRingIso S A B) AlgEquiv.refl (relTensorFunctor_map_mulRight_comp_iso S A B)
    (relTensorFunctor_obj_map_mulRight_comp_iso S A B)

end Relative

end TensorCat.CommModules
