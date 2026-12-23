/-
The tensor product over a commutative ring of finitely generated modules over two algebras,
as a functor of two variables to modules over the tensor product of the algebras.
-/
import Canon.Lemmas.TensorCat.CommModules.Action
import Canon.Lemmas.TensorCat.FiniteModules.TensorBalanced
import Canon.Lemmas.TensorCat.FiniteModules.TensorFunctor
import Canon.TensorCat.LinearFunctor

/-!
# The tensor product of modules over a commutative ring

Let `S` be a commutative ring and `A`, `B` algebras over `S`. For an `A`-module `M` and a
`B`-module `N`, the tensor product `M ⊗[S] N` is a module over `A ⊗[S] B`, a pure tensor
`a ⊗ b` acting as `(a • ·) ⊗ (b • ·)` (`FiniteModules.tensorModule`). On finitely generated
modules this is a functor of two variables

`relTensorFunctor S : FGModuleCat A ⥤ FGModuleCat B ⥤ FGModuleCat (A ⊗[S] B)`.

When `S` is an algebra over a field `k` and `A`, `B` are finite-dimensional over `k`, it is
additive, `k`-linear and right exact in each variable
(`isRightExactBilinear_relTensorFunctor`). Its value at the pair of modules `(A, B)` is the
module `A ⊗[S] B` (`relTensorRingIso`), the right multiplications by `a` and by `b` in the
two variables becoming the right multiplications by `a ⊗ 1` and `1 ⊗ b`; in particular the
right multiplications by a scalar of `S` in the two variables agree
(`relTensorFunctor_map_mulRight_algebraMap`).

For `S = k` this is the tensor product functor of
`Canon.Lemmas.TensorCat.FiniteModules.TensorFunctor`. The scalars of `S` act on a module over
`A` through `A` (`moduleOfAlgebraModule`, a local instance here).
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

universe w

namespace TensorCat.CommModules

open FiniteModules (tensorModule isScalarTower_tensor tmul_smul_tmul tensorLinearMap mulRight)

attribute [local instance] moduleOfAlgebraModule isScalarTower_of_algebraModule
  smulCommClass_of_algebraModule

section RelTensorObj

variable (S : Type w) [CommRing S] {A B : Type w} [Ring A] [Ring B] [Algebra S A] [Algebra S B]

attribute [local instance] tensorModule isScalarTower_tensor

/-- The tensor product over `S` of a finitely generated module over an `S`-algebra `A` and a
finitely generated module over an `S`-algebra `B` is finitely generated over `A ⊗[S] B`. -/
theorem finite_relTensor (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) :
    Module.Finite (A ⊗[S] B) (M ⊗[S] N) := by
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite A M).fg_top
  obtain ⟨t, ht⟩ := (inferInstance : Module.Finite B N).fg_top
  classical
  refine ⟨⟨Finset.image₂ (fun m n => m ⊗ₜ[S] n) s t, eq_top_iff.mpr ?_⟩⟩
  rintro z -
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul m n =>
    have hm : m ∈ Submodule.span A (s : Set M) := hs ▸ Submodule.mem_top
    have hn : n ∈ Submodule.span B (t : Set N) := ht ▸ Submodule.mem_top
    induction hn using Submodule.span_induction with
    | mem n hn =>
      induction hm using Submodule.span_induction with
      | mem m hm =>
        exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image₂_of_mem hm hn))
      | zero =>
        rw [TensorProduct.zero_tmul]
        exact zero_mem _
      | add m m' _ _ h h' =>
        rw [TensorProduct.add_tmul]
        exact add_mem h h'
      | smul a m _ h =>
        have e : (a • m) ⊗ₜ[S] n = (a ⊗ₜ[S] (1 : B)) • (m ⊗ₜ[S] n) := by
          rw [tmul_smul_tmul, one_smul]
        rw [e]
        exact Submodule.smul_mem _ _ h
    | zero =>
      rw [TensorProduct.tmul_zero]
      exact zero_mem _
    | add n n' _ _ h h' =>
      rw [TensorProduct.tmul_add]
      exact add_mem h h'
    | smul b n _ h =>
      have e : m ⊗ₜ[S] (b • n) = ((1 : A) ⊗ₜ[S] b) • (m ⊗ₜ[S] n) := by
        rw [tmul_smul_tmul, one_smul]
      rw [e]
      exact Submodule.smul_mem _ _ h

/-- The tensor product over `S` of a finitely generated `A`-module and a finitely generated
`B`-module, as a finitely generated module over `A ⊗[S] B`. -/
noncomputable def relTensorObj (M : FGModuleCat.{w} A) (N : FGModuleCat.{w} B) :
    FGModuleCat.{w} (A ⊗[S] B) :=
  haveI := finite_relTensor S M N
  FGModuleCat.of (A ⊗[S] B) (M ⊗[S] N)

/-- A pure tensor, as an element of the tensor product object. -/
abbrev relTensorObj.tmul {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B} (m : M) (n : N) :
    relTensorObj S M N := m ⊗ₜ[S] n

/-- Two morphisms out of a tensor product object agree when they agree on pure tensors. -/
theorem relTensorObj_hom_ext {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B}
    {W : FGModuleCat.{w} (A ⊗[S] B)} {φ ψ : relTensorObj S M N ⟶ W}
    (h : ∀ (m : M) (n : N),
      φ.hom.hom (relTensorObj.tmul S m n) = ψ.hom.hom (relTensorObj.tmul S m n)) : φ = ψ :=
  FiniteModules.hom_ext_of_closure
    (FiniteModules.closure_image2_tmul S (S := (Set.univ : Set M)) (T := (Set.univ : Set N))
      AddSubmonoid.closure_univ AddSubmonoid.closure_univ)
    (by
      rintro _ ⟨m, -, n, -, rfl⟩
      exact h m n)

/-- The tensor product of a morphism of `A`-modules and a morphism of `B`-modules. -/
noncomputable def relTensorHom {M M' : FGModuleCat.{w} A} {N N' : FGModuleCat.{w} B}
    (f : M ⟶ M') (g : N ⟶ N') : relTensorObj S M N ⟶ relTensorObj S M' N' :=
  haveI := finite_relTensor S M N
  haveI := finite_relTensor S M' N'
  FGModuleCat.ofHom (tensorLinearMap S f.hom.hom g.hom.hom)

/-- The tensor product over `S` of finitely generated modules over two `S`-algebras `A` and
`B`, as a functor of two variables with values in finitely generated modules over
`A ⊗[S] B`. -/
noncomputable def relTensorFunctor :
    FGModuleCat.{w} A ⥤ FGModuleCat.{w} B ⥤ FGModuleCat.{w} (A ⊗[S] B) where
  obj M :=
    { obj := fun N => relTensorObj S M N
      map := fun g => relTensorHom S (𝟙 M) g
      map_id := fun N => relTensorObj_hom_ext S fun m n => rfl
      map_comp := fun g g' => relTensorObj_hom_ext S fun m n => rfl }
  map f :=
    { app := fun N => relTensorHom S f (𝟙 N)
      naturality := fun N N' g => relTensorObj_hom_ext S fun m n => rfl }
  map_id M := by
    apply NatTrans.ext
    funext N
    exact relTensorObj_hom_ext S fun m n => rfl
  map_comp f f' := by
    apply NatTrans.ext
    funext N
    exact relTensorObj_hom_ext S fun m n => rfl

end RelTensorObj

section Bilinear

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] {A B : Type w} [Ring A]
  [Ring B] [Algebra k A] [Algebra k B] [Algebra S A] [Algebra S B] [IsScalarTower k S A]
  [IsScalarTower k S B] [Module.Finite k A] [Module.Finite k B]

/-- The tensor product over `S` of two finite-dimensional algebras over a field `k` that are
algebras over a commutative `k`-algebra `S` is finite-dimensional: it is a quotient of
their tensor product over `k`. -/
theorem finite_relTensorRing : Module.Finite k (A ⊗[S] B) :=
  Module.Finite.of_surjective (TensorProduct.mapOfCompatibleSMul S k k A B)
    (TensorProduct.mapOfCompatibleSMul_surjective S k k A B)

attribute [local instance] tensorModule isScalarTower_tensor

omit [Module.Finite k A] [Module.Finite k B] in
/-- The scalars of the ground field act on a tensor product object through either
factor. -/
theorem smul_relTensorObj_tmul {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B} (c : k) (m : M)
    (n : N) : c • relTensorObj.tmul S m n = relTensorObj.tmul S m (c • n) := by
  change algebraMap k (A ⊗[S] B) c • (m ⊗ₜ[S] n) = m ⊗ₜ[S] (algebraMap k B c • n)
  rw [Algebra.TensorProduct.algebraMap_apply, tmul_smul_tmul, one_smul,
    IsScalarTower.algebraMap_apply k S A, IsScalarTower.algebraMap_apply k S B]
  exact TensorProduct.smul_tmul (algebraMap k S c) m n

/-- The tensor product over `S` of finitely generated modules over finite-dimensional
algebras is additive, linear over the ground field and right exact in each variable. -/
theorem isRightExactBilinear_relTensorFunctor :
    IsRightExactBilinear k (relTensorFunctor S (A := A) (B := B)) := by
  have hA : IsNoetherianRing A := IsNoetherianRing.of_finite k A
  have hB : IsNoetherianRing B := IsNoetherianRing.of_finite k B
  have hfin : Module.Finite k (A ⊗[S] B) := finite_relTensorRing k S
  have hAB : IsNoetherianRing (A ⊗[S] B) := IsNoetherianRing.of_finite k (A ⊗[S] B)
  constructor
  · intro M
    have hadd : ((relTensorFunctor S (A := A) (B := B)).obj M).Additive := by
      refine ⟨fun {N N' g g'} => relTensorObj_hom_ext S fun m n => ?_⟩
      exact TensorProduct.tmul_add m (g.hom.hom n) (g'.hom.hom n)
    refine ⟨hadd, ⟨fun {N N'} g c => relTensorObj_hom_ext S fun m n => ?_⟩, ?_⟩
    · exact (smul_relTensorObj_tmul k S c m (g.hom.hom n)).symm
    · refine FiniteModules.preservesFiniteColimits_of_exact _ fun {N N' N''} r p hex hs => ⟨?_, ?_⟩
      · exact lTensor_exact M (f := r.hom.hom.restrictScalars S)
          (g := p.hom.hom.restrictScalars S) hex hs
      · exact LinearMap.lTensor_surjective M (g := p.hom.hom.restrictScalars S) hs
  · intro N
    have hadd : ((relTensorFunctor S (A := A) (B := B)).flip.obj N).Additive := by
      refine ⟨fun {M M' f f'} => relTensorObj_hom_ext S fun m n => ?_⟩
      exact TensorProduct.add_tmul (f.hom.hom m) (f'.hom.hom m) n
    refine ⟨hadd, ⟨fun {M M'} f c => relTensorObj_hom_ext S fun m n => ?_⟩, ?_⟩
    · refine ((smul_relTensorObj_tmul k S c (f.hom.hom m) n).trans ?_).symm
      change f.hom.hom m ⊗ₜ[S] (algebraMap k B c • n) = (algebraMap k A c • f.hom.hom m) ⊗ₜ[S] n
      rw [IsScalarTower.algebraMap_apply k S A, IsScalarTower.algebraMap_apply k S B]
      exact (TensorProduct.smul_tmul (algebraMap k S c) (f.hom.hom m) n).symm
    · refine FiniteModules.preservesFiniteColimits_of_exact _ fun {M M' M''} r p hex hs => ⟨?_, ?_⟩
      · exact rTensor_exact N (f := r.hom.hom.restrictScalars S)
          (g := p.hom.hom.restrictScalars S) hex hs
      · exact LinearMap.rTensor_surjective N (g := p.hom.hom.restrictScalars S) hs

end Bilinear

section Regular

variable (S : Type w) [CommRing S] (A B : Type w) [Ring A] [Ring B] [Algebra S A] [Algebra S B]

section

attribute [local instance] tensorModule isScalarTower_tensor

variable {A B}

/-- For linear maps `f : M → A` and `g : N → B` to the rings, the tensor product map
`M ⊗[S] N → A ⊗[S] B` takes the action of `A ⊗[S] B` to multiplication. -/
theorem map_smul_eq_mul {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B} (f : M →ₗ[A] A)
    (g : N →ₗ[B] B) (r : A ⊗[S] B) (z : M ⊗[S] N) :
    TensorProduct.map (f.restrictScalars S) (g.restrictScalars S) (r • z) =
      r * TensorProduct.map (f.restrictScalars S) (g.restrictScalars S) z := by
  induction r using TensorProduct.induction_on with
  | zero => rw [zero_smul, zero_mul, map_zero]
  | tmul a b =>
    induction z using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, mul_zero]
    | tmul x y =>
      rw [tmul_smul_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul]
      simp only [LinearMap.coe_restrictScalars, map_smul, smul_eq_mul]
    | add z z' hz hz' => rw [smul_add, map_add, map_add, mul_add, hz, hz']
  | add r r' hr hr' => rw [add_smul, map_add, add_mul, hr, hr']

end

variable {A B} in
/-- The tensor product over `S` of a module isomorphic to `A` and a module isomorphic to `B`
is isomorphic to `A ⊗[S] B`, as a linear equivalence over `A ⊗[S] B`. -/
noncomputable def relTensorObjEquivRing {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B}
    (f : M ≃ₗ[A] A) (g : N ≃ₗ[B] B) : relTensorObj S M N ≃ₗ[A ⊗[S] B] A ⊗[S] B where
  toFun := fun z => TensorProduct.congr (f.restrictScalars S) (g.restrictScalars S) z
  invFun := fun z => (TensorProduct.congr (f.restrictScalars S) (g.restrictScalars S)).symm z
  map_add' := fun z z' =>
    map_add (TensorProduct.congr (f.restrictScalars S) (g.restrictScalars S)) z z'
  map_smul' := fun r z => map_smul_eq_mul S f.toLinearMap g.toLinearMap r z
  left_inv := fun z =>
    (TensorProduct.congr (f.restrictScalars S) (g.restrictScalars S)).symm_apply_apply z
  right_inv := fun z =>
    (TensorProduct.congr (f.restrictScalars S) (g.restrictScalars S)).apply_symm_apply z

/-- The value of the tensor product functor over `S` at the pair of modules `(A, B)` is the
module `A ⊗[S] B`. -/
noncomputable def relTensorRingIso :
    ((relTensorFunctor S).obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B) ≅
      FGModuleCat.of (A ⊗[S] B) (A ⊗[S] B) :=
  let i := LinearEquiv.toFGModuleCatIso
    (relTensorObjEquivRing S (M := FGModuleCat.of A A) (N := FGModuleCat.of B B)
      (LinearEquiv.refl A A) (LinearEquiv.refl B B))
  i

/-- Right multiplication by `a ⊗ 1` on `A ⊗[S] B` corresponds to right multiplication by `a`
on the first factor of the tensor product of the modules `A` and `B`. -/
theorem relTensorFunctor_map_mulRight_comp_iso (a : A) :
    ((relTensorFunctor S).map (mulRight a)).app (FGModuleCat.of B B) ≫
        (relTensorRingIso S A B).hom =
      (relTensorRingIso S A B).hom ≫ mulRight (a ⊗ₜ[S] (1 : B)) := by
  refine relTensorObj_hom_ext S fun x y => ?_
  obtain ⟨x', rfl⟩ : ∃ x' : A, x' = x := ⟨x, rfl⟩
  obtain ⟨y', rfl⟩ : ∃ y' : B, y' = y := ⟨y, rfl⟩
  change (x' • a) ⊗ₜ[S] y' = (x' ⊗ₜ[S] y') • (a ⊗ₜ[S] (1 : B))
  rw [smul_eq_mul, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- Right multiplication by `1 ⊗ b` on `A ⊗[S] B` corresponds to right multiplication by `b`
on the second factor of the tensor product of the modules `A` and `B`. -/
theorem relTensorFunctor_obj_map_mulRight_comp_iso (b : B) :
    ((relTensorFunctor S).obj (FGModuleCat.of A A)).map (mulRight b) ≫
        (relTensorRingIso S A B).hom =
      (relTensorRingIso S A B).hom ≫ mulRight ((1 : A) ⊗ₜ[S] b) := by
  refine relTensorObj_hom_ext S fun x y => ?_
  obtain ⟨x', rfl⟩ : ∃ x' : A, x' = x := ⟨x, rfl⟩
  obtain ⟨y', rfl⟩ : ∃ y' : B, y' = y := ⟨y, rfl⟩
  change x' ⊗ₜ[S] (y' • b) = (x' ⊗ₜ[S] y') • ((1 : A) ⊗ₜ[S] b)
  rw [smul_eq_mul, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

variable {A B} in
/-- In a tensor product over `S`, a scalar of `S` moves from one factor to the other. -/
theorem algebraMap_smul_tmul {M : FGModuleCat.{w} A} {N : FGModuleCat.{w} B} (s : S) (m : M)
    (n : N) :
    relTensorObj.tmul S (algebraMap S A s • m) n =
      relTensorObj.tmul S m (algebraMap S B s • n) :=
  TensorProduct.smul_tmul s m n

/-- In the tensor product over `S` of the modules `A` and `B`, right multiplication by a
scalar of `S` on the first factor is right multiplication by it on the second. -/
theorem relTensorFunctor_map_mulRight_algebraMap (s : S) :
    ((relTensorFunctor S).map (mulRight (algebraMap S A s))).app (FGModuleCat.of B B) =
      ((relTensorFunctor S).obj (FGModuleCat.of A A)).map (mulRight (algebraMap S B s)) := by
  refine relTensorObj_hom_ext S fun x y => ?_
  obtain ⟨x', rfl⟩ : ∃ x' : A, x' = x := ⟨x, rfl⟩
  obtain ⟨y', rfl⟩ : ∃ y' : B, y' = y := ⟨y, rfl⟩
  change relTensorObj.tmul S (M := FGModuleCat.of A A) (N := FGModuleCat.of B B)
      (x' * algebraMap S A s) y' =
    relTensorObj.tmul S (M := FGModuleCat.of A A) (N := FGModuleCat.of B B) x'
      (y' * algebraMap S B s)
  rw [← Algebra.commutes, ← Algebra.commutes]
  exact algebraMap_smul_tmul S (M := FGModuleCat.of A A) (N := FGModuleCat.of B B) s x' y'

end Regular

end TensorCat.CommModules
