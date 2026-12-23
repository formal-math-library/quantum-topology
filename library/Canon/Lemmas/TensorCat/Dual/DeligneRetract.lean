/-
In a Deligne tensor product with a semisimple factor over a perfect field, every object is a
retract of a pure tensor.
-/
import Canon.Lemmas.Frobenius.ClassicallySeparable
import Canon.Lemmas.TensorCat.Dual.DeligneSemisimple
import Canon.Lemmas.TensorCat.FiniteModules.Restriction

/-!
# Objects of a Deligne tensor product with a semisimple factor are retracts of pure tensors

Let `A` and `B` be finite-dimensional algebras over a field `k` and let `X` be a finitely
generated module over `A ⊗[k] B`. Write `X|A` for `X` as a module over `A`, the element `a`
acting as `a ⊗ 1`. For a `B`-module `Y` and a `B`-linear map `φ : Y → B`, the map
`X|A ⊗[k] Y → X`, `x ⊗ y ↦ (1 ⊗ φ y) • x`, is linear over `A ⊗[k] B`
(`TensorCat.FiniteModules.retractHom`). For an element `y₀` of `Y` and a `B`-central element
`∑ uᵢ ⊗ vᵢ` of `B ⊗[k] B`, the map `X → X|A ⊗[k] Y`, `x ↦ ∑ ((1 ⊗ vᵢ) • x) ⊗ (uᵢ • y₀)`, is
linear over `A ⊗[k] B` as well (`TensorCat.FiniteModules.sectionHom`). If `∑ uᵢ * vᵢ = 1` and
`φ y₀ = 1`, the second map followed by the first is the identity of `X`.

So, if `B` is separable, `X` is a retract of the tensor product of the `A`-module `X|A` and the
`B`-module `B` (`TensorCat.FiniteModules.exists_retract_tensorFunctor_of_isSeparableAlgebra`).

A Deligne tensor product `T : M × N → P` of finite linear abelian categories is, up to
equivalences, the tensor product of modules over two finite-dimensional algebras, and the
algebra of a semisimple category over a perfect field is separable. Hence, if `N` is semisimple
and `k` is perfect, every object of `P` is a retract of an object `T (m, n)`
(`TensorCat.IsDeligneTensorProduct.exists_retract_of_isSemisimple`).
-/

open CategoryTheory TensorProduct

universe w

namespace TensorCat

namespace FiniteModules

open ModuleCat

variable (k : Type w) [Field k] {A B : Type w} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [Module.Finite k A] [Module.Finite k B]

attribute [local instance] tensorModule isScalarTower_tensor

/-- A finitely generated module `X` over `A ⊗ B`, as a module over `A`: the element `a` acts
as `a ⊗ 1`. -/
noncomputable abbrev restrictLeft (X : FGModuleCat.{w} (A ⊗[k] B)) : FGModuleCat.{w} A :=
  haveI : Module.Finite k (A ⊗[k] B) := Module.Finite.tensorProduct k A B
  (restrictFunctor k (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)).obj X

variable {k}
variable (X : FGModuleCat.{w} (A ⊗[k] B)) {Y : FGModuleCat.{w} B}

/-- The identity map from a module `X` over `A ⊗ B` to the same module over `A`, as a linear
equivalence over the ground field. -/
noncomputable def restrictLeftEquiv : X ≃ₗ[k] restrictLeft k X where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- On a module over `A ⊗ B` seen as a module over `A`, the element `a` acts as `a ⊗ 1`. -/
theorem smul_restrictLeftEquiv (a : A) (x : X) :
    a • restrictLeftEquiv X x = restrictLeftEquiv X ((a ⊗ₜ[k] (1 : B)) • x) := rfl

/-- The bilinear map `(x, y) ↦ (1 ⊗ φ y) • x` from `X|A × Y` to a module `X` over `A ⊗ B`, for
a `B`-linear map `φ : Y → B`. -/
noncomputable def retractBilin (φ : Y →ₗ[B] B) :
    restrictLeft k X →ₗ[k] Y →ₗ[k] X :=
  LinearMap.mk₂ k
    (fun (x : restrictLeft k X) (y : Y) => ((1 : A) ⊗ₜ[k] φ y) • (restrictLeftEquiv X).symm x)
    (fun x x' y => by rw [map_add, smul_add])
    (fun c x y => by rw [map_smul, smul_algebra_smul_comm])
    (fun x y y' => by rw [map_add, TensorProduct.tmul_add, add_smul])
    (fun c x y => by
      have h : φ (c • y) = c • φ y := (φ.restrictScalars k).map_smul c y
      rw [h, TensorProduct.tmul_smul, smul_assoc])

/-- The value of the bilinear map `(x, y) ↦ (1 ⊗ φ y) • x`. -/
theorem retractBilin_apply (φ : Y →ₗ[B] B) (x : X) (y : Y) :
    retractBilin X φ (restrictLeftEquiv X x) y = ((1 : A) ⊗ₜ[k] φ y) • x := rfl

/-- The map `X|A ⊗ Y → X`, `x ⊗ y ↦ (1 ⊗ φ y) • x`, for a `B`-linear map `φ : Y → B`, as a
morphism of modules over `A ⊗ B`. -/
noncomputable def retractHom (φ : Y →ₗ[B] B) :
    ((tensorFunctor k).obj (restrictLeft k X)).obj Y ⟶ X :=
  haveI : Module.Finite k (restrictLeft k X) := finite_of_fgModuleCat k A (restrictLeft k X)
  haveI : Module.Finite k Y := finite_of_fgModuleCat k B Y
  haveI : Module.Finite (A ⊗[k] B) (restrictLeft k X ⊗[k] Y) :=
    Module.Finite.of_restrictScalars_finite k (A ⊗[k] B) (restrictLeft k X ⊗[k] Y)
  FGModuleCat.ofHom
    { toFun := TensorProduct.lift (retractBilin X φ)
      map_add' := map_add _
      map_smul' := fun r z => by
        induction r using TensorProduct.induction_on with
        | zero => simp only [zero_smul, map_zero]
        | tmul a b' =>
          induction z using TensorProduct.induction_on with
          | zero => simp only [smul_zero, map_zero]
          | tmul x y =>
            obtain ⟨x, rfl⟩ := (restrictLeftEquiv X).surjective x
            rw [tmul_smul_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
              smul_restrictLeftEquiv, retractBilin_apply, retractBilin_apply, RingHom.id_apply,
              map_smul, ← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
              Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_one, smul_eq_mul]
          | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']
        | add r r' hr hr' => simp only [add_smul, map_add, hr, hr'] }

variable {X}

/-- For an element `x` of a module `X` over `A ⊗ B` and an element `y₀` of a `B`-module `Y`, the
linear map `B ⊗ B → X|A ⊗ Y` that takes `u ⊗ v` to `((1 ⊗ v) • x) ⊗ (u • y₀)`. -/
noncomputable def sectionMap (y₀ : Y) (x : X) : B ⊗[k] B →ₗ[k] restrictLeft k X ⊗[k] Y :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun (u v : B) => restrictLeftEquiv X (((1 : A) ⊗ₜ[k] v) • x) ⊗ₜ[k] (u • y₀))
    (fun u u' v => by rw [add_smul, TensorProduct.tmul_add])
    (fun c u v => by rw [smul_assoc, TensorProduct.tmul_smul c])
    (fun u v v' => by rw [TensorProduct.tmul_add, add_smul, map_add, TensorProduct.add_tmul])
    (fun c u v => by
      rw [TensorProduct.tmul_smul c, smul_assoc, map_smul, ← TensorProduct.smul_tmul']))

/-- The value of the map `u ⊗ v ↦ ((1 ⊗ v) • x) ⊗ (u • y₀)` on a pure tensor. -/
theorem sectionMap_tmul (y₀ : Y) (x : X) (u v : B) :
    sectionMap y₀ x (u ⊗ₜ[k] v) =
      restrictLeftEquiv X (((1 : A) ⊗ₜ[k] v) • x) ⊗ₜ[k] (u • y₀) := rfl

/-- The map `u ⊗ v ↦ ((1 ⊗ v) • x) ⊗ (u • y₀)` is additive in `x`. -/
theorem sectionMap_add (y₀ : Y) (x x' : X) (e : B ⊗[k] B) :
    sectionMap y₀ (x + x') e = sectionMap y₀ x e + sectionMap y₀ x' e := by
  induction e using TensorProduct.induction_on with
  | zero => simp only [map_zero, add_zero]
  | tmul u v =>
    rw [sectionMap_tmul, sectionMap_tmul, sectionMap_tmul, smul_add, map_add,
      TensorProduct.add_tmul]
  | add e e' h h' => rw [map_add, map_add, map_add, h, h', add_add_add_comm]

/-- The map `u ⊗ v ↦ ((1 ⊗ v) • x) ⊗ (u • y₀)` is zero for `x = 0`. -/
theorem sectionMap_zero (y₀ : Y) (e : B ⊗[k] B) : sectionMap y₀ (0 : X) e = 0 := by
  have h := sectionMap_add y₀ (0 : X) 0 e
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- The map `u ⊗ v ↦ ((1 ⊗ v) • x) ⊗ (u • y₀)` for `(a ⊗ 1) • x` in place of `x` is the
multiple by `a ⊗ 1` of the map for `x`. -/
theorem sectionMap_smul_left (y₀ : Y) (a : A) (x : X) (e : B ⊗[k] B) :
    sectionMap y₀ ((a ⊗ₜ[k] (1 : B)) • x) e = (a ⊗ₜ[k] (1 : B)) • sectionMap y₀ x e := by
  induction e using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul u v =>
    rw [sectionMap_tmul, sectionMap_tmul, tmul_smul_tmul, one_smul, smul_restrictLeftEquiv,
      ← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_one, one_mul]
  | add e e' h h' => rw [map_add, map_add, h, h', smul_add]

/-- The map `u ⊗ v ↦ ((1 ⊗ v) • x) ⊗ (u • y₀)` for `(1 ⊗ b) • x` in place of `x` is the map
for `x` after right multiplication by `1 ⊗ b` in `B ⊗ B`. -/
theorem sectionMap_smul_right (y₀ : Y) (b : B) (x : X) (e : B ⊗[k] B) :
    sectionMap y₀ (((1 : A) ⊗ₜ[k] b) • x) e = sectionMap y₀ x (e * ((1 : B) ⊗ₜ[k] b)) := by
  induction e using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul]
  | tmul u v =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, sectionMap_tmul, sectionMap_tmul, ← mul_smul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  | add e e' h h' => rw [map_add, add_mul, map_add, h, h']

/-- The multiple by `1 ⊗ b` of the map `u ⊗ v ↦ ((1 ⊗ v) • x) ⊗ (u • y₀)` is the same map
after left multiplication by `b ⊗ 1` in `B ⊗ B`. -/
theorem smul_sectionMap (y₀ : Y) (b : B) (x : X) (e : B ⊗[k] B) :
    ((1 : A) ⊗ₜ[k] b) • sectionMap y₀ x e = sectionMap y₀ x ((b ⊗ₜ[k] (1 : B)) * e) := by
  induction e using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero, mul_zero]
  | tmul u v =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, sectionMap_tmul, sectionMap_tmul, tmul_smul_tmul,
      one_smul, one_mul, mul_smul]
  | add e e' h h' => rw [map_add, smul_add, mul_add, map_add, h, h']

/-- If `φ y₀ = 1`, the map `x ⊗ y ↦ (1 ⊗ φ y) • x` takes the value at `e = ∑ uᵢ ⊗ vᵢ` of the
map `u ⊗ v ↦ ((1 ⊗ v) • x) ⊗ (u • y₀)` to `(1 ⊗ ∑ uᵢ * vᵢ) • x`. -/
theorem lift_retractBilin_sectionMap (φ : Y →ₗ[B] B) (y₀ : Y) (h : φ y₀ = 1) (x : X)
    (e : B ⊗[k] B) :
    TensorProduct.lift (retractBilin X φ) (sectionMap y₀ x e) =
      ((1 : A) ⊗ₜ[k] LinearMap.mul' k B e) • x := by
  induction e using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.tmul_zero, zero_smul]
  | tmul u v =>
    rw [sectionMap_tmul, TensorProduct.lift.tmul, retractBilin_apply, map_smul, h, ← mul_smul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_eq_mul, mul_one, LinearMap.mul'_apply]
  | add e e' h h' => rw [map_add, map_add, map_add, h, h', TensorProduct.tmul_add, add_smul]

variable (X)

/-- The map `X → X|A ⊗ Y`, `x ↦ ∑ ((1 ⊗ vᵢ) • x) ⊗ (uᵢ • y₀)`, for a central element
`e = ∑ uᵢ ⊗ vᵢ` of `B ⊗ B`, as a morphism of modules over `A ⊗ B`. -/
noncomputable def sectionHom (y₀ : Y) {e : B ⊗[k] B} (he : Frobenius.IsCentralElement e) :
    X ⟶ ((tensorFunctor k).obj (restrictLeft k X)).obj Y :=
  haveI : Module.Finite k (restrictLeft k X) := finite_of_fgModuleCat k A (restrictLeft k X)
  haveI : Module.Finite k Y := finite_of_fgModuleCat k B Y
  haveI : Module.Finite (A ⊗[k] B) (restrictLeft k X ⊗[k] Y) :=
    Module.Finite.of_restrictScalars_finite k (A ⊗[k] B) (restrictLeft k X ⊗[k] Y)
  FGModuleCat.ofHom
    { toFun := fun x => sectionMap y₀ x e
      map_add' := fun x x' => sectionMap_add y₀ x x' e
      map_smul' := fun r x => by
        induction r using TensorProduct.induction_on with
        | zero => simp only [zero_smul, sectionMap_zero, map_zero]
        | tmul a b =>
          have hab : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [RingHom.id_apply, hab, mul_smul, sectionMap_smul_left, sectionMap_smul_right,
            ← he b, ← smul_sectionMap, mul_smul]
        | add r r' hr hr' => simp only [add_smul, sectionMap_add, hr, hr', map_add] }

/-- The section and the retraction compose to the identity of `X` when `e` is a separability
element and `φ y₀ = 1`. -/
theorem sectionHom_comp_retractHom (φ : Y →ₗ[B] B) (y₀ : Y) (h : φ y₀ = 1) {e : B ⊗[k] B}
    (he : Frobenius.IsCentralElement e) (h1 : LinearMap.mul' k B e = 1) :
    sectionHom X y₀ he ≫ retractHom X φ = 𝟙 X := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx := lift_retractBilin_sectionMap φ y₀ h x e
  rw [h1] at hx
  exact hx.trans (one_smul _ x)

variable (k) in
/-- Every finitely generated module `X` over `A ⊗ B`, for finite-dimensional algebras `A` and
`B` over a field with `B` separable, is a retract of the tensor product of an `A`-module and
the `B`-module `B`: of `X` itself as an `A`-module, tensored with `B`. -/
theorem exists_retract_tensorFunctor_of_isSeparableAlgebra
    (hB : Frobenius.IsSeparableAlgebra k B) (X : FGModuleCat.{w} (A ⊗[k] B)) :
    ∃ (X' : FGModuleCat.{w} A)
      (s : X ⟶ ((tensorFunctor k).obj X').obj (FGModuleCat.of B B))
      (r : ((tensorFunctor k).obj X').obj (FGModuleCat.of B B) ⟶ X), s ≫ r = 𝟙 X := by
  obtain ⟨e, he, h1⟩ := hB
  exact ⟨restrictLeft k X, sectionHom X (Y := FGModuleCat.of B B) (1 : B) he,
    retractHom X (Y := FGModuleCat.of B B) LinearMap.id,
    sectionHom_comp_retractHom X _ _ rfl he h1⟩

end FiniteModules

variable {k : Type w} [Field k]

/-- In a Deligne tensor product `T : M × N → P` of finite linear abelian categories over a
perfect field, with `N` semisimple, every object of `P` is a retract of a pure tensor
`T (m, n)`. -/
theorem IsDeligneTensorProduct.exists_retract_of_isSemisimple [PerfectField k]
    {M N P : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
    [IsFiniteAbelian k M] [Category.{w} N] [Preadditive N] [Linear k N]
    [IsFiniteAbelian k N] [IsSemisimple N] [Category.{w} P] [Preadditive P] [Linear k P]
    {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T) (p : P) :
    ∃ (m : M) (n : N) (s : p ⟶ (T.obj m).obj n) (r : (T.obj m).obj n ⟶ p), s ≫ r = 𝟙 p := by
  obtain ⟨A, B, _, _, _, _, _, _, e₁, e₂, e, -, -, -, ⟨θ⟩⟩ := hT.exists_equivalence_fgModuleCat
  have hNB : IsNoetherianRing B := IsNoetherianRing.of_finite k B
  have hB : IsSemisimpleRing B :=
    FiniteModules.isSemisimple_iff_isSemisimpleRing.1 (IsSemisimple.of_isEquivalence e₂.functor)
  have hsep : Frobenius.IsSeparableAlgebra k B :=
    Frobenius.IsSeparableAlgebra.of_isSemisimpleRing_of_perfectField k B
  obtain ⟨X', s₀, r₀, h₀⟩ :=
    FiniteModules.exists_retract_tensorFunctor_of_isSeparableAlgebra k hsep (e.inverse.obj p)
  let m := e₁.inverse.obj X'
  let n := e₂.inverse.obj (FGModuleCat.of B B)
  let J : (T.obj m).obj n ≅
      e.functor.obj (((FiniteModules.tensorFunctor k).obj X').obj (FGModuleCat.of B B)) :=
    ((θ.app m).app n).symm ≪≫ e.functor.mapIso
      (((FiniteModules.tensorFunctor k).mapIso (e₁.counitIso.app X')).app (e₂.functor.obj n) ≪≫
        ((FiniteModules.tensorFunctor k).obj X').mapIso (e₂.counitIso.app (FGModuleCat.of B B)))
  refine ⟨m, n, (e.counitIso.app p).inv ≫ e.functor.map s₀ ≫ J.inv,
    J.hom ≫ e.functor.map r₀ ≫ (e.counitIso.app p).hom, ?_⟩
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← e.functor.map_comp_assoc, h₀, e.functor.map_id, Category.id_comp, Iso.inv_hom_id]
end TensorCat
