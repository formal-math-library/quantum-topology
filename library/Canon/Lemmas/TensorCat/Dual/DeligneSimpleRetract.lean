/-
In a Deligne tensor product over a perfect field, every simple object is a retract of a pure
tensor.
-/
import Canon.Lemmas.TensorCat.Dual.DeligneRetract
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.Artinian.Module

/-!
# Simple objects of a Deligne tensor product are retracts of pure tensors

Let `A` and `B` be finite-dimensional algebras over a perfect field `k` and let `X` be a simple
module over `A ⊗[k] B`.

* The Jacobson radical `J` of `B` acts as zero on `X`: the radical of `X` as a `B`-module is
  stable under `A`, so it is a proper submodule over `A ⊗[k] B`, hence zero, and it contains
  `J • X` (`TensorCat.FiniteModules.tmul_jacobson_smul_eq_zero_of_simple`).
* So `X` is the restriction of a module over `A ⊗[k] (B ⧸ J)`
  (`TensorCat.FiniteModules.exists_restrictFunctor_iso_of_smul_eq_zero`).
* The algebra `B ⧸ J` is semisimple, hence separable, so that module is a retract of the
  tensor product of an `A`-module and the `B ⧸ J`-module `B ⧸ J`; restriction of scalars along
  `A ⊗[k] B → A ⊗[k] (B ⧸ J)` commutes with the tensor product
  (`TensorCat.FiniteModules.nonempty_restrictFunctor_tensorFunctor_iso`).

Hence `X` is a retract of the tensor product of an `A`-module and the `B`-module `B ⧸ J`
(`TensorCat.FiniteModules.exists_retract_tensorFunctor_of_simple`), and every simple object of
a Deligne tensor product `T : M × N → P` of finite linear abelian categories over a perfect
field is a retract of an object `T (m, n)`
(`TensorCat.IsDeligneTensorProduct.exists_retract_of_simple`).
-/

open CategoryTheory TensorProduct

universe w

namespace TensorCat

namespace FiniteModules

open ModuleCat

variable (k : Type w) [Field k] {A B : Type w} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [Module.Finite k A] [Module.Finite k B]

attribute [local instance] tensorModule isScalarTower_tensor

/-- The Jacobson radical of `B` acts as zero on a simple module over `A ⊗ B`. -/
theorem tmul_jacobson_smul_eq_zero_of_simple (X : FGModuleCat.{w} (A ⊗[k] B)) (hX : Simple X)
    {b : B} (hb : b ∈ Ring.jacobson B) (x : X) : ((1 : A) ⊗ₜ[k] b) • x = 0 := by
  have hAB : IsNoetherianRing (A ⊗[k] B) := IsNoetherianRing.of_finite k (A ⊗[k] B)
  have hs : IsSimpleModule (A ⊗[k] B) X := (simple_iff_isSimpleModule X).1 hX
  let XB : FGModuleCat.{w} B :=
    (restrictFunctor k (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B)).obj X
  let L : A → XB →ₗ[B] XB := fun a =>
    { toFun := fun y => (a ⊗ₜ[k] (1 : B)) • (show X from y)
      map_add' := fun y y' => smul_add (a ⊗ₜ[k] (1 : B)) (show X from y) (show X from y')
      map_smul' := fun b y => by
        change (a ⊗ₜ[k] (1 : B)) • (((1 : A) ⊗ₜ[k] b) • (show X from y)) =
          ((1 : A) ⊗ₜ[k] b) • ((a ⊗ₜ[k] (1 : B)) • (show X from y))
        rw [← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_one, one_mul] }
  let W : Submodule (A ⊗[k] B) X :=
    { carrier := {y | (show XB from y) ∈ Module.jacobson B XB}
      add_mem' := fun {y y'} hy hy' => (Module.jacobson B XB).add_mem hy hy'
      zero_mem' := (Module.jacobson B XB).zero_mem
      smul_mem' := fun r y hy => by
        induction r using TensorProduct.induction_on with
        | zero => rw [zero_smul]; exact (Module.jacobson B XB).zero_mem
        | tmul a b =>
          have h1 : (a ⊗ₜ[k] b) • y = L a (b • (show XB from y)) := by
            change (a ⊗ₜ[k] b) • y = (a ⊗ₜ[k] (1 : B)) • (((1 : A) ⊗ₜ[k] b) • y)
            rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have h2 : b • (show XB from y) ∈ Module.jacobson B XB :=
            (Module.jacobson B XB).smul_mem b hy
          change (a ⊗ₜ[k] b) • y ∈ {y | (show XB from y) ∈ Module.jacobson B XB}
          rw [h1]
          exact Module.le_comap_jacobson (L a) h2
        | add r r' hr hr' =>
          rw [add_smul]
          exact (Module.jacobson B XB).add_mem hr hr' }
  have hnt : Nontrivial XB := IsSimpleModule.nontrivial (A ⊗[k] B) X
  have hlt : Module.jacobson B XB < ⊤ := Module.jacobson_lt_top B XB
  have hW : W = ⊥ := by
    rcases eq_bot_or_eq_top W with h | h
    · exact h
    · exfalso
      apply hlt.ne
      rw [eq_top_iff]
      intro y _
      have : (show X from y) ∈ W := by rw [h]; trivial
      exact this
  have hmem : (show XB from x) ∈ (⊤ : Submodule B XB) := trivial
  have h3 : b • (show XB from x) ∈ Module.jacobson B XB :=
    Ring.jacobson_smul_top_le B XB (Submodule.smul_mem_smul hb hmem)
  have h4 : ((1 : A) ⊗ₜ[k] b) • x ∈ W := h3
  rw [hW] at h4
  exact (Submodule.mem_bot _).1 h4

/-- A finitely generated module over `A ⊗ B` on which a two-sided ideal `J` of `B` acts as
zero is the restriction of a module over `A ⊗ (B ⧸ J)`. -/
theorem exists_restrictFunctor_iso_of_smul_eq_zero (J : Ideal B) [J.IsTwoSided]
    (X : FGModuleCat.{w} (A ⊗[k] B)) (h : ∀ b ∈ J, ∀ x : X, ((1 : A) ⊗ₜ[k] b) • x = 0) :
    ∃ X' : FGModuleCat.{w} (A ⊗[k] (B ⧸ J)), Nonempty ((restrictFunctor k
      (Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k J))).obj X' ≅ X) := by
  have hX : Module.Finite k X := finite_of_fgModuleCat k (A ⊗[k] B) X
  let ρ : A ⊗[k] B →ₐ[k] Module.End k X := Algebra.lsmul k k X
  let g : B ⧸ J →ₐ[k] Module.End k X :=
    Ideal.Quotient.liftₐ J (ρ.comp Algebra.TensorProduct.includeRight)
      fun b hb => LinearMap.ext fun x => h b hb x
  have hcomm : ∀ (a : A) (c : B ⧸ J),
      Commute ((ρ.comp Algebra.TensorProduct.includeLeft) a) (g c) := by
    intro a c
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    change ρ (a ⊗ₜ[k] 1) * ρ (1 ⊗ₜ[k] b) = ρ (1 ⊗ₜ[k] b) * ρ (a ⊗ₜ[k] 1)
    rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_one, one_mul]
  let φ : A ⊗[k] (B ⧸ J) →ₐ[k] Module.End k X :=
    Algebra.TensorProduct.lift (ρ.comp Algebra.TensorProduct.includeLeft) g hcomm
  let _ : Module (A ⊗[k] (B ⧸ J)) X := Module.compHom X φ.toRingHom
  have hst : IsScalarTower k (A ⊗[k] (B ⧸ J)) X := ⟨fun c r x => by
    change φ (c • r) x = c • φ r x
    rw [map_smul]
    rfl⟩
  have hfin : Module.Finite (A ⊗[k] (B ⧸ J)) X :=
    Module.Finite.of_restrictScalars_finite k (A ⊗[k] (B ⧸ J)) X
  have key : ∀ (r : A ⊗[k] B) (x : X),
      φ (Algebra.TensorProduct.map (AlgHom.id k A) (Ideal.Quotient.mkₐ k J) r) x = r • x := by
    intro r x
    induction r using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_smul, LinearMap.zero_apply]
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul]
      change (a ⊗ₜ[k] (1 : B)) • (((1 : A) ⊗ₜ[k] b) • x) = (a ⊗ₜ[k] b) • x
      rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add r r' hr hr' => simp only [map_add, add_smul, LinearMap.add_apply, hr, hr']
  exact ⟨FGModuleCat.of (A ⊗[k] (B ⧸ J)) X, ⟨(ModuleCat.isFG _).isoMk
    (LinearEquiv.toModuleIso
      (show (restrictFunctor k (Algebra.TensorProduct.map (AlgHom.id k A)
          (Ideal.Quotient.mkₐ k J))).obj (FGModuleCat.of (A ⊗[k] (B ⧸ J)) X) ≃ₗ[A ⊗[k] B] X from
        { toFun := fun x => x
          invFun := fun x => x
          map_add' := fun _ _ => rfl
          map_smul' := fun r x => key r x
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }))⟩⟩

/-- Restriction of scalars along `A ⊗ B → A ⊗ B'` takes the tensor product of an `A`-module
and a `B'`-module to the tensor product of the `A`-module with the restricted `B`-module: the
identity map, as an isomorphism. -/
theorem nonempty_restrictFunctor_tensorFunctor_iso {B' : Type w} [Ring B'] [Algebra k B']
    [Module.Finite k B'] (ψ : B →ₐ[k] B') (U : FGModuleCat.{w} A) (V : FGModuleCat.{w} B') :
    Nonempty ((restrictFunctor k (Algebra.TensorProduct.map (AlgHom.id k A) ψ)).obj
      (((tensorFunctor k).obj U).obj V) ≅
        ((tensorFunctor k).obj U).obj ((restrictFunctor k ψ).obj V)) := by
  let eV : V ≃ₗ[k] (restrictFunctor k ψ).obj V :=
    { toFun := fun v => v
      invFun := fun v => v
      map_add' := fun _ _ => rfl
      map_smul' := fun c v => by
        change algebraMap k B' c • v = ψ (algebraMap k B c) • v
        rw [ψ.commutes]
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : U ⊗[k] V ≃ₗ[k] U ⊗[k] (restrictFunctor k ψ).obj V :=
    TensorProduct.congr (LinearEquiv.refl k U) eV
  have key : ∀ (r : A ⊗[k] B) (z : U ⊗[k] V),
      e (Algebra.TensorProduct.map (AlgHom.id k A) ψ r • z) = r • e z := by
    intro r z
    induction r using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_smul]
    | tmul a b =>
      induction z using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | tmul u v => rfl
      | add z z' hz hz' => simp only [smul_add, map_add, hz, hz']
    | add r r' hr hr' => simp only [map_add, add_smul, hr, hr']
  exact ⟨(ModuleCat.isFG _).isoMk (LinearEquiv.toModuleIso
    (show (restrictFunctor k (Algebra.TensorProduct.map (AlgHom.id k A) ψ)).obj
        (((tensorFunctor k).obj U).obj V) ≃ₗ[A ⊗[k] B]
          ((tensorFunctor k).obj U).obj ((restrictFunctor k ψ).obj V) from
      { toFun := fun z => e z
        invFun := fun z => e.symm z
        map_add' := fun z z' => map_add e z z'
        map_smul' := fun r z => key r z
        left_inv := fun z => e.symm_apply_apply z
        right_inv := fun z => e.apply_symm_apply z }))⟩

/-- Every simple module `X` over `A ⊗ B`, for finite-dimensional algebras `A` and `B` over a
perfect field, is a retract of the tensor product of an `A`-module and a `B`-module: of `X`
itself as an `A`-module, tensored with the quotient of `B` by its Jacobson radical. -/
theorem exists_retract_tensorFunctor_of_simple [PerfectField k]
    (X : FGModuleCat.{w} (A ⊗[k] B)) (hX : Simple X) :
    ∃ (X' : FGModuleCat.{w} A) (Y' : FGModuleCat.{w} B)
      (s : X ⟶ ((tensorFunctor k).obj X').obj Y')
      (r : ((tensorFunctor k).obj X').obj Y' ⟶ X), s ≫ r = 𝟙 X := by
  have hB : IsArtinianRing B := IsArtinianRing.of_finite k B
  have hsep : Frobenius.IsSeparableAlgebra k (B ⧸ Ring.jacobson B) :=
    Frobenius.IsSeparableAlgebra.of_isSemisimpleRing_of_perfectField k (B ⧸ Ring.jacobson B)
  obtain ⟨X₀, ⟨i₁⟩⟩ := exists_restrictFunctor_iso_of_smul_eq_zero k (Ring.jacobson B) X
    fun b hb x => tmul_jacobson_smul_eq_zero_of_simple k X hX hb x
  obtain ⟨U, s₀, r₀, h₀⟩ := exists_retract_tensorFunctor_of_isSeparableAlgebra k hsep X₀
  obtain ⟨i₂⟩ := nonempty_restrictFunctor_tensorFunctor_iso k
    (Ideal.Quotient.mkₐ k (Ring.jacobson B)) U
    (FGModuleCat.of (B ⧸ Ring.jacobson B) (B ⧸ Ring.jacobson B))
  refine ⟨U, _, i₁.inv ≫ (restrictFunctor k _).map s₀ ≫ i₂.hom,
    i₂.inv ≫ (restrictFunctor k _).map r₀ ≫ i₁.hom, ?_⟩
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, h₀, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id]

end FiniteModules

variable {k : Type w} [Field k]

/-- In a Deligne tensor product `T : M × N → P` of finite linear abelian categories over a
perfect field, every simple object of `P` is a retract of a pure tensor `T (m, n)`. -/
theorem IsDeligneTensorProduct.exists_retract_of_simple [PerfectField k]
    {M N P : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
    [IsFiniteAbelian k M] [Category.{w} N] [Preadditive N] [Linear k N]
    [IsFiniteAbelian k N] [Category.{w} P] [Preadditive P] [Linear k P]
    {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T) (p : P) (hp : Simple p) :
    ∃ (m : M) (n : N) (s : p ⟶ (T.obj m).obj n) (r : (T.obj m).obj n ⟶ p), s ≫ r = 𝟙 p := by
  obtain ⟨A, B, _, _, _, _, _, _, e₁, e₂, e, -, -, -, ⟨θ⟩⟩ := hT.exists_equivalence_fgModuleCat
  have hs : Simple (e.inverse.obj p) := simple_obj e.inverse p
  obtain ⟨X', Y', s₀, r₀, h₀⟩ :=
    FiniteModules.exists_retract_tensorFunctor_of_simple k (e.inverse.obj p) hs
  let m := e₁.inverse.obj X'
  let n := e₂.inverse.obj Y'
  let J : (T.obj m).obj n ≅ e.functor.obj (((FiniteModules.tensorFunctor k).obj X').obj Y') :=
    ((θ.app m).app n).symm ≪≫ e.functor.mapIso
      (((FiniteModules.tensorFunctor k).mapIso (e₁.counitIso.app X')).app (e₂.functor.obj n) ≪≫
        ((FiniteModules.tensorFunctor k).obj X').mapIso (e₂.counitIso.app Y'))
  refine ⟨m, n, (e.counitIso.app p).inv ≫ e.functor.map s₀ ≫ J.inv,
    J.hom ≫ e.functor.map r₀ ≫ (e.counitIso.app p).hom, ?_⟩
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← e.functor.map_comp_assoc, h₀, e.functor.map_id, Category.id_comp, Iso.inv_hom_id]

end TensorCat
