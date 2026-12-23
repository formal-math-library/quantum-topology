/-
The universal property of the tensor product of bimodules over an algebra.
-/
import Canon.Lemmas.Subfactor.BimoduleTensor

/-!
# The universal property of the tensor product of bimodules

Let `A`, `B`, `C` be algebras over a commutative ring `k`. The tensor product `X ⊗_B Y` of an
`A`-`B`-bimodule and a `B`-`C`-bimodule is the target of the universal biadditive map on `X × Y`
that is balanced over `B`. Balance over `k` need not be asked, as the scalars act through `B`.

## Main results

* `Subfactor.bimodTensor.existsUnique_addHom`: for modules over the enveloping algebras.
* `Subfactor.bimodTensor.exists_of_actions`: for groups with two commuting actions.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe w u

namespace Subfactor.bimodTensor

variable {k : Type w} [CommRing k] {A B C : Type u} [Ring A] [Ring B] [Ring C] [Algebra k A]
  [Algebra k B] [Algebra k C]

/-- A biadditive map `f` on `X × Y` with `f (x b) y = f x (b y)` factors through `X ⊗_B Y` by
exactly one additive map. -/
theorem existsUnique_addHom (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ))
    (P : Type u) [AddCommGroup P] (f : X →+ Y →+ P)
    (hf : ∀ (x : X) (b : B) (y : Y),
      f (((1 : A) ⊗ₜ[k] op b) • x) y = f x ((b ⊗ₜ[k] (1 : Cᵐᵒᵖ)) • y)) :
    ∃! g : bimodTensor X Y →+ P, ∀ x y, g (tmul x y) = f x y := by
  have hk : ∀ (c : k) (x : X) (y : Y), f (c • x) y = f x (c • y) := fun c x y => by
    have h := hf x (algebraMap k B c) y
    rw [base_smul_def, base_smul_def, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply, ← h]
    congr 2
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one,
      MulOpposite.op_smul, MulOpposite.op_one]
  exact ⟨liftAddHom f hk hf, liftAddHom_tmul f hk hf, fun g hg =>
    addHom_ext fun x y => (hg x y).trans (liftAddHom_tmul f hk hf x y).symm⟩

/-- Let `M` be an `A`-`B`-bimodule and `N` a `B`-`C`-bimodule over `k`. As modules `X` and `Y` over
the enveloping algebras they have the tensor product `X ⊗_B Y`, with `a (m ⊗ n) c = a m ⊗ n c`, and
it is the target of the universal biadditive map `f` on `M × N` with `f (m b) n = f m (b n)`. -/
theorem exists_of_actions (M N : Type u) [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] [IsScalarTower k A M]
    [IsScalarTower k Bᵐᵒᵖ M] [Module B N] [Module Cᵐᵒᵖ N] [SMulCommClass B Cᵐᵒᵖ N]
    [IsScalarTower k B N] [IsScalarTower k Cᵐᵒᵖ N] :
    ∃ (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) (Y : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)) (eX : M ≃+ X)
      (eY : N ≃+ Y),
      (∀ (a : A) (b : Bᵐᵒᵖ) (m : M), (a ⊗ₜ[k] b) • eX m = eX (a • b • m)) ∧
      (∀ (b : B) (c : Cᵐᵒᵖ) (n : N), (b ⊗ₜ[k] c) • eY n = eY (b • c • n)) ∧
      (∀ (a : A) (c : Cᵐᵒᵖ) (m : M) (n : N),
        (a ⊗ₜ[k] c) • tmul (eX m) (eY n) = tmul (eX (a • m)) (eY (c • n))) ∧
      ∀ (P : Type u) [AddCommGroup P] (f : M →+ N →+ P),
        (∀ (m : M) (b : B) (n : N), f (op b • m) n = f m (b • n)) →
        ∃! g : bimodTensor X Y →+ P, ∀ m n, g (tmul (eX m) (eY n)) = f m n := by
  let iM : Module (A ⊗[k] Bᵐᵒᵖ) M := TensorProduct.Algebra.module
  let iN : Module (B ⊗[k] Cᵐᵒᵖ) N := TensorProduct.Algebra.module
  have hM : ∀ (a : A) (b : Bᵐᵒᵖ) (m : M), (a ⊗ₜ[k] b) • m = a • b • m :=
    fun a b m => TensorProduct.Algebra.smul_def a b m
  have hN : ∀ (b : B) (c : Cᵐᵒᵖ) (n : N), (b ⊗ₜ[k] c) • n = b • c • n :=
    fun b c n => TensorProduct.Algebra.smul_def b c n
  refine ⟨ModuleCat.of (A ⊗[k] Bᵐᵒᵖ) M, ModuleCat.of (B ⊗[k] Cᵐᵒᵖ) N, AddEquiv.refl M,
    AddEquiv.refl N, hM, hN, fun a c m n => ?_, fun P _ f hf => ?_⟩
  · exact (smul_tmul (X := ModuleCat.of (A ⊗[k] Bᵐᵒᵖ) M) (Y := ModuleCat.of (B ⊗[k] Cᵐᵒᵖ) N) a c m
      n).trans (congrArg₂ (tmul (X := ModuleCat.of (A ⊗[k] Bᵐᵒᵖ) M)
        (Y := ModuleCat.of (B ⊗[k] Cᵐᵒᵖ) N)) ((hM a 1 m).trans (congrArg (a • ·) (one_smul _ m)))
        ((hN 1 c n).trans (one_smul B _)))
  · refine existsUnique_addHom (ModuleCat.of (A ⊗[k] Bᵐᵒᵖ) M) (ModuleCat.of (B ⊗[k] Cᵐᵒᵖ) N) P f
      fun m b n => ?_
    exact (congrArg (fun t => f t n) ((hM 1 (op b) m).trans (one_smul A _))).trans
      ((hf m b n).trans (congrArg (f m) ((hN b 1 n).trans (congrArg (b • ·) (one_smul _ n))).symm))

end Subfactor.bimodTensor
