/-
Graded bimodules with two actions and over the enveloping algebra.
-/
import Canon.GradedModule.GradedBimodule
import Canon.RepresentationTheory.Soergel.GradedBimodule

/-!
# Graded bimodules with two actions and over the enveloping algebra

A bimodule over an algebra `R` on which the ground ring acts alike from both sides is a module over
`R ⊗ Rᵐᵒᵖ`.  For a grading by the integers the two notions of a graded bimodule agree, with the same
pieces.

## Main definitions

* `SharedLemmasB.gradedBimoduleEquiv`: the graded bimodules of one kind are those of the other.
-/

open MulOpposite TensorProduct CategoryTheory

universe u w

noncomputable section

namespace SharedLemmasB

variable {k : Type w} {R : Type u} [CommRing k] [Ring R] [Algebra k R] {𝒜 : ℤ → Submodule k R}
  [GradedAlgebra 𝒜]

omit [GradedAlgebra 𝒜] in
/-- The ground ring passes from one factor of the enveloping algebra to the other. -/
theorem algebraMap_tmul_one (r : k) :
    algebraMap k R r ⊗ₜ[k] (1 : Rᵐᵒᵖ) = 1 ⊗ₜ op (algebraMap k R r) := by
  rw [Algebra.algebraMap_eq_smul_one, op_smul, op_one, smul_tmul]

/-- A graded module over the enveloping algebra as a bimodule with two actions. -/
def twoActions (M : GradedBimodule.{u, u} 𝒜) :
    RightGradedModuleCat.GradedBimodule 𝒜 𝒜 ℤ :=
  letI : Module R M.bimod := Module.compHom M.bimod
    (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] Rᵐᵒᵖ)
  letI : Module Rᵐᵒᵖ M.bimod := Module.compHom M.bimod
    (Algebra.TensorProduct.includeRight : Rᵐᵒᵖ →ₐ[k] R ⊗[k] Rᵐᵒᵖ).toRingHom
  have hl : ∀ (a : R) (m : M.bimod), a • m = (a ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • m := fun _ _ => rfl
  have hr : ∀ (b : Rᵐᵒᵖ) (m : M.bimod), b • m = ((1 : R) ⊗ₜ[k] b) • m := fun _ _ => rfl
  { carrier := M.bimod
    smulComm := ⟨fun a b m => by
      rw [hl, hr, hr, hl, smul_smul, smul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]⟩
    central := fun r m => by rw [hl, hr, algebraMap_tmul_one]
    deg := M.grading
    isInternal := M.isGrading.isInternal
    smul_mem := fun ha hm => M.isGrading.left_mem ha hm
    op_smul_mem := fun hb hm => M.isGrading.right_mem hb hm
    algebraMap_smul_mem := fun r z m hm => by
      have h := M.isGrading.left_mem (SetLike.algebraMap_mem_graded 𝒜 r) hm
      rwa [zero_add] at h }

/-- A bimodule with two actions as a graded module over the enveloping algebra. -/
def oneAction (N : RightGradedModuleCat.GradedBimodule 𝒜 𝒜 ℤ) : GradedBimodule.{u, u} 𝒜 :=
  letI : Module k N.carrier := Module.compHom N.carrier (algebraMap k R)
  have hk : ∀ (r : k) (m : N.carrier), r • m = algebraMap k R r • m := fun _ _ => rfl
  haveI : IsScalarTower k R N.carrier := ⟨fun r a m => by
    rw [hk, Algebra.smul_def, mul_smul]⟩
  haveI : IsScalarTower k Rᵐᵒᵖ N.carrier := ⟨fun r b m => by
    rw [hk, N.central, Algebra.smul_def, mul_smul]
    rfl⟩
  letI : Module (R ⊗[k] Rᵐᵒᵖ) N.carrier := TensorProduct.Algebra.module
  have h : ∀ (a : R) (b : Rᵐᵒᵖ) (m : N.carrier), (a ⊗ₜ[k] b) • m = a • b • m :=
    TensorProduct.Algebra.smul_def
  { bimod := ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) N.carrier
    grading := N.deg
    isGrading :=
      { isInternal := N.isInternal
        left_mem := fun {i j r m} hr hm => by
          have h' := N.smul_mem hr hm
          rw [← one_smul Rᵐᵒᵖ m, ← h] at h'
          exact h'
        right_mem := fun {i j r m} hr hm => by
          have h' := N.op_smul_mem hr hm
          rw [← one_smul R (op r • m), ← h] at h'
          exact h' } }

/-- The action of a pure tensor. -/
theorem tmul_smul_oneAction (N : RightGradedModuleCat.GradedBimodule 𝒜 𝒜 ℤ) (a : R) (b : Rᵐᵒᵖ)
    (m : N.carrier) : (a ⊗ₜ[k] b) • (show (oneAction N).bimod from m) =
      (show (oneAction N).bimod from a • b • m) :=
  rfl

/-- The action of the enveloping algebra is that of its two factors. -/
theorem smul_oneAction_twoActions (M : GradedBimodule.{u, u} 𝒜) (t : R ⊗[k] Rᵐᵒᵖ) (m : M.bimod) :
    t • (show (oneAction (twoActions M)).bimod from m) =
      (show (oneAction (twoActions M)).bimod from t • m) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    exact (zero_smul (R ⊗[k] Rᵐᵒᵖ) (show (oneAction (twoActions M)).bimod from m)).trans
      (zero_smul (R ⊗[k] Rᵐᵒᵖ) m).symm
  | tmul a b =>
    refine (tmul_smul_oneAction (twoActions M) a b m).trans ?_
    show (a ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • ((1 : R) ⊗ₜ[k] b) • m = (a ⊗ₜ[k] b) • m
    rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add s t hs ht => exact (add_smul _ _ _).trans ((congrArg₂ _ hs ht).trans (add_smul s t m).symm)

/-- The two actions give the action of the enveloping algebra. -/
theorem oneAction_twoActions (M : GradedBimodule.{u, u} 𝒜) : oneAction (twoActions M) = M := by
  obtain ⟨X, g, hg⟩ := M
  have key : ∀ l : Module (R ⊗[k] Rᵐᵒᵖ) X, l = X.isModule → ∀ hg',
      GradedBimodule.mk (𝒜 := 𝒜) (@ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) _ X _ l) g hg' = ⟨X, g, hg⟩ := by
    rintro _ rfl _
    rfl
  exact key (oneAction (twoActions ⟨X, g, hg⟩)).bimod.isModule
    (Module.ext' _ _ (smul_oneAction_twoActions ⟨X, g, hg⟩))
    (oneAction (twoActions ⟨X, g, hg⟩)).isGrading

/-- The left action is that of the first factor. -/
theorem smul_twoActions_oneAction (N : RightGradedModuleCat.GradedBimodule 𝒜 𝒜 ℤ) (a : R)
    (m : N.carrier) : a • (show (twoActions (oneAction N)).carrier from m) =
      (show (twoActions (oneAction N)).carrier from a • m) :=
  congrArg (fun m : N.carrier => a • m) (one_smul Rᵐᵒᵖ m)

/-- The right action is that of the second factor. -/
theorem op_smul_twoActions_oneAction (N : RightGradedModuleCat.GradedBimodule 𝒜 𝒜 ℤ) (b : Rᵐᵒᵖ)
    (m : N.carrier) : b • (show (twoActions (oneAction N)).carrier from m) =
      (show (twoActions (oneAction N)).carrier from b • m) :=
  one_smul R (b • m)

/-- The action of the enveloping algebra gives the two actions. -/
theorem twoActions_oneAction (N : RightGradedModuleCat.GradedBimodule 𝒜 𝒜 ℤ) :
    twoActions (oneAction N) = N := by
  cases N with | @mk X i l r hc hz g hg h₁ h₂ h₃ =>
  have key : ∀ (l' : Module R X) (r' : Module Rᵐᵒᵖ X), l' = l → r' = r → ∀ hc' hz' h₁' h₂' h₃',
      @RightGradedModuleCat.GradedBimodule.mk k _ R R _ _ _ _ 𝒜 𝒜 ℤ _ _ X i l' r' hc' hz' g hg
        h₁' h₂' h₃' = @RightGradedModuleCat.GradedBimodule.mk k _ R R _ _ _ _ 𝒜 𝒜 ℤ _ _ X i l r hc
          hz g hg h₁ h₂ h₃ := by
    rintro _ _ rfl rfl _ _ _ _ _
    rfl
  let M : RightGradedModuleCat.GradedBimodule 𝒜 𝒜 ℤ := ⟨X, hz, g, hg, h₁, h₂, h₃⟩
  let N := twoActions (oneAction M)
  exact key N.isLeftModule N.isRightModule (Module.ext' _ _ (smul_twoActions_oneAction M))
    (Module.ext' _ _ (op_smul_twoActions_oneAction M)) N.smulComm N.central N.smul_mem
    N.op_smul_mem N.algebraMap_smul_mem

/-- **The two notions of a graded bimodule agree.** -/
def gradedBimoduleEquiv : GradedBimodule.{u, u} 𝒜 ≃ RightGradedModuleCat.GradedBimodule 𝒜 𝒜 ℤ where
  toFun := twoActions
  invFun := oneAction
  left_inv := oneAction_twoActions
  right_inv := twoActions_oneAction

end SharedLemmasB
