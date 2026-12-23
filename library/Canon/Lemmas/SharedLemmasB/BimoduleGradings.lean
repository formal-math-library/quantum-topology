/-
Graded bimodules over one graded algebra, with two actions and over the enveloping algebra.
-/
import Canon.GradedModule.GradedBimodule
import Canon.RepresentationTheory.Soergel.GradedBimodule

/-!
# Graded bimodules and the enveloping algebra

A graded bimodule over a graded algebra `R` is given by an action from the left and an action from
the right, or by one action of the enveloping algebra `R ⊗ Rᵐᵒᵖ`.  Both forms describe the same
bimodules.

## Main results

* `SharedLemmasB.BimoduleGradings.exists_agree`: a bimodule with two actions comes from one over the
  enveloping algebra.
* `SharedLemmasB.BimoduleGradings.exists_agree'`: the converse.
* `SharedLemmasB.BimoduleGradings.Agree.nonempty_iso`: the bimodule over the enveloping algebra is
  unique up to isomorphism.
-/

open CategoryTheory MulOpposite TensorProduct

universe u w

namespace SharedLemmasB.BimoduleGradings

variable {k : Type w} [CommRing k] {R : Type u} [Ring R] [Algebra k R] {𝒜 : ℤ → Submodule k R}
  [GradedAlgebra 𝒜]

/-- A graded bimodule with two actions and one over the enveloping algebra agree: a bijection
respects sums, both actions and degrees. -/
def Agree (P : RightGradedModuleCat.GradedBimodule 𝒜 𝒜 ℤ) (M : GradedBimodule.{u, u} 𝒜) : Prop :=
  ∃ e : P.carrier ≃+ M.bimod, (∀ (a : R) p, e (a • p) = (a ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • e p) ∧
    (∀ (b : R) p, e (op b • p) = ((1 : R) ⊗ₜ[k] op b) • e p) ∧
      ∀ i p, e p ∈ M.grading i ↔ p ∈ P.deg i

/-- Every graded bimodule with two actions agrees with one over the enveloping algebra. -/
theorem exists_agree (P : RightGradedModuleCat.GradedBimodule 𝒜 𝒜 ℤ) : ∃ M, Agree P M := by
  let _ : Module k P.carrier := Module.compHom P.carrier (algebraMap k R)
  have hk : ∀ (r : k) (p : P.carrier), r • p = algebraMap k R r • p := fun _ _ => rfl
  have : IsScalarTower k R P.carrier := ⟨fun r a p => by
    rw [hk, Algebra.smul_def, mul_smul]⟩
  have : IsScalarTower k Rᵐᵒᵖ P.carrier := ⟨fun r a p => by
    rw [hk, P.central, ← mul_smul, Algebra.smul_def]
    rfl⟩
  let _ : Module (R ⊗[k] Rᵐᵒᵖ) P.carrier := TensorProduct.Algebra.module
  have hl : ∀ (a : R) (p : P.carrier), (a ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • p = a • p := fun a p => by
    rw [TensorProduct.Algebra.smul_def, one_smul]
  have hr : ∀ (b : R) (p : P.carrier), ((1 : R) ⊗ₜ[k] op b) • p = op b • p := fun b p => by
    rw [TensorProduct.Algebra.smul_def, one_smul]
  refine ⟨⟨ModuleCat.of _ P.carrier, P.deg, P.isInternal, fun ha hp => ?_, fun hb hp => ?_⟩,
    AddEquiv.refl _, fun a p => (hl a p).symm, fun b p => (hr b p).symm, fun _ _ => Iff.rfl⟩
  · exact (hl _ _).symm ▸ P.smul_mem ha hp
  · exact (hr _ _).symm ▸ P.op_smul_mem hb hp

/-- Every graded bimodule over the enveloping algebra agrees with one with two actions. -/
theorem exists_agree' (M : GradedBimodule.{u, u} 𝒜) : ∃ P, Agree P M := by
  let _ : Module R M.bimod :=
    Module.compHom M.bimod (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] Rᵐᵒᵖ)
  let _ : Module Rᵐᵒᵖ M.bimod :=
    Module.compHom M.bimod (Algebra.TensorProduct.includeRight : Rᵐᵒᵖ →ₐ[k] R ⊗[k] Rᵐᵒᵖ).toRingHom
  have hl : ∀ (a : R) (p : M.bimod), a • p = (a ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • p := fun _ _ => rfl
  have hr : ∀ (b : R) (p : M.bimod), op b • p = ((1 : R) ⊗ₜ[k] op b) • p := fun _ _ => rfl
  have : SMulCommClass R Rᵐᵒᵖ M.bimod := ⟨fun a b p => by
    rw [← op_unop b, hl, hl, hr, hr, ← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]⟩
  exact ⟨{
    carrier := M.bimod
    central := fun r p => by
      rw [hl, hr, ← MulOpposite.algebraMap_apply, ← Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.algebraMap_apply']
    deg := M.grading
    isInternal := M.isGrading.isInternal
    smul_mem := M.isGrading.left_mem
    op_smul_mem := M.isGrading.right_mem
    algebraMap_smul_mem := fun r z p hp => by
      have h := M.isGrading.left_mem (SetLike.algebraMap_mem_graded 𝒜 r) hp
      rwa [zero_add] at h }, AddEquiv.refl _, hl, hr, fun _ _ => Iff.rfl⟩

/-- The bimodule over the enveloping algebra is determined up to isomorphism. -/
theorem Agree.nonempty_iso {P : RightGradedModuleCat.GradedBimodule 𝒜 𝒜 ℤ}
    {M M' : GradedBimodule.{u, u} 𝒜} (h : Agree P M) (h' : Agree P M') : Nonempty (M ≅ M') := by
  obtain ⟨e, hl, hr, hd⟩ := h
  obtain ⟨e', hl', hr', hd'⟩ := h'
  have hz : ∀ (N : ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) (n : N), (0 : R ⊗[k] Rᵐᵒᵖ) • n = 0 :=
    fun _ n => zero_smul (R ⊗[k] Rᵐᵒᵖ) n
  have key : ∀ (x : R ⊗[k] Rᵐᵒᵖ) (m : M.bimod), e' (e.symm (x • m)) = x • e' (e.symm m) := by
    intro x m
    induction x using TensorProduct.induction_on with
    | zero =>
      have h0 : e' (e.symm 0) = 0 := by rw [map_zero, map_zero]
      exact ((congrArg (fun q => e' (e.symm q)) (hz _ m)).trans h0).trans (hz _ _).symm
    | add x y hx hy => rw [add_smul, map_add, map_add, hx, hy, add_smul]
    | tmul a b =>
      obtain ⟨p, rfl⟩ := e.surjective m
      have h1 : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : Rᵐᵒᵖ)) * ((1 : R) ⊗ₜ[k] op (unop b)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, op_unop]
      rw [h1, mul_smul, mul_smul, ← hr, ← hl, e.symm_apply_apply, e.symm_apply_apply, hl', hr']
  let f : M.bimod ≃ₗ[R ⊗[k] Rᵐᵒᵖ] M'.bimod := { e.symm.trans e' with map_smul' := key }
  refine ⟨⟨⟨ModuleCat.ofHom f.toLinearMap, fun {i m} hm => ?_⟩,
    ⟨ModuleCat.ofHom f.symm.toLinearMap, fun {i m} hm => ?_⟩, ?_, ?_⟩⟩
  · exact (hd' i _).2 ((hd i _).1 ((congrArg (· ∈ M.grading i) (e.apply_symm_apply m)).mpr hm))
  · exact (hd i _).2 ((hd' i _).1 ((congrArg (· ∈ M'.grading i) (e'.apply_symm_apply m)).mpr hm))
  · exact GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext f.symm_apply_apply))
  · exact GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext f.apply_symm_apply))

end SharedLemmasB.BimoduleGradings
