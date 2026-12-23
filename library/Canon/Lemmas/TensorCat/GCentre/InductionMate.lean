/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Pivotal.DualFamily
import Canon.Lemmas.TensorCat.GCentre.InducedTrace

/-!
# Morphisms to induced objects of the `G`-centre

Morphisms from an object `V` of the `G`-centre to the induction of an object `W` are the morphisms
from the dual of `W` to the dual of `V`, because the dual of the induction of `W` is the induction
of the dual of `W`.

## Main results

* `TensorCat.Grading.GCentre.bijective_indUnit_rightMate`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open CenterInduction Pivotal

universe w w' v u

noncomputable section

namespace TensorCat.Grading.GCentre

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [MonoidalCategory C] {γ : Grading G C}

/-- Let `s'` and `s` commute with the evaluation of a pairing of `I` with `I'`. When the mate of a
morphism from an object of the centre to `I` intertwines `s'` with the half-braiding of the dual,
the morphism intertwines its half-braiding with `s`. -/
theorem whiskerRight_comp_of_rightMate {V : γ.GCentre} {N I I' : C} [ExactPairing V.1 N]
    [ExactPairing I I'] {U : C} (hU : γ.component 1 U) (s : I ⊗ U ≅ U ⊗ I) (s' : I' ⊗ U ⟶ U ⊗ I')
    (hs : (α_ I' I U).hom ≫ I' ◁ s.hom ≫ (α_ I' U I).inv ≫ s' ▷ I ≫ (α_ U I' I).hom ≫
      U ◁ ε_ I I' = ε_ I I' ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv) (p : V.1 ⟶ I)
    (hp : rightMate V.1 N I I' p ▷ U ≫ V.2.bent N U hU = s' ≫ U ◁ rightMate V.1 N I I' p) :
    p ▷ U ≫ s.hom = (V.2.β U hU).hom ≫ U ◁ p := by
  rw [← Iso.eq_comp_inv]
  apply (tensorLeftHomEquiv (V.1 ⊗ U) I I' U).symm.injective
  change I' ◁ _ ≫ (α_ _ _ _).inv ≫ ε_ I I' ▷ U ≫ (λ_ U).hom =
    I' ◁ _ ≫ (α_ _ _ _).inv ≫ ε_ I I' ▷ U ≫ (λ_ U).hom
  have hr := ExactPairing.rotate_evaluation V.1 N (V.2.β U hU).inv
  have hm := rightMate_evaluation V.1 N I I' p
  symm
  calc
    _ = I' ◁ ((V.2.β U hU).hom ≫ U ◁ p ≫ s.inv) ⊗≫
          (ε_ I I' ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv) ⊗≫ 𝟙 _ := by
      rw [Category.assoc]
      monoidal
    _ = I' ◁ ((V.2.β U hU).hom ≫ U ◁ p ≫ s.inv ≫ s.hom) ⊗≫ s' ▷ I ⊗≫ U ◁ ε_ I I' ⊗≫ 𝟙 _ := by
      rw [← hs]
      monoidal
    _ = I' ◁ (V.2.β U hU).hom ⊗≫ ((I' ⊗ U) ◁ p ≫ s' ▷ I) ⊗≫ U ◁ ε_ I I' ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Category.comp_id]
      monoidal
    _ = I' ◁ (V.2.β U hU).hom ⊗≫ s' ▷ V.1 ⊗≫ U ◁ (I' ◁ p ≫ ε_ I I') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = I' ◁ (V.2.β U hU).hom ⊗≫ (s' ≫ U ◁ rightMate V.1 N I I' p) ▷ V.1 ⊗≫ U ◁ ε_ V.1 N ⊗≫
          𝟙 _ := by
      rw [← hm]
      monoidal
    _ = (I' ◁ (V.2.β U hU).hom ≫ rightMate V.1 N I I' p ▷ (U ⊗ V.1)) ⊗≫
          (ExactPairing.rotate V.1 N (V.2.β U hU).inv ▷ V.1 ≫ (α_ U N V.1).hom ≫ U ◁ ε_ V.1 N ≫
            (ρ_ U).hom) := by
      rw [← hp]
      dsimp only [RelativeHalfBraiding.bent]
      monoidal
    _ = rightMate V.1 N I I' p ▷ (V.1 ⊗ U) ⊗≫ N ◁ ((V.2.β U hU).hom ≫ (V.2.β U hU).inv) ⊗≫
          ε_ V.1 N ▷ U ⊗≫ 𝟙 _ := by
      rw [hr, whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (rightMate V.1 N I I' p ▷ V.1 ≫ ε_ V.1 N) ▷ U ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]
      monoidal
    _ = _ := by
      rw [hm]
      monoidal

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {n : ℕ} {S : Fin n → C} (hS : γ.IsRepresentativeSimples k 1 S)
  [∀ V, HasBiproduct (summand S (duals S) V)]

/-- **Morphisms to an induced object** are the morphisms from the dual object to the dual: their
mates are extended from it. -/
theorem bijective_indUnit_rightMate {V : γ.GCentre} (W W' N : C) [ExactPairing W W']
    [ExactPairing V.1 N] {d : Fin n → k}
    (hd : ∀ i, rightTrace (S i) ((S i)ᘁ : C) (𝟙 _) = d i • 𝟙 _) (hd0 : ∀ i, d i ≠ 0) :
    letI := biprodPairing (summand S (duals S) W) (summand S (duals S) W') (fun i => (d i)⁻¹)
      fun i => inv_ne_zero (hd0 i)
    Function.Bijective fun p : V ⟶ induced hS W => indUnit hS W' ≫
      rightMate V.1 N (indObj S (duals S) W) (indObj S (duals S) W') p.f := by
  let P : ExactPairing (indObj S (duals S) W) (indObj S (duals S) W') :=
    biprodPairing (summand S (duals S) W) (summand S (duals S) W') (fun i => (d i)⁻¹)
      fun i => inv_ne_zero (hd0 i)
  let M : γ.GCentre := RelativeCenter.dualObj V N (fun U => (Uᘁ : C))
    PivotalCategoryB.leftDualPairing (dual_mem_one γ)
  let e := rightMateEquiv V.1 N (indObj S (duals S) W) (indObj S (duals S) W')
  have hs := fun (U : C) (hU : γ.component 1 U) =>
    segHom_segHom_biprodEv hS hS W W' hd hd0 hd hd0 U (Uᘁ : C) hU (one_mul 1)
  refine ⟨fun p q h => ?_, fun Φ => ?_⟩
  · have h₁ := fun p : V ⟶ induced hS W => descHom_indUnit hS W' M (e p.f) fun i =>
      rightMate_whiskerRight_bent (N := N) (hS.mem i) _ _ (hs _ (hS.mem i)) p.f
        (p.comm _ (hS.mem i))
    exact hom_ext (e.injective ((h₁ p).symm.trans ((congrArg (descHom hS W' M) h).trans (h₁ q))))
  · have he : rightMate V.1 N (indObj S (duals S) W) (indObj S (duals S) W')
        (e.symm (descHom hS W' M Φ)) = descHom hS W' M Φ := e.apply_symm_apply _
    refine ⟨⟨e.symm (descHom hS W' M Φ), fun U hU => ?_⟩, ?_⟩
    · refine whiskerRight_comp_of_rightMate (N := N) (I := indObj S (duals S) W)
        (I' := indObj S (duals S) W') hU ((induced hS W).2.β U hU) (indHom hS W' U (Uᘁ : C) hU)
        (hs U hU) _ ?_
      rw [he]
      exact descHom_comm hS W' M Φ U (Uᘁ : C) hU
    · exact (congrArg (indUnit hS W' ≫ ·) he).trans (indUnit_descHom hS W' M Φ)

end TensorCat.Grading.GCentre

end
