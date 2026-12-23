/-
The S-transformation, the twist and the loop along a leg.
-/
import Canon.Lyubashenko.Proofs.MappingClass.Adjoint
import Canon.Lyubashenko.Proofs.MappingClass.SegmentBraids

/-!
# The S-transformation and the twist

With `μ` the insertion of the integral twisted back and `N` the twist of `F`, `μ` is
invertible, `N μ N` is a multiple of the inverse of the S-transformation, and the S-transformation
conjugates `N` to `μ`.

## Main results

* `Lyubashenko.MappingClass.exists_loopIso`: `μ` is invertible, with the S-transformation.
* `Lyubashenko.MappingClass.leftContract_eq`: the S-transformation is its own transpose.
-/

universe w v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C}
  {m : F ⊗ F ⟶ F} {N : F ≅ F} {e : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  (H : HasStrandTwists θ i) (hθ : IsRibbon θ)
  (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y) (hm : IsLegMul i m)
  (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)
  (hN' : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L)
  (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) (hΛ : IsTwoSidedIntegral m e Λ)
  (hd : Λ ≫ N.inv ≫ e = 𝟙 (𝟙_ C))

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {Δ : F ⟶ F ⊗ F} {γ : F ⟶ F} {c : k}
  (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
  (hγ : ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C))
  (hnd : IsNondegeneratePairing ω) (hc : c ≠ 0)
  (hdp : Λ ≫ N.hom ≫ e = c • 𝟙 (𝟙_ C))

include k H hθ hω hm hN hN' he hΛ hd hΔ hγ hnd hc hdp in
/-- **The loop is invertible**, and the S-transformation is a multiple of the inverse of
`N μ N`, its own transpose, and conjugates the twist to the loop. -/
theorem exists_loopIso :
    ∃ M : F ≅ F, M.hom = insert m (Λ ≫ N.inv) ∧
      ((ρ_ F).inv ≫ F ◁ (Λ ≫ Δ) ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) =
        c • (N.inv ≫ M.inv ≫ N.inv) ∧
      (N.inv ≫ M.inv ≫ N.inv) ▷ F ≫ ω = F ◁ (N.inv ≫ M.inv ≫ N.inv) ≫ ω ∧
      M.hom ≫ N.inv ≫ M.inv ≫ N.inv = (N.inv ≫ M.inv ≫ N.inv) ≫ N.hom := by
  obtain ⟨μ, hμ⟩ : ∃ μ : F ⟶ F, μ = insert m (Λ ≫ N.inv) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : F ⟶ F, S = (ρ_ F).inv ≫ F ◁ (Λ ≫ Δ) ≫ (α_ F F F).inv ≫ ω ▷ F ≫
    (λ_ F).hom := ⟨_, rfl⟩
  have hA : μ ▷ F ≫ ω = F ◁ N.hom ≫ ω :=
    hμ ▸ insert_whiskerRight_pairing H.toIsLegFamily hθ hω hm hN hN' he hΛ hd hΔ
  have hA' : F ◁ μ ≫ ω = N.hom ▷ F ≫ ω :=
    hμ ▸ whiskerLeft_insert_pairing hθ hω hm hN hN' he hΛ hd H
  have hb : N.hom ≫ μ ≫ N.hom = μ ≫ N.hom ≫ μ :=
    hμ ▸ twist_braid_insert H hθ hN hN' hm he hΛ hd
  have hB : F ◁ (S ≫ N.hom) ≫ ω = c • ((N.inv ⊗ₘ N.inv) ≫ ω) := by
    rw [hS, H.pairing_contract_integral hθ hω hm hΔ he hγ hN hN' hΛ.2, hdp]
    simp
  have hJ : F ◁ (N.hom ≫ S ≫ N.hom) ≫ ω = c • (N.inv ▷ F ≫ ω) := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hB, Linear.comp_smul,
      MonoidalCategory.tensorHom_def', Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hJμ : (N.hom ≫ S ≫ N.hom) ≫ μ = c • 𝟙 F := by
    refine hnd.hom_ext_right ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hA', whisker_exchange_assoc, hJ,
      Linear.comp_smul, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
      Linear.smul_comp, Category.id_comp]
  have hmono : Mono μ := ⟨fun a b hab => by
    rw [← cancel_mono N.hom]
    refine (cancel_mono N.hom).2 (hnd.hom_ext ?_)
    have h1 := congrArg (fun x => x ▷ F ≫ ω) hab
    simp only [comp_whiskerRight, Category.assoc, hA] at h1
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc] at h1
    exact (cancel_epi (_ ◁ N.hom)).1 h1⟩
  obtain ⟨J, hJdef⟩ : ∃ J : F ⟶ F, J = c⁻¹ • (N.hom ≫ S ≫ N.hom) := ⟨_, rfl⟩
  have hJ1 : J ≫ μ = 𝟙 F := by
    rw [hJdef, Linear.smul_comp, hJμ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hJ2 : μ ≫ J = 𝟙 F := by
    rw [← cancel_mono μ, Category.assoc, hJ1, Category.comp_id, Category.id_comp]
  let M : F ≅ F := ⟨μ, J, hJ2, hJ1⟩
  have hSM : S = c • (N.inv ≫ M.inv ≫ N.inv) := by
    show S = c • (N.inv ≫ J ≫ N.inv)
    rw [hJdef]
    simp [smul_smul, hc]
  have hM : M.inv ≫ N.inv ≫ M.inv = N.inv ≫ M.inv ≫ N.inv := by
    rw [← cancel_epi (N ≪≫ M ≪≫ N).hom, Iso.trans_hom, Iso.trans_hom]
    conv_lhs => rw [show N.hom ≫ M.hom ≫ N.hom = M.hom ≫ N.hom ≫ M.hom from hb]
    simp
  have hl : M.inv ▷ F ≫ ω = F ◁ N.inv ≫ ω := by
    rw [← cancel_epi (F ◁ N.hom), ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
      whisker_exchange_assoc, ← hA, ← comp_whiskerRight_assoc,
      show M.inv ≫ μ = 𝟙 F from M.inv_hom_id]
    simp
  have hr : N.inv ▷ F ≫ ω = F ◁ M.inv ≫ ω := by
    rw [← cancel_epi (N.hom ▷ F), ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      ← whisker_exchange_assoc, ← hA', ← MonoidalCategory.whiskerLeft_comp_assoc,
      show M.inv ≫ μ = 𝟙 F from M.inv_hom_id]
    simp
  refine ⟨M, hμ, hS ▸ hSM, ?_, ?_⟩
  · calc (N.inv ≫ M.inv ≫ N.inv) ▷ F ≫ ω
        = F ◁ M.inv ≫ (N.inv ≫ M.inv) ▷ F ≫ ω := by
          simp only [comp_whiskerRight, Category.assoc, hr, ← whisker_exchange_assoc]
      _ = F ◁ M.inv ≫ F ◁ N.inv ≫ F ◁ M.inv ≫ ω := by
          rw [comp_whiskerRight, Category.assoc, hl, ← whisker_exchange_assoc, hr]
      _ = _ := by rw [← hM]; simp
  · rw [← hM]; simp [reassoc_of% hM]

include k hnd in
omit [BraidedCategory C] in
/-- The contraction on the other side of a self-transposed S-transformation is the same. -/
theorem leftContract_eq {S' : F ⟶ F}
    (hS : ((ρ_ F).inv ≫ F ◁ (Λ ≫ Δ) ≫ (α_ F F F).inv ≫ ω ▷ F ≫ (λ_ F).hom) = c • S')
    (hsym : S' ▷ F ≫ ω = F ◁ S' ≫ ω) :
    (λ_ F).inv ≫ (Λ ≫ Δ) ▷ F ≫ (α_ F F F).hom ≫ F ◁ ω ≫ (ρ_ F).hom = c • S' := by
  refine hnd.hom_ext_right ?_
  have h : F ◁ (c • S') ≫ ω = (c • S') ▷ F ≫ ω := by
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.smul_comp, hsym]
  rw [h, ← hS]
  calc _ = 𝟙 _ ⊗≫ (F ◁ (Λ ≫ Δ)) ▷ F ⊗≫ ((F ⊗ F) ◁ ω ≫ ω ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Lyubashenko.MappingClass
