/-
The twists along the handles on the forms of the power nested to the right.
-/
import Canon.Lyubashenko.Proofs.MappingClass.Nesting

/-!
# Twists along the handles on the right-nested power

The relations of a closed surface pass from the forms of the left-nested power to those of the
right-nested one, where the meridians and the loops act in single factors.

## Main results

* `Lyubashenko.MappingClass.exists_nestedHandles`: the twists and their relations.
-/

universe w v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

section Congr

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- What acts alike on the forms of the left-nested power does so on those of the right-nested
one. -/
theorem atFactorHom_congr {F : C} {g : ℕ} {x y : (End (leftPow F g))ˣ}
    (h : projAction k (leftPow F g) (𝟙_ C) x = projAction k (leftPow F g) (𝟙_ C) y) :
    atFactorHom k F g x = atFactorHom k F g y := by
  obtain ⟨z, rfl⟩ : ∃ z, y = x * z := ⟨x⁻¹ * y, (mul_inv_cancel_left x y).symm⟩
  rw [map_mul, left_eq_mul] at h
  rw [map_mul, left_eq_mul]
  refine (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_center_iff.2 fun a => ?_)
  obtain ⟨e, he⟩ : ∃ e, e = Linear.homCongr k (nestingIso F g).symm (Iso.refl (𝟙_ C)) := ⟨_, rfl⟩
  have hc := Subgroup.mem_center_iff.1 ((QuotientGroup.eq_one_iff _).1 h)
    (e.trans (a.trans e.symm))
  refine LinearEquiv.ext fun f => ?_
  have hf := LinearEquiv.congr_fun hc (e.symm f)
  have hz : ∀ p, coactHom k (BraidRep.tensorPow F g) (𝟙_ C) (carry (nestingIso F g).symm z) p =
      e (coactHom k (leftPow F g) (𝟙_ C) z (e.symm p)) := fun p => by
    subst he
    simp [coactHom, isoOfUnit, carry, Linear.homCongr_apply, Linear.homCongr_symm_apply,
      Iso.conj_apply, End.asHom]
  show a (coactHom k _ _ (carry (nestingIso F g).symm z) f) =
    coactHom k _ _ (carry (nestingIso F g).symm z) (a f)
  rw [hz, hz]
  simpa using congrArg e hf

end Congr

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {θ : 𝟭 C ≅ 𝟭 C}
  (H : HasStrandTwists θ i) (hθ : IsRibbon θ) {N : F ≅ F}
  (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)
  (hN' : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L) {m : F ⊗ F ⟶ F}
  (hm : IsLegMul i m)
  {e : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) {Λ : 𝟙_ C ⟶ F}
  (hΛ : IsTwoSidedIntegral m e Λ) (hd : Λ ≫ N.inv ≫ e = 𝟙 (𝟙_ C))
  {M : F ≅ F} (hM : M.hom = insert m (Λ ≫ N.inv))
  (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]
  {ω : F ⊗ F ⟶ 𝟙_ C} (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
  (hnd : IsNondegeneratePairing ω) {Δ : F ⟶ F ⊗ F} {γ : F ⟶ F} {c : k}
  (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
  (hγ : ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C))
  (hdp : Λ ≫ N.hom ≫ e = c • 𝟙 (𝟙_ C))

include H hθ hN hm hN' he hΛ hd hM hω hnd hΔ hγ hdp in
/-- **The twists along the handles on the right-nested power.** -/
theorem exists_nestedHandles {g : ℕ} (hg : 1 ≤ g) :
    ∃ T : HandleData (((BraidRep.tensorPow F g ⟶ 𝟙_ C) ≃ₗ[k] (BraidRep.tensorPow F g ⟶ 𝟙_ C)) ⧸
      Subgroup.center
        ((BraidRep.tensorPow F g ⟶ 𝟙_ C) ≃ₗ[k] (BraidRep.tensorPow F g ⟶ 𝟙_ C))),
      T.IsClosedHandleTwists g ∧ ∀ j : Fin g,
        T.d (j + 1) =
          QuotientGroup.mk (Linear.homCongr k (BraidRep.atFactor N g j) (Iso.refl (𝟙_ C))) ∧
        T.b (j + 1) =
          QuotientGroup.mk (Linear.homCongr k (BraidRep.atFactor M g j) (Iso.refl (𝟙_ C))) := by
  have h := projHandles_isClosedHandleTwists H hθ hN hN' hm he hΛ hd hM k hω hnd hΔ hγ hdp hg
  let D := coendHandles H N M g
  let φ := atFactorHom k F g
  refine ⟨⟨fun j => φ (D.d j), fun j => φ (D.b j), fun j => φ (D.e j), fun j => φ (D.a j),
    fun j => φ (D.z j), fun j => φ (D.zL j), fun j => φ (D.s j), fun j => φ (D.γ j)⟩,
    ⟨coendHandles_isHandleTwists H hN hθ hN' hm he hΛ hd hM g φ _ rfl
      fun {j} hj hj' => atFactorHom_congr k ?_,
    atFactorHom_congr k h.e_last, (atFactorHom_congr k (y := 1) ?_).trans (map_one φ)⟩,
    fun j => ⟨atFactorHom_meridian N k j, atFactorHom_meridian M k j⟩⟩
  · rw [map_pow, map_mul]
    exact h.pow_six hj hj'
  · exact h.z_last.trans (map_one _).symm

end Lyubashenko.MappingClass
