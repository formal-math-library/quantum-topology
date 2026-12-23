/-
The action on the forms of the tensor power, and the relations of the closed surface.
-/
import Canon.Lyubashenko.Proofs.MappingClass.Handles
import Canon.Lyubashenko.Proofs.MappingClass.TorusRelation
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The action on forms

The automorphisms of an object act on its morphisms to the unit by the inverse in front. Up to
scalars, the twists along the handles of the tensor power of `F` then satisfy all the relations of
handle twists on a closed surface.

## Main definitions

* `Lyubashenko.MappingClass.coactHom`, `Lyubashenko.MappingClass.projAction`: the action.

## Main results

* `Lyubashenko.MappingClass.projHandles_isClosedHandleTwists`: the relations.
-/

universe w v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

section Action

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Automorphisms acting on morphisms by the inverse in front. -/
def coactHom (X Z : C) : (End X)ˣ →* ((X ⟶ Z) ≃ₗ[k] (X ⟶ Z)) where
  toFun x := Linear.homCongr k (isoOfUnit x) (Iso.refl Z)
  map_one' := LinearEquiv.ext fun f => by simp [Linear.homCongr_apply, isoOfUnit, End.asHom]
  map_mul' x y := LinearEquiv.ext fun f => by
    simp [Linear.homCongr_apply, isoOfUnit, End.asHom]

/-- The action up to scalars. -/
def projAction (X Z : C) :
    (End X)ˣ →* ((X ⟶ Z) ≃ₗ[k] (X ⟶ Z)) ⧸ Subgroup.center ((X ⟶ Z) ≃ₗ[k] (X ⟶ Z)) :=
  (QuotientGroup.mk' _).comp (coactHom k X Z)

/-- The action of an isomorphism. -/
theorem projAction_unitOfIso {X Z : C} (A : X ≅ X) :
    projAction k X Z (unitOfIso A) = QuotientGroup.mk (Linear.homCongr k A (Iso.refl Z)) :=
  rfl

/-- Automorphisms that agree in front of every morphism act alike. -/
theorem coactHom_congr {X Z : C} {x y : (End X)ˣ}
    (h : ∀ f : X ⟶ Z, x.1.asHom ≫ f = y.1.asHom ≫ f) : coactHom k X Z x = coactHom k X Z y := by
  refine LinearEquiv.ext fun f => ?_
  show ((x⁻¹).1.asHom ≫ f) ≫ 𝟙 Z = ((y⁻¹).1.asHom ≫ f) ≫ 𝟙 Z
  have h' := h ((y⁻¹).1.asHom ≫ f)
  rw [← Category.assoc y.1.asHom, asHom_comp_inv, Category.id_comp] at h'
  conv_lhs => rw [← h', ← Category.assoc (x⁻¹).1.asHom, inv_asHom_comp, Category.id_comp]

/-- Automorphisms that differ by a scalar act alike up to scalars. -/
theorem projAction_congr {X Z : C} {x y : (End X)ˣ} {a : k}
    (h : x.1.asHom = a • y.1.asHom) : projAction k X Z x = projAction k X Z y := by
  refine (QuotientGroup.eq).2 ?_
  rw [← map_inv, ← map_mul, Subgroup.mem_center_iff]
  intro g
  have hz : ∀ f : X ⟶ Z, coactHom k X Z (x⁻¹ * y) f = a • f := fun f => by
    show ((x⁻¹ * y)⁻¹.1.asHom ≫ f) ≫ 𝟙 Z = a • f
    rw [mul_inv_rev, inv_inv, mul_asHom, Category.comp_id, h, Linear.smul_comp, asHom_comp_inv,
      Linear.smul_comp, Category.id_comp]
  refine LinearEquiv.ext fun f => ?_
  show g (coactHom k X Z (x⁻¹ * y) f) = coactHom k X Z (x⁻¹ * y) (g f)
  rw [hz, hz, map_smul]

end Action

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {θ : 𝟭 C ≅ 𝟭 C}

/-- In front of a form, the twist of a first strand and its object is that of the second. -/
theorem twist_form (hθ : IsRibbon θ) {W X : C} (f : W ⊗ (ᘁX : C) ⟶ 𝟙_ C) :
    (twistUnit θ W).1.asHom ▷ (ᘁX : C) ≫ f = W ◁ (twistUnit θ (ᘁX : C)).1.asHom ≫ f := by
  obtain ⟨g, hg⟩ : ∃ g : W ⟶ X, g ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X = f := by
    refine ⟨tensorRightHomEquiv W (ᘁX : C) X (𝟙_ C) f ≫ (λ_ X).hom, ?_⟩
    conv_rhs => rw [← (tensorRightHomEquiv W (ᘁX : C) X (𝟙_ C)).symm_apply_apply f]
    generalize tensorRightHomEquiv W (ᘁX : C) X (𝟙_ C) f = q
    simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
    monoidal
  obtain ⟨t, ht⟩ : ∃ t : ∀ X : C, X ⟶ X, t = fun X => θ.hom.app X := ⟨_, rfl⟩
  have hn : t W ≫ g = g ≫ t X := by subst ht; exact (θ.hom.naturality g).symm
  have hd : t X ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X = X ◁ t (ᘁX : C) ≫ ε_ (ᘁX : C) X := by
    subst ht; exact hθ.app_whiskerRight_comp_evaluation (ᘁX : C) X
  have hu : ∀ X : C, (twistUnit θ X).1.asHom = t X := fun X => by subst ht; rfl
  rw [hu, hu, ← hg, ← comp_whiskerRight_assoc, hn, comp_whiskerRight_assoc, hd,
    whisker_exchange_assoc]

section Closed

variable (H : HasStrandTwists θ i) (hθ : IsRibbon θ) {N : F ≅ F}
  (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L)

include hθ hN in
/-- The last prefix is the last meridian in front of a form. -/
theorem prefixTwist_form (U : C) (f : U ⊗ F ⟶ 𝟙_ C) :
    (prefixTwist H U).1.asHom ≫ f = (meridian N U).1.asHom ≫ f := by
  refine legMap_ext H.toIsLegFamily fun X => ?_
  have h1 := intertwines_prefixTwist H U X
  have h2 := intertwines_meridian' hN hθ H.toIsLegFamily U X
  unfold Intertwines at h1 h2
  rw [reassoc_of% h1, reassoc_of% h2, onLeft_val, onRight_val]
  exact twist_form hθ _

variable (hN' : ∀ L : C, i L ≫ N.inv = θ.inv.app L ▷ (ᘁL : C) ≫ i L) {m : F ⊗ F ⟶ F}
  (hm : IsLegMul i m)
  {e : F ⟶ 𝟙_ C} (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) {Λ : 𝟙_ C ⟶ F}
  (hΛ : IsTwoSidedIntegral m e Λ) (hd : Λ ≫ N.inv ≫ e = 𝟙 (𝟙_ C))
  {M : F ≅ F} (hM : M.hom = insert m (Λ ≫ N.inv))
  (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The twists along the handles, up to scalars. -/
noncomputable def projHandles (N M : F ≅ F) (g : ℕ) :
    HandleData (((leftPow F g ⟶ 𝟙_ C) ≃ₗ[k] (leftPow F g ⟶ 𝟙_ C)) ⧸
      Subgroup.center ((leftPow F g ⟶ 𝟙_ C) ≃ₗ[k] (leftPow F g ⟶ 𝟙_ C))) :=
  let φ := projAction k (leftPow F g) (𝟙_ C)
  let T := coendHandles H N M g
  ⟨fun j => φ (T.d j), fun j => φ (T.b j), fun j => φ (T.e j), fun j => φ (T.a j),
    fun j => φ (T.z j), fun j => φ (T.zL j), fun j => φ (T.s j), fun j => φ (T.γ j)⟩

variable {ω : F ⊗ F ⟶ 𝟙_ C} (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
  (hnd : IsNondegeneratePairing ω) {Δ : F ⟶ F ⊗ F} {γ : F ⟶ F} {c : k}
  (hΔ : ∀ X : C, i X ≫ Δ = coendComulLeg X ≫ (i X ⊗ₘ i X))
  (hγ : ∀ X : C, i X ≫ γ = dualCoendAntipodeTangle X ≫ i (ᘁX : C))
  (hdp : Λ ≫ N.hom ≫ e = c • 𝟙 (𝟙_ C))

include hθ hN hm hN' he hΛ hd hM hω hnd hΔ hγ hdp in
/-- **The handle twists of the coend satisfy the relations of a closed surface.** -/
theorem projHandles_isClosedHandleTwists {g : ℕ} (hg : 1 ≤ g) :
    (projHandles H k N M g).IsClosedHandleTwists g := by
  refine ⟨coendHandles_isHandleTwists H hN hθ hN' hm he hΛ hd hM g
    (projAction k (leftPow F g) (𝟙_ C)) _ rfl fun {j} hj hj' => ?_, ?_, ?_⟩
  · refine projAction_congr k (a := c * c) ?_
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    induction g, hj' using Nat.le_induction with
    | base =>
      simp only [coendHandles, tower_self, meridianAt, boundaryAt]
      have h : (onRight (leftPow F n) F (unitOfIso N) * onRight (leftPow F n) F (unitOfIso M)) ^ 6 =
          onRight (leftPow F n) F ((unitOfIso N * unitOfIso M) ^ 6) := by rw [map_pow, map_mul]
      refine (congrArg (fun z : (End (leftPow F n ⊗ F))ˣ => z.1.asHom) h).trans ?_
      rw [onRight_val, torus_relation H hθ hω hm hN hN' he hΛ hd hM k hΔ hγ hnd hdp,
        MonoidalLinear.whiskerLeft_smul]
      rfl
    | succ p hp ih =>
      simp only [coendHandles] at ih ⊢
      rw [tower_succ _ (by omega), tower_succ _ (by omega), tower_succ _ (by omega)]
      have h : (onLeft (leftPow F p) F (tower (meridianAt N) (n + 1) p) *
          onLeft (leftPow F p) F (tower (meridianAt M) (n + 1) p)) ^ 6 = onLeft (leftPow F p) F
            ((tower (meridianAt N) (n + 1) p * tower (meridianAt M) (n + 1) p) ^ 6) := by
        rw [map_pow, map_mul]
      refine (congrArg (fun z : (End (leftPow F p ⊗ F))ˣ => z.1.asHom) h).trans ?_
      rw [onLeft_val, ih (by omega), MonoidalLinear.smul_whiskerRight]
      rfl
  · refine congrArg (QuotientGroup.mk' _) (coactHom_congr k fun f => ?_)
    obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    simp only [coendHandles, tower_self, meridianAt, prefixAt]
    exact prefixTwist_form H hθ hN (leftPow F n) f
  · refine (congrArg (QuotientGroup.mk' _) (coactHom_congr k (y := 1) fun f => ?_)).trans ?_
    · simp only [coendHandles, tower_self]
      obtain ⟨t, ht⟩ : ∃ t : 𝟙_ C ⟶ 𝟙_ C, t = θ.hom.app (𝟙_ C) := ⟨_, rfl⟩
      have h1 : t = 𝟙 _ := ht.trans hθ.1.app_tensorUnit
      have hn : (twistUnit θ (leftPow F g)).1.asHom ≫ f = f ≫ t := by
        subst ht; exact (θ.hom.naturality f).symm
      rw [hn, h1]
      simp [End.asHom]
    · rw [map_one, map_one]

end Closed

end Lyubashenko.MappingClass
