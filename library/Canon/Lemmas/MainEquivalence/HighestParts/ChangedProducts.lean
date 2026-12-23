import Canon.Lemmas.MainEquivalence.HighestParts.TensorFactors
import Canon.Lemmas.SatakeTheory.Unique.SimpleScalars
import Canon.MainEquivalence.ShiftedProducts

/-!
# Products of irreducible representations that depend on a degree

Let products of representations depend on a degree. If there are automorphisms of all
representations after which they are the ordinary ones for the degrees in a subgroup `Λ`, then after
these automorphisms the product of two irreducible representations is a scalar, as soon as the sum
of their degrees lies in `Λ`.

The proof compares the ways to multiply two copies of both representations.

## Main definitions and results

* `MainEquivalence.ShiftedProducts.changed`: the products after the automorphisms.
* `MainEquivalence.ShiftedProducts.exists_changed_eq_smul`: they are scalars.
-/

universe u

open CategoryTheory MonoidalCategory FDComod
open scoped TensorProduct

namespace MainEquivalence.ShiftedProducts

attribute [local instance] nontrivial_irreducible

variable {k A : Type u} [Field k] [CommRing A] [Bialgebra k A] {Γ : Type*} [AddCommGroup Γ]
  {deg : Γ → ObjectProperty (FDComod k A)} (E : ShiftedProducts deg)
  (κ : Γ → ∀ V : FDComod k A, V ≅ V)

/-- The products, changed by automorphisms of all representations. -/
def changed (b : Γ) (V W : FDComod k A) : V ⊗ W ≅ V ⊗ W := E.iso b V W ≪≫ κ b (V ⊗ W)

variable {κ} (hn : ∀ (b : Γ) {V W : FDComod k A} (f : V ⟶ W), f ≫ (κ b W).hom = (κ b V).hom ≫ f)

include hn in
/-- They are natural. -/
theorem changed_natural (b : Γ) {V V' W W' : FDComod k A} (f : V ⟶ V') (g : W ⟶ W') :
    (f ⊗ₘ g) ≫ (E.changed κ b V' W').hom = (E.changed κ b V W).hom ≫ (f ⊗ₘ g) := by
  dsimp [changed]
  rw [← Category.assoc, E.natural, Category.assoc, hn, Category.assoc]

include hn in
/-- The products of three factors. -/
theorem changed_assoc (b : Γ) {v : Γ} {V : FDComod k A} (hV : deg v V) (W W' : FDComod k A) :
    (E.changed κ b (V ⊗ W) W').hom ≫ (E.iso b V W).hom ▷ W' = (α_ V W W').hom ≫
      (E.changed κ b V (W ⊗ W')).hom ≫ V ◁ (E.iso (b + v) W W').hom ≫ (α_ V W W').inv := by
  have h := hn b (V ◁ (E.iso (b + v) W W').hom ≫ (α_ V W W').inv)
  dsimp [changed]
  rw [Category.assoc, ← hn, ← Category.assoc, E.assoc b hV]
  simp only [Category.assoc] at h ⊢
  rw [h]

/-- A factor between two others. -/
theorem insert_apply (C V W : FDComod k A) (c : C) (x : V ⊗[k] W) :
    Hom.toLinearMap ((α_ C V W).inv ≫ (β_ C V).hom ▷ W ≫ (α_ V C W).hom) (c ⊗ₜ x) =
      (TensorProduct.mk k C W c).lTensor V x := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul v w => rfl

variable (hdeg : ∀ {v w V W}, deg v V → deg w W → deg (v + w) (V ⊗ W)) {Λ : AddSubgroup Γ}
  (hκ : ∀ (b : Γ) {x y X Y}, deg x X → deg y Y → x ∈ Λ → y ∈ Λ →
    (E.changed κ b X Y).hom = (κ b X).hom ⊗ₘ (κ (b + x) Y).hom) [IsAlgClosed k]

include hκ in
/-- The first factor is irreducible. -/
theorem exists_changed_left (b : Γ) {c : Γ} {C : FDComod k A} [Simple C] (hC : deg c C)
    (hc : c ∈ Λ) : ∃ r : k, ∀ {x X}, deg x X → x ∈ Λ →
      (E.changed κ b C X).hom = r • C ◁ (κ (b + c) X).hom := by
  obtain ⟨r, hr⟩ := exists_eq_smul_id (κ b C).hom
  refine ⟨r, fun hX hx => (hκ b hC hX hc hx).trans ?_⟩
  rw [hr, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Linear.smul_comp, Category.id_comp]

variable [CharZero k] [IsDomain A]

include hn hκ hdeg in
/-- **Representations of degree in `Λ` pass the irreducible ones by a scalar.** -/
theorem exists_exchange (b : Γ) {c v w : Γ} {C V W : FDComod k A} [Simple C] [Simple V]
    [Nontrivial W] (hC : deg c C) (hc : c ∈ Λ) (hV : deg v V) (hW : deg w W) (hvw : v + w ∈ Λ) :
    ∃ r : k, (E.iso b C V).inv ≫ (β_ C V).hom ≫ (E.iso b V C).hom = r • (β_ C V).hom := by
  -- the products of three factors
  have h₁ := E.changed_assoc hn b hC V W
  have h₂ := E.changed_assoc hn b hV C W
  have h₃ := E.changed_assoc hn b hV W C
  obtain ⟨r₁, hr₁⟩ := E.exists_changed_left hκ b hC hc
  replace hr₁ := hr₁ (hdeg hV hW) hvw
  obtain ⟨r₂, hr₂⟩ : ∃ r : k, (E.changed κ b (V ⊗ W) C).hom = r • (κ b (V ⊗ W)).hom ▷ C := by
    obtain ⟨r, hr⟩ := exists_eq_smul_id (κ (b + (v + w)) C).hom
    refine ⟨r, (hκ b (hdeg hV hW) hC hvw hc).trans ?_⟩
    rw [hr, MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_id, Linear.comp_smul, Category.comp_id]
  have hr₂' : r₂ ≠ 0 := fun h => toLinearMap_hom_ne_zero (E.changed κ b (V ⊗ W) C)
    (by rw [hr₂, h, zero_smul, toLinearMap_zero])
  have key : C ◁ (r₁ • (E.changed κ (b + c) V W).hom) ≫ (α_ C V W).inv ≫
      ((E.iso b C V).inv ≫ (β_ C V).hom ≫ (E.iso b V C).hom) ▷ W =
      (β_ C (V ⊗ W)).hom ≫ (r₂ • (E.changed κ b V W).hom) ▷ C ≫ (α_ V W C).hom ≫
        V ◁ ((E.iso (b + v) W C).inv ≫ (β_ W C).hom ≫ (E.iso (b + v) C W).hom) ≫
          (α_ V C W).inv := by
    have h₄ : C ◁ (r₁ • (E.changed κ (b + c) V W).hom) =
        (α_ C V W).inv ≫ (E.changed κ b (C ⊗ V) W).hom ≫ (E.iso b C V).hom ▷ W ≫
          (α_ C V W).hom := by
      rw [← Category.assoc (E.changed κ b (C ⊗ V) W).hom, h₁, hr₁]
      simp [changed, hn]
    have h₅ : (r₂ • (E.changed κ b V W).hom) ▷ C = (α_ V W C).hom ≫
        (E.changed κ b V (W ⊗ C)).hom ≫ V ◁ (E.iso (b + v) W C).hom ≫ (α_ V W C).inv := by
      rw [← h₃, hr₂]
      simp [changed, hn]
    have h₆ : (β_ C V).hom ▷ W ≫ (α_ V C W).hom =
        (α_ C V W).hom ≫ (β_ C (V ⊗ W)).hom ≫ (α_ V W C).hom ≫ V ◁ (β_ W C).hom :=
      hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
    have h₇ := E.changed_natural hn b (β_ C V).hom (𝟙 W)
    have h₈ := E.changed_natural hn b (𝟙 V) (β_ W C).hom
    rw [tensorHom_id] at h₇
    rw [id_tensorHom] at h₈
    rw [h₄, h₅]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, hom_inv_whiskerRight_assoc,
      whiskerLeft_hom_inv_assoc]
    rw [← reassoc_of% h₇, h₂, ← reassoc_of% h₈, reassoc_of% h₆, Iso.inv_hom_id_assoc]
  let Y : V ⊗[k] W ≃ₗ[k] V ⊗[k] W := (LinearEquiv.ofBijective (Hom.toLinearMap
    (E.changed κ b V W).hom) ((isIso_iff_bijective_toLinearMap _).1 inferInstance)).trans
      (.smulOfNeZero k _ r₂ hr₂')
  obtain ⟨f, g, hfg⟩ := exists_eq_tmul_of_exchange (Y := Y) (s := Hom.toLinearMap
    ((E.iso b C V).inv ≫ (β_ C V).hom ≫ (E.iso b V C).hom)) (s' := Hom.toLinearMap
      ((E.iso (b + v) W C).inv ≫ (β_ W C).hom ≫ (E.iso (b + v) C W).hom))
        (X := Hom.toLinearMap (r₁ • (E.changed κ (b + c) V W).hom)) (toLinearMap_hom_ne_zero
          ((E.iso (b + v) W C).symm ≪≫ β_ W C ≪≫ E.iso (b + v) C W)) fun v w c =>
          LinearMap.congr_fun (congrArg Hom.toLinearMap key) (c ⊗ₜ (v ⊗ₜ w))
  obtain ⟨r, hr⟩ := exists_eq_smul_id_of_eq_map (A := C) (B := V)
    (((E.iso b C V).inv ≫ (β_ C V).hom ≫ (E.iso b V C).hom) ≫ (β_ V C).hom) (f := g)
      (g := f.toLinearMap) (TensorProduct.ext' fun c v =>
        congrArg (TensorProduct.comm k V C) (hfg c v))
  refine ⟨r, ?_⟩
  have h := congrArg (· ≫ (β_ C V).hom) hr
  simpa using h

include hn hκ hdeg in
/-- The products of an irreducible representation of degree in `Λ` with two others, between them. -/
theorem exists_changed_insert (b : Γ) {c v w : Γ} {C V S : FDComod k A} [Simple C] [Simple V]
    [Nontrivial S] (hC : deg c C) (hc : c ∈ Λ) (hV : deg v V) (hS : deg w S) (hvw : v + w ∈ Λ) :
    ∃ r : k, ∀ {W}, deg w W → ∀ (c₀ : C) (x : V ⊗[k] W), Hom.toLinearMap
      ((E.changed κ b V (C ⊗ W)).hom ≫ V ◁ (E.iso (b + v) C W).hom)
        ((TensorProduct.mk k C W c₀).lTensor V x) = r • (TensorProduct.mk k C W c₀).lTensor V
          (Hom.toLinearMap (E.changed κ (b + c) V W).hom x) := by
  obtain ⟨r, hr⟩ := E.exists_exchange hn hdeg hκ b hC hc hV hS hvw
  obtain ⟨r₁, hr₁⟩ := E.exists_changed_left hκ b hC hc
  refine ⟨r * r₁, fun {W} hW c₀ x => ?_⟩
  replace hr₁ := hr₁ (hdeg hV hW) hvw
  have h₁ := E.changed_assoc hn b hC V W
  have h₂ := E.changed_assoc hn b hV C W
  have h₃ := E.changed_natural hn b (β_ C V).hom (𝟙 W)
  rw [tensorHom_id] at h₃
  have key : ((α_ C V W).inv ≫ (β_ C V).hom ▷ W ≫ (α_ V C W).hom) ≫
      (E.changed κ b V (C ⊗ W)).hom ≫ V ◁ (E.iso (b + v) C W).hom =
        (r * r₁) • C ◁ (E.changed κ (b + c) V W).hom ≫
          (α_ C V W).inv ≫ (β_ C V).hom ▷ W ≫ (α_ V C W).hom := by
    have h₄ : (β_ C V).hom ≫ (E.iso b V C).hom = r • (E.iso b C V).hom ≫ (β_ C V).hom := by
      rw [← Linear.comp_smul, ← hr, Iso.hom_inv_id_assoc]
    have h₅ : (α_ V C W).hom ≫ (E.changed κ b V (C ⊗ W)).hom ≫ V ◁ (E.iso (b + v) C W).hom =
        (E.changed κ b (V ⊗ C) W).hom ≫ (E.iso b V C).hom ▷ W ≫ (α_ V C W).hom := by
      rw [reassoc_of% h₂, Iso.inv_hom_id, Category.comp_id]
    simp only [Category.assoc]
    rw [h₅, reassoc_of% h₃, ← comp_whiskerRight_assoc, h₄, MonoidalLinear.smul_whiskerRight,
      comp_whiskerRight]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
    rw [reassoc_of% h₁, hr₁]
    simp [changed, hn, smul_smul]
  have h := LinearMap.congr_fun (congrArg Hom.toLinearMap key) (c₀ ⊗ₜ x)
  rw [← insert_apply, ← insert_apply]
  exact h

variable [TensorCat.IsSemisimple (FDComod k A)]
  (hsub : ∀ {x X S} [Simple S] (f : S ⟶ X), f ≠ 0 → deg x X → deg x S)

include hn hκ hdeg hsub in
/-- The products of any representation of degree in `Λ` with two others, between them. -/
theorem exists_changed_insert_map (b : Γ) {c v w : Γ} {C V W : FDComod k A} [Simple V]
    [Nontrivial W] (hC : deg c C) (hc : c ∈ Λ) (hV : deg v V) (hW : deg w W) (hvw : v + w ∈ Λ) :
    ∃ n : C →ₗ[k] C, ∀ (c₀ : C) (x : V ⊗[k] W), Hom.toLinearMap ((E.changed κ b V (C ⊗ W)).hom ≫
      V ◁ (E.iso (b + v) C W).hom) ((TensorProduct.mk k C W c₀).lTensor V x) =
        (TensorProduct.mk k C W (n c₀)).lTensor V
          (Hom.toLinearMap (E.changed κ (b + c) V W).hom x) := by
  obtain ⟨m, S, f, g, hS, hgf⟩ := SatakeTheory.exists_simple_sum C
  let Φ : C →ₗ[k] V ⊗[k] W →ₗ[k] V ⊗[k] (C ⊗[k] W) :=
    LinearMap.lTensorHom V ∘ₗ TensorProduct.mk k C W
  let F : V ⊗[k] (C ⊗[k] W) →ₗ[k] V ⊗[k] (C ⊗[k] W) := Hom.toLinearMap
    ((E.changed κ b V (C ⊗ W)).hom ≫ V ◁ (E.iso (b + v) C W).hom)
  let X : V ⊗[k] W →ₗ[k] V ⊗[k] W := Hom.toLinearMap (E.changed κ (b + c) V W).hom
  have key (j : Fin m) : ∃ r : k, ∀ (c₀ : S j) (x : V ⊗[k] W),
      F (Φ (Hom.toLinearMap (f j) c₀) x) = r • Φ (Hom.toLinearMap (f j) c₀) (X x) := by
    have := hS j
    by_cases hf : f j = 0
    · exact ⟨0, fun c₀ x => by simp [hf]⟩
    obtain ⟨r, hr⟩ := E.exists_changed_insert hn hdeg hκ b (hsub (f j) hf hC) hc hV hW hvw
    have h₁ := E.changed_natural hn b (𝟙 V) (f j ▷ W)
    have h₂ := E.natural (b + v) (f j) (𝟙 W)
    rw [id_tensorHom] at h₁
    rw [tensorHom_id] at h₂
    have h₃ : V ◁ f j ▷ W ≫ (E.changed κ b V (C ⊗ W)).hom ≫ V ◁ (E.iso (b + v) C W).hom =
        ((E.changed κ b V (S j ⊗ W)).hom ≫ V ◁ (E.iso (b + v) (S j) W).hom) ≫ V ◁ f j ▷ W := by
      rw [reassoc_of% h₁, ← MonoidalCategory.whiskerLeft_comp, h₂, Category.assoc,
        MonoidalCategory.whiskerLeft_comp]
    have h₄ (c₀ : S j) (x : V ⊗[k] W) : Hom.toLinearMap (V ◁ f j ▷ W)
        ((TensorProduct.mk k (S j) W c₀).lTensor V x) = Φ (Hom.toLinearMap (f j) c₀) x := by
      induction x with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul v w => rfl
    refine ⟨r, fun c₀ x => ?_⟩
    rw [← h₄, ← h₄, ← map_smul, ← hr hW]
    exact LinearMap.congr_fun (congrArg Hom.toLinearMap h₃) _
  choose r hr using key
  refine ⟨∑ j, r j • Hom.toLinearMap (f j) ∘ₗ Hom.toLinearMap (g j), fun c₀ x =>
    show F (Φ c₀ x) = Φ _ (X x) from ?_⟩
  have h := LinearMap.congr_fun (congrArg Hom.toLinearMap hgf) c₀
  rw [toLinearMap_sum, LinearMap.sum_apply] at h
  conv_lhs => rw [show c₀ = _ from h.symm]
  simp [hr]

include hn hκ hdeg hsub in
/-- **The products of two irreducible representations whose degrees add up to one in `Λ`** are the
ordinary ones up to a scalar. -/
theorem exists_changed_eq_smul (b : Γ) {v w : Γ} {V W : FDComod k A} [Simple V] [Simple W]
    (hV : deg v V) (hW : deg w W) (hvw : v + w ∈ Λ) :
    ∃ r : k, (E.changed κ b V W).hom = r • 𝟙 (V ⊗ W) := by
  obtain ⟨n, hn'⟩ := E.exists_changed_insert_map hn hdeg hκ hsub b
    (add_comm w v ▸ hdeg hW hV : deg (v + w) (W ⊗ V)) hvw hV hW hvw
  have h₁ := E.changed_assoc hn b hV W (V ⊗ W)
  have h₂ := E.assoc (b + v) hW V W
  have h₃ := hκ b (hdeg hV hW) (hdeg hV hW) hvw hvw
  have key : ((E.changed κ b V W).hom ⊗ₘ (E.changed κ (b + (v + w)) V W).hom) ≫
      (α_ V W (V ⊗ W)).hom = (α_ V W (V ⊗ W)).hom ≫ V ◁ (α_ W V W).inv ≫
        ((E.changed κ b V ((W ⊗ V) ⊗ W)).hom ≫ V ◁ (E.iso (b + v) (W ⊗ V) W).hom) ≫
          V ◁ ((E.iso (b + v) W V).hom ▷ W ≫ (α_ W V W).hom) := by
    have h₅ := E.changed_natural hn b (𝟙 V) (α_ W V W).hom
    rw [id_tensorHom] at h₅
    have h₆ : V ◁ (E.iso (b + v) (W ⊗ V) W).hom ≫
        V ◁ ((E.iso (b + v) W V).hom ▷ W ≫ (α_ W V W).hom) = V ◁ (α_ W V W).hom ≫
          V ◁ (E.iso (b + v) W (V ⊗ W)).hom ≫ V ◁ W ◁ (E.iso (b + (v + w)) V W).hom := by
      simp only [← MonoidalCategory.whiskerLeft_comp]
      rw [reassoc_of% h₂, Iso.inv_hom_id, Category.comp_id, add_assoc]
    have h₇ : (α_ V W (V ⊗ W)).hom ≫ (E.changed κ b V (W ⊗ V ⊗ W)).hom ≫
        V ◁ (E.iso (b + v) W (V ⊗ W)).hom = (E.changed κ b (V ⊗ W) (V ⊗ W)).hom ≫
          (E.iso b V W).hom ▷ (V ⊗ W) ≫ (α_ V W (V ⊗ W)).hom := by
      rw [reassoc_of% h₁, Iso.inv_hom_id, Category.comp_id]
    rw [Category.assoc, h₆, ← reassoc_of% h₅, whiskerLeft_inv_hom_assoc, reassoc_of% h₇, h₃,
      ← associator_naturality_right, ← MonoidalCategory.tensorHom_def_assoc,
      tensorHom_comp_tensorHom_assoc, ← hn, ← hn]
    rfl
  have h₄ (y : W ⊗[k] V) (x : V ⊗[k] W) : Hom.toLinearMap (V ◁ ((E.iso (b + v) W V).hom ▷ W ≫
      (α_ W V W).hom)) ((TensorProduct.mk k (W ⊗[k] V) W y).lTensor V x) =
        ((TensorProduct.assoc k W V W).toLinearMap ∘ₗ TensorProduct.mk k (W ⊗[k] V) W
          (Hom.toLinearMap (E.iso (b + v) W V).hom y)).lTensor V x := by
    induction x with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v w => rfl
  obtain ⟨f, g, hfg⟩ := exists_eq_map_of_tmul (X := Hom.toLinearMap (E.changed κ b V W).hom)
    (Y := Hom.toLinearMap (E.changed κ (b + (v + w)) V W).hom)
    (Y' := Hom.toLinearMap (E.changed κ (b + (v + w)) V W).hom)
    (X' := Hom.toLinearMap (E.iso (b + v) W V).hom ∘ₗ n) (toLinearMap_hom_ne_zero _)
    fun v₁ w₁ v₂ w₂ => (LinearMap.congr_fun (congrArg Hom.toLinearMap key)
      ((v₁ ⊗ₜ w₁) ⊗ₜ (v₂ ⊗ₜ w₂))).trans
        ((congrArg _ (hn' (w₁ ⊗ₜ v₂) (v₁ ⊗ₜ w₂))).trans (h₄ _ _))
  exact exists_eq_smul_id_of_eq_map _ hfg

end MainEquivalence.ShiftedProducts
