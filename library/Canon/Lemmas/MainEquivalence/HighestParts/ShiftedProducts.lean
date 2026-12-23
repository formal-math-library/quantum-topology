import Canon.Lemmas.MainEquivalence.HighestParts.ChangedProducts
import Canon.Lemmas.MainEquivalence.HighestParts.SummedTensorators

/-!
# Products of representations that depend on a degree

Let products of representations depend on a degree. If there are automorphisms of all
representations after which they are the ordinary ones for the degrees in a subgroup `Λ`, then there
are automorphisms of all representations after which they are the ordinary ones up to scalars for
all degrees, if the second factor is irreducible and the first one is a product of irreducible
representations, or if the first factor is irreducible and of degree in `Λ`.

For this multiply a representation with an irreducible one such that the sum of their degrees lies
in `Λ`.

## Main results

* `MainEquivalence.ShiftedProducts.exists_products`
-/

universe u

open CategoryTheory MonoidalCategory FDComod
open scoped TensorProduct

namespace MainEquivalence.ShiftedProducts

attribute [local instance] nontrivial_irreducible

variable {k A : Type u} [Field k] [CommRing A] [Bialgebra k A]
  [TensorCat.IsSemisimple (FDComod k A)]

/-- Representations are sums of irreducible ones. -/
theorem exists_sum_simple (V : FDComod k A) : ∃ (n : ℕ) (p : Fin n → {S : FDComod k A // Simple S})
    (i : ∀ j, (p j).1 ⟶ V) (r : ∀ j, V ⟶ (p j).1), ∑ j, r j ≫ i j = 𝟙 V :=
  have ⟨n, S, i, r, hS, h⟩ := SatakeTheory.exists_simple_sum V
  ⟨n, fun j => ⟨S j, hS j⟩, i, r, h⟩

/-- Representations that are not zero contain irreducible ones. -/
theorem exists_simple_hom (V : FDComod k A) [Nontrivial V] :
    ∃ (S : FDComod k A) (_ : Simple S) (f : S ⟶ V), f ≠ 0 :=
  SatakeTheory.exists_simple_hom_ne_zero fun h => toLinearMap_hom_ne_zero (Iso.refl V)
    (congrArg Hom.toLinearMap ((Limits.IsZero.iff_id_eq_zero V).1 h))

variable {Γ : Type*} [AddCommGroup Γ] {deg : Γ → ObjectProperty (FDComod k A)}
  (E : ShiftedProducts deg) {κ : Γ → ∀ V : FDComod k A, V ≅ V}
  (hn : ∀ (b : Γ) {V W : FDComod k A} (f : V ⟶ W), f ≫ (κ b W).hom = (κ b V).hom ≫ f)

include hn in
/-- Products with a second factor that are scalars for irreducible first ones. -/
theorem exists_changed_eq_whiskerRight (b : Γ) {Y W : FDComod k A}
    (h : ∀ (S : FDComod k A) [Simple S] (f : S ⟶ Y), f ≠ 0 →
      ∃ c : k, (E.changed κ b S W).hom = c • 𝟙 (S ⊗ W)) :
    ∃ n : Y ⟶ Y, (E.changed κ b Y W).hom = n ▷ W := by
  obtain ⟨m, p, i, r, hY⟩ := exists_sum_simple Y
  have key (j : Fin m) : ∃ c : k, i j ▷ W ≫ (E.changed κ b Y W).hom = c • i j ▷ W := by
    by_cases hi : i j = 0
    · exact ⟨0, by simp [hi]⟩
    have := (p j).2
    obtain ⟨c, hc⟩ := h _ (i j) hi
    have h₁ := E.changed_natural hn b (i j) (𝟙 W)
    rw [tensorHom_id, hc, Linear.smul_comp, Category.id_comp] at h₁
    exact ⟨c, h₁⟩
  choose c hc using key
  refine ⟨∑ j, c j • r j ≫ i j, ?_⟩
  rw [← Category.id_comp (E.changed κ b Y W).hom, ← id_whiskerRight, ← hY]
  simp [sum_whiskerRight, Preadditive.sum_comp, hc]

include hn in
/-- Products with a first factor that are scalars for irreducible second ones, after a map of the
first factor. -/
theorem exists_changed_eq_comp_whiskerLeft (b : Γ) {Y W : FDComod k A} (u : Y ⟶ Y)
    (h : ∀ (S : FDComod k A) [Simple S], ∃ c : k, (E.changed κ b Y S).hom = c • u ▷ S) :
    ∃ n : W ⟶ W, (E.changed κ b Y W).hom = u ▷ W ≫ Y ◁ n := by
  obtain ⟨m, p, i, r, hW⟩ := exists_sum_simple W
  have key (j : Fin m) : ∃ c : k, Y ◁ i j ≫ (E.changed κ b Y W).hom = c • u ▷ _ ≫ Y ◁ i j := by
    have := (p j).2
    obtain ⟨c, hc⟩ := h (p j).1
    have h₁ := E.changed_natural hn b (𝟙 Y) (i j)
    rw [id_tensorHom, hc, Linear.smul_comp] at h₁
    exact ⟨c, h₁⟩
  choose c hc using key
  refine ⟨∑ j, c j • r j ≫ i j, ?_⟩
  rw [← Category.id_comp (E.changed κ b Y W).hom, ← MonoidalCategory.whiskerLeft_id, ← hW]
  simp [whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum, hc, whisker_exchange_assoc]

variable [IsAlgClosed k] [CharZero k] [IsDomain A]
  (hdeg : ∀ {v w V W}, deg v V → deg w W → deg (v + w) (V ⊗ W))
  (hex : ∀ (S : FDComod k A) [Simple S], ∃! x, deg x S)

section Factors

variable (h₁ : ∀ b (V W : FDComod k A) [Simple V] [Simple W], ∃ r : k,
  (E.changed κ b V W).hom = r • 𝟙 (V ⊗ W))

include hn h₁ in
/-- One more factor. -/
theorem exists_changed_eq_smul_tensor {y : Γ} {Y W : FDComod k A} [Nontrivial Y] [Simple W]
    (hY : deg y Y) (h : ∀ b (S : FDComod k A) [Simple S], ∃ r : k,
      (E.changed κ b Y S).hom = r • (κ b Y).hom ▷ S) (b : Γ) (S : FDComod k A) [Simple S] :
    ∃ r : k, (E.changed κ b (Y ⊗ W) S).hom = r • (κ b (Y ⊗ W)).hom ▷ S := by
  obtain ⟨n, hn₁⟩ := E.exists_changed_eq_whiskerRight hn b (Y := Y ⊗ W) (W := S)
    fun T _ _ _ => h₁ b T S
  obtain ⟨m, hm⟩ := E.exists_changed_eq_comp_whiskerLeft hn b (W := W ⊗ S) (κ b Y).hom (h b)
  have h₂ := E.changed_assoc hn b hY W S
  rw [hn₁, hm] at h₂
  have key : ((κ b Y).inv ▷ W ≫ n ≫ (E.iso b Y W).hom) ▷ S ≫ (α_ Y W S).hom =
      (α_ Y W S).hom ≫ Y ◁ (m ≫ (E.iso (b + y) W S).hom) := by
    rw [comp_whiskerRight, comp_whiskerRight, h₂]
    simp
  have hm' : IsIso m := isIso_of_isIso_whiskerLeft (S := Y) <| by
    have h₃ : Y ◁ m = (κ b Y).inv ▷ (W ⊗ S) ≫ (E.changed κ b Y (W ⊗ S)).hom := by simp [hm]
    rw [h₃]
    infer_instance
  obtain ⟨f, hf⟩ := exists_eq_rTensor_of_tmul
    (X := Hom.toLinearMap ((κ b Y).inv ▷ W ≫ n ≫ (E.iso b Y W).hom))
    (Y := Hom.toLinearMap (m ≫ (E.iso (b + y) W S).hom)) fun y₀ w₀ s₀ =>
      LinearMap.congr_fun (congrArg Hom.toLinearMap key) ((y₀ ⊗ₜ w₀) ⊗ₜ s₀)
  obtain ⟨g, hg⟩ := exists_eq_smul_id_of_eq_map (m ≫ (E.iso (b + y) W S).hom) hf
  have h₄ : (κ b Y).inv ▷ W ≫ n ≫ (E.iso b Y W).hom = g • 𝟙 (Y ⊗ W) :=
    eq_of_whiskerRight_eq (S := S) (by
      rw [← cancel_mono (α_ Y W S).hom, key, hg]
      simp [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight])
  obtain ⟨c, hc⟩ := h b W
  have hc' : c ≠ 0 := fun h₀ => toLinearMap_hom_ne_zero (E.changed κ b Y W)
    (by rw [hc, h₀, zero_smul, toLinearMap_zero])
  refine ⟨c⁻¹ * g, ?_⟩
  rw [hn₁, ← MonoidalLinear.smul_whiskerRight]
  congr 1
  rw [mul_smul, eq_inv_smul_iff₀ hc', ← cancel_mono ((κ b Y).hom ▷ W), Linear.smul_comp,
    ← Linear.comp_smul, ← hc, Linear.smul_comp, ← hn, ← Linear.smul_comp]
  dsimp only [changed, Iso.trans_hom]
  rw [← Category.assoc]
  congr 1
  rw [← cancel_epi ((κ b Y).inv ▷ W), h₄]
  simp

include hn hdeg hex h₁ in
/-- Products of any number of irreducible factors. -/
theorem exists_changed_eq_smul_tensorHom : ∃ P : ObjectProperty (FDComod k A),
    (∀ V [Simple V], P V) ∧ (∀ Y W [Simple W], P Y → P (Y ⊗ W)) ∧ ∀ Y, P Y → ∃ y, deg y Y ∧
      ∀ b (W : FDComod k A) [Simple W], ∃ r : k, r ≠ 0 ∧
        (E.changed κ b Y W).hom = r • ((κ b Y).hom ⊗ₘ (κ (b + y) W).hom) := by
  refine ⟨fun Y => Nontrivial Y ∧ (∃ y, deg y Y) ∧ ∀ b (S : FDComod k A) [Simple S], ∃ r : k,
    (E.changed κ b Y S).hom = r • (κ b Y).hom ▷ S,
      fun V _ => ⟨inferInstance, (hex V).exists, fun b S _ => ?_⟩, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := h₁ b V S
    obtain ⟨c, hc, hc'⟩ := exists_hom_eq_smul_id (κ b V)
    exact ⟨r * c⁻¹, by rw [hr, hc', MonoidalLinear.smul_whiskerRight, id_whiskerRight, smul_smul,
      inv_mul_cancel_right₀ hc]⟩
  · rintro Y W _ ⟨hY, ⟨y, hy⟩, h⟩
    obtain ⟨w, hw, -⟩ := hex W
    exact ⟨inferInstance, ⟨y + w, hdeg hy hw⟩, E.exists_changed_eq_smul_tensor hn h₁ hy h⟩
  · rintro Y ⟨hY, ⟨y, hy⟩, h⟩
    refine ⟨y, hy, fun b W _ => ?_⟩
    obtain ⟨r, hr⟩ := h b W
    obtain ⟨c, hc, hc'⟩ := exists_hom_eq_smul_id (κ (b + y) W)
    have hr' : r ≠ 0 := fun h₀ => toLinearMap_hom_ne_zero (E.changed κ b Y W)
      (by rw [hr, h₀, zero_smul, toLinearMap_zero])
    exact ⟨r * c⁻¹, mul_ne_zero hr' (inv_ne_zero hc), by rw [hr, hc',
      MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_id, Linear.comp_smul, Category.comp_id, smul_smul,
      inv_mul_cancel_right₀ hc]⟩

end Factors

variable (hsub : ∀ {x X S} [Simple S] (f : S ⟶ X), f ≠ 0 → deg x X → deg x S) {Λ : AddSubgroup Γ}

section Complements

variable (hκ : ∀ (b : Γ) {x y X Y}, deg x X → deg y Y → x ∈ Λ → y ∈ Λ →
  (E.changed κ b X Y).hom = (κ b X).hom ⊗ₘ (κ (b + x) Y).hom)

include hn hdeg hex hsub hκ in
/-- An automorphism of all representations that takes the products with the first factors `Z` to the
ordinary ones. -/
theorem exists_iso_changed_eq_whiskerLeft (b : Γ) (z : Γ ⧸ Λ → Γ) (Z : Γ ⧸ Λ → FDComod k A)
    (hZ : ∀ {x : Γ} {S} [Simple S], deg x S → Simple (Z x) ∧ deg (z x) (Z x) ∧ z x + x ∈ Λ) :
    ∃ a : 𝟭 (FDComod k A) ≅ 𝟭 _, ∀ {x : Γ} {X}, deg x X →
      (E.changed κ (b - z x) (Z x) X).hom = Z x ◁ a.hom.app X := by
  have key (S : {S : FDComod k A // Simple S}) : ∃ r : kˣ, ∀ x, deg x S.1 →
      (E.changed κ (b - z x) (Z x) S.1).hom = r • 𝟙 (Z x ⊗ S.1) := by
    have := S.2
    obtain ⟨x, hx, hx'⟩ := hex S.1
    obtain ⟨_, hz, hzx⟩ := hZ hx
    obtain ⟨r, hr⟩ := E.exists_changed_eq_smul hn hdeg hκ hsub (b - z x) hz hx hzx
    have hr' : r ≠ 0 := fun h => toLinearMap_hom_ne_zero (E.changed κ (b - z x) (Z x) S.1)
      (by rw [hr, h, zero_smul, toLinearMap_zero])
    exact ⟨.mk0 r hr', fun y hy => hx' y hy ▸ hr⟩
  choose r hr using key
  have hf {S T : {S : FDComod k A // Simple S}} (f : S.1 ⟶ T.1) (hf : f ≠ 0) : r S = r T := by
    have := S.2
    have := T.2
    obtain ⟨x, hx, -⟩ := hex T.1
    have h := E.changed_natural hn (b - z x) (𝟙 (Z x)) f
    rw [hr S x (hsub f hf hx), hr T x hx] at h
    have := (hZ hx).1
    obtain ⟨z₀, hz₀⟩ := exists_ne (0 : Z x)
    obtain ⟨s, hs⟩ : ∃ s, Hom.toLinearMap f s ≠ 0 := by
      by_contra! h₀
      exact hf (hom_ext (LinearMap.ext h₀))
    have h' := LinearMap.congr_fun (congrArg Hom.toLinearMap h) (z₀ ⊗ₜ s)
    exact Units.ext (smul_left_injective k (SatakeTheory.tmul_ne_zero (k := k) hz₀ hs) h'.symm)
  obtain ⟨a, ha⟩ := Functor.exists_iso_of_sums exists_sum_simple (F := 𝟭 (FDComod k A))
    (G := 𝟭 _) (fun S => (⟨r S • 𝟙 S.1, (r S)⁻¹ • 𝟙 S.1, by simp [Units.smul_def], by
      simp [Units.smul_def]⟩ : S.1 ≅ S.1)) fun {S T} f => by
        by_cases h : f = 0
        · simp [h]
        · simp [hf f h, Units.smul_def]
  refine ⟨a, fun {x X} hX => ?_⟩
  refine Functor.hom_ext_of_sums exists_sum_simple (F := tensorLeft (Z x)) fun S f => ?_
  by_cases h : f = 0
  · simp [h]
  have := S.2
  have h₁ := E.changed_natural hn (b - z x) (𝟙 (Z x)) f
  have h₂ : f ≫ a.hom.app X = a.hom.app S.1 ≫ f := a.hom.naturality f
  rw [id_tensorHom, hr S x (hsub f h hX)] at h₁
  change Z x ◁ f ≫ _ = Z x ◁ f ≫ _
  rw [h₁, ← MonoidalCategory.whiskerLeft_comp, h₂, ha]
  simp [Units.smul_def]

include hn hdeg hex hsub hκ in
/-- Products of two irreducible factors and products with an irreducible factor of degree in
`Λ`. -/
theorem exists_changed (hcomp : ∀ {x S} [Simple S], deg x S →
    ∃ (z : Γ) (Z : FDComod k A), Simple Z ∧ deg z Z ∧ z + x ∈ Λ) :
    ∃ a : Γ → (𝟭 (FDComod k A) ≅ 𝟭 _), (∀ b (V W : FDComod k A) [Simple V] [Simple W], ∃ r : k,
      (E.iso b V W).hom ≫ (a b).hom.app (V ⊗ W) = r • 𝟙 (V ⊗ W)) ∧
    ∀ (b w : Γ) {c : Γ} {C : FDComod k A} [Simple C], deg c C → c ∈ Λ →
      ∃ r : k, r ≠ 0 ∧ ∀ {W}, deg w W →
        (E.iso b C W).hom ≫ (a b).hom.app (C ⊗ W) = r • C ◁ (a (b + c)).hom.app W := by
  -- factors of the opposite degrees
  obtain ⟨z, Z, hZ⟩ : ∃ (z : Γ ⧸ Λ → Γ) (Z : Γ ⧸ Λ → FDComod k A),
      ∀ {x : Γ} {S : FDComod k A} [Simple S], deg x S →
        Simple (Z x) ∧ deg (z x) (Z x) ∧ z x + x ∈ Λ := by
    have key (q : Γ ⧸ Λ) : ∃ (z : Γ) (Z : FDComod k A), ∀ (x : Γ) (S : FDComod k A) [Simple S],
        deg x S → (x : Γ ⧸ Λ) = q → Simple Z ∧ deg z Z ∧ z + x ∈ Λ := by
      by_cases h : ∃ (x : Γ) (S : FDComod k A), Simple S ∧ deg x S ∧ (x : Γ ⧸ Λ) = q
      · obtain ⟨x, S, _, hS, rfl⟩ := h
        obtain ⟨z, Z, hZ, hz, hzx⟩ := hcomp hS
        refine ⟨z, Z, fun y T _ _ hy => ⟨hZ, hz, ?_⟩⟩
        have h := Λ.add_mem hzx (QuotientAddGroup.eq.1 hy.symm)
        rwa [add_assoc, add_neg_cancel_left] at h
      · exact ⟨0, 𝟙_ _, fun x S hS hx hxq => absurd ⟨x, S, hS, hx, hxq⟩ h⟩
    choose z Z h using key
    exact ⟨z, Z, fun {x S} _ hS => h x x S hS rfl⟩
  choose a ha using (E.exists_iso_changed_eq_whiskerLeft hn hdeg hex hsub hκ · z Z hZ)
  refine ⟨a, fun b V W _ _ => ?_, fun b w {c C} _ hC hc => ?_⟩
  · obtain ⟨v, hv, -⟩ := hex V
    obtain ⟨w, hw, -⟩ := hex W
    obtain ⟨S, _, f, hf⟩ := exists_simple_hom (V ⊗ W : FDComod k A)
    obtain ⟨_, hz, hzx⟩ := hZ (hsub f hf (hdeg hv hw))
    obtain ⟨n, hN⟩ := E.exists_changed_eq_whiskerRight hn (b - z ↑(v + w))
      fun S _ f hf => E.exists_changed_eq_smul hn hdeg hκ hsub _ (hsub f hf (hdeg hz hv)) hw
        (by rwa [add_assoc])
    have h₁ := E.changed_assoc hn (b - z ↑(v + w)) hz V W
    rw [sub_add_cancel, ha b (hdeg hv hw), hN] at h₁
    have key : (n ≫ (E.iso (b - z ↑(v + w)) (Z ↑(v + w)) V).hom) ▷ W ≫ (α_ _ _ _).hom =
        (α_ _ _ _).hom ≫ Z ↑(v + w) ◁ ((a b).hom.app (V ⊗ W) ≫ (E.iso b V W).hom) := by
      rw [comp_whiskerRight, h₁]
      simp
    obtain ⟨g, hg⟩ := exists_eq_rTensor_of_tmul (X := Hom.toLinearMap
      (n ≫ (E.iso (b - z ↑(v + w)) (Z ↑(v + w)) V).hom)) (Y := Hom.toLinearMap
        ((a b).hom.app (V ⊗ W) ≫ (E.iso b V W).hom)) fun z₀ v₀ w₀ =>
          LinearMap.congr_fun (congrArg Hom.toLinearMap key) ((z₀ ⊗ₜ v₀) ⊗ₜ w₀)
    have : IsIso ((a b).hom.app (V ⊗ W) ≫ (E.iso b V W).hom) := inferInstance
    obtain ⟨r, hr⟩ := exists_eq_smul_id_of_eq_map (A := V) (B := W)
      ((a b).hom.app (V ⊗ W) ≫ (E.iso b V W).hom) hg
    exact ⟨r, ((a b).hom.naturality (E.iso b V W).hom).trans hr⟩
  · by_cases h : ∃ (S : FDComod k A) (_ : Simple S), deg w S
    · obtain ⟨S, _, hS⟩ := h
      obtain ⟨_, hz, hzw⟩ := hZ hS
      obtain ⟨r, hr⟩ := E.exists_changed_insert hn hdeg hκ (b - z w) hC hc hz hS hzw
      have hcw : ((c + w : Γ) : Γ ⧸ Λ) = w := QuotientAddGroup.eq.2 (by simpa using hc)
      have key {W : FDComod k A} (hW : deg w W) : (E.iso b C W).hom ≫ (a b).hom.app (C ⊗ W) =
          r • C ◁ (a (b + c)).hom.app W := by
        have h₁ := ha b (hdeg hC hW)
        have h₂ := ha (b + c) hW
        rw [hcw] at h₁
        have h₃ := hr hW
        rw [h₁, sub_add_cancel, sub_add_eq_add_sub, h₂] at h₃
        obtain ⟨z₀, hz₀⟩ := exists_ne (0 : Z w)
        obtain ⟨φ, hφ⟩ : ∃ φ : Z w →ₗ[k] k, φ z₀ = 1 := Module.Projective.exists_dual_eq_one k hz₀
        refine ((a b).hom.naturality (E.iso b C W).hom).trans
          (hom_ext (TensorProduct.ext' fun c₀ w₀ => ?_))
        let K : Z w ⊗[k] (C ⊗[k] W) →ₗ[k] C ⊗[k] W :=
          (TensorProduct.lid k (C ⊗[k] W)).toLinearMap ∘ₗ φ.rTensor (C ⊗[k] W)
        have hK (x : C ⊗[k] W) : K (z₀ ⊗ₜ x) = x := by simp [K, hφ]
        exact (hK _).symm.trans ((congrArg K (h₃ c₀ (z₀ ⊗ₜ w₀))).trans
          ((map_smul K r _).trans (congrArg (r • ·) (hK _))))
      refine ⟨r, fun h₀ => toLinearMap_hom_ne_zero (E.iso b C S ≪≫ (a b).app (C ⊗ S)) ?_, key⟩
      have h₁ := key hS
      rw [h₀, zero_smul] at h₁
      exact congrArg Hom.toLinearMap h₁
    · refine ⟨1, one_ne_zero, fun {W} hW => ?_⟩
      have hW' : Subsingleton W := by
        by_contra h'
        have := not_subsingleton_iff_nontrivial.1 h'
        obtain ⟨S, _, f, hf⟩ := exists_simple_hom W
        exact h ⟨S, ‹_›, hsub f hf hW⟩
      refine hom_ext (TensorProduct.ext' fun c₀ w₀ => ?_)
      rw [Subsingleton.elim w₀ 0, TensorProduct.tmul_zero, map_zero, map_zero]

end Complements

include hdeg hex hsub in
/-- **Products that depend on a degree are the ordinary ones** up to scalars and automorphisms of
all representations, if they are for the degrees in a subgroup `Λ`. -/
theorem exists_products (hcomp : ∀ {x S} [Simple S], deg x S →
      ∃ (z : Γ) (Z : FDComod k A), Simple Z ∧ deg z Z ∧ z + x ∈ Λ)
    {κ : Γ → (𝟭 (FDComod k A) ≅ 𝟭 _)} (hκ : ∀ (b : Γ) {x y V W}, deg x V → deg y W → x ∈ Λ →
      y ∈ Λ → (E.iso b V W).hom ≫ (κ b).hom.app (V ⊗ W) =
        (κ b).hom.app V ⊗ₘ (κ (b + x)).hom.app W) :
    ∃ (a : Γ → (𝟭 (FDComod k A) ≅ 𝟭 _)) (P : ObjectProperty (FDComod k A)),
      (∀ V [Simple V], P V) ∧ (∀ Y W [Simple W], P Y → P (Y ⊗ W)) ∧
      (∀ Y, P Y → ∃ y, deg y Y ∧ ∀ b (W : FDComod k A) [Simple W], ∃ r : k, r ≠ 0 ∧
        (E.iso b Y W).hom ≫ (a b).hom.app (Y ⊗ W) =
          r • ((a b).hom.app Y ⊗ₘ (a (b + y)).hom.app W)) ∧
      ∀ (b w : Γ) {c : Γ} {C : FDComod k A} [Simple C], deg c C → c ∈ Λ →
        ∃ r : k, r ≠ 0 ∧ ∀ {W}, deg w W → (E.iso b C W).hom ≫ (a b).hom.app (C ⊗ W) =
          r • ((a b).hom.app C ⊗ₘ (a (b + c)).hom.app W) := by
  obtain ⟨a, h₁, h₂⟩ := E.exists_changed (κ := fun b V => (κ b).app V)
    (fun b _ _ f => (κ b).hom.naturality f) hdeg hex hsub hκ hcomp
  obtain ⟨P, hP₁, hP₂, hP₃⟩ := E.exists_changed_eq_smul_tensorHom (κ := fun b V => (a b).app V)
    (fun b _ _ f => (a b).hom.naturality f) hdeg hex h₁
  refine ⟨a, P, hP₁, hP₂, hP₃, fun b w {c C} _ hC hc => ?_⟩
  obtain ⟨r, hr, h⟩ := h₂ b w hC hc
  obtain ⟨d, hd', hd⟩ := exists_hom_eq_smul_id (V := C) ((a b).app C)
  refine ⟨r * d⁻¹, mul_ne_zero hr (inv_ne_zero hd'), fun {W} hW => (h hW).trans ?_⟩
  have h₃ (f : W ⟶ W) : (d • 𝟙 C) ⊗ₘ f = d • C ◁ f := by
    rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
      Linear.smul_comp, Category.id_comp]
  refine Eq.trans ?_ (congrArg (fun f : C ⟶ C => (r * d⁻¹) • (f ⊗ₘ (a (b + c)).hom.app W)) hd.symm)
  exact (((congrArg (_ • ·) (h₃ _)).trans (smul_smul _ _ _)).trans
    (congrArg (· • _) (inv_mul_cancel_right₀ hd' r))).symm

end MainEquivalence.ShiftedProducts
