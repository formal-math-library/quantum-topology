import Canon.Lemmas.MainEquivalence.HighestParts.TwistedParts
import Canon.MainEquivalence.ShiftedProducts

/-!
# Shifted products and a line

Products of representations that depend on a degree are compared for two degrees that differ by the
degree of a line. The products with the line are automorphisms of the other factor, so the line can
be moved past the two factors of a product. The products for the two degrees agree up to the
automorphisms obtained.

## Main results

* `FDComod.full_tensorRight_characterObj`: maps between products with a line.
* `MainEquivalence.ShiftedProducts.exists_shift`: products for successive degrees.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory FDComod HopfAlgebra
open scoped TensorProduct

namespace FDComod

variable {k A : Type u} [Field k] [CommRing A] [Bialgebra k A] {g : A} (hg : IsGroupLikeElem k g)

/-- A map is determined by its product with a line. -/
theorem faithful_tensorRight_characterObj : (tensorRight (characterObj g hg)).Faithful :=
  ⟨fun {_ W} _ _ h => hom_ext (LinearMap.ext fun v => (TensorProduct.rid k W).symm.injective
    (LinearMap.congr_fun (congrArg Hom.toLinearMap h) (v ⊗ₜ[k] (1 : k))))⟩

/-- **Maps between products with a line** come from maps between the other factors. -/
theorem full_tensorRight_characterObj (hg' : Function.Injective (· * g)) :
    (tensorRight (characterObj g hg)).Full := ⟨fun {V W} f => by
  let e (V : FDComod k A) : (corestrict (mulCharacter hg)).obj V ≅ V ⊗ characterObj g hg :=
    corestrictMulCharacterIso V hg
  have := LanglandsSatake.full_corestrict (mulCharacter hg) hg'
  obtain ⟨f', hf'⟩ := (corestrict (mulCharacter hg)).map_surjective ((e V).hom ≫ f ≫ (e W).inv)
  rw [← Category.assoc, Iso.eq_comp_inv] at hf'
  exact ⟨f', (cancel_epi (e V).hom).1 (Eq.trans (hom_ext (LinearMap.ext fun _ => rfl)) hf')⟩⟩

end FDComod

namespace MainEquivalence

/-- Natural automorphisms of the products with an object come from automorphisms of the other
factors if maps do. -/
theorem exists_whiskerRight_eq {C : Type*} [Category* C] [MonoidalCategory C] {U : C}
    [(tensorRight U).Full] [(tensorRight U).Faithful] (e : ∀ V : C, V ⊗ U ≅ V ⊗ U)
    (he : ∀ {V W : C} (f : V ⟶ W), f ▷ U ≫ (e W).hom = (e V).hom ≫ f ▷ U) :
    ∃ a : ∀ V : C, V ≅ V, (∀ {V W : C} (f : V ⟶ W), f ≫ (a W).hom = (a V).hom ≫ f) ∧
      ∀ V, (a V).hom ▷ U = (e V).hom := by
  have h (V : C) : (tensorRight U).preimage (e V).hom ▷ U = (e V).hom :=
    (tensorRight U).map_preimage _
  exact ⟨fun V => (tensorRight U).preimageIso (e V), fun f =>
    (tensorRight U).map_injective (by simpa [h] using he f), h⟩

variable {k A H : Type u} [Field k] [CommRing A] [Bialgebra k A] [CommRing H] [HopfAlgebra k H]
  {i : A →ₐc[k] H} {g : A} {ζ : A →ₐc[k] AddMonoidAlgebra k ℤ}

/-- **Shifted products at `n` and at `n + 1`** agree up to automorphisms if there is a line of
degree one. -/
theorem ShiftedProducts.exists_shift
    (E : ShiftedProducts fun (x : ℤ) (V : FDComod k A) => weightSpace ζ V x = ⊤)
    (hi : Function.Injective i) (hg : IsGroupLikeElem k g)
    (hζ : ζ g = AddMonoidAlgebra.single 1 1) :
    ∃ r : ℤ → (𝟭 (FDComod k A) ≅ 𝟭 _), ∀ n x V W, weightSpace ζ V x = ⊤ →
      (E.iso n V W).hom ≫ (r n).hom.app (V ⊗ W) =
        ((r n).hom.app V ⊗ₘ (r (n + x)).hom.app W) ≫ (E.iso (n + 1) V W).hom := by
  let U := characterObj g hg
  have hU : weightSpace ζ U 1 = ⊤ :=
    Submodule.eq_top_iff'.2 fun v => mem_weightSpace.2 (congrArg (v ⊗ₜ[k] ·) hζ)
  have := full_tensorRight_characterObj hg fun x y h => hi
    ((hg.map i).isUnit.mul_left_injective (by simpa using congrArg i h))
  have := faithful_tensorRight_characterObj hg
  have hr (n : ℤ) (V) {W W'} (f : W ⟶ W') : V ◁ f ≫ (E.iso n V W').hom =
      (E.iso n V W).hom ≫ V ◁ f := by
    simpa using E.natural n (𝟙 V) f
  have hl (n : ℤ) (V) {W W'} (f : W ⟶ W') : f ▷ V ≫ (E.iso n W' V).hom =
      (E.iso n W V).hom ≫ f ▷ V := by
    simpa using E.natural n f (𝟙 V)
  choose c hc hc' using fun n => exists_whiskerRight_eq (fun V => E.iso n V U) (hl n U)
  choose a ha ha' using fun n => exists_whiskerRight_eq (U := U)
    (fun V => (β_ U V).symm ≪≫ E.iso n U V ≪≫ β_ U V) fun f => by simp [reassoc_of% hr n U f]
  have ha' (n : ℤ) (V) : U ◁ (a n V).hom = (E.iso n U V).hom := by
    rw [← cancel_mono (β_ U V).hom, BraidedCategory.braiding_naturality_right, ha']
    simp
  let a₁ (n : ℤ) : 𝟭 (FDComod k A) ≅ 𝟭 _ := NatIso.ofComponents (a n) fun f => ha n f
  let c₁ (n : ℤ) : 𝟭 (FDComod k A) ≅ 𝟭 _ := NatIso.ofComponents (c n) fun f => hc n f
  refine ⟨fun n => c₁ n ≪≫ (a₁ n).symm, fun n x V W hV => ?_⟩
  let s := (α_ V U W).hom ≫ V ◁ (β_ U W).hom ≫ (α_ V W U).inv
  let l := (α_ V W U).hom ≫ (E.iso n V (W ⊗ U)).hom ≫ (α_ V W U).inv
  have hs : (β_ U V).hom ▷ W ≫ s = (α_ U V W).hom ≫ (β_ U (V ⊗ W)).hom := by
    simp [s]
  have h₁ : (E.iso n (V ⊗ U) W).hom ≫ s ≫ ((a n V).hom ▷ W) ▷ U =
      s ≫ ((a n (V ⊗ W)).hom ≫ (E.iso (n + 1) V W).hom) ▷ U := by
    have h := E.assoc n hU V W
    rw [← ha', ← ha'] at h
    rw [← cancel_epi ((β_ U V).hom ▷ W), reassoc_of% hl n W, reassoc_of% hs, reassoc_of% hs,
      ← BraidedCategory.braiding_naturality_right, ← BraidedCategory.braiding_naturality_right,
      ← associator_naturality_middle_assoc, reassoc_of% h]
    simp
  have h₂ : (E.iso n (V ⊗ U) W).hom ≫ s ≫ ((c n V).hom ▷ W) ▷ U =
      s ≫ l ≫ (V ◁ (a (n + x) W).hom) ▷ U := by
    have h := E.assoc n hV U W
    rw [← hc' n, ← ha'] at h
    have h' : ((c n V).hom ▷ U) ▷ W ≫ s = s ≫ ((c n V).hom ▷ W) ▷ U := by
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left, Category.assoc, Category.assoc]
    rw [← h', reassoc_of% h]
    simp only [s, l, Iso.inv_hom_id_assoc, Category.assoc, ← reassoc_of% hr,
      ← associator_inv_naturality_middle]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right,
      MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hr]
  have h₃ : ((c n (V ⊗ W)).hom ≫ (E.iso n V W).hom) ▷ U =
      l ≫ (V ◁ (c (n + x) W).hom) ▷ U := by
    have h := E.assoc n hV W U
    rw [← hc' n, ← hc' (n + x)] at h
    simp [l, h]
  have : IsIso s := by dsimp only [s]; infer_instance
  clear_value s l
  have h : (c n (V ⊗ W)).hom ≫ (E.iso n V W).hom ≫ ((a n V).hom ⊗ₘ (a (n + x) W).hom) =
      (a n (V ⊗ W)).hom ≫ (E.iso (n + 1) V W).hom ≫ ((c n V).hom ⊗ₘ (c (n + x) W).hom) := by
    rw [tensorHom_def', tensorHom_def']
    refine (tensorRight U).map_injective ((cancel_epi s).1 ?_)
    have h₄ : V ◁ (c (n + x) W).hom ≫ V ◁ (a (n + x) W).hom =
      V ◁ (a (n + x) W).hom ≫ V ◁ (c (n + x) W).hom := by
        simp only [← MonoidalCategory.whiskerLeft_comp, ha]
    have h₅ : (c n V).hom ▷ W ≫ V ◁ (c (n + x) W).hom ≫ (a n V).hom ▷ W =
      (a n V).hom ▷ W ≫ V ◁ (c (n + x) W).hom ≫ (c n V).hom ▷ W := by
        rw [whisker_exchange, whisker_exchange, ← comp_whiskerRight_assoc, ha,
          comp_whiskerRight_assoc]
    change s ≫ (_ ≫ _ ≫ _ ≫ _) ▷ U = s ≫ (_ ≫ _ ≫ _ ≫ _) ▷ U
    rw [← Category.assoc, comp_whiskerRight, h₃, Category.assoc, ← comp_whiskerRight,
      reassoc_of% h₄, comp_whiskerRight, ← reassoc_of% h₂, ← comp_whiskerRight, h₅,
      comp_whiskerRight, reassoc_of% h₁, ← comp_whiskerRight, Category.assoc]
  change _ ≫ (c n (V ⊗ W)).hom ≫ (a n (V ⊗ W)).inv =
    (((c n V).hom ≫ (a n V).inv) ⊗ₘ ((c (n + x) W).hom ≫ (a (n + x) W).inv)) ≫ _
  rw [← Category.assoc, Iso.comp_inv_eq, hc, ← cancel_mono ((a n V).hom ⊗ₘ (a (n + x) W).hom),
    Category.assoc, h, ha, E.natural]
  simp [tensorHom_comp_tensorHom]

end MainEquivalence
