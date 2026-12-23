/-
The regular bimodule category of a braided category, with the other braiding in the middle.
-/
import Canon.TensorCat.Picard.InducedBimodule
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The other choice of the middle associator

The middle associator of `TensorCat.braidedBimoduleCategory` exchanges `c` and `d` by the inverse
of `c_{c,d}`, and then `C` as a module category over itself is the regular bimodule category. The
braiding `c_{d,c}` gives a bimodule category too. It is the regular one exactly when `C` has a
twist: natural automorphisms `θ` with `θ_{x ⊗ y} = (θ_x ⊗ θ_y) ∘ c_{y,x} ∘ c_{x,y}`.

* `TensorCat.exists_comparison_braiding_iff`: the equivalence, for isomorphisms of the two right
  actions, the identity of the left module category `C` being the functor.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- With `c_{d,c}` in the middle associator the two bimodule categories on `C` are identified,
by isomorphisms `x ⊗ m ≅ m ⊗ x` between the right actions, exactly when `C` has a twist. -/
theorem exists_comparison_braiding_iff :
    (∃ e : ∀ m x : C, x ⊗ m ≅ m ⊗ x,
      (∀ {m m' x x' : C} (f : m ⟶ m') (g : x ⟶ x'),
        (g ⊗ₘ f) ≫ (e m' x').hom = (e m x).hom ≫ (f ⊗ₘ g)) ∧
      (∀ m x y : C, (e m (x ⊗ y)).hom ≫ (α_ m x y).inv =
        ((β_ x y).hom ▷ m ≫ (α_ y x m).hom) ≫ (e (x ⊗ m) y).hom ≫ (e m x).hom ▷ y) ∧
      (∀ c m d : C, ((α_ d c m).inv ≫ (β_ d c).hom ▷ m ≫ (α_ c d m).hom) ≫ c ◁ (e m d).hom =
        (e (c ⊗ m) d).hom ≫ (α_ c m d).hom) ∧
      ∀ m : C, (e m (𝟙_ C)).hom ≫ (ρ_ m).hom = (λ_ m).hom) ↔
    ∃ θ : ∀ x : C, x ≅ x, (∀ {x y : C} (f : x ⟶ y), f ≫ (θ y).hom = (θ x).hom ≫ f) ∧
      ∀ x y : C, (θ (x ⊗ y)).hom =
        (β_ x y).hom ≫ (β_ y x).hom ≫ ((θ x).hom ⊗ₘ (θ y).hom) := by
  constructor
  · rintro ⟨e, hn, ha, hm, -⟩
    let t (x : C) : x ≅ x := (ρ_ x).symm ≪≫ e (𝟙_ C) x ≪≫ λ_ x
    have ht (x : C) : (e (𝟙_ C) x).hom = (ρ_ x).hom ≫ (t x).hom ≫ (λ_ x).inv := by simp [t]
    refine ⟨t, fun {x y} f => ?_, fun x y => ?_⟩
    · have h := hn (𝟙 (𝟙_ C)) f
      rw [ht, ht, tensorHom_id, id_tensorHom, rightUnitor_naturality_assoc, Category.assoc,
        Category.assoc, ← leftUnitor_inv_naturality, cancel_epi] at h
      simpa using h =≫ (λ_ y).hom
    · have he (c d : C) : (e c d).hom = (β_ d c).hom ≫ c ◁ (t d).hom := by
        have h := hm c (𝟙_ C) d
        have h' := hn (ρ_ c).hom (𝟙 d)
        rw [id_tensorHom, tensorHom_id, ← triangle, ← reassoc_of% h, ht] at h'
        rw [← cancel_epi (d ◁ (ρ_ c).hom), h']
        simp
      have h := ha (𝟙_ C) x y
      rw [ht, he, he] at h
      rw [← cancel_epi (ρ_ (x ⊗ y)).hom, ← cancel_mono (λ_ (x ⊗ y)).inv,
        ← cancel_mono (α_ (𝟙_ C) x y).inv]
      simp only [Category.assoc] at h ⊢
      rw [h, tensorHom_def']
      simp
  · rintro ⟨θ, hn, hθ⟩
    have h1 : (θ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
      have h2 := hn (λ_ (𝟙_ C)).hom
      have h3 : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
        rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
      rw [hθ, h3, Category.id_comp, Category.id_comp, tensorHom_def, Category.assoc,
        leftUnitor_naturality, unitors_equal, rightUnitor_naturality_assoc, cancel_epi] at h2
      rw [← cancel_epi (θ (𝟙_ C)).hom, Category.comp_id, ← h2]
    refine ⟨fun m x => β_ x m ≪≫ whiskerLeftIso m (θ x), fun {m m' x x'} f g => ?_,
      fun m x y => ?_, fun c m d => ?_, fun m => ?_⟩
    · change _ ≫ (β_ x' m').hom ≫ m' ◁ (θ x').hom = ((β_ x m).hom ≫ m ◁ (θ x).hom) ≫ _
      rw [BraidedCategory.braiding_naturality_assoc, Category.assoc, ← id_tensorHom, ← id_tensorHom,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hn, Category.comp_id, Category.id_comp]
    · have h2 := BraidedCategory.braiding_naturality_left ((β_ x y).hom ≫ (β_ y x).hom) m
      simp only [Iso.trans_hom, whiskerLeftIso_hom, hθ]
      rw [← Category.assoc (β_ x y).hom, whiskerLeft_comp, Category.assoc, Category.assoc,
        ← reassoc_of% h2, tensorHom_def']
      simp only [comp_whiskerRight, BraidedCategory.braiding_tensor_left_hom, whiskerLeft_comp,
        BraidedCategory.braiding_tensor_right_hom, whisker_assoc, Category.assoc,
        Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, tensor_whiskerLeft]
      rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_right_assoc]
    · simp
    · simp [h1]

end TensorCat
