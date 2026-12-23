import Canon.Lemmas.MainEquivalence.Deformations.LeibnizIdentity
import Canon.Lemmas.MainEquivalence.Deformations.MapsWithCoefficients
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The Leibniz rule at a factor that maps to the unit

In a symmetric monoidal category, let `e : E ⟶ 𝟙` be given.  Maps with coefficients can be applied
after a factor `E` is sent to the unit.  The Leibniz rule then moves the factor `E` past the two
others.

## Main definitions and results

* `SatakeTheory.MainEquivalence.exchangeLast`: the last two of three factors exchanged.
* `SatakeTheory.MainEquivalence.comp_leibniz`: the Leibniz rule.
* `SatakeTheory.MainEquivalence.leibniz_comp_unit`: on the square of the unit it is twice the map.
-/

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Squares of maps, with isomorphisms. -/
theorem comp_conj_eq {C : Type*} [Category* C] {a b c a' b' c' : C} {t : a ⟶ b} {i : b ≅ c}
    {m : a ⟶ c} (h : t ≫ i.hom = m) {t' : a' ⟶ b'} {i' : b' ≅ c'} {m' : a' ⟶ c'}
    (h' : t' ≫ i'.hom = m') {d : c ⟶ c'} {e : a ⟶ a'} (hd : m ≫ d = e ≫ m') :
    t ≫ i.hom ≫ d ≫ i'.inv = e ≫ t' := by
  rw [reassoc_of% h, reassoc_of% hd, ← h', assoc, Iso.hom_inv_id, comp_id]

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C] {E E' L M N : C}

/-- The last two of three factors exchanged. -/
abbrev exchangeLast (L M N : C) : (L ⊗ M) ⊗ N ≅ (L ⊗ N) ⊗ M :=
  α_ L M N ≪≫ whiskerLeftIso L (β_ M N) ≪≫ (α_ L N M).symm

theorem exchangeLast_symm (L M N : C) : (exchangeLast L M N).symm = exchangeLast L N M := by
  ext
  simp [SymmetricCategory.braiding_swap_eq_inv_braiding M N]

theorem leibnizLeft_id (x : M ⟶ M ⊗ L) :
    leibnizLeft x (𝟙 N) = x ▷ N ≫ (exchangeLast M L N).hom := by
  simp only [leibnizLeft, tensorμ, tensorHom_def, id_comp, Iso.trans_hom, whiskerLeftIso_hom,
    Iso.symm_hom, assoc]
  monoidal

theorem exchangeLast_comp (e : E ⟶ 𝟙_ C) :
    (exchangeLast M N E).hom ≫ (M ◁ e ≫ (ρ_ M).hom) ▷ N = (M ⊗ N) ◁ e ≫ (ρ_ _).hom := by
  have h : (β_ N E).hom ≫ e ▷ N = N ◁ e ≫ (ρ_ N).hom ≫ (λ_ N).inv := by
    rw [← braiding_tensorUnit_right, BraidedCategory.braiding_naturality_right]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, comp_whiskerRight, assoc]
  rw [← associator_inv_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h]
  monoidal

/-- A map with coefficients next to a factor that maps to the unit. -/
theorem leibnizLeft_comp_unit (e : E ⟶ 𝟙_ C) (x : M ⟶ M ⊗ L) :
    leibnizLeft x (𝟙 E) ≫ (M ◁ e ≫ (ρ_ M).hom) ▷ L = (M ◁ e ≫ (ρ_ M).hom) ≫ x := by
  have h := exchangeLast_comp (M := M) (N := L) e
  rw [leibnizLeft_id, assoc, h]
  simp only [assoc]
  rw [← whisker_exchange_assoc]
  simp

/-- A map with coefficients next to a factor that maps to the unit. -/
theorem leibnizRight_comp_unit (e : E ⟶ 𝟙_ C) (y : N ⟶ N ⊗ L) :
    leibnizRight (𝟙 E) y ≫ (e ▷ N ≫ (λ_ N).hom) ▷ L = (e ▷ N ≫ (λ_ N).hom) ≫ y := by
  rw [leibnizRight_id]
  simp only [assoc, comp_whiskerRight]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
  monoidal

/-- Maps move past a factor that maps to the unit. -/
theorem exchangeLast_comp_unit (e : N ⟶ 𝟙_ C) (d : M ⊗ E ⟶ M ⊗ E') :
    ((exchangeLast M N E).hom ≫ d ▷ N ≫ (exchangeLast M N E').inv) ≫
      (M ◁ e ≫ (ρ_ M).hom) ▷ E' = (M ◁ e ≫ (ρ_ M).hom) ▷ E ≫ d := by
  have h (E : C) : (exchangeLast M N E).inv ≫ (M ◁ e ≫ (ρ_ M).hom) ▷ E =
      (M ⊗ E) ◁ e ≫ (ρ_ _).hom := by
    rw [← exchangeLast_comp, ← exchangeLast_symm, Iso.symm_inv]
  rw [assoc, assoc, h, ← whisker_exchange_assoc, rightUnitor_naturality, ← reassoc_of% (h E),
    Iso.hom_inv_id_assoc]

section

variable {A : Type*} [Category* A] [MonoidalCategory A] (F : A ⥤ C) [F.Monoidal]

omit [SymmetricCategory C] in
/-- The image of a tensor product with an object that is identified with the unit. -/
theorem tensorHom_comp_unit {B N : A} {i : N ⟶ 𝟙_ A} (a : M ⟶ F.obj B)
    {b : F.obj (𝟙_ A) ⟶ F.obj N} (h : b ≫ F.map i = 𝟙 _) :
    (a ⊗ₘ b) ≫ μ F B N ≫ F.map (B ◁ i ≫ (ρ_ B).hom) = M ◁ η F ≫ (ρ_ M).hom ≫ a := by
  rw [Functor.map_comp, ← μ_natural_right_assoc, Functor.Monoidal.map_rightUnitor,
    Functor.Monoidal.μ_δ_assoc, tensorHom_def, assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h,
    MonoidalCategory.whiskerLeft_id, id_comp, ← whisker_exchange_assoc, rightUnitor_naturality]

omit [SymmetricCategory C] in
/-- The image of a map with coefficients, at a factor that maps to the unit. -/
theorem map_comp_unit_withCoefficients {B E L : A} {e : E ⟶ 𝟙_ A} (x : B ⟶ B ⊗ L) {M E' L' : C}
    (a : M ≅ F.obj B) {b : E' ⟶ F.obj E} (c : L' ≅ F.obj L) {e' : E' ⟶ 𝟙_ C}
    (h : b ≫ F.map e ≫ η F = e') :
    ((a.hom ⊗ₘ b) ≫ μ F B E) ≫ F.map (B ◁ e ≫ (ρ_ B).hom ≫ x) ≫ δ F B L ≫ (a.inv ⊗ₘ c.inv) =
      M ◁ e' ≫ (ρ_ M).hom ≫ a.hom ≫ withCoefficients F x c.inv ≫ a.inv ▷ L' := by
  subst h
  have h : F.obj B ◁ F.map e ≫ μ F B (𝟙_ A) ≫ F.map (ρ_ B).hom =
      F.obj B ◁ (F.map e ≫ η F) ≫ (ρ_ _).hom := by
    rw [Functor.Monoidal.map_rightUnitor, Functor.Monoidal.μ_δ_assoc,
      MonoidalCategory.whiskerLeft_comp, assoc]
  rw [Functor.map_comp, Functor.map_comp, withCoefficients, assoc, assoc, assoc,
    ← μ_natural_right_assoc, reassoc_of% h, tensorHom_def, tensorHom_def']
  simp only [assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
    rightUnitor_naturality_assoc]

omit [SymmetricCategory C] in
/-- The images of units under composites. -/
theorem comp_unit_eq {B : Type*} [Category* B] [MonoidalCategory B] {F : A ⥤ B} {G : B ⥤ C}
    {H : A ⥤ C} [F.Monoidal] [G.Monoidal] [H.Monoidal] {r : H.obj (𝟙_ A) ≅ G.obj (F.obj (𝟙_ A))}
    (h : ε (F ⋙ G) ≫ r.inv = ε H) : r.hom ≫ G.map (η F) ≫ η G = η H := by
  have e : ε G ≫ G.map (ε F) ≫ r.inv = ε H := by
    rw [← h, Functor.LaxMonoidal.comp_ε, assoc]
  rw [← cancel_epi (ε H), Functor.Monoidal.ε_η, ← e]
  simp

end

variable [Preadditive C]

/-- **The Leibniz rule** after a factor that maps to the unit. -/
theorem comp_leibniz (e : E ⟶ 𝟙_ C) (x : M ⟶ M ⊗ L) (y : N ⟶ N ⊗ L) :
    (M ⊗ N) ◁ e ≫ (ρ_ _).hom ≫ leibniz (𝟙 M) x (𝟙 N) y =
      (α_ M N E).hom ≫ M ◁ (N ◁ e ≫ (ρ_ N).hom ≫ y) ≫ (α_ M N L).inv +
        (exchangeLast M N E).hom ≫ (M ◁ e ≫ (ρ_ M).hom ≫ x) ▷ N ≫ (exchangeLast M N L).inv := by
  rw [leibniz, leibnizLeft_id, leibnizRight_id, add_comm, Preadditive.comp_add,
    Preadditive.comp_add]
  congr 1
  · monoidal
  · rw [← Iso.symm_hom (exchangeLast M N L), exchangeLast_symm, ← assoc (M ◁ e),
      comp_whiskerRight, assoc, ← reassoc_of% (exchangeLast_comp (M := M) (N := N) e)]

variable {A : Type*} [Category* A] [MonoidalCategory A] (F : A ⥤ C) [F.Monoidal]

/-- The Leibniz rule for the square of the unit. -/
theorem leibniz_comp_unit (x : F.obj (𝟙_ A) ⟶ F.obj (𝟙_ A) ⊗ L) :
    δ F _ _ ≫ leibniz (𝟙 _) x (𝟙 _) x ≫ μ F _ _ ▷ L ≫ F.map (λ_ (𝟙_ A)).hom ▷ L =
      F.map (λ_ (𝟙_ A)).hom ≫ (x + x) := by
  have h₁ : μ F (𝟙_ A) (𝟙_ A) ≫ F.map (λ_ (𝟙_ A)).hom = η F ▷ _ ≫ (λ_ _).hom := by
    rw [Functor.Monoidal.map_leftUnitor, Functor.Monoidal.μ_δ_assoc]
  have h₂ : μ F (𝟙_ A) (𝟙_ A) ≫ F.map (λ_ (𝟙_ A)).hom = _ ◁ η F ≫ (ρ_ _).hom := by
    rw [unitors_equal, Functor.Monoidal.map_rightUnitor, Functor.Monoidal.μ_δ_assoc]
  rw [← comp_whiskerRight, leibniz, Preadditive.add_comp, Preadditive.comp_add]
  nth_rw 1 [h₂]
  rw [h₁, leibnizLeft_comp_unit, leibnizRight_comp_unit, ← h₁, ← h₂, assoc,
    Functor.Monoidal.δ_μ_assoc, Preadditive.comp_add]

end SatakeTheory.MainEquivalence
