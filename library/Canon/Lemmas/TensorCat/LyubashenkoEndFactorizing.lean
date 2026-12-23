/-
The element matched with an integral of the end by the copairing of the ribbon morphism.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.LyubashenkoNormalization
import Canon.Lemmas.TensorCat.LyubashenkoEndHopf
import Canon.Lemmas.TensorCat.BraidedHopfInvariant
import Canon.Lemmas.TensorCat.LyubashenkoEndIntegral
import Canon.TensorCat.Centralizer

/-!
# The element matched with an integral

The copairing `w` of the end acts on `Y ⊗ X` by the inverse double braiding.  So `u : X ⟶ E ⊗ X`,
the action of its second factor, is a coaction that crosses to an inverse braiding, while the unit
crosses to a braiding.  An integral `l` on the first factor of `w` gives an element acting by
`ξ = u ≫ l`, and `ξ ≫ u = ξ ⊗ 1`: the images of `ξ` are transparent.  When the Müger centre is
trivial they are sums of units, so that element is a two-sided cointegral.

The image `B` of the copairing in its first factor is closed under unit, product and coproduct, so
it has a nonzero invariant morphism `M`.  The images of `M` acting are killed by `B`, hence
transparent, so `M` is invariant under all of `E` and is `l(M) S(L)` for normalised `l` and `L`:
the integral does not vanish on `B`, and the element is not zero.

## Main results

* `LyubashenkoEnd.copairing_action`: the action of the copairing.
* `LyubashenkoEnd.isTwoSidedCointegral_copairing`: the element is a two-sided cointegral.
* `LyubashenkoEnd.copairing_integral_ne_zero`: it is not zero for a nonzero integral.
* `LyubashenkoEnd.exists_isFactorizingPair`: a factorizing pair with value one, and one through a
  multiple of every nonzero integral.
-/

universe w v u

namespace CategoryTheory.RibbonCategory.LyubashenkoEnd

open MonoidalCategory BraidedCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] (E : LyubashenkoEnd C)

/-- The copairing `(v ⊗ v) Δ v⁻¹ η` of the ribbon morphism `v`. -/
def copairing : 𝟙_ C ⟶ E.obj ⊗ E.obj :=
  E.one ≫ E.ribbon.inv ≫ E.comul ≫ (E.ribbon.hom ⊗ₘ E.ribbon.hom)

/-- The ribbon morphism acts by the twist. -/
theorem ribbon_action (X : C) :
    E.ribbon.hom ▷ X ≫ E.action X = E.action X ≫ (BalancedCategory.twist X).hom := by
  calc E.ribbon.hom ▷ X ≫ E.action X
      = (E.ribbon.hom ≫ E.π X) ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ ε_ X Xᘁ ≫ (ρ_ X).hom := by
        simp [action]
    _ = E.π X ▷ X ⊗≫ ((BalancedCategory.twist X).hom ▷ (Xᘁ ⊗ X) ≫ X ◁ ε_ X Xᘁ) ⊗≫ 𝟙 _ := by
        rw [E.ribbon_π]; monoidal
    _ = _ := by
        rw [← whisker_exchange]; simp only [action]; monoidal

/-- The copairing acts by the inverse double braiding. -/
theorem copairing_action (X Y : C) :
    E.copairing ▷ (X ⊗ Y) ≫ tensorμ _ _ _ _ ≫ (E.action X ⊗ₘ E.action Y) =
      (λ_ _).hom ≫ (β_ Y X).inv ≫ (β_ X Y).inv := by
  simp only [copairing, comp_whiskerRight, Category.assoc]
  rw [tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, E.ribbon_action, E.ribbon_action,
    ← tensorHom_comp_tensorHom, ← reassoc_of% (E.comul_action X Y)]
  have hr : E.ribbon.inv ▷ (X ⊗ Y) ≫ E.action (X ⊗ Y) =
      E.action (X ⊗ Y) ≫ (BalancedCategory.twist (X ⊗ Y)).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← E.ribbon_action, ← comp_whiskerRight_assoc]
    simp
  rw [reassoc_of% hr, reassoc_of% (E.one_action (X ⊗ Y))]
  congr 1
  rw [Iso.inv_comp_eq, BalancedCategory.twist_tensor]
  have hn : ((BalancedCategory.twist X).hom ⊗ₘ (BalancedCategory.twist Y).hom) ≫
      (β_ Y X).inv ≫ (β_ X Y).inv = (β_ Y X).inv ≫ (β_ X Y).inv ≫
        ((BalancedCategory.twist X).hom ⊗ₘ (BalancedCategory.twist Y).hom) := by
    simp only [MonoidalCategory.tensorHom_def, Category.assoc]
    rw [braiding_inv_naturality_right_assoc, braiding_inv_naturality_left_assoc,
      braiding_inv_naturality_left, braiding_inv_naturality_right_assoc]
  rw [Category.assoc, Category.assoc, hn]
  simp

/-- The coaction: the second factor of the copairing acts. -/
def coaction (X : C) : X ⟶ E.obj ⊗ X :=
  (λ_ X).inv ≫ E.copairing ▷ X ≫ (α_ _ _ _).hom ≫ E.obj ◁ E.action X

/-- The coaction crosses to an inverse braiding. -/
theorem coaction_cross (X Y : C) :
    E.coaction X ▷ Y ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X Y).hom ≫ (α_ _ _ _).inv ≫
      E.action Y ▷ X = (β_ Y X).inv := by
  calc _ = 𝟙 _ ⊗≫ E.copairing ▷ (X ⊗ Y) ⊗≫
        E.obj ◁ (E.action X ▷ Y ≫ (β_ X Y).hom) ⊗≫ E.action Y ▷ X ⊗≫ 𝟙 _ := by
        simp only [coaction]; monoidal
    _ = 𝟙 _ ⊗≫ (E.copairing ▷ (X ⊗ Y) ≫ (E.obj ⊗ E.obj) ◁ (β_ X Y).hom) ⊗≫
          E.obj ◁ (β_ E.obj Y).hom ▷ X ⊗≫ ((E.obj ⊗ Y) ◁ E.action X ≫ E.action Y ▷ X) ⊗≫ 𝟙 _ := by
        rw [braiding_naturality_left, braiding_tensor_left_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ X Y).hom ⊗≫
          (E.copairing ▷ (Y ⊗ X) ≫ tensorμ _ _ _ _ ≫ (E.action Y ⊗ₘ E.action X)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, MonoidalCategory.tensorHom_def']
        simp only [tensorμ]
        monoidal
    _ = _ := by
        rw [E.copairing_action]
        simp [monoidalComp]

/-- The unit crosses to a braiding. -/
theorem one_cross (X Y : C) :
    ((λ_ X).inv ≫ E.one ▷ X) ▷ Y ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X Y).hom ≫ (α_ _ _ _).inv ≫
      E.action Y ▷ X = (β_ X Y).hom := by
  calc _ = 𝟙 _ ⊗≫ (E.one ▷ (X ⊗ Y) ≫ E.obj ◁ (β_ X Y).hom) ⊗≫ E.action Y ▷ X ⊗≫ 𝟙 _ := by
        monoidal
    _ = (β_ X Y).hom ⊗≫ (E.one ▷ Y ≫ E.action Y) ▷ X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [E.one_action]; monoidal

/-- The coaction is coassociative. -/
theorem coaction_assoc (X : C) :
    E.coaction X ≫ E.obj ◁ E.coaction X ≫ (α_ _ _ _).inv = E.coaction X ≫ E.comul ▷ X := by
  refine hom_ext_crossed (D := E.obj ⊗ E.obj) (V := fun j : C × C => j.1 ⊗ j.2)
    (fun j => tensorμ _ _ _ _ ≫ (E.action j.1 ⊗ₘ E.action j.2))
    (fun hh => E.hom_ext_action₂ fun Z Y => hh (Z, Y)) fun j => ?_
  obtain ⟨Z, Y⟩ := j
  have hr : (E.coaction X ≫ E.comul ▷ X) ▷ (Z ⊗ Y) ≫ (α_ _ _ _).hom ≫
      (E.obj ⊗ E.obj) ◁ (β_ X (Z ⊗ Y)).hom ≫ (α_ _ _ _).inv ≫
      (tensorμ _ _ _ _ ≫ (E.action Z ⊗ₘ E.action Y)) ▷ X = (β_ (Z ⊗ Y) X).inv := by
    rw [← E.coaction_cross X (Z ⊗ Y), E.comul_action Z Y, comp_whiskerRight _ _ X,
      comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, associator_inv_naturality_left_assoc]
    simp only [comp_whiskerRight]
  rw [hr]
  calc _ = 𝟙 _ ⊗≫ E.coaction X ▷ (Z ⊗ Y) ⊗≫
        E.obj ◁ (E.coaction X ▷ Z ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X Z).hom ≫ (α_ _ _ _).inv ≫
          (β_ E.obj Z).hom ▷ X) ▷ Y ⊗≫
        (E.obj ⊗ Z) ◁ (E.obj ◁ (β_ X Y).hom) ⊗≫
        ((E.obj ⊗ Z) ◁ E.action Y ≫ E.action Z ▷ Y) ▷ X ⊗≫ 𝟙 _ := by
        simp only [MonoidalCategory.tensorHom_def', tensorμ, braiding_tensor_right_hom]
        calc _ = 𝟙 _ ⊗≫ E.coaction X ▷ (Z ⊗ Y) ⊗≫ E.obj ◁ E.coaction X ▷ (Z ⊗ Y) ⊗≫
              (E.obj ⊗ E.obj) ◁ (β_ X Z).hom ▷ Y ⊗≫
              ((E.obj ⊗ E.obj ⊗ Z) ◁ (β_ X Y).hom ≫
                (E.obj ◁ (β_ E.obj Z).hom) ▷ (Y ⊗ X)) ⊗≫
              ((E.obj ⊗ Z) ◁ E.action Y ≫ E.action Z ▷ Y) ▷ X ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ E.coaction X ▷ (Z ⊗ Y) ⊗≫ E.obj ◁ (β_ X Z).hom ▷ Y ⊗≫
          ((E.obj ⊗ Z) ◁ (E.coaction X ▷ Y ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X Y).hom ≫
            (α_ _ _ _).inv ≫ E.action Y ▷ X) ≫ E.action Z ▷ (Y ⊗ X)) ⊗≫ 𝟙 _ := by
        have hb : E.coaction X ▷ Z ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X Z).hom ≫ (α_ _ _ _).inv ≫
            (β_ E.obj Z).hom ▷ X = (β_ X Z).hom ≫ Z ◁ E.coaction X ≫ (α_ _ _ _).inv := by
          rw [← reassoc_of% (braiding_naturality_left (E.coaction X) Z), braiding_tensor_left_hom]
          simp
        rw [hb]; monoidal
    _ = 𝟙 _ ⊗≫ (E.coaction X ▷ Z ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X Z).hom ≫ (α_ _ _ _).inv ≫
          E.action Z ▷ X) ▷ Y ⊗≫ Z ◁ (E.coaction X ▷ Y ≫ (α_ _ _ _).hom ≫
            E.obj ◁ (β_ X Y).hom ≫ (α_ _ _ _).inv ≫ E.action Y ▷ X) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [E.coaction_cross, E.coaction_cross, braiding_tensor_left_inv]
        simp [monoidalComp]

/-- The element matched with a form acts by the coaction followed by the form. -/
theorem copairing_form_action (l : E.obj ⟶ 𝟙_ C) (X : C) :
    (E.copairing ≫ l ▷ E.obj ≫ (λ_ E.obj).hom) ▷ X ≫ E.action X =
      (λ_ X).hom ≫ E.coaction X ≫ l ▷ X ≫ (λ_ X).hom := by
  calc _ = 𝟙 _ ⊗≫ E.copairing ▷ X ⊗≫ (l ▷ (E.obj ⊗ X) ≫ 𝟙_ C ◁ E.action X) ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by
        rw [← whisker_exchange]; simp only [coaction]; monoidal

/-- An integral turns the coaction into the unit after itself. -/
theorem coaction_integral_comp_coaction {l : E.obj ⟶ 𝟙_ C}
    (hl : E.comul ≫ l ▷ E.obj ≫ (λ_ E.obj).hom = l ≫ E.one) (X : C) :
    (E.coaction X ≫ l ▷ X ≫ (λ_ X).hom) ≫ E.coaction X =
      (E.coaction X ≫ l ▷ X ≫ (λ_ X).hom) ≫ (λ_ X).inv ≫ E.one ▷ X := by
  calc (E.coaction X ≫ l ▷ X ≫ (λ_ X).hom) ≫ E.coaction X
      = E.coaction X ≫ (l ▷ X ≫ 𝟙_ C ◁ E.coaction X) ≫ (λ_ _).hom := by simp
    _ = (E.coaction X ≫ E.obj ◁ E.coaction X ≫ (α_ _ _ _).inv) ≫
          (l ▷ E.obj ≫ (λ_ E.obj).hom) ▷ X := by
        rw [← whisker_exchange]; simp
    _ = E.coaction X ≫ (l ≫ E.one) ▷ X := by
        rw [E.coaction_assoc, Category.assoc, ← comp_whiskerRight, hl]
    _ = _ := by simp

/-- The coaction is counital. -/
theorem coaction_counit (X : C) : E.coaction X ≫ E.counit ▷ X ≫ (λ_ X).hom = 𝟙 X := by
  have h := E.coaction_cross X (𝟙_ C)
  rw [E.counit_action, braiding_tensorUnit_right, braiding_inv_tensorUnit_left] at h
  calc _ = (ρ_ X).inv ≫ (E.coaction X ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫
        E.obj ◁ ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (α_ _ _ _).inv ≫
        ((ρ_ E.obj).hom ≫ E.counit) ▷ X) ≫ (λ_ X).hom := by monoidal
    _ = _ := by rw [h]; simp

/-- The coaction on the unit is the unit. -/
theorem coaction_unit : E.coaction (𝟙_ C) = (λ_ _).inv ≫ E.one ▷ 𝟙_ C := by
  refine hom_ext_crossed E.action (fun hh => E.hom_ext_action hh) fun Y => ?_
  rw [E.coaction_cross, E.one_cross, braiding_inv_tensorUnit_right, braiding_tensorUnit_left]

/-- The coaction on a tensor product is the product of the coactions. -/
theorem coaction_tensor (X Y : C) :
    E.coaction (X ⊗ Y) = X ◁ E.coaction Y ≫ (α_ _ _ _).inv ≫
      (E.coaction X ▷ E.obj ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X E.obj).hom ≫
        (α_ _ _ _).inv ≫ E.mul ▷ X) ▷ Y ≫ (α_ _ _ _).hom := by
  refine hom_ext_crossed E.action (fun hh => E.hom_ext_action hh) fun Z => ?_
  rw [E.coaction_cross]
  symm
  calc _ = 𝟙 _ ⊗≫ X ◁ E.coaction Y ▷ Z ⊗≫ E.coaction X ▷ (E.obj ⊗ Y ⊗ Z) ⊗≫
        E.obj ◁ (β_ X E.obj).hom ▷ (Y ⊗ Z) ⊗≫
        (E.mul ▷ (X ⊗ Y ⊗ Z) ≫ E.obj ◁ (X ◁ (β_ Y Z).hom ≫ (α_ _ _ _).inv ≫ (β_ X Z).hom ▷ Y)) ⊗≫
        E.action Z ▷ (X ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [braiding_tensor_left_hom]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ E.coaction Y ▷ Z ⊗≫ E.coaction X ▷ (E.obj ⊗ Y ⊗ Z) ⊗≫
          E.obj ◁ ((β_ X E.obj).hom ▷ (Y ⊗ Z) ≫ (E.obj ⊗ X) ◁ (β_ Y Z).hom) ⊗≫
          (E.obj ⊗ E.obj) ◁ (β_ X Z).hom ▷ Y ⊗≫
          (E.mul ▷ Z ≫ E.action Z) ▷ (X ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ E.coaction Y ▷ Z ⊗≫
          (E.coaction X ▷ (E.obj ⊗ Y ⊗ Z) ≫ (E.obj ⊗ X) ◁ (E.obj ◁ (β_ Y Z).hom)) ⊗≫
          E.obj ◁ ((β_ X E.obj).hom ▷ Z ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X Z).hom ≫
            (α_ _ _ _).inv ≫ E.action Z ▷ X) ▷ Y ⊗≫
          E.action Z ▷ (X ⊗ Y) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, E.mul_action]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ E.coaction Y ▷ Z ⊗≫ X ◁ (E.obj ◁ (β_ Y Z).hom) ⊗≫
          (E.coaction X ▷ (E.obj ⊗ Z) ≫ (E.obj ⊗ X) ◁ E.action Z) ▷ Y ⊗≫
          E.obj ◁ (β_ X Z).hom ▷ Y ⊗≫ E.action Z ▷ (X ⊗ Y) ⊗≫ 𝟙 _ := by
        have hb : (β_ X E.obj).hom ▷ Z ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X Z).hom ≫
            (α_ _ _ _).inv ≫ E.action Z ▷ X =
            (α_ _ _ _).hom ≫ X ◁ E.action Z ≫ (β_ X Z).hom := by
          rw [braiding_naturality_right, braiding_tensor_right_hom]; simp
        rw [hb, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (E.coaction Y ▷ Z ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ Y Z).hom ≫ (α_ _ _ _).inv ≫
          E.action Z ▷ Y) ⊗≫ (E.coaction X ▷ Z ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X Z).hom ≫
          (α_ _ _ _).inv ≫ E.action Z ▷ X) ▷ Y ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [E.coaction_cross, E.coaction_cross, braiding_tensor_right_inv]
        simp [monoidalComp]

end CategoryTheory.RibbonCategory.LyubashenkoEnd

namespace CategoryTheory.RibbonCategory.LyubashenkoEnd

open MonoidalCategory BraidedCategory Limits

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteTensorCategory k C]
  [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] (E : LyubashenkoEnd C)

include k in
/-- With trivial Müger centre the element matched with an integral is a two-sided cointegral. -/
theorem isTwoSidedCointegral_copairing (hF : TensorCat.HasTrivialMugerCenter C)
    {l : E.obj ⟶ 𝟙_ C} (hl : E.comul ≫ l ▷ E.obj ≫ (λ_ E.obj).hom = l ≫ E.one) :
    E.IsTwoSidedCointegral (E.copairing ≫ l ▷ E.obj ≫ (λ_ E.obj).hom) := by
  refine E.isTwoSidedCointegral_of_action fun X => ?_
  rw [E.copairing_form_action]
  have hξ := E.coaction_integral_comp_coaction hl X
  revert hξ
  generalize E.coaction X ≫ l ▷ X ≫ (λ_ X).hom = ξ
  intro hξ
  have hK : TensorCat.mugerCenter C (Limits.image ξ) := fun Y _ => by
    have h1 := congrArg (fun t => t ▷ Y ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X Y).hom ≫
      (α_ _ _ _).inv ≫ E.action Y ▷ X) hξ
    have h0 := congrArg (ξ ▷ Y ≫ ·) (E.one_cross X Y)
    simp only [comp_whiskerRight _ _ Y, Category.assoc] at h1 h0
    rw [E.coaction_cross, h0] at h1
    have h2 : ξ ▷ Y ≫ (β_ X Y).hom ≫ (β_ Y X).hom = ξ ▷ Y := by
      rw [← reassoc_of% h1, Iso.inv_hom_id, Category.comp_id]
    have he : Epi (factorThruImage ξ ▷ Y) :=
      (IsFiniteTensorCategory.mono_epi_whiskerRight k (factorThruImage ξ) Y).2 inferInstance
    have hi : Mono (Limits.image.ι ξ ▷ Y) :=
      (IsFiniteTensorCategory.mono_epi_whiskerRight k (Limits.image.ι ξ) Y).1 inferInstance
    rw [TensorCat.Centralize, ← cancel_mono (Limits.image.ι ξ ▷ Y),
      ← cancel_epi (factorThruImage ξ ▷ Y), Category.id_comp, Category.assoc,
      ← braiding_naturality_right, ← braiding_naturality_left_assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight, Limits.image.fac, h2]
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := hF _ hK
  refine ⟨n, fun s => factorThruImage ξ ≫ e.hom ≫ b.π s,
    fun s => b.ι s ≫ e.inv ≫ Limits.image.ι ξ, ?_⟩
  congr 1
  have he : e.hom ≫ (∑ s, b.π s ≫ b.ι s) ≫ e.inv = 𝟙 _ := by rw [IsBilimit.total hb]; simp
  calc ξ = factorThruImage ξ ≫ (e.hom ≫ (∑ s, b.π s ≫ b.ι s) ≫ e.inv) ≫ Limits.image.ι ξ := by
        rw [he]; simp
    _ = _ := by simp [Preadditive.comp_sum, Preadditive.sum_comp]

include k in
/-- When the copairing matches nonzero integrals with nonzero elements, every nonzero integral
has a multiple in a factorizing pair with value one. -/
theorem exists_smul_isFactorizingPair [IsAlgClosed k] [Simple (𝟙_ C)]
    (hC : IsUnimodularCategory k C) (hF : TensorCat.HasTrivialMugerCenter C)
    {l : E.obj ⟶ 𝟙_ C} (hl : E.IsTwoSidedIntegral l) (hl0 : l ≠ 0)
    (hne : E.copairing ≫ l ▷ E.obj ≫ (λ_ E.obj).hom ≠ 0) :
    ∃ (a : k) (L : 𝟙_ C ⟶ E.obj), a ≠ 0 ∧
      E.IsTwoSidedCointegral L ∧ L ≫ (a • l) = 𝟙 (𝟙_ C) ∧ E.IsFactorizingPair (a • l) L := by
  obtain ⟨l₀, L₀, -, hL₀, hLl, hu, hu'⟩ := exists_integral_cointegral k hC E
  obtain ⟨b, rfl⟩ := hu l hl
  obtain ⟨c, hc⟩ := hu' _ (E.isTwoSidedCointegral_copairing k hF hl.2)
  have hb : b ≠ 0 := fun h => hl0 (by rw [h, zero_smul])
  have hc0 : c ≠ 0 := fun h => hne (by rw [hc, h, zero_smul])
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (b * c)⁻¹ two_pos
  have ha0 : a ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at ha
    exact inv_ne_zero (mul_ne_zero hb hc0) ha.symm
  have hal : E.IsTwoSidedIntegral (a • b • l₀) := by
    generalize b • l₀ = l' at hl
    constructor
    · simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, hl.1]
    · simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, hl.2]
  have hL : E.IsTwoSidedCointegral ((a * c) • L₀) := ⟨by
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, hL₀.1], by
    simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, hL₀.2]⟩
  have hnorm : ((a * c) • L₀) ≫ (a • b • l₀) = 𝟙 (𝟙_ C) := by
    rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, hLl, smul_smul, smul_smul]
    have h1 : a * c * (a * b) = 1 := by
      rw [show a * c * (a * b) = a ^ 2 * (b * c) by ring, ha,
        inv_mul_cancel₀ (mul_ne_zero hb hc0)]
    rw [mul_assoc (a * c), h1, one_smul]
  refine ⟨a, (a * c) • L₀, ha0, hL, hnorm, hal.1, hL.1, hnorm,
    cointegral_comp_antipode hal hL hnorm, antipode_comp_integral hal hL hnorm, ?_⟩
  have e : E.copairing ≫ (a • b • l₀) ▷ E.obj ≫ (λ_ E.obj).hom =
        a • (E.copairing ≫ (b • l₀) ▷ E.obj ≫ (λ_ E.obj).hom) := by
      rw [MonoidalLinear.smul_whiskerRight a, Linear.smul_comp, Linear.comp_smul]
  rw [hc, smul_smul] at e
  simpa [copairing, smul_smul] using e

omit [Linear k C] [MonoidalLinear k C] [IsFiniteTensorCategory k C] in
/-- The image of the copairing in its first factor: the coactions factor through it, and a
morphism on `E` kills it when it kills every coaction. -/
theorem exists_copairing_image :
    ∃ (B : C) (ι : B ⟶ E.obj) (_ : Mono ι) (u : ∀ X : C, X ⟶ B ⊗ X),
      (∀ X, u X ≫ ι ▷ X = E.coaction X) ∧
      ∀ {Z : C} (g : E.obj ⟶ Z), (∀ X, E.coaction X ≫ g ▷ X = 0) → ι ≫ g = 0 := by
  let : ExactPairing (E.objᘁ : C) E.obj :=
    BraidedCategory.exactPairing_swap E.obj (E.objᘁ : C)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (E.objᘁ : C) ⟶ E.obj, Φ = (λ_ _).inv ≫ E.copairing ▷ (E.objᘁ : C) ≫
      (α_ _ _ _).hom ≫ E.obj ◁ ε_ (E.objᘁ : C) E.obj ≫ (ρ_ E.obj).hom := ⟨_, rfl⟩
  have hw : E.copairing = η_ (E.objᘁ : C) E.obj ≫ Φ ▷ E.obj := by
    symm
    calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ (E.objᘁ : C) E.obj ≫ E.copairing ▷ ((E.objᘁ : C) ⊗ E.obj)) ⊗≫
          E.obj ◁ (ε_ (E.objᘁ : C) E.obj ▷ E.obj) ⊗≫ 𝟙 _ := by
          rw [hΦ]; monoidal
      _ = E.copairing ⊗≫ E.obj ◁ (E.obj ◁ η_ (E.objᘁ : C) E.obj ⊗≫
          ε_ (E.objᘁ : C) E.obj ▷ E.obj) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  refine ⟨Limits.image Φ, Limits.image.ι Φ, inferInstance, fun X =>
    (λ_ X).inv ≫ (η_ (E.objᘁ : C) E.obj ≫ factorThruImage Φ ▷ E.obj) ▷ X ≫ (α_ _ _ _).hom ≫
      Limits.image Φ ◁ E.action X, fun X => ?_, fun {Z} g hg => ?_⟩
  · simp only [coaction, Category.assoc, hw]
    rw [whisker_exchange, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc,
      Category.assoc, ← comp_whiskerRight, Limits.image.fac]
  · have h0 : E.copairing ≫ g ▷ E.obj = 0 := by
      refine hom_ext_whiskerLeft E.action (fun hh => E.hom_ext_action hh) fun X => ?_
      calc (E.copairing ≫ g ▷ E.obj) ▷ X ≫ (α_ _ _ _).hom ≫ Z ◁ E.action X
          = 𝟙 _ ⊗≫ E.copairing ▷ X ⊗≫ (g ▷ (E.obj ⊗ X) ≫ Z ◁ E.action X) ⊗≫ 𝟙 _ := by monoidal
        _ = (λ_ X).hom ≫ E.coaction X ≫ g ▷ X := by
            rw [← whisker_exchange]; simp only [coaction]; monoidal
        _ = _ := by rw [hg X]; simp
    have h1 : Φ ≫ g = 0 := by
      calc Φ ≫ g = 𝟙 _ ⊗≫ E.copairing ▷ (E.objᘁ : C) ⊗≫
            (E.obj ◁ ε_ (E.objᘁ : C) E.obj ≫ g ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [hΦ]; monoidal
        _ = 𝟙 _ ⊗≫ (E.copairing ≫ g ▷ E.obj) ▷ (E.objᘁ : C) ⊗≫
            Z ◁ ε_ (E.objᘁ : C) E.obj ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
        _ = 0 := by rw [h0]; simp [monoidalComp]
    rwa [← Limits.image.fac Φ, Category.assoc, ← comp_zero (f := factorThruImage Φ),
      cancel_epi] at h1

omit [MonoidalLinear k C] [IsFiniteTensorCategory k C] in
/-- Criterion for a morphism on `E ⊗ M` to kill the image of the coactions. -/
theorem whiskerRight_eq_zero_of_coaction {B : C} {ι : B ⟶ E.obj}
    (hι : ∀ {Z : C} (g : E.obj ⟶ Z), (∀ X, E.coaction X ≫ g ▷ X = 0) → ι ≫ g = 0)
    {M Z : C} (g : E.obj ⊗ M ⟶ Z)
    (hg : ∀ X, E.coaction X ▷ M ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X M).hom ≫ (α_ _ _ _).inv ≫
      g ▷ X = 0) : ι ▷ M ≫ g = 0 := by
  have h1 := hι ((ρ_ _).inv ≫ E.obj ◁ η_ M (Mᘁ : C) ≫ (α_ _ _ _).inv ≫ g ▷ (Mᘁ : C)) fun X => by
    calc _ = E.coaction X ⊗≫ E.obj ◁ ((λ_ X).inv ≫ η_ M (Mᘁ : C) ▷ X) ⊗≫
          g ▷ (Mᘁ : C) ▷ X ⊗≫ 𝟙 _ := by monoidal
      _ = E.coaction X ⊗≫ E.obj ◁ ((ρ_ X).inv ≫ X ◁ η_ M (Mᘁ : C) ≫
            (β_ X (M ⊗ (Mᘁ : C))).hom) ⊗≫ g ▷ (Mᘁ : C) ▷ X ⊗≫ 𝟙 _ := by
          rw [braiding_naturality_right, braiding_tensorUnit_right]; monoidal
      _ = 𝟙 _ ⊗≫ (E.coaction X ▷ 𝟙_ C ≫ (E.obj ⊗ X) ◁ η_ M (Mᘁ : C)) ⊗≫
            E.obj ◁ (β_ X M).hom ▷ (Mᘁ : C) ⊗≫
            ((E.obj ⊗ M) ◁ (β_ X (Mᘁ : C)).hom ≫ g ▷ ((Mᘁ : C) ⊗ X)) ⊗≫ 𝟙 _ := by
          rw [braiding_tensor_right_hom]; monoidal
      _ = 𝟙 _ ⊗≫ X ◁ η_ M (Mᘁ : C) ⊗≫ (E.coaction X ▷ M ≫ (α_ _ _ _).hom ≫
            E.obj ◁ (β_ X M).hom ≫ (α_ _ _ _).inv ≫ g ▷ X) ▷ (Mᘁ : C) ⊗≫
            Z ◁ (β_ X (Mᘁ : C)).hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange (E.coaction X) (η_ M (Mᘁ : C)),
            whisker_exchange g (β_ X (Mᘁ : C)).hom]
          monoidal
      _ = 0 := by rw [hg X]; simp [monoidalComp]
  calc ι ▷ M ≫ g = 𝟙 _ ⊗≫ ι ▷ M ⊗≫ E.obj ◁ (η_ M (Mᘁ : C) ▷ M ⊗≫ M ◁ ε_ M (Mᘁ : C)) ⊗≫ g := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ ι ▷ M ⊗≫ E.obj ◁ (η_ M (Mᘁ : C) ▷ M) ⊗≫
          (g ▷ ((Mᘁ : C) ⊗ M) ≫ Z ◁ ε_ M (Mᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = (ι ≫ (ρ_ _).inv ≫ E.obj ◁ η_ M (Mᘁ : C) ≫ (α_ _ _ _).inv ≫ g ▷ (Mᘁ : C)) ▷ M ⊗≫
          Z ◁ ε_ M (Mᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 0 := by rw [h1]; simp [monoidalComp]

omit [MonoidalLinear k C] [IsFiniteTensorCategory k C] in
/-- Criterion for a morphism on `X ⊗ E` to kill the image of the coactions. -/
theorem whiskerLeft_eq_zero_of_coaction {B : C} {ι : B ⟶ E.obj}
    (hι : ∀ {Z : C} (g : E.obj ⟶ Z), (∀ X, E.coaction X ≫ g ▷ X = 0) → ι ≫ g = 0)
    {X Z : C} (h : X ⊗ E.obj ⟶ Z)
    (hh : ∀ Y, X ◁ E.coaction Y ≫ (α_ _ _ _).inv ≫ h ▷ Y = 0) : X ◁ ι ≫ h = 0 := by
  let : ExactPairing (Xᘁ : C) X := BraidedCategory.exactPairing_swap X (Xᘁ : C)
  have h1 := hι ((λ_ _).inv ≫ η_ (Xᘁ : C) X ▷ E.obj ≫ (α_ _ _ _).hom ≫ (Xᘁ : C) ◁ h) fun Y => by
    calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ E.coaction Y ≫ η_ (Xᘁ : C) X ▷ (E.obj ⊗ Y)) ⊗≫
          (Xᘁ : C) ◁ h ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ η_ (Xᘁ : C) X ▷ Y ⊗≫
          (Xᘁ : C) ◁ (X ◁ E.coaction Y ≫ (α_ _ _ _).inv ≫ h ▷ Y) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = 0 := by rw [hh Y]; simp [monoidalComp]
  calc X ◁ ι ≫ h
      = 𝟙 _ ⊗≫ (X ◁ η_ (Xᘁ : C) X ⊗≫ ε_ (Xᘁ : C) X ▷ X) ▷ B ⊗≫ X ◁ ι ⊗≫ h := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ η_ (Xᘁ : C) X ▷ B ⊗≫ (ε_ (Xᘁ : C) X ▷ (X ⊗ B) ≫ 𝟙_ C ◁ (X ◁ ι ≫ h)) ⊗≫
          𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ (Xᘁ : C) X ▷ B ≫ ((Xᘁ : C) ⊗ X) ◁ ι) ⊗≫
          (X ⊗ (Xᘁ : C)) ◁ h ⊗≫ ε_ (Xᘁ : C) X ▷ Z ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (ι ≫ (λ_ _).inv ≫ η_ (Xᘁ : C) X ▷ E.obj ≫ (α_ _ _ _).hom ≫
          (Xᘁ : C) ◁ h) ⊗≫ ε_ (Xᘁ : C) X ▷ Z ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 0 := by rw [h1]; simp [monoidalComp]

include k in
/-- With trivial Müger centre the element matched with a nonzero integral is not zero. -/
theorem copairing_integral_ne_zero [IsAlgClosed k] [Simple (𝟙_ C)] (hC : IsUnimodularCategory k C)
    (hF : TensorCat.HasTrivialMugerCenter C) {l : E.obj ⟶ 𝟙_ C} (hl : E.IsTwoSidedIntegral l)
    (hl0 : l ≠ 0) : E.copairing ≫ l ▷ E.obj ≫ (λ_ E.obj).hom ≠ 0 := by
  intro h0
  obtain ⟨B, ι, _, u, hu, hι⟩ := E.exists_copairing_image
  have := (IsFiniteTensorCategory.mono_epi_whiskerRight k ι B).1 inferInstance
  have hq : ι ≫ cokernel.π ι = 0 := cokernel.condition ι
  -- the unit
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : 𝟙_ C ⟶ B, e₁ ≫ ι = E.one := by
    refine ⟨Abelian.monoLift ι E.one ?_, Abelian.monoLift_comp _ _ _⟩
    have hz : E.coaction (𝟙_ C) ≫ cokernel.π ι ▷ 𝟙_ C = 0 := by
      rw [← hu, Category.assoc, ← comp_whiskerRight, hq]; simp
    rw [E.coaction_unit] at hz
    calc E.one ≫ cokernel.π ι = ((λ_ _).inv ≫ E.one ▷ 𝟙_ C ≫
          cokernel.π ι ▷ 𝟙_ C) ≫ (ρ_ _).hom := by
          simp [unitors_inv_equal]
      _ = 0 := by
          simp only [Category.assoc] at hz
          rw [hz]; simp
  -- the product
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : B ⊗ B ⟶ B, m₁ ≫ ι = (ι ⊗ₘ ι) ≫ E.mul := by
    refine ⟨Abelian.monoLift ι ((ι ⊗ₘ ι) ≫ E.mul) ?_, Abelian.monoLift_comp _ _ _⟩
    rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc]
    refine E.whiskerRight_eq_zero_of_coaction hι _ fun X => ?_
    have h := E.whiskerLeft_eq_zero_of_coaction hι
      (X := X) (E.coaction X ▷ E.obj ≫ (α_ _ _ _).hom ≫ E.obj ◁ (β_ X E.obj).hom ≫
        (α_ _ _ _).inv ≫ (E.mul ≫ cokernel.π ι) ▷ X) fun Y => by
        calc _ = E.coaction (X ⊗ Y) ≫ cokernel.π ι ▷ (X ⊗ Y) ≫ (α_ _ _ _).inv := by
              rw [E.coaction_tensor]; monoidal
          _ = 0 := by
              rw [← hu, Category.assoc, ← comp_whiskerRight_assoc, hq]; simp
    calc _ = (E.coaction X ▷ B ≫ (E.obj ⊗ X) ◁ ι) ≫ (α_ _ _ _).hom ≫
          E.obj ◁ (β_ X E.obj).hom ≫ (α_ _ _ _).inv ≫ (E.mul ≫ cokernel.π ι) ▷ X := by
          simp only [Category.assoc, comp_whiskerRight]
          rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            braiding_naturality_right]
          simp
      _ = _ := by
          rw [← whisker_exchange, Category.assoc, h]
  -- the coproduct
  obtain ⟨Δ₁, hΔ₁⟩ : ∃ Δ₁ : B ⟶ B ⊗ B, Δ₁ ≫ (ι ⊗ₘ ι) = ι ≫ E.comul := by
    have : Mono (ι ⊗ₘ ι) := by
      have := (IsFiniteTensorCategory.mono_epi_whiskerLeft k E.obj ι).1 inferInstance
      rw [MonoidalCategory.tensorHom_def]
      exact mono_comp _ _
    refine ⟨Abelian.monoLift (ι ⊗ₘ ι) (ι ≫ E.comul) ?_, Abelian.monoLift_comp _ _ _⟩
    rw [Category.assoc]
    refine hι _ fun X => ?_
    calc E.coaction X ≫ (E.comul ≫ cokernel.π (ι ⊗ₘ ι)) ▷ X
        = (E.coaction X ≫ E.comul ▷ X) ≫ cokernel.π (ι ⊗ₘ ι) ▷ X := by simp
      _ = u X ≫ (ι ▷ X ≫ E.obj ◁ (u X ≫ ι ▷ X)) ≫ (α_ _ _ _).inv ≫
            cokernel.π (ι ⊗ₘ ι) ▷ X := by
          rw [← E.coaction_assoc]; simp only [Category.assoc, hu]; rw [reassoc_of% (hu X)]
      _ = u X ≫ B ◁ u X ≫ (α_ _ _ _).inv ≫ ((ι ⊗ₘ ι) ≫ cokernel.π (ι ⊗ₘ ι)) ▷ X := by
          rw [← whisker_exchange, MonoidalCategory.tensorHom_def']
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
          monoidal
      _ = 0 := by rw [cokernel.condition]; simp
  -- the invariant morphism
  obtain ⟨S, hS⟩ := E.exists_antipode
  have hεm : E.mul ≫ E.counit = (E.counit ⊗ₘ E.counit) ≫ (λ_ _).hom := by
    have h := E.mul_action (𝟙_ C)
    rw [E.counit_action, rightUnitor_naturality_assoc] at h
    rw [← cancel_epi (ρ_ (E.obj ⊗ E.obj)).hom, h, MonoidalCategory.tensorHom_def']
    calc _ = 𝟙 _ ⊗≫ E.obj ◁ E.counit ⊗≫ E.counit ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by monoidal
  obtain ⟨M, hM0, hM⟩ := TensorCat.exists_invariant_of_mono k E.mul_assoc' E.one_mul' E.mul_one'
    E.comul_assoc E.counit_comul E.comul_counit hS E.mul_comul E.one_comul E.one_counit hεm
    ι he₁ hm₁ hΔ₁
  -- it is invariant under all of `E`
  have hinv : E.obj ◁ (M ≫ ι) ≫ E.mul = E.counit ▷ B ≫ (λ_ B).hom ≫ M ≫ ι := by
    refine E.hom_ext_action fun X => ?_
    simp only [comp_whiskerRight _ _ X, Category.assoc, E.mul_action]
    rw [whisker_assoc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    obtain ⟨g, hg⟩ : ∃ g : B ⊗ X ⟶ X, g = (M ≫ ι) ▷ X ≫ E.action X := ⟨_, rfl⟩
    have hB : B ◁ g ≫ ι ▷ X ≫ E.action X = (ι ≫ E.counit) ▷ (B ⊗ X) ≫ (λ_ _).hom ≫ g := by
      calc B ◁ g ≫ ι ▷ X ≫ E.action X
          = B ◁ ((M ≫ ι) ▷ X) ≫ (ι ▷ (E.obj ⊗ X) ≫ E.obj ◁ E.action X) ≫ E.action X := by
            rw [← whisker_exchange, hg, MonoidalCategory.whiskerLeft_comp]; simp
        _ = (α_ _ _ _).inv ≫ (B ◁ (M ≫ ι) ≫ ι ▷ E.obj ≫ E.mul) ▷ X ≫ E.action X := by
            simp only [comp_whiskerRight _ _ X, Category.assoc, E.mul_action]; monoidal
        _ = _ := by rw [hM, hg]; monoidal
    have hK : TensorCat.mugerCenter C (Limits.image g) := fun Y _ => by
      have he := (IsFiniteTensorCategory.mono_epi_whiskerLeft k B (factorThruImage g)).2
        inferInstance
      have hA : ι ▷ Limits.image g ≫ E.action _ =
          (ι ≫ E.counit) ▷ Limits.image g ≫ (λ_ _).hom := by
        rw [← cancel_epi (B ◁ factorThruImage g), ← cancel_mono (Limits.image.ι g)]
        simp only [Category.assoc]
        rw [← E.action_naturality, ← whisker_exchange_assoc,
          ← MonoidalCategory.whiskerLeft_comp_assoc, Limits.image.fac, hB,
          whisker_exchange_assoc, leftUnitor_naturality_assoc, Limits.image.fac]
      have h1 : (β_ (Limits.image g) Y).inv = (β_ Y (Limits.image g)).hom := by
        rw [← E.coaction_cross Y (Limits.image g), ← hu]
        calc _ = 𝟙 _ ⊗≫ u Y ▷ Limits.image g ⊗≫
              (ι ▷ (Y ⊗ Limits.image g) ≫ E.obj ◁ (β_ Y (Limits.image g)).hom) ⊗≫
              E.action (Limits.image g) ▷ Y ⊗≫ 𝟙 _ := by monoidal
          _ = 𝟙 _ ⊗≫ u Y ▷ Limits.image g ⊗≫ B ◁ (β_ Y (Limits.image g)).hom ⊗≫
              (ι ▷ Limits.image g ≫ E.action _) ▷ Y ⊗≫ 𝟙 _ := by
              rw [← whisker_exchange]; monoidal
          _ = 𝟙 _ ⊗≫ u Y ▷ Limits.image g ⊗≫
              (B ◁ (β_ Y (Limits.image g)).hom ≫ (ι ≫ E.counit) ▷ (Limits.image g ⊗ Y)) ⊗≫
              𝟙 _ := by rw [hA]; monoidal
          _ = ((u Y ≫ ι ▷ Y) ≫ E.counit ▷ Y ≫ (λ_ Y).hom) ▷ Limits.image g ≫
              (β_ Y (Limits.image g)).hom := by
              rw [whisker_exchange]; monoidal
          _ = _ := by rw [hu, E.coaction_counit]; simp
      rw [TensorCat.Centralize, ← h1, Iso.hom_inv_id]
    obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := hF _ hK
    have hsum : g = ∑ s, (factorThruImage g ≫ e.hom ≫ b.π s) ≫
        b.ι s ≫ e.inv ≫ Limits.image.ι g := by
      have he : e.hom ≫ (∑ s, b.π s ≫ b.ι s) ≫ e.inv = 𝟙 _ := by rw [IsBilimit.total hb]; simp
      calc g = factorThruImage g ≫ (e.hom ≫ (∑ s, b.π s ≫ b.ι s) ≫ e.inv) ≫
            Limits.image.ι g := by rw [he]; simp
        _ = _ := by simp [Preadditive.comp_sum, Preadditive.sum_comp]
    have hE : E.obj ◁ g ≫ E.action X = E.counit ▷ (B ⊗ X) ≫ (λ_ _).hom ≫ g := by
      conv_lhs => rw [hsum]
      conv_rhs => rw [hsum]
      simp only [whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [MonoidalCategory.whiskerLeft_comp_assoc, E.action_naturality, E.counit_action,
        Category.assoc, ← rightUnitor_naturality_assoc, whisker_exchange_assoc, ← unitors_equal]
      simp
    rw [← hg, hE, hg]
    monoidal
  -- so it is seen by the integral, which vanishes on `B`
  obtain ⟨l₀, L₀, hl₀, hL₀, hLl, hline, -⟩ := exists_integral_cointegral k hC E
  obtain ⟨c, rfl⟩ := hline l hl
  have hM' := TensorCat.invariant_eq_comp_antipode E.mul_assoc' E.one_mul' E.mul_one' E.comul_assoc
    E.counit_comul E.comul_counit hS E.mul_comul hl₀.1 hL₀.1 hLl hinv
  have hc : c ≠ 0 := fun h => hl0 (by rw [h, zero_smul])
  have hιl : ι ≫ (c • l₀) = 0 := hι _ fun X => by
    have h := E.copairing_form_action (c • l₀) X
    rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at h
    rw [← cancel_epi (λ_ X).hom, ← cancel_mono (λ_ X).hom, comp_zero, zero_comp, Category.assoc,
      Category.assoc, ← h]
  rw [Linear.comp_smul, smul_eq_zero_iff_right hc] at hιl
  rw [Category.assoc, reassoc_of% hιl, zero_comp, comp_zero] at hM'
  exact hM0 ((cancel_mono ι).1 (by rw [hM', zero_comp]))

include k in
/-- With trivial Müger centre there is a factorizing pair with value one, and every nonzero
integral has a multiple in one. -/
theorem exists_isFactorizingPair [IsAlgClosed k] [Simple (𝟙_ C)] (hC : IsUnimodularCategory k C)
    (hF : TensorCat.HasTrivialMugerCenter C) :
    (∃ (l : E.obj ⟶ 𝟙_ C) (L : 𝟙_ C ⟶ E.obj),
      E.IsTwoSidedIntegral l ∧ E.IsTwoSidedCointegral L ∧ L ≫ l = 𝟙 (𝟙_ C) ∧
        E.IsFactorizingPair l L) ∧
    ∀ l : E.obj ⟶ 𝟙_ C, E.IsTwoSidedIntegral l → l ≠ 0 →
      ∃ (a : k) (L : 𝟙_ C ⟶ E.obj),
        E.IsTwoSidedCointegral L ∧ L ≫ (a • l) = 𝟙 (𝟙_ C) ∧
          E.IsFactorizingPair (a • l) L := by
  have main : ∀ l : E.obj ⟶ 𝟙_ C, E.IsTwoSidedIntegral l → l ≠ 0 →
      ∃ (a : k) (L : 𝟙_ C ⟶ E.obj),
        E.IsTwoSidedCointegral L ∧ L ≫ (a • l) = 𝟙 (𝟙_ C) ∧
          E.IsFactorizingPair (a • l) L := fun l hl hl0 => by
    obtain ⟨a, L, -, h⟩ := E.exists_smul_isFactorizingPair k hC hF hl hl0
      (E.copairing_integral_ne_zero k hC hF hl hl0)
    exact ⟨a, L, h⟩
  obtain ⟨l, L, hl, -, hLl, -, -⟩ := exists_integral_cointegral k hC E
  obtain ⟨a, L', hL', hLl', hp⟩ := main l hl fun h =>
    id_nonzero (𝟙_ C) (by rw [← hLl, h, comp_zero])
  refine ⟨⟨a • l, L', ⟨?_, ?_⟩, hL', hLl', hp⟩, main⟩
  · simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, hl.1]
  · simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, hl.2]

end CategoryTheory.RibbonCategory.LyubashenkoEnd
