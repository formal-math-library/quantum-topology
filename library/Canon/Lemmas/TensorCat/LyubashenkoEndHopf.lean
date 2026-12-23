/-
The Lyubashenko end as a Hopf algebra object, and its integrals under the antipode.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.TwoSidedIntegrals
import Canon.Lemmas.CategoryTheory.Monoidal.AntipodeInverse
import Canon.Lemmas.TensorCat.LyubashenkoEndAntipode
import Canon.Lemmas.TensorCat.LyubashenkoEndFourier
import Canon.Lemmas.TensorCat.LyubashenkoEndIntegral

/-!
# The Hopf algebra `∫_X X ⊗ X*` and the axioms on its integrals

An end with Lyubashenko's structure morphisms is a Hopf algebra object with the given antipode.
Hence a form is a two-sided integral as soon as it absorbs on the second factor, and for an
element that absorbs on the left, normalised by such a form, being two-sided is the same as being
fixed by the antipode.  A normalised two-sided pair is fixed by the antipode.

## Main results

* `LyubashenkoEnd.hopfObj`: the Hopf algebra object.
* `LyubashenkoEnd.isTwoSidedIntegral_iff_comul`: two-sidedness of an integral is automatic.
* `LyubashenkoEnd.isTwoSidedCointegral_iff_antipode`: two-sidedness of a normalised cointegral is
  invariance under the antipode.
* `HopfPairing.integralElement_right`: the same for any Hopf algebra object.
* `LyubashenkoEnd.antipode_comp_integral`, `LyubashenkoEnd.cointegral_comp_antipode`.
-/

universe v u

namespace CategoryTheory.RibbonCategory.LyubashenkoEnd

open MonoidalCategory BraidedCategory
open scoped _root_.CategoryTheory.MonObj ComonObj HopfObj

/-- An element fixed by a split epimorphic antipode which absorbs on the left absorbs on the
right. -/
theorem _root_.CategoryTheory.HopfPairing.integralElement_right {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] {X : C} [HopfObj X] (L : 𝟙_ C ⟶ X) (T : X ⟶ X)
    (hT : T ≫ 𝒮[X] = 𝟙 X) (hS : L ≫ 𝒮[X] = L)
    (hL : (λ_ X).inv ≫ L ▷ X ≫ μ[X] = ε[X] ≫ L) :
    (ρ_ X).inv ≫ X ◁ L ≫ μ[X] = ε[X] ≫ L := by
  have h := congrArg (· ≫ 𝒮[X]) hL
  simp only [Category.assoc, HopfObj.mul_antipode, hS] at h
  have e : (λ_ X).inv ≫ L ▷ X ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ μ[X] =
      𝒮[X] ≫ (ρ_ X).inv ≫ X ◁ L ≫ μ[X] :=
    calc _ = (λ_ X).inv ≫ ((L ≫ 𝒮[X]) ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ μ[X] := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      _ = ((λ_ X).inv ≫ 𝟙_ C ◁ 𝒮[X]) ≫ (L ▷ X ≫ (β_ X X).hom) ≫ μ[X] := by
          rw [hS, tensorHom_def']
          simp
      _ = _ := by
          rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left,
            ← leftUnitor_inv_naturality]
          simp
  rw [e] at h
  calc (ρ_ X).inv ≫ X ◁ L ≫ μ[X]
    _ = T ≫ 𝒮[X] ≫ (ρ_ X).inv ≫ X ◁ L ≫ μ[X] := by rw [reassoc_of% hT]
    _ = T ≫ (𝒮[X] ≫ ε[X]) ≫ L := by rw [h, HopfObj.antipode_counit]
    _ = _ := by rw [Category.assoc, reassoc_of% hT]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] (E : LyubashenkoEnd C)

/-- The counit of the end is multiplicative. -/
theorem mul_counit : E.mul ≫ E.counit = (E.counit ⊗ₘ E.counit) ≫ (λ_ (𝟙_ C)).hom := by
  have h := E.mul_action (𝟙_ C)
  rw [E.counit_action, rightUnitor_naturality_assoc] at h
  rw [← cancel_epi (ρ_ (E.obj ⊗ E.obj)).hom, h, MonoidalCategory.tensorHom_def']
  simp only [Category.assoc, unitors_equal, rightUnitor_naturality]
  monoidal

/-- The end is a Hopf algebra object. -/
@[instance_reducible]
def hopfObj : HopfObj E.obj where
  one := E.one
  mul := E.mul
  one_mul := E.one_mul'
  mul_one := E.mul_one'
  mul_assoc := E.mul_assoc'
  counit := E.counit
  comul := E.comul
  counit_comul := by
    rw [← cancel_mono (λ_ E.obj).hom, Category.assoc, E.counit_comul, Iso.inv_hom_id]
  comul_counit := by
    rw [← cancel_mono (ρ_ E.obj).hom, Category.assoc, E.comul_counit, Iso.inv_hom_id]
  comul_assoc := E.comul_assoc.symm
  mul_comul := E.mul_comul
  one_comul := by
    refine E.one_comul.trans ?_
    rfl
  mul_counit := by
    refine E.mul_counit.trans ?_
    rfl
  one_counit := E.one_counit
  antipode := E.antipode
  antipode_left := E.antipode_left
  antipode_right := E.antipode_right

/-- A form is a two-sided integral exactly when it absorbs on the second factor. -/
theorem isTwoSidedIntegral_iff_comul {l : E.obj ⟶ 𝟙_ C} :
    E.IsTwoSidedIntegral l ↔ E.comul ≫ E.obj ◁ l ≫ (ρ_ E.obj).hom = l ≫ E.one :=
  ⟨fun h => h.1, E.isTwoSidedIntegral_of_right⟩

variable {E} {l : E.obj ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ E.obj}

/-- The antipode fixes the integral of a normalised two-sided pair. -/
theorem antipode_comp_integral (hl : E.IsTwoSidedIntegral l) (hL : E.IsTwoSidedCointegral L)
    (hLl : L ≫ l = 𝟙 _) : E.antipode ≫ l = l := by
  conv_lhs => rw [← antipode_eq hl hLl hL E.antipode_left]
  have h2 : E.comul ≫ l ▷ E.obj ≫ (λ_ E.obj).hom = l ≫ E.one := hl.2
  calc _ = 𝟙 _ ⊗≫ E.obj ◁ (L ≫ E.comul) ⊗≫ (β_ E.obj E.obj).hom ▷ E.obj ⊗≫
        (E.obj ◁ (E.mul ≫ l) ≫ l ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        simp only [Category.assoc]; monoidal
    _ = 𝟙 _ ⊗≫ E.obj ◁ (L ≫ E.comul) ⊗≫ ((β_ E.obj E.obj).hom ≫ l ▷ E.obj) ▷ E.obj ⊗≫
          (E.mul ≫ l) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ E.obj ◁ (L ≫ E.comul ≫ l ▷ E.obj ≫ (λ_ E.obj).hom) ⊗≫ (E.mul ≫ l) ⊗≫ 𝟙 _ := by
        rw [← braiding_naturality_right, braiding_tensorUnit_right]; monoidal
    _ = (ρ_ E.obj).inv ≫ (E.obj ◁ E.one ≫ E.mul) ≫ l := by
        rw [h2, reassoc_of% hLl]; monoidal
    _ = l := by rw [E.mul_one', Iso.inv_hom_id_assoc]

/-- A normalised integral and left absorbing element make the antipode invertible. -/
theorem isIso_antipode (hl : E.IsTwoSidedIntegral l)
    (hL : (λ_ E.obj).inv ≫ L ▷ E.obj ≫ E.mul = E.counit ≫ L) (hLl : L ≫ l = 𝟙 _) :
    IsIso E.antipode :=
  @AntipodeInverse.isIso_antipode _ _ _ _ E.obj E.hopfObj l L hl.1 hL hLl

/-- The antipode fixes the cointegral of a normalised two-sided pair. -/
theorem cointegral_comp_antipode (hl : E.IsTwoSidedIntegral l) (hL : E.IsTwoSidedCointegral L)
    (hLl : L ≫ l = 𝟙 _) : L ≫ E.antipode = L := by
  have := isIso_antipode hl hL.1 hLl
  have h : antipodeInverse l L = inv E.antipode :=
    IsIso.eq_inv_of_hom_inv_id (antipode_comp_antipodeInverse hl hL hLl E.antipode_left)
  conv_lhs => rw [← antipodeInverse_cointegral hL hLl, h, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]

/-- An element which absorbs on the left, normalised by an integral, is a two-sided cointegral
exactly when the antipode fixes it. -/
theorem isTwoSidedCointegral_iff_antipode (hl : E.IsTwoSidedIntegral l)
    (hL : (λ_ E.obj).inv ≫ L ▷ E.obj ≫ E.mul = E.counit ≫ L) (hLl : L ≫ l = 𝟙 _) :
    E.IsTwoSidedCointegral L ↔ L ≫ E.antipode = L := by
  refine ⟨fun h => cointegral_comp_antipode hl h hLl, fun h => ⟨hL, ?_⟩⟩
  have := isIso_antipode hl hL hLl
  exact @HopfPairing.integralElement_right _ _ _ _ E.obj E.hopfObj L (inv E.antipode)
    (IsIso.inv_hom_id _) h hL

end CategoryTheory.RibbonCategory.LyubashenkoEnd
