import Canon.Lemmas.MainEquivalence.Deformations.NaturalDerivation
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Maps to shifts as maps of inverse images

Let the shift by one of a monoidal category be the tensor product with an object `P`, and let maps
`M ⟶ W ⊗ K` be maps `F M ⟶ F W` for a monoidal functor `F`, through a functional on `F K`.  Then the
maps to the shifts of `K` are maps `F M ⟶ F (P ⊗ ⋯ ⊗ P)`.  Composition with a class of degree two on
`K` is composition with a map on `F M`, if both come from one natural derivation.

## Main definitions

* `SatakeTheory.MainEquivalence.tensorPowers P n`: the tensor powers of an object.
* `SatakeTheory.MainEquivalence.shiftTwoTensor j K`: the shift by two as a tensor product.
* `SatakeTheory.MainEquivalence.functionalOf F κ t`: the map `F M ⟶ F W` of a map `M ⟶ W ⊗ K`.
* `SatakeTheory.MainEquivalence.shiftedFunctional j F κ z`: the map of a map to a shift.

## Main results

* `SatakeTheory.MainEquivalence.bijective_shiftedFunctional`: maps to shifts.
* `SatakeTheory.MainEquivalence.NaturalDerivation.shiftedFunctional_comp`: composition with a class.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section Shifts

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The tensor powers of an object. -/
def tensorPowers (P : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => tensorPowers P n ⊗ P

variable [HasShift C ℤ] {P : C} (j : shiftFunctor C (1 : ℤ) ≅ tensorLeft P)

/-- The shift by two as a tensor product. -/
def shiftTwoTensor (K : C) : K⟦(2 : ℤ)⟧ ⟶ (P ⊗ P) ⊗ K :=
  (shiftFunctorAdd' C (1 : ℤ) 1 2 (by norm_num)).hom.app K ≫ j.hom.app (K⟦(1 : ℤ)⟧) ≫
    P ◁ j.hom.app K ≫ (α_ P P K).inv

variable {W : C} {a b c : ℤ} (s : shiftFunctor C a ≅ tensorLeft W)

/-- A shift as a tensor product gives the next one. -/
def nextShift (h : 1 + a = b) : shiftFunctor C b ≅ tensorLeft (W ⊗ P) :=
  shiftFunctorAdd' C (1 : ℤ) a b h ≪≫ Functor.isoWhiskerLeft _ s ≪≫
    Functor.isoWhiskerRight j _ ≪≫ (tensorLeftTensor _ _).symm

/-- The next shift on objects. -/
theorem nextShift_hom_app (h : 1 + a = b) (K : C) :
    (nextShift j s h).hom.app K = (shiftFunctorAdd' C (1 : ℤ) a b h).hom.app K ≫
      s.hom.app (K⟦(1 : ℤ)⟧) ≫ W ◁ j.hom.app K ≫ (α_ W P K).inv :=
  rfl

/-- Two more shifts. -/
theorem shiftFunctorAdd'_inv_comp_nextShift (h₁ : 1 + a = b) (h₂ : 1 + b = c) (h : 2 + a = c)
    (K : C) : (shiftFunctorAdd' C (2 : ℤ) a c h).inv.app K ≫
      (nextShift j (nextShift j s h₁) h₂).hom.app K = s.hom.app (K⟦(2 : ℤ)⟧) ≫
        W ◁ shiftTwoTensor j K ≫ (α_ W (P ⊗ P) K).inv ≫ (α_ W P P).inv ▷ K := by
  have h₃ := shiftFunctorAdd'_assoc_hom_app (C := C) (1 : ℤ) 1 a 2 b c (by norm_num) h₁
    (by omega) K
  have h₄ : s.hom.app (K⟦(2 : ℤ)⟧) ≫
      W ◁ (shiftFunctorAdd' C (1 : ℤ) 1 2 (by norm_num)).hom.app K = _ :=
    (s.hom.naturality _).symm
  refine (cancel_epi ((shiftFunctorAdd' C (2 : ℤ) a c h).hom.app K)).1 ?_
  refine (Iso.hom_inv_id_app_assoc _ _ _).trans ?_
  rw [nextShift_hom_app, nextShift_hom_app, shiftTwoTensor]
  simp only [MonoidalCategory.whiskerLeft_comp, assoc]
  rw [reassoc_of% h₄, reassoc_of% h₃, ← associator_inv_naturality_right_assoc, pentagon_inv]
  rfl

/-- The shifts as tensor products. -/
def shiftTensor : ∀ n : ℕ, shiftFunctor C (n : ℤ) ≅ tensorLeft (tensorPowers P n)
  | 0 => shiftFunctorZero' C _ Nat.cast_zero ≪≫ (leftUnitorNatIso C).symm
  | n + 1 => nextShift j (shiftTensor n) (by push_cast; ring)

end Shifts

section Functionals

variable {C C₀ : Type*} [Category* C] [Category* C₀] [MonoidalCategory C] [MonoidalCategory C₀]
  (F : C ⥤ C₀) [F.Monoidal] {K : C} (κ : F.obj K ⟶ 𝟙_ C₀) {M W : C} (t : M ⟶ W ⊗ K)

/-- The functional on `F M` of a map `M ⟶ W ⊗ K` and a functional on `F K`. -/
def functionalOf : F.obj M ⟶ F.obj W :=
  F.map t ≫ δ F W K ≫ F.obj W ◁ κ ≫ (ρ_ _).hom

/-- Maps on the factor that stays. -/
theorem functionalOf_comp_whiskerRight {W' : C} (a : W ⟶ W') :
    functionalOf F κ (t ≫ a ▷ K) = functionalOf F κ t ≫ F.map a := by
  rw [functionalOf, functionalOf, F.map_comp, assoc, ← δ_natural_left_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality, assoc, assoc, assoc]

/-- Maps on the factor of the functional. -/
theorem functionalOf_comp_whiskerLeft {Q : C} (u : K ⟶ Q ⊗ K) :
    functionalOf F κ (t ≫ W ◁ u ≫ (α_ W Q K).inv) =
      F.map t ≫ δ F W K ≫ F.obj W ◁ functionalOf F κ u ≫ μ F W Q := by
  have h : F.map (α_ W Q K).inv ≫ δ F (W ⊗ Q) K = δ F W (Q ⊗ K) ≫ F.obj W ◁ δ F Q K ≫
      (α_ _ _ _).inv ≫ μ F W Q ▷ F.obj K := by
    have h := congrArg (· ≫ μ F W Q ▷ F.obj K) (associativity_inv F W Q K)
    simp only [assoc, Functor.Monoidal.whiskerRight_δ_μ, comp_id] at h
    exact h.symm
  simp only [functionalOf, F.map_comp, assoc, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% h, ← δ_natural_right_assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
    ← associator_inv_naturality_right_assoc, rightUnitor_tensor_hom, assoc, Iso.inv_hom_id_assoc]

end Functionals

variable {C C₀ C₁ : Type*} [Category* C] [Category* C₀] [Category* C₁] [MonoidalCategory C]
  [MonoidalCategory C₀] [MonoidalCategory C₁]

/-- The composite with a second functor. -/
theorem map_functionalOf (F : C ⥤ C₀) [F.Monoidal] (G : C₀ ⥤ C₁) [G.Monoidal] {K M W : C}
    (κ : F.obj K ⟶ 𝟙_ C₀) (t : M ⟶ W ⊗ K) :
    G.map (functionalOf F κ t) = functionalOf (F ⋙ G) (G.map κ ≫ η G) t := by
  rw [functionalOf, G.map_comp, G.map_comp, G.map_comp, ← right_unitality_hom G (F.obj W),
    ← δ_natural_right_assoc, functionalOf, MonoidalCategory.whiskerLeft_comp, assoc, comp_δ, assoc]
  rfl

variable [BraidedCategory C₁]

/-- Maps with coefficients on the second factor to the unit. -/
theorem leibnizRight_unit {L M N : C₁} (y : N ⟶ 𝟙_ C₁ ⊗ L) :
    leibnizRight (𝟙 M) y ≫ (ρ_ M).hom ▷ L = M ◁ (y ≫ (λ_ L).hom) := by
  simp only [leibnizRight, tensorμ, braiding_tensorUnit_left]
  monoidal

variable [Preadditive C₁] [MonoidalPreadditive C₁]

/-- A natural derivation on functionals. -/
theorem NaturalDerivation.app_comp_functionalOf {U : C ⥤ C₁} [U.Monoidal] {L : C₁}
    (E : NaturalDerivation U L) {K M W : C} (hW : E.app W = 0) (κ : U.obj K ⟶ 𝟙_ C₁)
    (t : M ⟶ W ⊗ K) : E.app M ≫ functionalOf U κ t ▷ L =
      U.map t ≫ δ U W K ≫ U.obj W ◁ (E.app K ≫ κ ▷ L ≫ (λ_ L).hom) := by
  have h := E.tensor W K
  rw [hW, leibniz, leibnizLeft, MonoidalPreadditive.zero_tensor, Limits.zero_comp, zero_add] at h
  have h₂ : E.app (W ⊗ K) ≫ δ U W K ▷ L = δ U W K ≫ leibnizRight (𝟙 _) (E.app K) := by
    rw [← cancel_epi (μ U W K), reassoc_of% h, Functor.Monoidal.whiskerRight_μ_δ, comp_id,
      Functor.Monoidal.μ_δ_assoc]
  have h₃ := leibnizRight_comp_tensorHom (𝟙 (U.obj W)) (E.app K) (𝟙 _) κ
  rw [functionalOf, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight, ← assoc (E.app M),
    ← E.naturality, assoc, reassoc_of% h₂, ← id_tensorHom, reassoc_of% h₃, leibnizRight_unit, assoc]

variable {F : C ⥤ C₀} [F.Monoidal] {G : C₀ ⥤ C₁} [G.Monoidal] {L : C₁}

/-- **Functionals and natural derivations.**  If a natural derivation that is zero on `W` gives a
map `f` on `F M` and a map `ψ` on `F K`, then `ψ` after a map `M ⟶ W ⊗ K` is the functional of this
map after `f`. -/
theorem NaturalDerivation.comp_functionalOf [G.Faithful] {K M W Q : C} {κ : F.obj K ⟶ 𝟙_ C₀}
    (E : NaturalDerivation (F ⋙ G) L) (hW : E.app W = 0) (l : L ⟶ G.obj (F.obj Q))
    {ψ : F.obj K ⟶ F.obj Q} (hψ : E.app K ≫ (G.map κ ≫ η G) ▷ L ≫ (λ_ L).hom ≫ l = G.map ψ)
    {f : F.obj M ⟶ F.obj M ⊗ F.obj Q} (hf : G.map f ≫ δ G _ _ = E.app M ≫ _ ◁ l)
    (t : M ⟶ W ⊗ K) :
    F.map t ≫ δ F W K ≫ F.obj W ◁ ψ = f ≫ functionalOf F κ t ▷ F.obj Q := by
  have h := E.app_comp_functionalOf hW (G.map κ ≫ η G) t
  rw [← map_functionalOf] at h
  refine G.map_injective ((cancel_mono (δ G _ _)).1 ?_)
  rw [G.map_comp, G.map_comp, G.map_comp, assoc, assoc, assoc, ← δ_natural_left, reassoc_of% hf,
    ← δ_natural_right, ← hψ]
  refine Eq.trans ?_ (((congrArg (· ≫ _ ◁ l) h).symm.trans (assoc _ _ _)).trans
    (congrArg (E.app M ≫ ·) (whisker_exchange _ _).symm))
  simp only [comp_δ, assoc, MonoidalCategory.whiskerLeft_comp]
  rfl

variable [HasShift C ℤ] {P K M : C} (j : shiftFunctor C (1 : ℤ) ≅ tensorLeft P)

/-- The functional of a map to a shift. -/
def shiftedFunctional (F : C ⥤ C₀) [F.Monoidal] (κ : F.obj K ⟶ 𝟙_ C₀) {n : ℕ}
    (z : ShiftedHom M K (n : ℤ)) : F.obj M ⟶ F.obj (tensorPowers P n) :=
  functionalOf F κ (z ≫ (shiftTensor j n).hom.app K)

/-- **Maps to shifts are maps of inverse images.** -/
theorem bijective_shiftedFunctional {κ : F.obj K ⟶ 𝟙_ C₀}
    (hκ : ∀ W : C, Function.Bijective (functionalOf F κ (M := M) (W := W))) (n : ℕ) :
    Function.Bijective (shiftedFunctional j F κ (M := M) (n := n)) :=
  (hκ _).comp ((shiftTensor j n).app K).homToEquiv.bijective

/-- **Composition with a class of degree two** is composition with the map of a natural
derivation. -/
theorem NaturalDerivation.shiftedFunctional_comp [G.Faithful] {κ : F.obj K ⟶ 𝟙_ C₀}
    (E : NaturalDerivation (F ⋙ G) L) (hE : ∀ n, E.app (tensorPowers P n) = 0)
    (l : L ⟶ G.obj (F.obj (P ⊗ P))) {ξ : ShiftedHom K K (2 : ℤ)}
    (hξ : E.app K ≫ (G.map κ ≫ η G) ▷ L ≫ (λ_ L).hom ≫ l =
      G.map (functionalOf F κ (ξ ≫ shiftTwoTensor j K)))
    {f : F.obj M ⟶ F.obj M ⊗ F.obj (P ⊗ P)} (hf : G.map f ≫ δ G _ _ = E.app M ≫ _ ◁ l)
    {n : ℕ} (h : (2 : ℤ) + n = (n + 2 : ℕ)) (z : ShiftedHom M K (n : ℤ)) :
    shiftedFunctional j F κ (z.comp ξ h) =
      f ≫ shiftedFunctional j F κ z ▷ _ ≫ μ F _ _ ≫ F.map (α_ (tensorPowers P n) P P).inv := by
  have key := E.comp_functionalOf (hE n) l hξ hf (z ≫ (shiftTensor j n).hom.app K)
  have hz : z.comp ξ h ≫ (shiftTensor j (n + 2)).hom.app K =
      ((z ≫ (shiftTensor j n).hom.app K) ≫ tensorPowers P n ◁ (ξ ≫ shiftTwoTensor j K) ≫
        (α_ _ (P ⊗ P) K).inv) ≫ (α_ (tensorPowers P n) P P).inv ▷ K := by
    have h₁ := shiftFunctorAdd'_inv_comp_nextShift j (shiftTensor j n) (b := (n + 1 : ℕ))
      (by push_cast; ring) (by push_cast; ring) h K
    have h₂ : ξ⟦(n : ℤ)⟧' ≫ (shiftTensor j n).hom.app (K⟦(2 : ℤ)⟧) =
        (shiftTensor j n).hom.app K ≫ tensorPowers P n ◁ ξ := (shiftTensor j n).hom.naturality ξ
    refine (assoc _ _ _).trans ((congrArg (z ≫ ·) ((assoc _ _ _).trans
      (congrArg (_ ≫ ·) h₁))).trans ?_)
    rw [reassoc_of% h₂]
    simp only [MonoidalCategory.whiskerLeft_comp, assoc]
  refine (congrArg (functionalOf F κ) hz).trans ((functionalOf_comp_whiskerRight F κ _ _).trans ?_)
  rw [functionalOf_comp_whiskerLeft, assoc, assoc, assoc, reassoc_of% key]
  rfl

end SatakeTheory.MainEquivalence
