import Canon.Lemmas.ModularExtension.Mext.EquivalenceFormal
import Canon.Lemmas.TensorCat.Orbit.Center

/-!
# Equivalent extensions through the orbit category of a central involution

Let `E` be a central involution, with object `Z`, of a linear monoidal category `F`, and let
`J₁ : N ⥤ F` and `J₂ : N' ⥤ F` be full and faithful linear monoidal functors from braided
categories whose images carry half-braidings in `F` that restrict to the inverse braiding of
`N` and to the braiding of `N'`, centralize each other and centralize `Z`.  If there is no
non-zero morphism `J₁ x ⟶ J₁ x' ⊗ Z` or `J₂ y ⟶ J₂ y' ⊗ Z`, the two functors stay full and
faithful after passing to the orbit category of `E`, where tensoring with `Z` becomes the
identity; if moreover their images in the orbit category are the same, the categories `N` and
`N'` are braided equivalent, compatibly with functors `ι : B ⥤ N` and `ι' : B ⥤ N'` that
become isomorphic in `F`.

## Main results

* `TensorCat.Orbit.tensorInvolutionIso`: in the orbit category, `V ⊗ Z ≅ V`.
* `TensorCat.isEquivalentExtension_of_centralInvolution`: the equivalence of extensions.
-/

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCat

namespace Orbit

section Contract

variable {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C] {B : CentralInvolution C}

/-- The inverse of the contraction of two factors `Z`. -/
def contractInv (B : CentralInvolution C) (W : C) : W ⟶ (W ⊗ B.Z.1) ⊗ B.Z.1 :=
  (ρ_ W).inv ≫ W ◁ B.ι.inv ≫ (α_ W B.Z.1 B.Z.1).inv

/-- The contraction of two factors `Z` undoes its inverse. -/
@[reassoc (attr := simp)]
theorem contractInv_contract (W : C) : contractInv B W ≫ contract B W = 𝟙 W := by
  simp [contractInv, contract]

end Contract

variable {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C] [Preadditive C]
  {B : CentralInvolution C}

/-- A morphism of the orbit category without twisted part comes from a morphism of `C`. -/
theorem eq_inc_of_f₁_eq_zero {V W : C} (g : (of V : Orbit B) ⟶ of W) (h : g.f₁ = 0) :
    g = inc g.f₀ := by
  ext
  · rfl
  · exact h

variable [MonoidalPreadditive C]

/-- The functor to the orbit category is linear. -/
instance functor_linear (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    (functor B).Linear k where
  map_smul {V W} f r := by
    ext
    · rfl
    · exact (smul_zero (A := V ⟶ W ⊗ B.Z.1) r).symm

/-- In the orbit category, tensoring with the object `Z` of the central involution is
isomorphic to the identity: the isomorphism `V ⊗ Z ≅ V` has no untwisted part, and its twisted
part is the identity of `V ⊗ Z`. -/
def tensorInvolutionIso (B : CentralInvolution C) (V : C) :
    (of (V ⊗ B.Z.1) : Orbit B) ≅ of V where
  hom := ⟨0, 𝟙 (V ⊗ B.Z.1)⟩
  inv := ⟨0, contractInv B V⟩
  hom_inv_id := by
    ext
    · change (0 : V ⊗ B.Z.1 ⟶ V) ≫ 0 + 𝟙 (V ⊗ B.Z.1) ≫ contractInv B V ▷ B.Z.1 ≫
        contract B (V ⊗ B.Z.1) = 𝟙 (V ⊗ B.Z.1)
      rw [contract_tensor, ← comp_whiskerRight, contractInv_contract]
      simp
    · change (0 : V ⊗ B.Z.1 ⟶ V) ≫ contractInv B V + 𝟙 (V ⊗ B.Z.1) ≫ 0 ▷ B.Z.1 = 0
      simp
  inv_hom_id := by
    ext
    · change (0 : V ⟶ V ⊗ B.Z.1) ≫ 0 + contractInv B V ≫ 𝟙 (V ⊗ B.Z.1) ▷ B.Z.1 ≫
        contract B V = 𝟙 V
      simp
    · change (0 : V ⟶ V ⊗ B.Z.1) ≫ 𝟙 (V ⊗ B.Z.1) + contractInv B V ≫ 0 ▷ B.Z.1 = 0
      simp

end Orbit

section Main

variable {B : Type u₄} [Category.{v₄} B] [MonoidalCategory B] [BraidedCategory B]
  {N : Type u₁} [Category.{v₁} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {N' : Type u₂} [Category.{v₂} N'] [Preadditive N'] [Linear ℂ N'] [MonoidalCategory N']
  [BraidedCategory N']
  {F : Type u₃} [Category.{v₃} F] [Preadditive F] [Linear ℂ F] [MonoidalCategory F]
  [MonoidalPreadditive F] [MonoidalLinear ℂ F]

/-- **Equivalent extensions through an orbit category.**  Let `E` be a central involution,
with object `Z`, of a linear monoidal category `F`, and let `J₁ : N ⥤ F` and `J₂ : N' ⥤ F` be
full and faithful linear monoidal functors from braided categories.  Suppose that the objects
`J₁ x` and `J₂ y` carry half-braidings in `F` such that the half-braiding of `J₁ x` at `J₁ x'`
is the image of the inverse braiding of `N`, the half-braiding of `J₂ y` at `J₂ y'` is the
image of the braiding of `N'`, and the half-braidings of `J₁ x` and `J₂ y` centralize each
other and centralize `Z`.  Suppose moreover that there is no non-zero morphism
`J₁ x ⟶ J₁ x' ⊗ Z` or `J₂ y ⟶ J₂ y' ⊗ Z`, and that every `J₁ x` is isomorphic in the orbit
category of `E` to some `J₂ y`, and conversely.  Then braided functors `ι : B ⥤ N` and
`ι' : B ⥤ N'` with a monoidal isomorphism `ι ⋙ J₁ ≅ ι' ⋙ J₂` are equivalent extensions of
`B`. -/
theorem isEquivalentExtension_of_centralInvolution (E : CentralInvolution F) (ι : B ⥤ N)
    [ι.Braided] (ι' : B ⥤ N') [ι'.Braided]
    (J₁ : N ⥤ F) [J₁.Monoidal] [J₁.Full] [J₁.Faithful] [J₁.Additive] [J₁.Linear ℂ]
    (J₂ : N' ⥤ F) [J₂.Monoidal] [J₂.Full] [J₂.Faithful] [J₂.Additive] [J₂.Linear ℂ]
    (τ₁ : ∀ x : N, HalfBraiding (J₁.obj x)) (τ₂ : ∀ y : N', HalfBraiding (J₂.obj y))
    (hτ₁ : ∀ x x' : N,
      ((τ₁ x).β (J₁.obj x')).hom = μ J₁ x x' ≫ J₁.map (β_ x' x).inv ≫ δ J₁ x' x)
    (hτ₂ : ∀ y y' : N',
      ((τ₂ y).β (J₂.obj y')).hom = μ J₂ y y' ≫ J₂.map (β_ y y').hom ≫ δ J₂ y' y)
    (hc : ∀ (x : N) (y : N'),
      ((τ₁ x).β (J₂.obj y)).hom ≫ ((τ₂ y).β (J₁.obj x)).hom = 𝟙 (J₁.obj x ⊗ J₂.obj y))
    (hE₁ : ∀ x : N,
      ((τ₁ x).β E.Z.1).hom ≫ (E.Z.2.β (J₁.obj x)).hom = 𝟙 (J₁.obj x ⊗ E.Z.1))
    (hE₂ : ∀ y : N',
      ((τ₂ y).β E.Z.1).hom ≫ (E.Z.2.β (J₂.obj y)).hom = 𝟙 (J₂.obj y ⊗ E.Z.1))
    (hV₁ : ∀ (x x' : N) (h : J₁.obj x ⟶ J₁.obj x' ⊗ E.Z.1), h = 0)
    (hV₂ : ∀ (y y' : N') (h : J₂.obj y ⟶ J₂.obj y' ⊗ E.Z.1), h = 0)
    (hS₁ : ∀ x : N, ∃ y : N',
      Nonempty ((Orbit.of (J₁.obj x) : Orbit E) ≅ Orbit.of (J₂.obj y)))
    (hS₂ : ∀ y : N', ∃ x : N,
      Nonempty ((Orbit.of (J₁.obj x) : Orbit E) ≅ Orbit.of (J₂.obj y)))
    (κ : ι ⋙ J₁ ≅ ι' ⋙ J₂) (hκ : NatTrans.IsMonoidal κ.hom) :
    IsEquivalentExtension ι ι' := by
  have hfull₁ : (J₁ ⋙ Orbit.functor E).Full :=
    ⟨fun {x x'} g => ⟨J₁.preimage g.f₀, (congrArg Orbit.inc (J₁.map_preimage g.f₀)).trans
      (Orbit.eq_inc_of_f₁_eq_zero g (hV₁ x x' g.f₁)).symm⟩⟩
  have hfull₂ : (J₂ ⋙ Orbit.functor E).Full :=
    ⟨fun {y y'} g => ⟨J₂.preimage g.f₀, (congrArg Orbit.inc (J₂.map_preimage g.f₀)).trans
      (Orbit.eq_inc_of_f₁_eq_zero g (hV₂ y y' g.f₁)).symm⟩⟩
  have hess : (J₁ ⋙ Orbit.functor E).essImage = (J₂ ⋙ Orbit.functor E).essImage := by
    ext A
    constructor
    · rintro ⟨x, ⟨e⟩⟩
      obtain ⟨y, ⟨e'⟩⟩ := hS₁ x
      exact ⟨y, ⟨e'.symm ≪≫ e⟩⟩
    · rintro ⟨y, ⟨e⟩⟩
      obtain ⟨x, ⟨e'⟩⟩ := hS₂ y
      exact ⟨x, ⟨e' ≪≫ e⟩⟩
  have hκ' : NatTrans.IsMonoidal
      ((Functor.associator ι J₁ (Orbit.functor E)).symm ≪≫
        Functor.isoWhiskerRight κ (Orbit.functor E) ≪≫
          Functor.associator ι' J₂ (Orbit.functor E)).hom := by
    change NatTrans.IsMonoidal ((Functor.associator ι J₁ (Orbit.functor E)).inv ≫
      Functor.whiskerRight κ.hom (Orbit.functor E) ≫
        (Functor.associator ι' J₂ (Orbit.functor E)).hom)
    infer_instance
  refine isEquivalentExtension_of_essImage_eq ι ι' (J₁ ⋙ Orbit.functor E)
    (J₂ ⋙ Orbit.functor E) hess
    (fun x => (Orbit.centerObj E ⟨J₁.obj x, τ₁ x⟩ (hE₁ x)).2)
    (fun y => (Orbit.centerObj E ⟨J₂.obj y, τ₂ y⟩ (hE₂ y)).2) ?_ ?_ ?_ _ hκ'
  · intro x x'
    change Orbit.inc ((τ₁ x).β (J₁.obj x')).hom = _
    rw [hτ₁, Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ, Functor.comp_map]
    change _ = (𝟙 _ ≫ Orbit.inc (μ J₁ x x')) ≫ Orbit.inc (J₁.map (β_ x' x).inv) ≫
      Orbit.inc (δ J₁ x' x) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, ← Orbit.inc_comp, ← Orbit.inc_comp]
  · intro y y'
    change Orbit.inc ((τ₂ y).β (J₂.obj y')).hom = _
    rw [hτ₂, Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ, Functor.comp_map]
    change _ = (𝟙 _ ≫ Orbit.inc (μ J₂ y y')) ≫ Orbit.inc (J₂.map (β_ y y').hom) ≫
      Orbit.inc (δ J₂ y' y) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, ← Orbit.inc_comp, ← Orbit.inc_comp]
  · intro x y
    change Orbit.inc ((τ₁ x).β (J₂.obj y)).hom ≫ Orbit.inc ((τ₂ y).β (J₁.obj x)).hom = _
    rw [← Orbit.inc_comp, hc]
    rfl

end Main

end TensorCat
