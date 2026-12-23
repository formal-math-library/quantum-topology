/-
The action of the Drinfeld centre on a bimodule category equivalent to the identity bimodule
category is fully faithful.
-/
import Canon.Lemmas.TensorCat.Dual.ZigzagProjective
import Canon.Lemmas.TensorCat.TCSep.ActCenter

/-!
# The centre acts fully faithfully on an invertible bimodule category

Let `C` be a finite tensor category and let `Z` be a bimodule category from `C` to `C` that is
equivalent to the identity bimodule category of `C`. The functor
`TensorCat.FinBimodCat.actCenter Z` from the Drinfeld centre of `C` to the 2-endomorphisms of
`Z`, `X ↦ X ⊙ₗ -`, is full and faithful: the 3-morphisms `Y ⊙ₗ - ⟶ X ⊙ₗ -` are the morphisms
`Y ⟶ X` of the centre.

The proof works with the underlying functor `F : Z ⥤ C` of the equivalence, which is an
equivalence of categories commuting with both actions. A family `γ ζ : Y ⊙ₗ ζ ⟶ X ⊙ₗ ζ`
gives the family `μₗ F Y ζ ≫ F.map (γ ζ) ≫ δₗ F X ζ : Y ⊗ F ζ ⟶ X ⊗ F ζ` of morphisms of `C`.
If `γ` is natural and commutes with the right action, this family is natural in `F ζ` and
commutes with tensoring on the right, so it is `ψ ▷ F ζ` for one morphism `ψ : Y ⟶ X`, read
off at an object `ζ₀` with `F ζ₀ ≅ 𝟙`. If `γ` commutes with the structure of the left action
given by the half-braidings, then `ψ` commutes with the half-braidings.

## Main statements

* `TensorCat.exists_actionHomLeft_eq_of_isEquivalence`: the statement for a functor `F : M ⥤ C`
  from a bimodule category to the regular one that is an equivalence of categories, for two
  objects of `C` with families of isomorphisms `x ⊗ c ≅ c ⊗ x`.
* `TensorCat.FinBimodCat.full_actCenter_of_equivalence`,
  `TensorCat.FinBimodCat.faithful_actCenter_of_equivalence`: the functor `actCenter Z` is full
  and faithful when `Z` is equivalent to the identity bimodule category.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Regular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensoring on the right with an object isomorphic to the unit is faithful. -/
theorem whiskerRight_injective_of_iso_unit {u : C} (e : u ≅ 𝟙_ C) {a b : C} {f g : a ⟶ b}
    (h : f ▷ u = g ▷ u) : f = g := by
  have hf : ∀ t : a ⟶ b, t = (ρ_ a).inv ≫ a ◁ e.inv ≫ t ▷ u ≫ b ◁ e.hom ≫ (ρ_ b).hom := by
    intro t
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, e.inv_hom_id]
    simp
  rw [hf f, hf g, h]

variable {M : Type u} [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction C M]
  [BimoduleCategory C C M] (F : M ⥤ C) [F.LeftLinear C] [F.RightLinear C]

omit [MonoidalRightAction C M] [BimoduleCategory C C M] [F.RightLinear C] in
/-- A functor to the regular module category that commutes with the left action turns the
morphism of `(p ⊗ q) ⊙ₗ ζ ≅ p ⊙ₗ q ⊙ₗ ζ` given by a morphism `b : p ⊗ q ⟶ p' ⊗ q'` into
`b ▷ F ζ`, up to its lineators and the associators. -/
theorem map_actionAssocIso_conj_comp_δₗ {p q p' q' : C} (b : p ⊗ q ⟶ p' ⊗ q') (ζ : M) :
    F.map ((αₗ p q ζ).inv ≫ b ⊵ₗ ζ ≫ (αₗ p' q' ζ).hom) ≫ δₗ F p' (q' ⊙ₗ ζ) ≫
        p' ◁ δₗ F q' ζ =
      δₗ F p (q ⊙ₗ ζ) ≫ p ◁ δₗ F q ζ ≫ (α_ p q (F.obj ζ)).inv ≫ b ▷ F.obj ζ ≫
        (α_ p' q' (F.obj ζ)).hom := by
  have h1 := δₗ_associativity F p' q' ζ
  have h2 := δₗ_associativity_inv F p q ζ
  have h3 := δₗ_naturality_left F b ζ
  simp only [selfLeftAction_actionHomRight, selfLeftAction_actionHomLeft,
    selfLeftAction_actionAssocIso] at h1 h2 h3
  simp only [Functor.map_comp, Category.assoc]
  rw [← h1, reassoc_of% h3, reassoc_of% h2]

/-- The compatibility of a functor to the regular bimodule category with the middle
associators, written for the inverses of its lineators. -/
theorem whiskerLeft_μᵣ_comp_μₗ_comp_map_middleAssocIso_inv
    (hmid : ∀ (c : C) (m : M) (d : C),
      F.map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫ c ◁ δᵣ F m d =
        δᵣ F (c ⊙ₗ m) d ≫ δₗ F c m ▷ d ≫ (α_ c (F.obj m) d).hom)
    (c : C) (ζ : M) (d : C) :
    c ◁ μᵣ F ζ d ≫ μₗ F c (ζ ⊙ᵣ d) ≫ F.map (BimoduleCategory.middleAssocIso c ζ d).inv =
      (α_ c (F.obj ζ) d).inv ≫ μₗ F c ζ ▷ d ≫ μᵣ F (c ⊙ₗ ζ) d := by
  let e₁ : F.obj ((c ⊙ₗ ζ) ⊙ᵣ d) ≅ c ⊗ F.obj ζ ⊗ d :=
    F.mapIso (BimoduleCategory.middleAssocIso c ζ d) ≪≫
      (Functor.LeftLinear.μₗIso F c (ζ ⊙ᵣ d)).symm ≪≫
        whiskerLeftIso c (Functor.RightLinear.μᵣIso F ζ d).symm
  let e₂ : F.obj ((c ⊙ₗ ζ) ⊙ᵣ d) ≅ c ⊗ F.obj ζ ⊗ d :=
    (Functor.RightLinear.μᵣIso F (c ⊙ₗ ζ) d).symm ≪≫
      whiskerRightIso (Functor.LeftLinear.μₗIso F c ζ).symm d ≪≫ α_ c (F.obj ζ) d
  have h : e₁ = e₂ := Iso.ext (by simpa [e₁, e₂] using hmid c ζ d)
  simpa [e₁, e₂] using congrArg Iso.inv h

section Family

variable {x y : C} (γ : ∀ m : M, y ⊙ₗ m ⟶ x ⊙ₗ m)

omit [MonoidalRightAction C M] [BimoduleCategory C C M] [F.RightLinear C] in
/-- For a full functor `F` to the regular module category commuting with the left action and
a natural family `γ ζ : y ⊙ₗ ζ ⟶ x ⊙ₗ ζ`, the family `μₗ F y ζ ≫ F.map (γ ζ) ≫ δₗ F x ζ` of
morphisms `y ⊗ F ζ ⟶ x ⊗ F ζ` is natural with respect to all morphisms `F ζ ⟶ F ζ'`. -/
theorem whiskerLeft_comp_μₗ_comp_map_comp_δₗ [F.Full]
    (hnat : ∀ {m m' : M} (f : m ⟶ m'), y ⊴ₗ f ≫ γ m' = γ m ≫ x ⊴ₗ f)
    {ζ ζ' : M} (u : F.obj ζ ⟶ F.obj ζ') :
    y ◁ u ≫ μₗ F y ζ' ≫ F.map (γ ζ') ≫ δₗ F x ζ' =
      (μₗ F y ζ ≫ F.map (γ ζ) ≫ δₗ F x ζ) ≫ x ◁ u := by
  obtain ⟨f, rfl⟩ := F.map_surjective u
  have h1 := μₗ_naturality_right F y f
  have h2 := δₗ_naturality_right F x f
  have h3 := congrArg F.map (hnat f)
  simp only [Functor.map_comp] at h3
  simp only [selfLeftAction_actionHomRight] at h1 h2
  rw [reassoc_of% h1, reassoc_of% h3, Category.assoc, Category.assoc, h2]

/-- For a functor `F` to the regular bimodule category commuting with both actions and a
family `γ ζ : y ⊙ₗ ζ ⟶ x ⊙ₗ ζ` commuting with the middle associators, the family
`μₗ F y ζ ≫ F.map (γ ζ) ≫ δₗ F x ζ` at `ζ ⊙ᵣ d` is its value at `ζ` tensored with `d`, up to
the right lineators of `F` and the associators. -/
theorem μₗ_comp_map_comp_δₗ_actionObj_right
    (hmid : ∀ (c : C) (m : M) (d : C),
      F.map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫ c ◁ δᵣ F m d =
        δᵣ F (c ⊙ₗ m) d ≫ δₗ F c m ▷ d ≫ (α_ c (F.obj m) d).hom)
    (hright : ∀ (m : M) (d : C),
      (BimoduleCategory.middleAssocIso y m d).inv ≫ γ m ⊵ᵣ d =
        γ (m ⊙ᵣ d) ≫ (BimoduleCategory.middleAssocIso x m d).inv)
    (ζ : M) (d : C) :
    y ◁ μᵣ F ζ d ≫ (μₗ F y (ζ ⊙ᵣ d) ≫ F.map (γ (ζ ⊙ᵣ d)) ≫ δₗ F x (ζ ⊙ᵣ d)) ≫
        x ◁ δᵣ F ζ d =
      (α_ y (F.obj ζ) d).inv ≫ (μₗ F y ζ ≫ F.map (γ ζ) ≫ δₗ F x ζ) ▷ d ≫
        (α_ x (F.obj ζ) d).hom := by
  have h1 := whiskerLeft_μᵣ_comp_μₗ_comp_map_middleAssocIso_inv F hmid y ζ d
  have h2 : δₗ F x (ζ ⊙ᵣ d) ≫ x ◁ δᵣ F ζ d =
      F.map (BimoduleCategory.middleAssocIso x ζ d).inv ≫ δᵣ F (x ⊙ₗ ζ) d ≫ δₗ F x ζ ▷ d ≫
        (α_ x (F.obj ζ) d).hom := by
    rw [← hmid x ζ d, ← Functor.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
  have h3 := congrArg F.map (hright ζ d)
  simp only [Functor.map_comp] at h3
  have h4 := μᵣ_naturality_left F (γ ζ) d
  calc y ◁ μᵣ F ζ d ≫ (μₗ F y (ζ ⊙ᵣ d) ≫ F.map (γ (ζ ⊙ᵣ d)) ≫ δₗ F x (ζ ⊙ᵣ d)) ≫
          x ◁ δᵣ F ζ d
      = y ◁ μᵣ F ζ d ≫ μₗ F y (ζ ⊙ᵣ d) ≫
          (F.map (γ (ζ ⊙ᵣ d)) ≫ F.map (BimoduleCategory.middleAssocIso x ζ d).inv) ≫
            δᵣ F (x ⊙ₗ ζ) d ≫ δₗ F x ζ ▷ d ≫ (α_ x (F.obj ζ) d).hom := by
        simp only [Category.assoc]
        rw [h2]
    _ = (y ◁ μᵣ F ζ d ≫ μₗ F y (ζ ⊙ᵣ d) ≫
          F.map (BimoduleCategory.middleAssocIso y ζ d).inv) ≫ F.map (γ ζ ⊵ᵣ d) ≫
            δᵣ F (x ⊙ₗ ζ) d ≫ δₗ F x ζ ▷ d ≫ (α_ x (F.obj ζ) d).hom := by
        rw [← h3]
        simp only [Category.assoc]
    _ = (α_ y (F.obj ζ) d).inv ≫ μₗ F y ζ ▷ d ≫ (μᵣ F (y ⊙ₗ ζ) d ≫ F.map (γ ζ ⊵ᵣ d)) ≫
          δᵣ F (x ⊙ₗ ζ) d ≫ δₗ F x ζ ▷ d ≫ (α_ x (F.obj ζ) d).hom := by
        rw [h1]
        simp only [Category.assoc]
    _ = (α_ y (F.obj ζ) d).inv ≫ μₗ F y ζ ▷ d ≫ (F.map (γ ζ) ▷ d ≫ μᵣ F (x ⊙ₗ ζ) d) ≫
          δᵣ F (x ⊙ₗ ζ) d ≫ δₗ F x ζ ▷ d ≫ (α_ x (F.obj ζ) d).hom := by
        rw [← h4]
        rfl
    _ = (α_ y (F.obj ζ) d).inv ≫ (μₗ F y ζ ≫ F.map (γ ζ) ≫ δₗ F x ζ) ▷ d ≫
          (α_ x (F.obj ζ) d).hom := by
        simp

/-- For a full functor `F` to the regular bimodule category commuting with both actions, an
object `ζ₀` with `F ζ₀ ≅ 𝟙` and a natural family `γ ζ : y ⊙ₗ ζ ⟶ x ⊙ₗ ζ` commuting with the
middle associators, every `μₗ F y ζ ≫ F.map (γ ζ) ≫ δₗ F x ζ` is the morphism `y ⟶ x` read
off at `ζ₀`, tensored with `F ζ`. -/
theorem μₗ_comp_map_comp_δₗ_eq_whiskerRight [F.Full]
    (hmid : ∀ (c : C) (m : M) (d : C),
      F.map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫ c ◁ δᵣ F m d =
        δᵣ F (c ⊙ₗ m) d ≫ δₗ F c m ▷ d ≫ (α_ c (F.obj m) d).hom)
    (hnat : ∀ {m m' : M} (f : m ⟶ m'), y ⊴ₗ f ≫ γ m' = γ m ≫ x ⊴ₗ f)
    (hright : ∀ (m : M) (d : C),
      (BimoduleCategory.middleAssocIso y m d).inv ≫ γ m ⊵ᵣ d =
        γ (m ⊙ᵣ d) ≫ (BimoduleCategory.middleAssocIso x m d).inv)
    {ζ₀ : M} (e : F.obj ζ₀ ≅ 𝟙_ C) (ζ : M) :
    μₗ F y ζ ≫ F.map (γ ζ) ≫ δₗ F x ζ =
      ((ρ_ y).inv ≫ y ◁ e.inv ≫ (μₗ F y ζ₀ ≫ F.map (γ ζ₀) ≫ δₗ F x ζ₀) ≫ x ◁ e.hom ≫
        (ρ_ x).hom) ▷ F.obj ζ := by
  have hb := μₗ_comp_map_comp_δₗ_actionObj_right F γ hmid hright ζ₀ (F.obj ζ)
  let u : F.obj (ζ₀ ⊙ᵣ F.obj ζ) ≅ F.obj ζ :=
    (Functor.RightLinear.μᵣIso F ζ₀ (F.obj ζ)).symm ≪≫ whiskerRightIso e (F.obj ζ) ≪≫
      λ_ (F.obj ζ)
  have hn := whiskerLeft_comp_μₗ_comp_map_comp_δₗ F γ hnat u.hom
  have key : μₗ F y ζ ≫ F.map (γ ζ) ≫ δₗ F x ζ =
      y ◁ u.inv ≫ (μₗ F y (ζ₀ ⊙ᵣ F.obj ζ) ≫ F.map (γ (ζ₀ ⊙ᵣ F.obj ζ)) ≫
        δₗ F x (ζ₀ ⊙ᵣ F.obj ζ)) ≫ x ◁ u.hom := by
    rw [← hn, ← MonoidalCategory.whiskerLeft_comp_assoc, u.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [key]
  simp only [u, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv, MonoidalCategory.whiskerLeft_comp, Category.assoc] at hb ⊢
  rw [reassoc_of% hb]
  monoidal

omit [MonoidalRightAction C M] [BimoduleCategory C C M] [F.RightLinear C] in
/-- Let `F` be a functor to the regular module category commuting with the left action, and
let `γ ζ : y ⊙ₗ ζ ⟶ x ⊙ₗ ζ` be a family commuting with the isomorphisms
`y ⊙ₗ c ⊙ₗ ζ ≅ c ⊙ₗ y ⊙ₗ ζ` and `x ⊙ₗ c ⊙ₗ ζ ≅ c ⊙ₗ x ⊙ₗ ζ` given by two families `βy`, `βx`.
If `F` carries `γ` to tensoring with a morphism `ψ : y ⟶ x` and some `F ζ₀` is isomorphic to the
unit, then `ψ` commutes with `βy` and `βx`. -/
theorem whiskerRight_comp_eq_of_map_comp_δₗ_eq
    (βx : ∀ c : C, x ⊗ c ≅ c ⊗ x) (βy : ∀ c : C, y ⊗ c ≅ c ⊗ y)
    (hleft : ∀ (c : C) (m : M),
      ((αₗ y c m).inv ≫ (βy c).hom ⊵ₗ m ≫ (αₗ c y m).hom) ≫ c ⊴ₗ γ m =
        γ (c ⊙ₗ m) ≫ (αₗ x c m).inv ≫ (βx c).hom ⊵ₗ m ≫ (αₗ c x m).hom)
    (ψ : y ⟶ x) (hψ : ∀ ζ, F.map (γ ζ) ≫ δₗ F x ζ = δₗ F y ζ ≫ ψ ▷ F.obj ζ)
    {ζ₀ : M} (e : F.obj ζ₀ ≅ 𝟙_ C) (c : C) :
    ψ ▷ c ≫ (βx c).hom = (βy c).hom ≫ c ◁ ψ := by
  apply whiskerRight_injective_of_iso_unit e
  have h := congrArg F.map (hleft c ζ₀)
  rw [F.map_comp _ (c ⊴ₗ γ ζ₀), F.map_comp (γ (c ⊙ₗ ζ₀)) _] at h
  have hx := map_actionAssocIso_conj_comp_δₗ F (βx c).hom ζ₀
  have hy := map_actionAssocIso_conj_comp_δₗ F (βy c).hom ζ₀
  have h1 : F.map (c ⊴ₗ γ ζ₀) ≫ δₗ F c (x ⊙ₗ ζ₀) ≫ c ◁ δₗ F x ζ₀ =
      δₗ F c (y ⊙ₗ ζ₀) ≫ c ◁ δₗ F y ζ₀ ≫ c ◁ ψ ▷ F.obj ζ₀ := by
    have := δₗ_naturality_right F c (γ ζ₀)
    simp only [selfLeftAction_actionHomRight] at this
    rw [reassoc_of% this, ← MonoidalCategory.whiskerLeft_comp, hψ,
      MonoidalCategory.whiskerLeft_comp]
  have h2 : F.map (γ (c ⊙ₗ ζ₀)) ≫ δₗ F x (c ⊙ₗ ζ₀) ≫ x ◁ δₗ F c ζ₀ =
      δₗ F y (c ⊙ₗ ζ₀) ≫ y ◁ δₗ F c ζ₀ ≫ ψ ▷ (c ⊗ F.obj ζ₀) := by
    rw [reassoc_of% (hψ (c ⊙ₗ ζ₀))]
    exact congrArg (δₗ F y (c ⊙ₗ ζ₀) ≫ ·) (whisker_exchange ψ (δₗ F c ζ₀)).symm
  have key : δₗ F y (c ⊙ₗ ζ₀) ≫ y ◁ δₗ F c ζ₀ ≫ (α_ y c (F.obj ζ₀)).inv ≫
      (βy c).hom ▷ F.obj ζ₀ ≫ (α_ c y (F.obj ζ₀)).hom ≫ c ◁ ψ ▷ F.obj ζ₀ =
      δₗ F y (c ⊙ₗ ζ₀) ≫ y ◁ δₗ F c ζ₀ ≫ ψ ▷ (c ⊗ F.obj ζ₀) ≫ (α_ x c (F.obj ζ₀)).inv ≫
        (βx c).hom ▷ F.obj ζ₀ ≫ (α_ c x (F.obj ζ₀)).hom := by
    calc _ = F.map ((αₗ y c ζ₀).inv ≫ (βy c).hom ⊵ₗ ζ₀ ≫ (αₗ c y ζ₀).hom) ≫
          δₗ F c (y ⊙ₗ ζ₀) ≫ c ◁ δₗ F y ζ₀ ≫ c ◁ ψ ▷ F.obj ζ₀ := by
            rw [reassoc_of% hy]
      _ = F.map ((αₗ y c ζ₀).inv ≫ (βy c).hom ⊵ₗ ζ₀ ≫ (αₗ c y ζ₀).hom) ≫
          F.map (c ⊴ₗ γ ζ₀) ≫ δₗ F c (x ⊙ₗ ζ₀) ≫ c ◁ δₗ F x ζ₀ := by rw [h1]
      _ = F.map (γ (c ⊙ₗ ζ₀)) ≫
          F.map ((αₗ x c ζ₀).inv ≫ (βx c).hom ⊵ₗ ζ₀ ≫ (αₗ c x ζ₀).hom) ≫
            δₗ F c (x ⊙ₗ ζ₀) ≫ c ◁ δₗ F x ζ₀ := by rw [reassoc_of% h]
      _ = F.map (γ (c ⊙ₗ ζ₀)) ≫ δₗ F x (c ⊙ₗ ζ₀) ≫ x ◁ δₗ F c ζ₀ ≫
          (α_ x c (F.obj ζ₀)).inv ≫ (βx c).hom ▷ F.obj ζ₀ ≫ (α_ c x (F.obj ζ₀)).hom := by
            rw [hx]
      _ = _ := by rw [reassoc_of% h2]
  have key' := congrArg (fun t => (α_ y c (F.obj ζ₀)).hom ≫ t ≫ (α_ c x (F.obj ζ₀)).inv)
    ((cancel_epi _).1 ((cancel_epi _).1 key))
  simp only [whiskerRight_tensor, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id] at key'
  simp only [comp_whiskerRight, whisker_assoc]
  exact key'.symm

end Family

/-- Let `F : M ⥤ C` be a functor from a bimodule category over `C` to the regular one that is
an equivalence of categories and commutes with both actions and the middle associators, and let
`x`, `y` be objects of `C` with families of isomorphisms `βx c : x ⊗ c ≅ c ⊗ x` and
`βy c : y ⊗ c ≅ c ⊗ y`. A natural family `γ m : y ⊙ₗ m ⟶ x ⊙ₗ m` that commutes with the middle
associators and with the isomorphisms `y ⊙ₗ c ⊙ₗ m ≅ c ⊙ₗ y ⊙ₗ m`, `x ⊙ₗ c ⊙ₗ m ≅ c ⊙ₗ x ⊙ₗ m`
given by `βy` and `βx` is the action of one morphism `ψ : y ⟶ x` that commutes with `βy` and
`βx`. -/
theorem exists_actionHomLeft_eq_of_isEquivalence [F.IsEquivalence]
    (hmid : ∀ (c : C) (m : M) (d : C),
      F.map (BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫ c ◁ δᵣ F m d =
        δᵣ F (c ⊙ₗ m) d ≫ δₗ F c m ▷ d ≫ (α_ c (F.obj m) d).hom)
    {x y : C} (βx : ∀ c : C, x ⊗ c ≅ c ⊗ x) (βy : ∀ c : C, y ⊗ c ≅ c ⊗ y)
    (γ : ∀ m : M, y ⊙ₗ m ⟶ x ⊙ₗ m)
    (hnat : ∀ {m m' : M} (f : m ⟶ m'), y ⊴ₗ f ≫ γ m' = γ m ≫ x ⊴ₗ f)
    (hleft : ∀ (c : C) (m : M),
      ((αₗ y c m).inv ≫ (βy c).hom ⊵ₗ m ≫ (αₗ c y m).hom) ≫ c ⊴ₗ γ m =
        γ (c ⊙ₗ m) ≫ (αₗ x c m).inv ≫ (βx c).hom ⊵ₗ m ≫ (αₗ c x m).hom)
    (hright : ∀ (m : M) (d : C),
      (BimoduleCategory.middleAssocIso y m d).inv ≫ γ m ⊵ᵣ d =
        γ (m ⊙ᵣ d) ≫ (BimoduleCategory.middleAssocIso x m d).inv) :
    ∃ ψ : y ⟶ x, (∀ c : C, ψ ▷ c ≫ (βx c).hom = (βy c).hom ≫ c ◁ ψ) ∧
      ∀ m : M, γ m = ψ ⊵ₗ m := by
  let e : F.obj (F.objPreimage (𝟙_ C)) ≅ 𝟙_ C := F.objObjPreimageIso (𝟙_ C)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : y ⟶ x, ∀ ζ, μₗ F y ζ ≫ F.map (γ ζ) ≫ δₗ F x ζ = ψ ▷ F.obj ζ :=
    ⟨_, μₗ_comp_map_comp_δₗ_eq_whiskerRight F γ hmid hnat hright e⟩
  have hψ' : ∀ ζ, F.map (γ ζ) ≫ δₗ F x ζ = δₗ F y ζ ≫ ψ ▷ F.obj ζ := by
    intro ζ
    rw [← hψ ζ]
    simp
  refine ⟨ψ, whiskerRight_comp_eq_of_map_comp_δₗ_eq F γ βx βy hleft ψ hψ' e,
    fun m => F.map_injective ?_⟩
  have h := δₗ_naturality_left F ψ m
  simp only [selfLeftAction_actionHomLeft] at h
  rw [← cancel_mono (δₗ F x m), hψ', h]

omit [MonoidalRightAction C M] [BimoduleCategory C C M] [F.RightLinear C] in
/-- For a functor `F : M ⥤ C` to the regular module category that commutes with the left action
and has the unit in its essential image, a morphism of `C` is determined by its action on
`M`. -/
theorem eq_of_actionHomLeft_eq [F.EssSurj] {x y : C} {ψ ψ' : y ⟶ x}
    (h : ∀ m : M, ψ ⊵ₗ m = ψ' ⊵ₗ m) : ψ = ψ' := by
  apply whiskerRight_injective_of_iso_unit (F.objObjPreimageIso (𝟙_ C))
  have h1 := δₗ_naturality_left F ψ (F.objPreimage (𝟙_ C))
  have h2 := δₗ_naturality_left F ψ' (F.objPreimage (𝟙_ C))
  simp only [selfLeftAction_actionHomLeft] at h1 h2
  rw [h, h2] at h1
  exact ((cancel_epi _).1 h1).symm

end Regular

namespace FinBimodCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {Z : FinBimodCat k C C}

/-- On a bimodule category `Z` from `C` to `C` that is equivalent to the identity bimodule
category of `C`, every 3-morphism between the 2-morphisms `Y ⊙ₗ -` and `X ⊙ₗ -` of two objects
of the Drinfeld centre of `C` comes from a morphism `Y ⟶ X` of the centre: the functor
`actCenter Z` is full. -/
theorem full_actCenter_of_equivalence (Φ : Bicategory.Equivalence Z (regular C)) :
    Z.actCenter.Full := by
  let F : Z.carrier ⥤ C.carrier := Φ.hom.toFunctor
  let _ : F.LeftLinear C.carrier := Φ.hom.leftLinear
  let _ : F.RightLinear C.carrier := Φ.hom.rightLinear
  have : F.IsEquivalence := isEquivalence_of_equivalence Φ
  refine ⟨fun {Y X} γ => ?_⟩
  obtain ⟨ψ, hψ, hγ⟩ := exists_actionHomLeft_eq_of_isEquivalence F
    (fun c m d => Φ.hom.middle c m d) (fun c => DrinfeldCenter.halfBraiding X c)
    (fun c => DrinfeldCenter.halfBraiding Y c) (fun m => γ.1.app m)
    (fun f => γ.1.naturality f) (fun c m => γ.2.1 c m) (fun m d => γ.2.2 m d)
  exact ⟨DrinfeldCenter.homMk ψ hψ,
    BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => (hγ m).symm))⟩

/-- On a bimodule category `Z` from `C` to `C` that is equivalent to the identity bimodule
category of `C`, a morphism of the Drinfeld centre of `C` is determined by the 3-morphism it
gives: the functor `actCenter Z` is faithful. -/
theorem faithful_actCenter_of_equivalence (Φ : Bicategory.Equivalence Z (regular C)) :
    Z.actCenter.Faithful := by
  let F : Z.carrier ⥤ C.carrier := Φ.hom.toFunctor
  let _ : F.LeftLinear C.carrier := Φ.hom.leftLinear
  have : F.IsEquivalence := isEquivalence_of_equivalence Φ
  refine ⟨fun {Y X} ψ ψ' h => DrinfeldCenter.hom_ext (eq_of_actionHomLeft_eq F fun m => ?_)⟩
  exact congrArg (fun t => t.1.app m) h

end FinBimodCat

end TensorCat
