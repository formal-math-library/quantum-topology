/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tangle.Ribbon.Generation
import Canon.Tangle.FramedRibbon
import Mathlib.CategoryTheory.Localization.Monoidal.Basic

/-!
# Generators of the category of framed tangles as a monoidal category

The cups and the caps are the duality morphisms of the category of framed tangles.  With the two
crossings of strands directed downwards they generate it as a monoidal category: in a braided
category the braiding with a dual object is made of the braiding with the object and the duality.

## Main results

* `CategoryTheory.BraidedCategory.braiding_hom_eq_of_exactPairing`,
  `CategoryTheory.BraidedCategory.braiding_inv_eq_of_exactPairing`: the braiding with a dual.
* `TangleB.FT.exists_exactPairing_isClassOf`: the cups and the caps are duality morphisms.
* `TangleB.FT.eq_top_of_isMonoidal`: the generators.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace CategoryTheory.BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The braiding with a dual object is the inverse of the braiding with the object, turned by the
duality. -/
theorem braiding_hom_eq_of_exactPairing (X X' Y : C) [ExactPairing X X'] :
    (β_ X' Y).hom = (ρ_ (X' ⊗ Y)).inv ≫ (X' ⊗ Y) ◁ η_ X X' ≫ (α_ X' Y (X ⊗ X')).hom ≫
      X' ◁ ((α_ Y X X').inv ≫ (β_ X Y).inv ▷ X' ≫ (α_ X Y X').hom) ≫
        (α_ X' X (Y ⊗ X')).inv ≫ ε_ X X' ▷ (Y ⊗ X') ≫ (λ_ (Y ⊗ X')).hom := by
  have h : X' ◁ (β_ X Y).inv ≫ (α_ X' X Y).inv ≫ ε_ X X' ▷ Y ≫ (λ_ Y).hom =
      (α_ X' Y X).inv ≫ (β_ X' Y).hom ▷ X ≫ (α_ Y X' X).hom ≫ Y ◁ ε_ X X' ≫ (ρ_ Y).hom := by
    have h1 := congrArg (· ≫ (ρ_ Y).hom) (braiding_naturality_left (ε_ X X') Y)
    rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h1
    rw [← cancel_epi (X' ◁ (β_ X Y).hom), ← cancel_epi (α_ X' X Y).hom]
    simpa [← MonoidalCategory.whiskerLeft_comp_assoc] using h1
  symm
  calc _ = 𝟙 _ ⊗≫ (X' ⊗ Y) ◁ η_ X X' ⊗≫
        (X' ◁ (β_ X Y).inv ≫ (α_ X' X Y).inv ≫ ε_ X X' ▷ Y ≫ (λ_ Y).hom) ▷ X' := by monoidal
    _ = 𝟙 _ ⊗≫ ((X' ⊗ Y) ◁ η_ X X' ≫ (β_ X' Y).hom ▷ (X ⊗ X')) ⊗≫
        Y ◁ ε_ X X' ▷ X' ⊗≫ 𝟙 _ := by
        rw [h]; monoidal
    _ = (β_ X' Y).hom ⊗≫ Y ◁ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The inverse of the braiding with a dual object is the braiding with the object, turned by the
duality. -/
theorem braiding_inv_eq_of_exactPairing (X X' Y : C) [ExactPairing X' X] :
    (β_ X' Y).inv = (λ_ (Y ⊗ X')).inv ≫ η_ X' X ▷ (Y ⊗ X') ≫ (α_ X' X (Y ⊗ X')).hom ≫
      X' ◁ ((α_ X Y X').inv ≫ (β_ X Y).hom ▷ X' ≫ (α_ Y X X').hom) ≫
        (α_ X' Y (X ⊗ X')).inv ≫ (X' ⊗ Y) ◁ ε_ X' X ≫ (ρ_ (X' ⊗ Y)).hom := by
  have h : (α_ X Y X').inv ≫ (β_ X Y).hom ▷ X' ≫ (α_ Y X X').hom ≫ Y ◁ ε_ X' X ≫ (ρ_ Y).hom =
      X ◁ (β_ X' Y).inv ≫ (α_ X X' Y).inv ≫ ε_ X' X ▷ Y ≫ (λ_ Y).hom := by
    have h1 := congrArg (· ≫ (ρ_ Y).hom) (braiding_naturality_left (ε_ X' X) Y)
    rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h1
    rw [← cancel_epi (X ◁ (β_ X' Y).hom), ← cancel_epi (α_ X X' Y).hom]
    simpa [← MonoidalCategory.whiskerLeft_comp_assoc] using h1.symm
  symm
  calc _ = 𝟙 _ ⊗≫ η_ X' X ▷ (Y ⊗ X') ⊗≫ X' ◁
        ((α_ X Y X').inv ≫ (β_ X Y).hom ▷ X' ≫ (α_ Y X X').hom ≫ Y ◁ ε_ X' X ≫ (ρ_ Y).hom) := by
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ X' X ▷ (Y ⊗ X') ≫ (X' ⊗ X) ◁ (β_ X' Y).inv) ⊗≫
        X' ◁ ε_ X' X ▷ Y ⊗≫ 𝟙 _ := by
        rw [h]; monoidal
    _ = (β_ X' Y).inv ⊗≫ (η_ X' X ▷ X' ⊗≫ X' ◁ ε_ X' X) ▷ Y ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

end CategoryTheory.BraidedCategory

namespace TangleB.FT

/-- **The duality morphisms of the category of framed tangles.**  The object of a strand is dual to
that of the opposite strand, by the classes of the cup and of the cap. -/
theorem exists_exactPairing_isClassOf (s : Bool) :
    ∃ P : ExactPairing (of [s]) (of [!s]),
      FramedHom.IsClassOf P.coevaluation' (FramedTangleB.cup s) ∧
        FramedHom.IsClassOf P.evaluation' (FramedTangleB.cap s) :=
  ⟨strandPairing s, FramedHom.isClassOf_mk _ _, FramedHom.isClassOf_mk _ _⟩

/-- The braiding of two strands is the class of a crossing. -/
theorem braiding_hom_eq_crossing (s t : Bool) : (β_ (of [s]) (of [t])).hom =
    (FramedHom.crossing true s t : of [s] ⊗ of [t] ⟶ of [t] ⊗ of [s]) :=
  (classFunctor_map_braiding_hom [s] [t]).symm.trans
    ((congrArg (fun e : RibbonCat.pt s ⊗ RibbonCat.pt t ≅ RibbonCat.pt t ⊗ RibbonCat.pt s =>
      classFunctor.map e.hom) (RibbonCat.braiding_pt_pt s t)).trans
      (FramedHom.stacking.real_X_hom s t))

/-- The inverse of the braiding of two strands is the class of the opposite crossing. -/
theorem braiding_inv_eq_crossing (s t : Bool) : (β_ (of [s]) (of [t])).inv =
    (FramedHom.crossing false t s : of [t] ⊗ of [s] ⟶ of [s] ⊗ of [t]) := by
  rw [← show classFunctor.mapIso (β_ (RibbonCat.pt s) (RibbonCat.pt t)) = β_ (of [s]) (of [t]) from
    Iso.ext (classFunctor_map_braiding_hom [s] [t])]
  exact (congrArg (fun e : RibbonCat.pt s ⊗ RibbonCat.pt t ≅ RibbonCat.pt t ⊗ RibbonCat.pt s =>
    classFunctor.map e.inv) (RibbonCat.braiding_pt_pt s t)).trans
      (FramedHom.stacking.real_X_inv s t)

/-- **The category of framed tangles is generated, as a monoidal category,** by the two crossings of
strands directed downwards, the cups and the caps. -/
theorem eq_top_of_isMonoidal (W : MorphismProperty FT) [W.IsMonoidal]
    (hcrossing : ∀ (p : Bool) (f : of [true] ⊗ of [true] ⟶ of [true] ⊗ of [true]),
      FramedHom.IsClassOf f (FramedTangleB.crossing p false false) → W f)
    (hcup : ∀ (s : Bool) (f : 𝟙_ FT ⟶ of [s] ⊗ of [!s]),
      FramedHom.IsClassOf f (FramedTangleB.cup s) → W f)
    (hcap : ∀ (s : Bool) (f : of [!s] ⊗ of [s] ⟶ 𝟙_ FT),
      FramedHom.IsClassOf f (FramedTangleB.cap s) → W f) : W = ⊤ := by
  have he {v w : FT} (h : v = w) : W (eqToHom h) := by
    subst h
    exact W.id_mem _
  have hα (u v w : FT) : W (α_ u v w).hom ∧ W (α_ u v w).inv :=
    ⟨he (List.append_assoc u v w), he (List.append_assoc u v w).symm⟩
  have hρ (v : FT) : W (ρ_ v).hom ∧ W (ρ_ v).inv :=
    ⟨he (List.append_nil v), he (List.append_nil v).symm⟩
  have hl (v : FT) : W (λ_ v).hom ∧ W (λ_ v).inv := ⟨W.id_mem v, W.id_mem v⟩
  have key (B : BraidedCategory FT) (u v w : FT) (P : ExactPairing u v) (Q : ExactPairing v u)
      (hP : W (η_ u v) ∧ W (ε_ u v)) (hQ : W (η_ v u) ∧ W (ε_ v u))
      (h : W (B.braiding u w).hom ∧ W (B.braiding u w).inv) :
      W (B.braiding v w).hom ∧ W (B.braiding v w).inv := by
    rw [@braiding_hom_eq_of_exactPairing FT _ _ B u v w P,
      @braiding_inv_eq_of_exactPairing FT _ _ B u v w Q]
    constructor <;>
    repeat' first
      | exact (hα _ _ _).1 | exact (hα _ _ _).2 | exact (hρ _).1 | exact (hρ _).2
      | exact (hl _).1 | exact (hl _).2 | exact hP.1 | exact hP.2 | exact hQ.1 | exact hQ.2
      | exact h.1 | exact h.2
      | apply W.comp_mem | apply W.whiskerLeft_mem | apply W.whiskerRight_mem
  have hη (s) : W (FramedHom.cup s : 𝟙_ FT ⟶ of [s] ⊗ of [!s]) :=
    hcup s _ (FramedHom.isClassOf_mk _ _)
  have hε (s) : W (FramedHom.cap s : of [!s] ⊗ of [s] ⟶ 𝟙_ FT) :=
    hcap s _ (FramedHom.isClassOf_mk _ _)
  have key' (B : BraidedCategory FT) (w : FT) (h : W (B.braiding (of [true]) w).hom ∧
      W (B.braiding (of [true]) w).inv) (s : Bool) :
      W (B.braiding (of [s]) w).hom ∧ W (B.braiding (of [s]) w).inv := by
    cases s
    · exact key B (of [true]) (of [false]) w (strandPairing true) (strandPairing false)
        ⟨hη true, hε true⟩ ⟨hη false, hε false⟩ h
    · exact h
  have h0 : W (β_ (of [true]) (of [true])).hom ∧ W (β_ (of [true]) (of [true])).inv := by
    rw [braiding_hom_eq_crossing, braiding_inv_eq_crossing]
    exact ⟨hcrossing true _ (FramedHom.isClassOf_mk _ _),
      hcrossing false _ (FramedHom.isClassOf_mk _ _)⟩
  have hβ (s t : Bool) : W (β_ (of [s]) (of [t])).hom ∧ W (β_ (of [s]) (of [t])).inv :=
    key' _ _ (key' (reverseBraiding FT) (of [true]) h0.symm t).symm s
  have hgen {v w : List Bool} (f : FramedHom v w) (hf : FramedHom.IsGenerated f) :
      W (X := of v) (Y := of w) f := by
    induction hf with
    | strands v => exact W.id_mem (of v)
    | crossing p s t =>
      cases p
      · rw [← braiding_inv_eq_crossing]
        exact (hβ t s).2
      · rw [← braiding_hom_eq_crossing]
        exact (hβ s t).1
    | cup s => exact hη s
    | cap s => exact hε s
    | comp _ _ hf hg => exact W.comp_mem _ _ hf hg
    | tensor _ _ hf hg => exact W.tensorHom_mem _ _ hf hg
  exact MorphismProperty.ext _ _ fun _ _ f =>
    ⟨fun _ => trivial, fun _ => hgen f (FramedHom.isGenerated f)⟩

end TangleB.FT
