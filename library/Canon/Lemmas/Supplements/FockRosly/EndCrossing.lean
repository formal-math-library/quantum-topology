/-
Crossings of the legs of two edges of a ciliated graph.
-/
import Canon.Lemmas.FurtherTheory.FockRosly.HandleExchange
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Crossings at the half-edges of a ciliated graph

A factor at one half-edge of a ciliated graph crosses a factor at another by the braiding if its
half-edge comes first at a common vertex, by the inverse braiding if it comes second, and by the
flip, which is a map of modules only, if the half-edges meet different vertices.

## Main definitions

* `Supplements.FockRosly.endCrossing Γ h k X Y`: the crossing of a factor at `h` with one at `k`.
* `Supplements.FockRosly.edgeCrossing Γ e f a b W W'`: the crossing of the legs of two edges.

## Main results

* `Supplements.FockRosly.slides_braiding_endCrossing`: the legs at two half-edges of one vertex
  may cross each other before or after they cross a third.
-/

open PowerSeries CategoryTheory MonoidalCategory BraidedCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph DefectTQFT.FockRosly
  FurtherTheory.FockRosly

noncomputable section

namespace Supplements.FockRosly

section Monoidal

variable {C : Type*} [Category C] [MonoidalCategory C] {X X' Y Y' Z Z' W W' : C}

/-- The crossing of a pair `X ⊗ X'` with a pair `Y ⊗ Y'` on its right, from crossings of the four
pairs of factors. -/
def crossPairs (c₁₁ : X ⊗ Y ≅ Y ⊗ X) (c₁₂ : X ⊗ Y' ≅ Y' ⊗ X) (c₂₁ : X' ⊗ Y ≅ Y ⊗ X')
    (c₂₂ : X' ⊗ Y' ≅ Y' ⊗ X') : (X ⊗ X') ⊗ (Y ⊗ Y') ≅ (Y ⊗ Y') ⊗ (X ⊗ X') :=
  crossLeft (crossRight c₁₁ c₁₂) (crossRight c₂₁ c₂₂)

/-- The crossing of two pairs read from the other side. -/
theorem crossPairs_symm (c₁₁ : X ⊗ Y ≅ Y ⊗ X) (c₁₂ : X ⊗ Y' ≅ Y' ⊗ X) (c₂₁ : X' ⊗ Y ≅ Y ⊗ X')
    (c₂₂ : X' ⊗ Y' ≅ Y' ⊗ X') :
    (crossPairs c₁₁ c₁₂ c₂₁ c₂₂).symm = crossPairs c₁₁.symm c₂₁.symm c₁₂.symm c₂₂.symm := by
  rw [crossPairs, crossLeft_symm, crossRight_symm, crossRight_symm, crossPairs,
    crossLeft_crossRight]

/-- Maps `x` of the left and `y` of the right factor commute with the crossings `c` and `d`. -/
def Commutes (x : X ⟶ Z) (y : Y ⟶ W) (c : X ⊗ Y ≅ Y ⊗ X) (d : Z ⊗ W ≅ W ⊗ Z) : Prop :=
  (x ⊗ₘ y) ≫ d.hom = c.hom ≫ (y ⊗ₘ x)

namespace Commutes

variable {x : X ⟶ Z} {x' : X' ⟶ Z'} {y : Y ⟶ W} {y' : Y' ⟶ W'}

/-- Maps commute with crossings when each of them slides past the other factor. -/
theorem of_slides {c : X ⊗ Y ≅ Y ⊗ X} {c' : Z ⊗ Y ≅ Y ⊗ Z} {d : Z ⊗ W ≅ W ⊗ Z}
    {e : Y ⊗ Z ≅ Z ⊗ Y} {e' : W ⊗ Z ≅ Z ⊗ W} (he : c'.symm = e) (he' : d.symm = e')
    (hx : Slides x c c') (hy : Slides y e e') : Commutes x y c d := by
  subst he he'
  unfold Slides at hx hy
  rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at hy
  rw [Commutes, MonoidalCategory.tensorHom_def, Category.assoc, ← hy, reassoc_of% hx,
    tensorHom_def']

theorem crossLeft {c : X ⊗ Y ≅ Y ⊗ X} {c' : X' ⊗ Y ≅ Y ⊗ X'} {d : Z ⊗ W ≅ W ⊗ Z}
    {d' : Z' ⊗ W ≅ W ⊗ Z'} (h : Commutes x y c d) (h' : Commutes x' y c' d') :
    Commutes (x ⊗ₘ x') y (BraidedCategory.crossLeft c c') (BraidedCategory.crossLeft d d') := by
  have h₁ : (x ⊗ₘ (x' ⊗ₘ y)) ≫ Z ◁ d'.hom = X ◁ c'.hom ≫ (x ⊗ₘ (y ⊗ₘ x')) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h',
      Category.comp_id, Category.id_comp]
  have h₂ : ((x ⊗ₘ y) ⊗ₘ x') ≫ d.hom ▷ Z' = c.hom ▷ X' ≫ ((y ⊗ₘ x) ⊗ₘ x') := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
      Category.comp_id, Category.id_comp]
  simp only [Commutes, BraidedCategory.crossLeft, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [associator_naturality_assoc, reassoc_of% h₁, associator_inv_naturality_assoc, reassoc_of% h₂,
    associator_naturality]

theorem crossRight {c : X ⊗ Y ≅ Y ⊗ X} {c' : X ⊗ Y' ≅ Y' ⊗ X} {d : Z ⊗ W ≅ W ⊗ Z}
    {d' : Z ⊗ W' ≅ W' ⊗ Z} (h : Commutes x y c d) (h' : Commutes x y' c' d') :
    Commutes x (y ⊗ₘ y') (BraidedCategory.crossRight c c') (BraidedCategory.crossRight d d') := by
  have h₁ : ((x ⊗ₘ y) ⊗ₘ y') ≫ d.hom ▷ W' = c.hom ▷ Y' ≫ ((y ⊗ₘ x) ⊗ₘ y') := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
      Category.comp_id, Category.id_comp]
  have h₂ : (y ⊗ₘ (x ⊗ₘ y')) ≫ W ◁ d'.hom = Y ◁ c'.hom ≫ (y ⊗ₘ (y' ⊗ₘ x)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h',
      Category.comp_id, Category.id_comp]
  simp only [Commutes, BraidedCategory.crossRight, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_assoc, reassoc_of% h₁, associator_naturality_assoc, reassoc_of% h₂,
    associator_inv_naturality]

/-- The crossing of two pairs is natural. -/
theorem crossPairs {c₁₁ : X ⊗ Y ≅ Y ⊗ X} {c₁₂ : X ⊗ Y' ≅ Y' ⊗ X} {c₂₁ : X' ⊗ Y ≅ Y ⊗ X'}
    {c₂₂ : X' ⊗ Y' ≅ Y' ⊗ X'} {d₁₁ : Z ⊗ W ≅ W ⊗ Z} {d₁₂ : Z ⊗ W' ≅ W' ⊗ Z} {d₂₁ : Z' ⊗ W ≅ W ⊗ Z'}
    {d₂₂ : Z' ⊗ W' ≅ W' ⊗ Z'} (h₁₁ : Commutes x y c₁₁ d₁₁) (h₁₂ : Commutes x y' c₁₂ d₁₂)
    (h₂₁ : Commutes x' y c₂₁ d₂₁) (h₂₂ : Commutes x' y' c₂₂ d₂₂) :
    Commutes (x ⊗ₘ x') (y ⊗ₘ y') (FockRosly.crossPairs c₁₁ c₁₂ c₂₁ c₂₂)
      (FockRosly.crossPairs d₁₁ d₁₂ d₂₁ d₂₂) :=
  (h₁₁.crossRight h₁₂).crossLeft (h₂₁.crossRight h₂₂)

end Commutes

end Monoidal

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {X Y Z X' Y' : HadicWeightRep Λ B α}

/-- A crossing of representations as a crossing of modules. -/
def moduleCrossing (c : X ⊗ Y ≅ Y ⊗ X) : forget.obj X ⊗ forget.obj Y ≅
    forget.obj Y ⊗ forget.obj X := forget.mapIso c

theorem slides_moduleCrossing {r : X ⟶ Y} {c : X ⊗ Z ≅ Z ⊗ X} {c' : Y ⊗ Z ≅ Z ⊗ Y}
    (h : Slides r c c') : Slides (forget.map r) (moduleCrossing c) (moduleCrossing c') :=
  congrArg forget.map h

variable [BraidedCategory (HadicWeightRep Λ B α)] {V H : Type*} [Finite V] [Finite H]

/-- The braiding is natural in both factors. -/
theorem commutes_braiding (x : X ⟶ X') (y : Y ⟶ Y') :
    Commutes (forget.map x) (forget.map y) (moduleCrossing (β_ X Y)) (moduleCrossing (β_ X' Y')) :=
  congrArg forget.map (braiding_naturality x y)

open Classical in
/-- The crossing of a factor `X` at the half-edge `h` with a factor `Y` at the half-edge `k` on its
right: the braiding if `h` comes before `k` at a common vertex, the inverse braiding if it comes
after, and the flip if they meet different vertices. -/
def endCrossing (Γ : CiliatedGraph V H) (h k : H) (X Y : HadicWeightRep Λ B α) :
    forget.obj X ⊗ forget.obj Y ≅ forget.obj Y ⊗ forget.obj X :=
  if Γ.Before h k then moduleCrossing (β_ X Y)
  else if Γ.Before k h then moduleCrossing (β_ Y X).symm
  else β_ (forget.obj X) (forget.obj Y)

variable {Γ : CiliatedGraph V H} {h h' k : H}

theorem endCrossing_of_before (hk : Γ.Before h k) (X Y : HadicWeightRep Λ B α) :
    endCrossing Γ h k X Y = moduleCrossing (β_ X Y) := if_pos hk

theorem endCrossing_of_after (hk : Γ.Before k h) (X Y : HadicWeightRep Λ B α) :
    endCrossing Γ h k X Y = moduleCrossing (β_ Y X).symm :=
  (if_neg (before_asymm Γ hk)).trans (if_pos hk)

theorem endCrossing_of_not (h₁ : ¬Γ.Before h k) (h₂ : ¬Γ.Before k h) (X Y : HadicWeightRep Λ B α) :
    endCrossing Γ h k X Y = β_ (forget.obj X) (forget.obj Y) :=
  (if_neg h₁).trans (if_neg h₂)

theorem endCrossing_symm (Γ : CiliatedGraph V H) (h k : H) (X Y : HadicWeightRep Λ B α) :
    (endCrossing Γ h k X Y).symm = endCrossing Γ k h Y X := by
  by_cases h₁ : Γ.Before h k
  · rw [endCrossing_of_before h₁, endCrossing_of_after h₁]
    rfl
  by_cases h₂ : Γ.Before k h
  · rw [endCrossing_of_before h₂, endCrossing_of_after h₂]
    rfl
  · rw [endCrossing_of_not h₁ h₂, endCrossing_of_not h₂ h₁]
    ext1
    exact (SymmetricCategory.braiding_swap_eq_inv_braiding _ _).symm

/-- Crossings are natural in the first factor. -/
theorem slides_endCrossing (r : X ⟶ Y) (Γ : CiliatedGraph V H) (h k : H)
    (Z : HadicWeightRep Λ B α) :
    Slides (forget.map r) (endCrossing Γ h k X Z) (endCrossing Γ h k Y Z) := by
  by_cases h₁ : Γ.Before h k
  · rw [endCrossing_of_before h₁, endCrossing_of_before h₁]
    exact slides_moduleCrossing (braiding_naturality_left r Z)
  by_cases h₂ : Γ.Before k h
  · rw [endCrossing_of_after h₂, endCrossing_of_after h₂]
    exact slides_moduleCrossing (c := (β_ Z X).symm) (c' := (β_ Z Y).symm)
      (braiding_inv_naturality_left r Z)
  · rw [endCrossing_of_not h₁ h₂, endCrossing_of_not h₁ h₂]
    exact braiding_naturality_left (forget.map r) (forget.obj Z)

/-- Crossings are natural in both factors. -/
theorem commutes_endCrossing (x : X ⟶ X') (y : Y ⟶ Y') (Γ : CiliatedGraph V H) (h k : H) :
    Commutes (forget.map x) (forget.map y) (endCrossing Γ h k X Y) (endCrossing Γ h k X' Y') :=
  .of_slides (endCrossing_symm Γ h k X' Y) (endCrossing_symm Γ h k X' Y')
    (slides_endCrossing x Γ h k Y) (slides_endCrossing y Γ k h X')

/-- The braiding of the factors at two half-edges of one vertex, the first of them on the left,
slides past a factor at another half-edge. -/
theorem slides_braiding_endCrossing (hh : Γ.Before h h') (hk : k ≠ h) (hk' : k ≠ h')
    (X X' Z : HadicWeightRep Λ B α) :
    Slides (forget.map (β_ X X').hom)
      (crossLeft (endCrossing Γ h k X Z) (endCrossing Γ h' k X' Z))
      (crossLeft (endCrossing Γ h' k X' Z) (endCrossing Γ h k X Z)) := by
  have key {c d} (h : Slides (β_ X X').hom (crossLeft c d) (crossLeft d c)) :
      Slides (forget.map (β_ X X').hom) (crossLeft (moduleCrossing (Y := Z) c) (moduleCrossing d))
        (crossLeft (moduleCrossing d) (moduleCrossing c)) := slides_moduleCrossing h
  by_cases hu : Γ.vert k = Γ.vert h
  · rcases before_or_before Γ hk hu with h₁ | h₁
    · rw [endCrossing_of_after h₁, endCrossing_of_after (before_trans Γ h₁ hh)]
      have h₂ := slides_sameLevel (β_ X X').hom 0 1 Z
      simp only [levelBraiding_of_gt one_pos] at h₂
      exact key h₂
    rcases before_or_before Γ hk' (hu.trans hh.1) with h₂ | h₂
    · rw [endCrossing_of_before h₁, endCrossing_of_after h₂]
      exact key (slides_braiding_mixed X X' Z)
    · rw [endCrossing_of_before h₁, endCrossing_of_before h₂]
      have h₃ := slides_sameLevel (β_ X X').hom 1 0 Z
      simp only [levelBraiding_of_lt one_pos] at h₃
      exact key h₃
  · rw [endCrossing_of_not (fun i => hu i.1.symm) fun i => hu i.1,
      endCrossing_of_not (fun i => hu (i.1.symm.trans hh.1.symm)) fun i => hu (i.1.trans hh.1.symm)]
    have h₃ := slides_sameLevel (W := forget.obj X') (W' := forget.obj X)
      (show forget.obj X ⊗ forget.obj X' ⟶ _ from forget.map (β_ X X').hom) 1 0 (forget.obj Z)
    simp only [levelBraiding_of_lt one_pos] at h₃
    exact h₃

/-- The crossing of the legs of an entry of `e`, those at its end `a` first, with the legs of an
entry of `f` on their right, those at its end `b` first. -/
def edgeCrossing (Γ : CiliatedGraph V H) (e f : H) (a b : Bool) (W W' : HadicWeightRep Λ B α) :
    (forget.obj (legExt a W) ⊗ forget.obj (legExt (!a) W)) ⊗
        (forget.obj (legExt b W') ⊗ forget.obj (legExt (!b) W')) ≅
      (forget.obj (legExt b W') ⊗ forget.obj (legExt (!b) W')) ⊗
        (forget.obj (legExt a W) ⊗ forget.obj (legExt (!a) W)) :=
  crossPairs (endCrossing Γ (Γ.edgeEnd e a) (Γ.edgeEnd f b) _ _)
    (endCrossing Γ (Γ.edgeEnd e a) (Γ.edgeEnd f !b) _ _)
    (endCrossing Γ (Γ.edgeEnd e !a) (Γ.edgeEnd f b) _ _)
    (endCrossing Γ (Γ.edgeEnd e !a) (Γ.edgeEnd f !b) _ _)

theorem edgeCrossing_symm (Γ : CiliatedGraph V H) (e f : H) (a b : Bool)
    (W W' : HadicWeightRep Λ B α) :
    (edgeCrossing Γ e f a b W W').symm = edgeCrossing Γ f e b a W' W := by
  simp only [edgeCrossing, crossPairs_symm, endCrossing_symm]

end Supplements.FockRosly
