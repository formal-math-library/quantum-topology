/-
The legs of the two trees of pants read in a row of their leaves.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeFlat

/-!
# Two trees in a row

The tree of pants with pants at one leg and an annulus at the other has four leaves.  Morphisms on
the four colours in a row are, before the flattening, the legs of pants with the legs of the inner
pants and of the annulus inside them; for the inner pants on the left an associator follows.

## Main results

* `TreeShape.flatIso_leftTree`, `TreeShape.flatIso_rightTree`: **the two trees in a row.**
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

section Row

variable {D' : Type u} [Category.{v} D'] [MonoidalCategory D']

/-- The row of one leaf. -/
private abbrev leafRow (Z : D') : Z ⊗ 𝟙_ D' ≅ listObj id [Z] :=
  whiskerLeftIso Z (Iso.refl (𝟙_ D'))

/-- The row of two rows, as `TreeShape.flatIso` joins them at an edge. -/
private abbrev edgeRow {A B : D'} {L M : List D'} (a : A ≅ listObj id L) (b : B ≅ listObj id M) :
    A ⊗ B ≅ listObj id (L ++ M) :=
  (a ⊗ᵢ b) ≪≫ (appIso id L M).symm ≪≫ eqToIso rfl

/-- An edge with nothing after it. -/
private abbrev edgeRowNil {A : D'} {L : List D'} (a : A ≅ listObj id L) :
    A ⊗ 𝟙_ D' ≅ listObj id (L ++ []) :=
  edgeRow a (M := []) (Iso.refl _)

/-- Two pants and an annulus, in a row. -/
private theorem row_leftTree {Z₀ Z₁ Z₂ Z₃ A B E D : D'} (a : Z₀ ⟶ A) (b : Z₁ ⟶ B) (c : Z₂ ⟶ E)
    (d : Z₃ ⟶ D) :
    (whiskerLeftIso Z₀ (edgeRow (edgeRowNil (edgeRow (leafRow Z₁) (edgeRowNil (leafRow Z₂))))
        (edgeRowNil (edgeRowNil (edgeRowNil (leafRow Z₃)))))).hom ≫
        (a ⊗ₘ (b ⊗ₘ (c ⊗ₘ ((ρ_ Z₃).hom ≫ d)))) =
      (a ⊗ₘ (((ρ_ ((Z₁ ⊗ 𝟙_ D') ⊗ ((Z₂ ⊗ 𝟙_ _) ⊗ 𝟙_ _))).hom ≫
          (((ρ_ Z₁).hom ≫ b) ⊗ₘ ((ρ_ (Z₂ ⊗ 𝟙_ _)).hom ≫ (ρ_ Z₂).hom ≫ c))) ⊗ₘ
        ((ρ_ (((Z₃ ⊗ 𝟙_ _) ⊗ 𝟙_ _) ⊗ 𝟙_ _)).hom ≫ (ρ_ _).hom ≫
          ((ρ_ (Z₃ ⊗ 𝟙_ _)).hom ≫ (ρ_ Z₃).hom ≫ d)))) ≫ A ◁ (α_ B E D).hom := by
  dsimp only [edgeRowNil, edgeRow, leafRow, List.cons_append, List.nil_append]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
    eqToIso.hom, eqToHom_refl, Category.comp_id, appIso, Iso.trans_inv, whiskerLeftIso_inv,
    Iso.symm_inv, MonoidalCategory.tensorHom_def]
  dsimp only [listObj, id, List.cons_append, List.nil_append]
  monoidal

/-- An annulus and two pants, in a row. -/
private theorem row_rightTree {Z₀ Z₁ Z₂ Z₃ A B E D : D'} (a : Z₀ ⟶ A) (b : Z₁ ⟶ B) (c : Z₂ ⟶ E)
    (d : Z₃ ⟶ D) :
    (whiskerLeftIso Z₀ (edgeRow (edgeRowNil (edgeRowNil (leafRow Z₁)))
        (edgeRowNil (edgeRowNil (edgeRow (leafRow Z₂) (edgeRowNil (leafRow Z₃))))))).hom ≫
        (a ⊗ₘ (b ⊗ₘ (c ⊗ₘ ((ρ_ Z₃).hom ≫ d)))) =
      (a ⊗ₘ (((ρ_ ((Z₁ ⊗ 𝟙_ D') ⊗ 𝟙_ _)).hom ≫ ((ρ_ (Z₁ ⊗ 𝟙_ _)).hom ≫ (ρ_ Z₁).hom ≫ b)) ⊗ₘ
        ((ρ_ (((Z₂ ⊗ 𝟙_ _) ⊗ ((Z₃ ⊗ 𝟙_ _) ⊗ 𝟙_ _)) ⊗ 𝟙_ _)).hom ≫ (ρ_ _).hom ≫
          (((ρ_ Z₂).hom ≫ c) ⊗ₘ ((ρ_ (Z₃ ⊗ 𝟙_ _)).hom ≫ (ρ_ Z₃).hom ≫ d))))) := by
  dsimp only [edgeRowNil, edgeRow, leafRow, List.cons_append, List.nil_append]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
    eqToIso.hom, eqToHom_refl, Category.comp_id, appIso, Iso.trans_inv, whiskerLeftIso_inv,
    Iso.symm_inv, MonoidalCategory.tensorHom_def]
  dsimp only [listObj, id, List.cons_append, List.nil_append]
  monoidal

end Row

namespace TreeShape

variable {ι : Type t} {s : ι → ι} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {z : ι → Center C} {i : ι} {Z₀ Z₁ Z₂ Z₃ A B E D : Center C}

/-- The left tree of two pants in a row. -/
theorem flatIso_leftTree
    (h : ((leaf (spike (spike (spike (leaf nil) (spike (leaf nil) nil)) nil)
      (spike (spike (spike (leaf nil) nil) nil) nil))).leaves s i).map z = [Z₀, Z₁, Z₂, Z₃])
    (hB : (leaf (spike (spike (spike (leaf nil) (spike (leaf nil) nil)) nil)
      (spike (spike (spike (leaf nil) nil) nil) nil))).block s z i =
      Z₀ ⊗ ((((Z₁ ⊗ 𝟙_ (Center C)) ⊗ ((Z₂ ⊗ 𝟙_ _) ⊗ 𝟙_ _)) ⊗ 𝟙_ _) ⊗
        ((((Z₃ ⊗ 𝟙_ _) ⊗ 𝟙_ _) ⊗ 𝟙_ _) ⊗ 𝟙_ _)))
    (a : Z₀ ⟶ A) (b : Z₁ ⟶ B) (c : Z₂ ⟶ E) (d : Z₃ ⟶ D) :
    (flatIso s z _ i).hom ≫ eqToHom (congrArg (listObj id) h) ≫
        (a ⊗ₘ (b ⊗ₘ (c ⊗ₘ ((ρ_ Z₃).hom ≫ d)))) =
      eqToHom hB ≫ (a ⊗ₘ (((ρ_ ((Z₁ ⊗ 𝟙_ (Center C)) ⊗ ((Z₂ ⊗ 𝟙_ _) ⊗ 𝟙_ _))).hom ≫
          (((ρ_ Z₁).hom ≫ b) ⊗ₘ ((ρ_ (Z₂ ⊗ 𝟙_ _)).hom ≫ (ρ_ Z₂).hom ≫ c))) ⊗ₘ
        ((ρ_ (((Z₃ ⊗ 𝟙_ _) ⊗ 𝟙_ _) ⊗ 𝟙_ _)).hom ≫ (ρ_ _).hom ≫
          ((ρ_ (Z₃ ⊗ 𝟙_ _)).hom ≫ (ρ_ Z₃).hom ≫ d)))) ≫ A ◁ (α_ B E D).hom := by
  simp only [leaves, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
  refine Eq.trans ?_ (Category.id_comp _).symm
  exact row_leftTree a b c d

/-- The right tree of two pants in a row. -/
theorem flatIso_rightTree
    (h : ((leaf (spike (spike (spike (leaf nil) nil) nil)
      (spike (spike (spike (leaf nil) (spike (leaf nil) nil)) nil) nil))).leaves s i).map z =
      [Z₀, Z₁, Z₂, Z₃])
    (hB : (leaf (spike (spike (spike (leaf nil) nil) nil)
      (spike (spike (spike (leaf nil) (spike (leaf nil) nil)) nil) nil))).block s z i =
      Z₀ ⊗ ((((Z₁ ⊗ 𝟙_ (Center C)) ⊗ 𝟙_ _) ⊗ 𝟙_ _) ⊗
        ((((Z₂ ⊗ 𝟙_ _) ⊗ ((Z₃ ⊗ 𝟙_ _) ⊗ 𝟙_ _)) ⊗ 𝟙_ _) ⊗ 𝟙_ _)))
    (a : Z₀ ⟶ A) (b : Z₁ ⟶ B) (c : Z₂ ⟶ E) (d : Z₃ ⟶ D) :
    (flatIso s z _ i).hom ≫ eqToHom (congrArg (listObj id) h) ≫
        (a ⊗ₘ (b ⊗ₘ (c ⊗ₘ ((ρ_ Z₃).hom ≫ d)))) =
      eqToHom hB ≫ (a ⊗ₘ (((ρ_ ((Z₁ ⊗ 𝟙_ (Center C)) ⊗ 𝟙_ _)).hom ≫
          ((ρ_ (Z₁ ⊗ 𝟙_ _)).hom ≫ (ρ_ Z₁).hom ≫ b)) ⊗ₘ
        ((ρ_ (((Z₂ ⊗ 𝟙_ _) ⊗ ((Z₃ ⊗ 𝟙_ _) ⊗ 𝟙_ _)) ⊗ 𝟙_ _)).hom ≫ (ρ_ _).hom ≫
          (((ρ_ Z₂).hom ≫ c) ⊗ₘ ((ρ_ (Z₃ ⊗ 𝟙_ _)).hom ≫ (ρ_ Z₃).hom ≫ d))))) := by
  simp only [leaves, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
  refine Eq.trans ?_ (Category.id_comp _).symm
  exact row_rightTree a b c d

end TreeShape

end ShortProofs.TuraevViroExtended

end
