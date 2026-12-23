/-
The words of the 2-cells of a banded surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandValue

/-!
# The words of a banded surface

## Main results

* `TuraevViro.Excision.IsBandGluing.word_tube`, `TuraevViro.Excision.IsBandGluing.word_band`,
  `TuraevViro.Excision.IsBandGluing.word_keep`: the words of the tube, of the band and of the
  2-cells kept.
* `TuraevViro.Excision.spaceCast_discLabelIncl`: vertices read at equal colours.
-/

universe w v u

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex StringNet
open ShortProofs.TuraevViroExtended
open scoped TensorProduct

variable {n₀ n : ℕ} {ι₀ ι α J : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {word : J → List α} {L : List α}
  {Pl : MergePlan word L} {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v} {a b : ι₀}
  {j : ι → ι₀} {emb : α → K.Dart} {cell : J → K.OrdTriangle}
  {ιD : K₀.Dart ⊕ Bool → K.Dart}
  {keep : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K.OrdTriangle ⊕ ι}
  {em : K₀.OrdEdge ⊕ PUnit.{1} → K.OrdEdge}
  {C : Type u} [Category.{v} C]

/-- Morphisms with one cast are casts of each other. -/
theorem exists_eqToHom_of_comp_eqToHom {X A B : C} {x : X ⟶ A} {y : X ⟶ B} {p : A = B}
    (h : x ≫ eqToHom p = y) : ∃ e, x = y ≫ eqToHom e := by
  subst p
  exact ⟨rfl, by simpa using h⟩

/-- A property of the value at a 2-cell read at an equal one. -/
theorem comp_eqToHom_congr {F : Type*} {W : F → C} {X B : C} (Z : ∀ f, X ⟶ W f) {y : X ⟶ B}
    {f g : F} (h : f = g) (hf : ∀ p : W f = B, Z f ≫ eqToHom p = y) (p : W g = B) :
    Z g ≫ eqToHom p = y := by
  subst h
  exact hf p

variable [MonoidalCategory C]

section Words

variable [RightRigidCategory C]

namespace IsBandGluing

variable (hT : IsBandGluing Pl U T a b j emb cell ιD keep em) (Y₀ : ι₀ → Center C)

include hT in
/-- The word of the tube on the sides of the band. -/
theorem word_tube (X : K₀.OrdEdge ⊕ PUnit.{1} → C) (σ : α → Bool)
    (hσ : ∀ x, T.orientation.1 (emb x) = σ x) (μ : α → C)
    (hμ : ∀ z x, x ∈ L → ιD z = emb x → μ x = X ((tubeMap U.toMap U.base hT.ne).edge z)) :
    discWord (tubeColours (Sum.inr a) (Sum.inr b) (U.colours Y₀) ⟨Sum.inr a, hT.ne⟩)
        (boundaryWord (tubeMap U.toMap U.base hT.ne) (tubeOrientation U.base U.orientation hT.ne)
          (tubeBase U.toMap U.base hT.ne).1 X ⟨Sum.inr a, hT.ne⟩) =
      listObj (fun x => signed (σ x) (μ x)) L := by
  obtain rfl : σ = fun x => T.orientation.1 (emb x) := funext fun x => (hσ x).symm
  classical
  exact (discWord_of_eq_none (if_pos rfl) _).trans
    (hT.isMerged.word_target hT.orientation_eq hμ).symm

include hT in
/-- The word of a triangle of the band. -/
theorem word_band (Y : ι → Center C) (lab : K.OrdEdge → C) (σ : α → Bool)
    (hσ : ∀ x, T.orientation.1 (emb x) = σ x) (μ : α → C)
    (hμ : ∀ x, lab (T.toMap.edge (emb x)) = μ x) (i : J) :
    discWord (T.colours Y (Sum.inl (cell i)))
        (boundaryWord T.toMap T.orientation T.base.1 lab (Sum.inl (cell i))) =
      listObj (fun x => signed (σ x) (μ x)) (word i) :=
  (discWord_of_eq_none rfl _).trans (MergePlan.listObj_eq_of_map_map (f := id) (g := emb)
    ((List.map_id _).trans (hT.isBand.walk_eq i).symm) fun d _ y _ he => by
      obtain rfl : d = emb y := he
      simp only [leg, hμ, hσ])

include hT in
/-- The word of a 2-cell kept. -/
theorem word_keep (l : K₀.OrdEdge → C) (lab : K.OrdEdge → C)
    (hl : ∀ z, lab (T.toMap.edge (ιD (Sum.inl z))) = l (U.toMap.edge z))
    (f : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b}) (hf : f.1 ≠ Sum.inr a) :
    discWord (T.colours (Y₀ ∘ j) (keep f))
        (boundaryWord T.toMap T.orientation T.base.1 lab (keep f)) =
      discWord (U.colours Y₀ f.1) (boundaryWord U.toMap U.orientation U.base.1 l f.1) := by
  classical
  refine congrArg₂ discWord ((hT.colours_keep Y₀ f fun e => hf (congrArg Subtype.val e)).symm.trans
    (if_neg hf)) (MergePlan.listObj_eq_of_map_map (f := id) (g := fun z => ιD (Sum.inl z))
      ((List.map_id _).trans (hT.walk_keep f hf).symm) fun d _ z _ he => ?_)
  obtain rfl : d = ιD (Sum.inl z) := he
  simp only [leg, hT.orientation_inl, hl]

end IsBandGluing

end Words

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in

/-- The vertices of one labelling read at equal colours. -/
theorem spaceCast_discLabelIncl {Y Y' : ι → Center C} (h : Y = Y')
    (lab : K.OrdEdge → SimpleClass C)
    (Z : ∀ f, 𝟙_ C ⟶ cellWord T.toMap T.orientation T.base (T.colours Y) lab f) :
    spaceCast k T h (discLabelIncl k T.toMap T.orientation T.base (T.colours Y) lab
        (PiTensorProduct.tprod k Z)) =
      discLabelIncl k T.toMap T.orientation T.base (T.colours Y') lab
        (PiTensorProduct.tprod k fun f => Z f ≫ eqToHom (by rw [h])) := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  rfl

end TuraevViro.Excision
