import Canon.Lemmas.CategoryTheory.TwoSidedDualTurn
import Canon.Lemmas.WebCategory.FullFaithful
import Canon.Lemmas.WebCategory.FunctorUnique

/-!
# The pivotal structure of planar webs

The dual of a word of strands is the reversed word of the dual strands, with nested cups and caps on
both sides.  Every web slides through them, since a full turn of a vertex is trivial, so that the
category of planar webs is pivotal, whatever its relations.

## Main definitions

* `Skein.PlanarWebCategory.strandTwoSidedDual`: the dual of a strand on both sides.
* `Skein.PlanarWebCategory.wordTwoSidedDual`: the dual of a word on both sides.
* `Skein.PlanarWebCategory.pivotalCategory`

## Main results

* `Skein.PlanarWebCategory.exists_balanced`: every web slides through the nested cups and caps.
-/

universe u

open CategoryTheory MonoidalCategory PresentedBicategory

namespace Skein.PlanarWebCategory

open PlanarWebSignature

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} (rel : S.Relations K)

/-- The dual of a strand is a right dual, with the cup and the cap of the strand read from the
other side. -/
@[reducible]
def strandDual (d : S.Colour) : ExactPairing (ofColour rel d) (ofColour rel (S.dual d)) where
  coevaluation' := homMk (layer K [] (.cup d) [])
    (ι_mem_cells ⟨rfl, rfl, rfl, by simp [ofColour, Piece.cod, isDiag_nil_iff]⟩)
  evaluation' := homMk (layer K [] (.cap (S.dual d)) [])
    (ι_mem_cells ⟨rfl, rfl, by simp [ofColour, Piece.dom, S.dual_dual],
      by simp [Piece.cod, isDiag_nil_iff]⟩)
  coevaluation_evaluation' := by
    change _ ≫ eqToHom (congrArg mk (List.append_assoc [S.dual d] [d] [S.dual d]).symm) ≫ _ =
      eqToHom (congrArg mk (List.append_nil [S.dual d])) ≫
        eqToHom (congrArg mk (List.nil_append [S.dual d]).symm)
    simp only [eqToHom_eq_homMk]
    refine Hom₂.mk_eq_mk_iff.2 ?_
    simpa [whisk_ι, layer, ofColour, S.dual_dual] using
      ((diagEq_zigzagRight rel (S.dual d)).sub_mem)
  evaluation_coevaluation' := by
    change _ ≫ eqToHom (congrArg mk (List.append_assoc [d] [S.dual d] [d])) ≫ _ =
      eqToHom (congrArg mk (List.nil_append [d])) ≫
        eqToHom (congrArg mk (List.append_nil [d]).symm)
    simp only [eqToHom_eq_homMk]
    refine Hom₂.mk_eq_mk_iff.2 ?_
    simpa [whisk_ι, layer, ofColour] using ((diagEq_zigzagLeft rel d).sub_mem)

/-- The dual of a strand is a dual on both sides. -/
def strandTwoSidedDual (d : S.Colour) :
    TwoSidedDualB (ofColour rel d) (ofColour rel (S.dual d)) :=
  ⟨strandDual rel d, strandPairing rel d⟩

/-- The word of the dual colours in reverse order. -/
def dualWord : List S.Colour → List S.Colour
  | [] => []
  | c :: t => dualWord t ++ [S.dual c]

/-- The dual word is a dual on both sides, by nested cups and caps. -/
def wordTwoSidedDual : ∀ t : List S.Colour,
    TwoSidedDualB (⟨t⟩ : PlanarWebCategory S rel) ⟨dualWord t⟩
  | [] => TwoSidedDualB.unit _
  | c :: t => (strandTwoSidedDual rel c).tensor (wordTwoSidedDual t)

/-- A vertex as a web to its word of legs. -/
def vertexTo (v : S.Vertex) {Y : PlanarWebCategory S rel} (h : S.legs v = Y.word) : 𝟙_ _ ⟶ Y :=
  homMk (layer K [] (.vertex v) []) (layer_mem_webSpan rfl (by simp [Piece.cod, h]))

/-- Bending the first leg of a vertex over to the last place turns the vertex. -/
theorem turn_vertexTo {v : S.Vertex} {c : S.Colour} {W : PlanarWebCategory S rel}
    (h : S.legs v = (ofColour rel c ⊗ W).word)
    (h' : S.legs (S.turn v) = (W ⊗ ofColour rel c).word) :
    (strandTwoSidedDual rel c).turn (vertexTo rel v h) = vertexTo rel (S.turn v) h' := by
  have h₁ : S.IsWeb [] (W ⊗ ofColour rel c).word [([], .cup (S.dual c), []),
      ([S.dual c], .vertex v, [c]), ([], .cap (S.dual c), W.word ++ [c])] :=
    ⟨rfl, rfl, rfl, rfl, rfl, by simp [Piece.dom, Piece.cod, S.dual_dual], rfl, rfl,
      by simp [Piece.dom, Piece.cod, h, S.dual_dual, ofColour], isDiag_nil _ _⟩
  have h₂ : (strandTwoSidedDual rel c).turn (vertexTo rel v h) =
      homMk (layerProd K _) (prod_mem_cells h₁) :=
    Hom₂.mk_congr (by simp [layerProd, layer, ofColour])
  have h₃ : layer K [] (.vertex (S.turn v)) [] ∈ webSpan K [] (W ⊗ ofColour rel c).word :=
    layer_mem_webSpan rfl (by simp [Piece.cod, h'])
  exact h₂.trans (Hom₂.mk_eq_mk_iff.2 (mem_ideal_of_mem
    (Or.inl ⟨_, _, .turn v c W.word h, by simp [layerProd, layer]⟩)
      (Submodule.sub_mem _ (prod_mem_cells h₁) h₃)))

theorem vertexTo_comp_eqToHom {v : S.Vertex} {Y Y' : PlanarWebCategory S rel}
    (h : S.legs v = Y.word) (e : Y = Y') :
    vertexTo rel v h ≫ eqToHom e = vertexTo rel v (h.trans (congrArg word e)) := by
  subst e
  simp

theorem vertexTo_comp_associator {v : S.Vertex} {X Y Z : PlanarWebCategory S rel}
    (h : S.legs v = ((X ⊗ Y) ⊗ Z).word) : vertexTo rel v h ≫ (α_ X Y Z).hom =
      vertexTo rel v (h.trans (List.append_assoc X.word Y.word Z.word)) :=
  vertexTo_comp_eqToHom rel h (congrArg mk (List.append_assoc X.word Y.word Z.word))

/-- Bending the first legs of a vertex over to the end turns the vertex as often. -/
theorem turn_vertexTo_word (s : List S.Colour) {v : S.Vertex} {W : PlanarWebCategory S rel}
    (h : S.legs v = ((⟨s⟩ : PlanarWebCategory S rel) ⊗ W).word) :
    ∃ h', (wordTwoSidedDual rel s).turn (vertexTo rel v h) =
      vertexTo rel (S.turn^[s.length] v) h' := by
  induction s generalizing v W with
  | nil => exact ⟨h.trans (List.append_nil _).symm, Hom₂.mk_congr (by simp [layer, dualWord])⟩
  | cons c s ih =>
    have h₁ : S.legs (S.turn v) = ((⟨s⟩ ⊗ W) ⊗ ofColour rel c).word := by
      rw [S.legs_turn, h]
      simp [ofColour]
    obtain ⟨h₂, e₂⟩ := ih (v := S.turn v) (W := W ⊗ ofColour rel c)
      (h₁.trans (List.append_assoc _ _ _))
    have h₃ : S.legs v = ((ofColour rel c ⊗ ⟨s⟩) ⊗ W).word := h
    refine ⟨h₂.trans (List.append_assoc W.word [c] s), ?_⟩
    change ((strandTwoSidedDual rel c).tensor (wordTwoSidedDual rel s)).turn (vertexTo rel v h₃) = _
    rw [TwoSidedDualB.turn_tensor, vertexTo_comp_associator, turn_vertexTo rel _ h₁,
      vertexTo_comp_associator, e₂, vertexTo_comp_associator]
    rfl

/-- The full turn of a vertex is trivial, so a vertex is balanced. -/
theorem balanced_vertex (v : S.Vertex) : ∃ g, (TwoSidedDualB.unit _).Balanced
    (wordTwoSidedDual rel (S.legs v)) (piece rel (.vertex v)) g := by
  have h : S.legs v = ((⟨S.legs v⟩ : PlanarWebCategory S rel) ⊗ 𝟙_ _).word :=
    (List.append_nil (S.legs v)).symm
  have h₁ : piece rel (.vertex v) ≫ (ρ_ _).inv = vertexTo rel v h :=
    vertexTo_comp_eqToHom rel rfl (congrArg mk h)
  obtain ⟨h', h₂⟩ := turn_vertexTo_word rel (S.legs v) h
  have h₃ : vertexTo rel (S.turn^[(S.legs v).length] v) h' =
      piece rel (.vertex v) ≫ (λ_ _).inv := by
    refine Hom₂.mk_congr ?_
    rw [S.turn_iterate]
    exact (mul_one _).symm
  exact TwoSidedDualB.balanced_of_turn _ ((congrArg _ h₁).trans (h₂.trans h₃))

/-- The dual of two words side by side is the tensor product of the duals. -/
theorem exists_balanced_tensor (x y : List S.Colour) :
    ∃ g : (⟨dualWord y⟩ ⊗ ⟨dualWord x⟩ : PlanarWebCategory S rel) ≅ ⟨dualWord (x ++ y)⟩,
      (wordTwoSidedDual rel (x ++ y)).Balanced
        ((wordTwoSidedDual rel x).tensor (wordTwoSidedDual rel y)) (𝟙 _) g.hom := by
  induction x with
  | nil => exact ⟨ρ_ _, (wordTwoSidedDual rel y).balanced_leftUnitor_inv⟩
  | cons c x ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso g _, ?_⟩
    have h := (hg.whiskerLeft (strandTwoSidedDual rel c)).comp
      (TwoSidedDualB.balanced_associator_inv (strandTwoSidedDual rel c) (wordTwoSidedDual rel x)
        (wordTwoSidedDual rel y))
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
    exact h

/-- The dual of the dual of a strand is the strand. -/
theorem exists_balanced_dual (c : S.Colour) :
    ∃ g : (ofColour rel (S.dual (S.dual c))) ≅ ofColour rel c,
      (strandTwoSidedDual rel c).flip.Balanced (strandTwoSidedDual rel (S.dual c)) (𝟙 _) g.hom := by
  have e : ofColour rel (S.dual (S.dual c)) = ofColour rel c := by rw [S.dual_dual]
  refine ⟨eqToIso e, ?_, ?_⟩
  · change eqToHom e ▷ _ ≫ _ = _
    rw [eqToHom_eq_homMk]
    exact Hom₂.mk_congr (by simp [layer, S.dual_dual])
  · change _ = _ ◁ eqToHom e ≫ _
    rw [eqToHom_eq_homMk]
    exact Hom₂.mk_congr (by simp [layer, S.dual_dual])

/-- The dual of the word of the ends of a cup or a cap. -/
theorem exists_balanced_ends (c : S.Colour) : ∃ g, ((strandTwoSidedDual rel c).tensor
    (strandTwoSidedDual rel c).flip).Balanced (wordTwoSidedDual rel [c, S.dual c])
      (whiskerLeftIso (ofColour rel c) (ρ_ (ofColour rel (S.dual c))).symm).hom (Iso.hom g) := by
  obtain ⟨g, hg⟩ := exists_balanced_dual rel c
  have h := (hg.comp (strandTwoSidedDual rel (S.dual c)).balanced_rightUnitor_inv).whiskerLeft
    (strandTwoSidedDual rel c)
  rw [Category.id_comp] at h
  exact ⟨whiskerRightIso (λ_ _ ≪≫ g) _, h⟩

/-- Every web is balanced: it slides through the cups and the caps on both sides as the same web
upside down. -/
theorem exists_balanced {X Y : PlanarWebCategory S rel} (f : X ⟶ Y) :
    ∃ g, (wordTwoSidedDual rel X.word).Balanced (wordTwoSidedDual rel Y.word) f g := by
  refine hom_induction (P := fun {X Y} f => ∃ g, (wordTwoSidedDual rel X.word).Balanced
    (wordTwoSidedDual rel Y.word) f g) (fun X => ⟨_, .id _⟩)
    (fun f f' ⟨g, h⟩ ⟨g', h'⟩ => ⟨_, h.comp h'⟩) (fun X {Y Z} f ⟨g, h⟩ => ?_)
    (fun {Y Z} f X ⟨g, h⟩ => ?_) (fun X Y => ⟨_, .zero _ _⟩)
    (fun f f' ⟨g, h⟩ ⟨g', h'⟩ => ⟨_, h.add h'⟩) (fun c f ⟨g, h⟩ => ⟨_, h.smul c⟩) (fun p => ?_) f
  · obtain ⟨i, hi⟩ := exists_balanced_tensor rel X.word Y.word
    obtain ⟨j, hj⟩ := exists_balanced_tensor rel X.word Z.word
    have := (hi.comp (h.whiskerLeft (wordTwoSidedDual rel X.word))).comp
      (TwoSidedDualB.Balanced.symm (f := Iso.refl _) hj)
    exact ⟨_, by simpa using this⟩
  · obtain ⟨i, hi⟩ := exists_balanced_tensor rel Y.word X.word
    obtain ⟨j, hj⟩ := exists_balanced_tensor rel Z.word X.word
    have := (hi.comp (h.whiskerRight (wordTwoSidedDual rel X.word))).comp
      (TwoSidedDualB.Balanced.symm (f := Iso.refl _) hj)
    exact ⟨_, by simpa using this⟩
  · cases p with
    | cup c =>
      obtain ⟨g, hg⟩ := exists_balanced_ends rel c
      have h := (strandTwoSidedDual rel c).balanced_coevaluation.comp hg
      have e : (strandTwoSidedDual rel c).right.coevaluation' ≫ (whiskerLeftIso (ofColour rel c)
        (ρ_ (ofColour rel (S.dual c))).symm).hom = piece rel (.cup c) :=
          Hom₂.mk_congr (by simp [layer])
      exact ⟨_, e ▸ h⟩
    | cap c =>
      obtain ⟨g, hg⟩ := exists_balanced_ends rel c
      have h := hg.symm.comp (strandTwoSidedDual rel c).balanced_evaluation
      have e : (whiskerLeftIso (ofColour rel c) (ρ_ (ofColour rel (S.dual c))).symm).inv ≫
        (strandTwoSidedDual rel c).left.evaluation' = piece rel (.cap c) :=
          Hom₂.mk_congr (by simp [layer])
      exact ⟨_, e ▸ h⟩
    | vertex v => exact balanced_vertex rel v

/-- The dual of a word is the dual word. -/
instance rightRigidCategory : RightRigidCategory (PlanarWebCategory S rel) where
  rightDual X := { rightDual := ⟨dualWord X.word⟩, exact := (wordTwoSidedDual rel X.word).right }

/-- **The category of planar webs is pivotal.** -/
instance pivotalCategory : PivotalCategoryB (PlanarWebCategory S rel) :=
  TwoSidedDualB.pivotalCategoryOfBalanced (fun X => (wordTwoSidedDual rel X.word).left)
    (exists_balanced rel) fun X Y =>
      let ⟨g, h⟩ := exists_balanced_tensor rel X.word Y.word
      ⟨g.hom, h⟩

end Skein.PlanarWebCategory
