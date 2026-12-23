/-
The pairing of the vectors of a 2-cell seen from its two sides.
-/
import Canon.Lemmas.FurtherTheory.DualityPairing.Properties
import Canon.Lemmas.TuraevViro.Extended.CellGraph

/-!
# The pairing of the two sides of a 2-cell

The vectors at the vertex inside a 2-cell are paired with those at the vertex inside the same 2-cell
turned over: the value of the graph on the sphere with these two vertices.  This is the duality
pairing `⟨V₁, …, Vₙ⟩ ⊗ ⟨Vₙ*, …, V₁*⟩ → k`, and it is perfect, so that a vector is determined by its
pairings.

## Main results

* `TuraevViro.Cylinder.reshetikhinTuraevWithArcs_faceGraph`: it is the duality pairing.
* `TuraevViro.Cylinder.eq_iff_faceGraph`: the pairings determine a vector.
-/

universe w v u t

namespace TuraevViro.Cylinder

open CategoryTheory MonoidalCategory PivotalCategoryB StringDiagram Autonomous TensorCat

section Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private theorem nest_rows (p q : C) (b b' : List C) :
    (rowAppend (p :: b) (b' ++ [q])).hom ≫ ((rowAppend [p] b).hom ⊗ₘ (rowAppend b' [q]).hom) ≫
        (α_ p _ _).hom ≫ p ◁ (α_ _ _ q).inv =
      eqToHom (congrArg rowObj (congrArg (p :: ·) (List.append_assoc b b' [q]).symm)) ≫
        (rowAppend [p] ((b ++ b') ++ [q])).hom ≫
          p ◁ ((rowAppend (b ++ b') [q]).hom ≫ (rowAppend b b').hom ▷ q) := by
  have h : ∀ {l l' : List C} (h : l = l'),
      eqToHom (congrArg rowObj (congrArg (p :: ·) h)) ≫ (rowAppend [p] l').hom =
        (rowAppend [p] l).hom ≫ p ◁ eqToHom (congrArg rowObj h) := by
    intro l l' h
    subst h
    simp
  have h₁ := h (List.append_assoc b b' [q]).symm
  rw [rowAppend_assoc b b' [q], reassoc_of% h₁, MonoidalCategory.tensorHom_def, Category.assoc,
    reassoc_of% rowAppend_cons_hom p b (b' ++ [q])]
  simp

private theorem nest_rows_cast {p q : C} {b b' r s u : List C} (hr : r = b ++ b')
    (hu : u = r ++ [q]) (hs : s = p :: (b ++ (b' ++ [q]))) (hs' : s = p :: u)
    (e : rowObj (p :: u) = rowObj ([p] ++ u)) :
    (eqToHom (congrArg rowObj hs) ≫ (rowAppend (p :: b) (b' ++ [q])).hom) ≫
        ((rowAppend [p] b).hom ⊗ₘ (rowAppend b' [q]).hom) ≫ (α_ p _ _).hom ≫ p ◁ (α_ _ _ q).inv =
      eqToHom (congrArg rowObj hs') ≫ (eqToIso e ≪≫ rowAppend [p] u).hom ≫
        p ◁ ((eqToIso (congrArg rowObj hu) ≪≫ rowAppend r [q]).hom ≫
          (eqToHom (congrArg rowObj hr) ≫ (rowAppend b b').hom) ▷ q) := by
  subst hr hu hs
  rw [Category.assoc, nest_rows]
  simp

private theorem caps_step {W Wd B Bo S S₁ S₂ S₃ R R' : C} {w : S ⟶ S₁} {k₁ : S₁ ≅ W ⊗ S₂}
    {k₂ : S₂ ≅ S₃ ⊗ Wd} {ε' : S₃ ⟶ 𝟙_ C} {j₂ : Wd ≅ 𝟙_ C ⊗ Wd} {j₁ : W ⊗ Wd ≅ W ⊗ Wd}
    {c : W ⊗ Wd ⟶ 𝟙_ C} {k₃ : S₃ ⟶ B ⊗ Bo} {ε : B ⊗ Bo ⟶ 𝟙_ C} {m : S ⟶ R ⊗ R'} {e₁ : R ⟶ W ⊗ B}
    {e₂ : R' ⟶ Bo ⊗ Wd} {c' : W ⊗ Wd ⟶ 𝟙_ C} (hε : ε' = k₃ ≫ ε) (hj₂ : j₂ = (λ_ Wd).symm)
    (hj₁ : j₁ = Iso.refl _) (hc : c = c')
    (h : m ≫ (e₁ ⊗ₘ e₂) ≫ (α_ _ _ _).hom ≫ W ◁ (α_ _ _ _).inv =
      w ≫ k₁.hom ≫ W ◁ (k₂.hom ≫ k₃ ▷ Wd)) :
    w ≫ (k₁.hom ≫ W ◁ (k₂.hom ≫ ε' ▷ Wd ≫ j₂.inv) ≫ j₁.inv) ≫ c =
      m ≫ (e₁ ⊗ₘ e₂) ≫ (α_ _ _ _).hom ≫ W ◁ ((α_ _ _ _).inv ≫ ε ▷ Wd ≫ (λ_ Wd).hom) ≫ c' := by
  subst hε hj₂ hj₁ hc
  have h' := congrArg (· ≫ W ◁ (ε ▷ Wd ≫ (λ_ Wd).hom) ≫ c) h
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc] at h' ⊢
  simpa using h'.symm

private theorem close_rows {b b' c c' r : List C} (hb : b = c) (hb' : b' = c') (hr : r = b ++ b')
    (hr' : r = c ++ c') {l : C} (φ : 𝟙_ C ⟶ rowObj b) (ψ : 𝟙_ C ⟶ rowObj b')
    (i : rowObj b' ≅ 𝟙_ C ⊗ rowObj b') (hi : i = (λ_ (rowObj b')).symm)
    (ε : rowObj c ⊗ rowObj c' ⟶ l) :
    ψ ≫ (i.hom ≫ φ ▷ rowObj b' ≫ (eqToIso (congrArg rowObj hr) ≪≫ rowAppend b b').inv) ≫
        eqToHom (congrArg rowObj hr') ≫ (rowAppend c c').hom ≫ ε =
      (λ_ (𝟙_ C)).inv ≫ ((φ ≫ eqToHom (congrArg rowObj hb)) ⊗ₘ
        (ψ ≫ eqToHom (congrArg rowObj hb'))) ≫ ε := by
  subst hb hb' hr hi
  simp [tensorHom_def']

end Rows

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The objects of a row of legs are those of the row of their ends. -/
theorem legRow_eq_endRow {ι : Type*} (V : ι → C) (a : List (ι × Bool)) :
    legRow V a = endRow V a :=
  List.map_congr_left fun e _ => by rcases e with ⟨i, _ | _⟩ <;> rfl

/-- The objects of the row opposite to a row of legs are those of the row of the opposite ends. -/
theorem oppositeRow_eq_endRow : ∀ a : List (End C),
    oppositeRow (colorObj C) a = endRow (colorObj C) (oppositeEnds a)
  | [] => rfl
  | e :: a => by
    rw [oppositeRow, oppositeRow_eq_endRow a]
    refine Eq.trans ?_ (List.map_append (l₁ := oppositeEnds a) (l₂ := [(e.1, !e.2)])).symm
    rcases e with ⟨i, _ | _⟩ <;> rfl

/-- The objects of a row and the opposite one side by side. -/
theorem endRow_append_oppositeEnds (a : List (End C)) :
    endRow (colorObj C) (a ++ oppositeEnds a) =
      legRow (colorObj C) a ++ oppositeRow (colorObj C) a := by
  rw [legRow_eq_endRow, oppositeRow_eq_endRow]
  exact List.map_append

variable [PivotalCategoryB C]

/-- **The nested highest points denote the nested evaluations.** -/
theorem denote_map_nestedCaps : ∀ a : List (End C),
    (denote (crossingCoupons C)).map (nestedCaps a) =
      eqToHom (congrArg rowObj (endRow_append_oppositeEnds a)) ≫
        (rowAppend (legRow (colorObj C) a) (oppositeRow (colorObj C) a)).hom ≫
          nestedCap (colorObj C) a
  | [] => by
    change 𝟙 (𝟙_ C) = 𝟙 _ ≫ (λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom
    simp
  | e :: a => by
    have h₁ : (denote (crossingCoupons C)).map (nestedCaps (e :: a)) = _ :=
      (Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (eqToHom_map _ _)
        ((Functor.map_comp _ _ _).trans (congrArg (· ≫ _)
          ((denote_map_leftStrands [e] _).trans (congrArg (fun t => _ ≫ _ ◁ t ≫ _)
            (denote_map_rightStrands [(e.1, !e.2)] (nestedCaps a)))))))
    refine h₁.trans (Eq.trans ?_ (Category.assoc _ _ _))
    obtain ⟨x, b⟩ := e
    have h₂ : endRow (colorObj C) ((a ++ oppositeEnds a) ++ [(x, !b)]) =
        endRow (colorObj C) (a ++ oppositeEnds a) ++ [signedEnd (colorObj C) (x, !b)] :=
      List.map_append
    have h₃ : ∀ b : Bool, endRow (colorObj C) ((x, b) :: (a ++ (oppositeEnds a ++ [(x, !b)]))) =
        endRow (colorObj C) ((x, b) :: ((a ++ oppositeEnds a) ++ [(x, !b)])) := fun b =>
      congrArg (fun l => endRow (colorObj C) ((x, b) :: l)) (List.append_assoc _ _ _).symm
    cases b
    · refine caps_step ((denote_map_nestedCaps a).trans (Category.assoc _ _ _).symm)
        (Iso.ext (Category.id_comp _)) (Iso.ext (Category.id_comp _))
        (denote_map_turn_false (K := crossingCoupons C) x).2.2.2 ?_
      exact nest_rows_cast (endRow_append_oppositeEnds a) h₂
        (endRow_append_oppositeEnds ((x, false) :: a)) (h₃ false) _
    · refine caps_step ((denote_map_nestedCaps a).trans (Category.assoc _ _ _).symm)
        (Iso.ext (Category.id_comp _)) (Iso.ext (Category.id_comp _))
        (denote_map_capRight_true (K := crossingCoupons C) x) ?_
      exact nest_rows_cast (endRow_append_oppositeEnds a) h₂
        (endRow_append_oppositeEnds ((x, true) :: a)) (h₃ true) _

end Pairing

section Value

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]

omit [IsSphericalFusion k C] [Preadditive C] [Linear k C] in
/-- The value of a part of a graph closed by a vertex. -/
theorem denote_map_closeBy (a : List (End C))
    (d : drawingRow (crossingCoupons C) [] ⟶ drawingRow (crossingCoupons C) a)
    (φ : VertexSpace a) (hφ : (denote (crossingCoupons C)).map d = φ)
    (ψ : VertexSpace (oppositeEnds a)) :
    (denote (crossingCoupons C)).map (closeBy a d ψ) =
      (λ_ (𝟙_ C)).inv ≫ ((φ ≫ eqToHom (congrArg rowObj (legRow_eq_endRow (colorObj C) a).symm)) ⊗ₘ
        (ψ ≫ eqToHom (congrArg rowObj (oppositeRow_eq_endRow a).symm))) ≫
          nestedCap (colorObj C) a := by
  have h : (denote (crossingCoupons C)).map (closeBy a d ψ) = _ :=
    (Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) (denote_map_vertexLayer _ ψ)
      ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·)
        ((denote_map_rightStrands (oppositeEnds a) d).trans (congrArg (fun t => _ ≫ t ▷ _ ≫ _) hφ))
        (denote_map_nestedCaps a))))
  refine h.trans ?_
  exact close_rows (legRow_eq_endRow (colorObj C) a).symm (oppositeRow_eq_endRow a).symm
    List.map_append (endRow_append_oppositeEnds a) φ ψ _ (Iso.ext (Category.id_comp _)) _

/-- **The graph with two vertices has the value of the duality pairing**
`⟨V₁, …, Vₙ⟩ ⊗ ⟨Vₙ*, …, V₁*⟩ → k`. -/
theorem reshetikhinTuraevWithArcs_faceGraph (a : List (End C)) (φ : VertexSpace a)
    (ψ : VertexSpace (oppositeEnds a)) :
    reshetikhinTuraevWithArcs k (faceGraph a φ ψ) =
      dualityPairing k (colorObj C) a
        (φ ≫ eqToHom (congrArg rowObj (legRow_eq_endRow (colorObj C) a).symm))
        (ψ ≫ eqToHom (congrArg rowObj (oppositeRow_eq_endRow a).symm)) :=
  congrArg (endScalar k) (denote_map_closeBy a _ φ (denote_map_vertexLayer a φ) ψ)

/-- A part of a graph closed by a vertex has the value of the graph with two vertices, the morphism
of the part being the vector of the other one. -/
theorem reshetikhinTuraevWithArcs_closeBy (a : List (End C))
    (d : drawingRow (crossingCoupons C) [] ⟶ drawingRow (crossingCoupons C) a)
    (ψ : VertexSpace (oppositeEnds a)) :
    reshetikhinTuraevWithArcs k (Quot.mk _ (closeBy a d ψ)) =
      reshetikhinTuraevWithArcs k (faceGraph a ((denote (crossingCoupons C)).map d) ψ) :=
  (congrArg (endScalar k) (denote_map_closeBy a d _ rfl ψ)).trans
    (reshetikhinTuraevWithArcs_faceGraph k a _ ψ).symm

/-- **A vector is determined by its pairings** with the vectors of the other side of the 2-cell. -/
theorem eq_iff_faceGraph {a : List (End C)} {W : C} (i : W ≅ rowObj (endRow (colorObj C) a))
    (x z : 𝟙_ C ⟶ W) : x = z ↔ ∀ ψ, reshetikhinTuraevWithArcs k (faceGraph a (x ≫ i.hom) ψ) =
      reshetikhinTuraevWithArcs k (faceGraph a (z ≫ i.hom) ψ) := by
  refine ⟨fun h ψ => by rw [h], fun h => ?_⟩
  obtain ⟨B, hB, hB'⟩ := FurtherTheory.DualityPairing.exists_isPerfPair (colorObj C) k a
  refine (cancel_mono (i ≪≫ eqToIso (congrArg rowObj (legRow_eq_endRow (colorObj C) a).symm)).hom).1
    (hB.bijective_left.injective (LinearMap.ext fun ψ => ?_))
  have h := h (ψ ≫ eqToHom (congrArg rowObj (oppositeRow_eq_endRow a)))
  simp only [reshetikhinTuraevWithArcs_faceGraph, ← hB'] at h
  simpa using h

end Value

end TuraevViro.Cylinder
