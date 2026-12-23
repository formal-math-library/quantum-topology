/-
A loop at the corners of a vertex as an insertion between coloured plaquettes.
-/
import Canon.StringNet.GappedBoundary.Model
import Canon.Lemmas.TensorCat.GappedBoundary.VertexInsert

/-!
# A loop at the corners of a vertex as an insertion between coloured plaquettes

An edge onto which the loop `s` of a plaquette is pulled is an edge between two plaquettes, the
one with the loop being coloured `s` and the others by the unit object. Under this identification
the loop at the corners of a vertex is the insertion with these colours, for every set of corners
that the plaquette may have there.

* `StringNet.sideColour`: the colour on a side of an edge.
* `StringNet.pulledIso`, `StringNet.boundaryPulledIso`: the identifications.
* `StringNet.splitCorner`, `mergeCorner`, `boundarySplitCorner`, `boundaryMergeCorner`: a loop in
  all the corners of each of the four kinds of vertices.
* `StringNet.splitCorner_eq_splitInsert`, `mergeCorner_eq_mergeInsert`,
  `boundarySplitCorner_eq_outInsert`, `boundaryMergeCorner_eq_inInsert`: the loop at the corners
  of each of the four kinds of vertices.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.GappedBoundary

/-- The colour on a side of an edge: `s` when the plaquette with the loop `s` is there, which `b`
says, and else the unit object. -/
def sideColour {C : Type u} [Category.{v} C] [MonoidalCategory C] (b : Bool) (s : C) : C :=
  bif b then s else 𝟙_ C

/-- On which sides of the single, the left and the right edge of a vertex a plaquette lies, when it
is at any of the three corners: two edges have the plaquette between them or not. -/
def IsBulkCorner (q₀ q₁ q₂ : EdgeSides) : Prop :=
  q₀.1 = q₁.1 ∧ q₁.2 = q₂.1 ∧ q₂.2 = q₀.2

/-- On which sides of the bulk edge of a boundary vertex a plaquette lies, and whether it is next to
the boundary edge that comes in and to the one that goes out, when it is at any of the two
corners. -/
def IsBoundaryCorner (split : Bool) (q : EdgeSides) (b₁ b₂ : Bool) : Prop :=
  q.1 = (bif split then b₁ else b₂) ∧ q.2 = bif split then b₂ else b₁

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- An edge with a loop `s` pulled onto it is an edge between coloured plaquettes. -/
def pulledIso : ∀ (q : EdgeSides) (s y : C),
    pulled q s y ≅ bulkEdge (sideColour q.1 s) (sideColour q.2 s) y
  | .left, s, y => whiskerLeftIso s ((ρ_ y).symm ≪≫ whiskerLeftIso y (unitDualIso C).symm)
  | .right, _, _ => (λ_ _).symm
  | .both, _, _ => Iso.refl _
  | .away, _, y => (bulkUnit y).symm

/-- A boundary edge with a loop `s` pulled onto it is a boundary edge next to a coloured
plaquette. -/
def boundaryPulledIso : ∀ (b : Bool) (s : C) (m : M),
    boundaryPulled b s m ≅ sideColour b s ⊙ₗ m
  | true, _, _ => Iso.refl _
  | false, _, m => (λₗ m).symm

section Insertion

variable [PivotalCategoryB C]

/-- The cap of a loop is the coevaluation of the pivotal structure. -/
theorem loopCap_eq_pivotalCoevaluation (s : C) : loopCap s = pivotalCoevaluation s :=
  rfl

/-- The coevaluation of the unit object. -/
private theorem coevaluationUnit :
    pivotalCoevaluation (𝟙_ C) = (ρ_ (𝟙_ C)).inv ≫ (unitDualIso C).inv ▷ 𝟙_ C := by
  rw [← pivotalCoevaluation_unit, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
    id_whiskerRight, Category.comp_id]

variable {s a b c x : C} {m n : M}

/-- A loop at the left corner of a splitting vertex. -/
private theorem split_left (φ : a ⟶ b ⊗ c) :
    (s ◁ ((ρ_ a).inv ≫ a ◁ (unitDualIso C).inv)) ≫ splitInsert s (𝟙_ C) (𝟙_ C) φ ≫
        ((s ◁ (b ◁ (unitDualIso C).hom ≫ (ρ_ b).hom)) ⊗ₘ (bulkUnit c).hom) =
      s ◁ φ ≫ (α_ s b c).inv := by
  simp only [splitInsert, bulkEdge, coevaluationUnit, tensorHom_def, bulkUnit, Iso.trans_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ s ◁ (a ◁ (unitDualIso C).inv ≫ φ ▷ unitDual C) ⊗≫
        s ◁ b ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ▷ c ▷ unitDual C ⊗≫
        s ◁ b ◁ c ◁ (unitDualIso C).hom ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ s ◁ (φ ▷ 𝟙_ C) ⊗≫
        s ◁ b ◁ c ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ⊗≫ 𝟙 _ := by
      conv_lhs => rw [whisker_exchange, Iso.inv_hom_id]
      monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

/-- A loop at the right corner of a splitting vertex. -/
private theorem split_right (φ : a ⟶ b ⊗ c) :
    (λ_ (a ⊗ (sᘁ : C))).inv ≫ splitInsert (𝟙_ C) (𝟙_ C) s φ ≫
        ((bulkUnit b).hom ⊗ₘ (λ_ (c ⊗ (sᘁ : C))).hom) =
      φ ▷ (sᘁ : C) ≫ (α_ b c (sᘁ : C)).hom := by
  simp only [splitInsert, bulkEdge, coevaluationUnit, tensorHom_def, bulkUnit, Iso.trans_hom,
    whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ φ ▷ (sᘁ : C) ⊗≫
        b ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ▷ (c ⊗ (sᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

/-- A loop between the legs of a splitting vertex. -/
private theorem split_middle (φ : a ⟶ b ⊗ c) :
    (bulkUnit a).inv ≫ splitInsert (𝟙_ C) s (𝟙_ C) φ ≫
        ((λ_ (b ⊗ (sᘁ : C))).hom ⊗ₘ (s ◁ (c ◁ (unitDualIso C).hom ≫ (ρ_ c).hom))) =
      φ ≫ b ◁ ((λ_ c).inv ≫ loopCap s ▷ c ≫ (α_ (sᘁ : C) s c).hom) ≫
        (α_ b (sᘁ : C) (s ⊗ c)).inv := by
  let F : a ⟶ (b ⊗ (sᘁ : C)) ⊗ (s ⊗ c) := φ ⊗≫ b ◁ pivotalCoevaluation s ▷ c ⊗≫ 𝟙 _
  simp only [splitInsert, bulkEdge, tensorHom_def, bulkUnit, Iso.trans_inv, whiskerLeftIso_inv,
    loopCap_eq_pivotalCoevaluation]
  calc
    _ = 𝟙 _ ⊗≫ (a ◁ (unitDualIso C).inv ≫ F ▷ unitDual C) ⊗≫
        ((b ⊗ (sᘁ : C)) ⊗ (s ⊗ c)) ◁ (unitDualIso C).hom ⊗≫ 𝟙 _ := by
      dsimp only [F]; monoidal
    _ = 𝟙 _ ⊗≫ F ▷ 𝟙_ C ⊗≫
        ((b ⊗ (sᘁ : C)) ⊗ (s ⊗ c)) ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; dsimp only [F]; monoidal

/-- A loop at the two outer corners of a splitting vertex. -/
private theorem split_left_right (φ : a ⟶ b ⊗ c) :
    splitInsert s (𝟙_ C) s φ ≫
        ((s ◁ (b ◁ (unitDualIso C).hom ≫ (ρ_ b).hom)) ⊗ₘ (λ_ (c ⊗ (sᘁ : C))).hom) =
      s ◁ (φ ▷ (sᘁ : C) ≫ (α_ b c (sᘁ : C)).hom) ≫ (α_ s b (c ⊗ (sᘁ : C))).inv := by
  simp only [splitInsert, bulkEdge, coevaluationUnit, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ s ◁ φ ▷ (sᘁ : C) ⊗≫
        s ◁ b ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ▷ (c ⊗ (sᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

/-- A loop at the left corner of a splitting vertex and between its legs. -/
private theorem split_left_middle (φ : a ⟶ b ⊗ c) :
    (s ◁ ((ρ_ a).inv ≫ a ◁ (unitDualIso C).inv)) ≫ splitInsert s s (𝟙_ C) φ ≫
        (𝟙 _ ⊗ₘ (s ◁ (c ◁ (unitDualIso C).hom ≫ (ρ_ c).hom))) =
      s ◁ (φ ≫ b ◁ ((λ_ c).inv ≫ loopCap s ▷ c ≫ (α_ (sᘁ : C) s c).hom) ≫
        (α_ b (sᘁ : C) (s ⊗ c)).inv) ≫ (α_ s (b ⊗ (sᘁ : C)) (s ⊗ c)).inv := by
  let F : a ⟶ (b ⊗ (sᘁ : C)) ⊗ (s ⊗ c) := φ ⊗≫ b ◁ pivotalCoevaluation s ▷ c ⊗≫ 𝟙 _
  simp only [splitInsert, bulkEdge, id_tensorHom, loopCap_eq_pivotalCoevaluation]
  calc
    _ = 𝟙 _ ⊗≫ s ◁ (a ◁ (unitDualIso C).inv ≫ F ▷ unitDual C) ⊗≫
        s ◁ ((b ⊗ (sᘁ : C)) ⊗ (s ⊗ c)) ◁ (unitDualIso C).hom ⊗≫ 𝟙 _ := by
      dsimp only [F]; monoidal
    _ = 𝟙 _ ⊗≫ s ◁ (F ▷ 𝟙_ C) ⊗≫
        s ◁ ((b ⊗ (sᘁ : C)) ⊗ (s ⊗ c)) ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ⊗≫
          𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; dsimp only [F]; monoidal

/-- A loop at the right corner of a splitting vertex and between its legs. -/
private theorem split_middle_right (φ : a ⟶ b ⊗ c) :
    (λ_ (a ⊗ (sᘁ : C))).inv ≫ splitInsert (𝟙_ C) s s φ ≫ ((λ_ (b ⊗ (sᘁ : C))).hom ⊗ₘ 𝟙 _) =
      (φ ▷ (sᘁ : C) ≫ (α_ b c (sᘁ : C)).hom) ≫
        b ◁ ((λ_ (c ⊗ (sᘁ : C))).inv ≫ loopCap s ▷ (c ⊗ (sᘁ : C)) ≫
          (α_ (sᘁ : C) s (c ⊗ (sᘁ : C))).hom) ≫ (α_ b (sᘁ : C) (s ⊗ (c ⊗ (sᘁ : C)))).inv := by
  simp only [splitInsert, bulkEdge, tensorHom_id, loopCap_eq_pivotalCoevaluation]
  monoidal

/-- A loop at all corners of a splitting vertex. -/
private theorem split_all (φ : a ⟶ b ⊗ c) :
    splitInsert s s s φ =
      s ◁ ((φ ▷ (sᘁ : C) ≫ (α_ b c (sᘁ : C)).hom) ≫
        b ◁ ((λ_ (c ⊗ (sᘁ : C))).inv ≫ loopCap s ▷ (c ⊗ (sᘁ : C)) ≫
          (α_ (sᘁ : C) s (c ⊗ (sᘁ : C))).hom) ≫ (α_ b (sᘁ : C) (s ⊗ (c ⊗ (sᘁ : C)))).inv) ≫
        (α_ s (b ⊗ (sᘁ : C)) (s ⊗ (c ⊗ (sᘁ : C)))).inv := by
  simp only [splitInsert, bulkEdge, loopCap_eq_pivotalCoevaluation]
  monoidal

/-- No loop at a splitting vertex. -/
private theorem split_away (φ : a ⟶ b ⊗ c) :
    (bulkUnit a).inv ≫ splitInsert (𝟙_ C) (𝟙_ C) (𝟙_ C) φ ≫
      ((bulkUnit b).hom ⊗ₘ (bulkUnit c).hom) = φ := by
  rw [splitInsert_unit, Iso.inv_hom_id_assoc]

omit [PivotalCategoryB C] in
/-- A loop at the left corner of a merging vertex. -/
private theorem merge_left (φ : b ⊗ c ⟶ a) :
    ((s ◁ ((ρ_ b).inv ≫ b ◁ (unitDualIso C).inv)) ⊗ₘ (bulkUnit c).inv) ≫
        mergeInsert s (𝟙_ C) (𝟙_ C) φ ≫ (s ◁ (a ◁ (unitDualIso C).hom ≫ (ρ_ a).hom)) =
      (α_ s b c).hom ≫ s ◁ φ := by
  simp only [mergeInsert, bulkEdge, ← unitDualIso_hom_whiskerRight_comp, tensorHom_def',
    bulkUnit, Iso.trans_inv, whiskerLeftIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ s ◁ b ◁ c ◁ (unitDualIso C).inv ⊗≫
        s ◁ b ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ▷ c ▷ unitDual C ⊗≫
        s ◁ (φ ▷ unitDual C ≫ a ◁ (unitDualIso C).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ s ◁ b ◁ c ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ⊗≫
        s ◁ (φ ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      conv_lhs => rw [← whisker_exchange, Iso.inv_hom_id]
      monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

omit [PivotalCategoryB C] in
/-- A loop at the right corner of a merging vertex. -/
private theorem merge_right (φ : b ⊗ c ⟶ a) :
    ((bulkUnit b).inv ⊗ₘ (λ_ (c ⊗ (sᘁ : C))).inv) ≫ mergeInsert (𝟙_ C) (𝟙_ C) s φ ≫
        (λ_ (a ⊗ (sᘁ : C))).hom =
      (α_ b c (sᘁ : C)).inv ≫ φ ▷ (sᘁ : C) := by
  simp only [mergeInsert, bulkEdge, ← unitDualIso_hom_whiskerRight_comp, tensorHom_def',
    bulkUnit, Iso.trans_inv, whiskerLeftIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ b ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ▷ (c ⊗ (sᘁ : C)) ⊗≫
        φ ▷ (sᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

omit [PivotalCategoryB C] in
/-- A loop between the legs of a merging vertex. -/
private theorem merge_middle (φ : b ⊗ c ⟶ a) :
    ((λ_ (b ⊗ (sᘁ : C))).inv ⊗ₘ (s ◁ ((ρ_ c).inv ≫ c ◁ (unitDualIso C).inv))) ≫
        mergeInsert (𝟙_ C) s (𝟙_ C) φ ≫ (bulkUnit a).hom =
      ((α_ b (sᘁ : C) (s ⊗ c)).hom ≫
        b ◁ ((α_ (sᘁ : C) s c).inv ≫ ε_ s (sᘁ : C) ▷ c ≫ (λ_ c).hom)) ≫ φ := by
  let F : (b ⊗ (sᘁ : C)) ⊗ (s ⊗ c) ⟶ a := 𝟙 _ ⊗≫ b ◁ ε_ s (sᘁ : C) ▷ c ⊗≫ φ
  simp only [mergeInsert, bulkEdge, tensorHom_def', bulkUnit, Iso.trans_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ ((b ⊗ (sᘁ : C)) ⊗ (s ⊗ c)) ◁ (unitDualIso C).inv ⊗≫
        (F ▷ unitDual C ≫ a ◁ (unitDualIso C).hom) ⊗≫ 𝟙 _ := by
      dsimp only [F]; monoidal
    _ = 𝟙 _ ⊗≫ ((b ⊗ (sᘁ : C)) ⊗ (s ⊗ c)) ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ⊗≫
        F ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; dsimp only [F]; monoidal

omit [PivotalCategoryB C] in
/-- A loop at the two outer corners of a merging vertex. -/
private theorem merge_left_right (φ : b ⊗ c ⟶ a) :
    ((s ◁ ((ρ_ b).inv ≫ b ◁ (unitDualIso C).inv)) ⊗ₘ (λ_ (c ⊗ (sᘁ : C))).inv) ≫
        mergeInsert s (𝟙_ C) s φ =
      (α_ s b (c ⊗ (sᘁ : C))).hom ≫ s ◁ ((α_ b c (sᘁ : C)).inv ≫ φ ▷ (sᘁ : C)) := by
  simp only [mergeInsert, bulkEdge, ← unitDualIso_hom_whiskerRight_comp, tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ s ◁ b ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ▷ (c ⊗ (sᘁ : C)) ⊗≫
        s ◁ φ ▷ (sᘁ : C) := by monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

omit [PivotalCategoryB C] in
/-- A loop at the left corner of a merging vertex and between its legs. -/
private theorem merge_left_middle (φ : b ⊗ c ⟶ a) :
    (𝟙 _ ⊗ₘ (s ◁ ((ρ_ c).inv ≫ c ◁ (unitDualIso C).inv))) ≫ mergeInsert s s (𝟙_ C) φ ≫
        (s ◁ (a ◁ (unitDualIso C).hom ≫ (ρ_ a).hom)) =
      (α_ s (b ⊗ (sᘁ : C)) (s ⊗ c)).hom ≫ s ◁ (((α_ b (sᘁ : C) (s ⊗ c)).hom ≫
        b ◁ ((α_ (sᘁ : C) s c).inv ≫ ε_ s (sᘁ : C) ▷ c ≫ (λ_ c).hom)) ≫ φ) := by
  let F : (b ⊗ (sᘁ : C)) ⊗ (s ⊗ c) ⟶ a := 𝟙 _ ⊗≫ b ◁ ε_ s (sᘁ : C) ▷ c ⊗≫ φ
  simp only [mergeInsert, bulkEdge, id_tensorHom]
  calc
    _ = 𝟙 _ ⊗≫ s ◁ ((b ⊗ (sᘁ : C)) ⊗ (s ⊗ c)) ◁ (unitDualIso C).inv ⊗≫
        s ◁ (F ▷ unitDual C ≫ a ◁ (unitDualIso C).hom) ⊗≫ 𝟙 _ := by
      dsimp only [F]; monoidal
    _ = 𝟙 _ ⊗≫ s ◁ ((b ⊗ (sᘁ : C)) ⊗ (s ⊗ c)) ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ⊗≫
        s ◁ (F ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; dsimp only [F]; monoidal

omit [PivotalCategoryB C] in
/-- A loop at the right corner of a merging vertex and between its legs. -/
private theorem merge_middle_right (φ : b ⊗ c ⟶ a) :
    ((λ_ (b ⊗ (sᘁ : C))).inv ⊗ₘ 𝟙 _) ≫ mergeInsert (𝟙_ C) s s φ ≫ (λ_ (a ⊗ (sᘁ : C))).hom =
      ((α_ b (sᘁ : C) (s ⊗ (c ⊗ (sᘁ : C)))).hom ≫
        b ◁ ((α_ (sᘁ : C) s (c ⊗ (sᘁ : C))).inv ≫ ε_ s (sᘁ : C) ▷ (c ⊗ (sᘁ : C)) ≫
          (λ_ (c ⊗ (sᘁ : C))).hom)) ≫ (α_ b c (sᘁ : C)).inv ≫ φ ▷ (sᘁ : C) := by
  simp only [mergeInsert, bulkEdge, tensorHom_id]
  monoidal

omit [PivotalCategoryB C] in
/-- A loop at all corners of a merging vertex. -/
private theorem merge_all (φ : b ⊗ c ⟶ a) :
    mergeInsert s s s φ =
      (α_ s (b ⊗ (sᘁ : C)) (s ⊗ (c ⊗ (sᘁ : C)))).hom ≫ s ◁ (((α_ b (sᘁ : C)
        (s ⊗ (c ⊗ (sᘁ : C)))).hom ≫ b ◁ ((α_ (sᘁ : C) s (c ⊗ (sᘁ : C))).inv ≫
          ε_ s (sᘁ : C) ▷ (c ⊗ (sᘁ : C)) ≫ (λ_ (c ⊗ (sᘁ : C))).hom)) ≫
            (α_ b c (sᘁ : C)).inv ≫ φ ▷ (sᘁ : C)) := by
  simp only [mergeInsert, bulkEdge]
  monoidal

omit [PivotalCategoryB C] in
/-- No loop at a merging vertex. -/
private theorem merge_away (φ : b ⊗ c ⟶ a) :
    ((bulkUnit b).inv ⊗ₘ (bulkUnit c).inv) ≫ mergeInsert (𝟙_ C) (𝟙_ C) (𝟙_ C) φ ≫
      (bulkUnit a).hom = φ := by
  rw [mergeInsert_unit, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Iso.inv_hom_id,
    id_tensorHom_id, Category.id_comp]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The action of the inverse of a left unitor. -/
private theorem leftUnitorInv_action (y : C) (d : M) :
    (λ_ y).inv ⊵ₗ d = (λₗ (y ⊙ₗ d)).inv ≫ (αₗ (𝟙_ C) y d).inv := by
  rw [← cancel_epi ((λ_ y).hom ⊵ₗ d), hom_inv_actionHomLeft, leftUnitor_actionHom]
  simp

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The action of the inverse of a right unitor. -/
private theorem rightUnitorInv_action (y : C) (d : M) :
    (ρ_ y).inv ⊵ₗ d = y ⊴ₗ (λₗ d).inv ≫ (αₗ y (𝟙_ C) d).inv := by
  rw [← cancel_epi ((ρ_ y).hom ⊵ₗ d), hom_inv_actionHomLeft, rightUnitor_actionHom]
  simp

/-- A loop left of a bulk edge that leaves the boundary. -/
private theorem out_left (φ : m ⟶ x ⊙ₗ n) :
    outInsert s (𝟙_ C) φ ≫
        ((s ◁ (x ◁ (unitDualIso C).hom ≫ (ρ_ x).hom)) ⊙ₗₘ (λₗ n).hom) =
      s ⊴ₗ φ ≫ (αₗ s x n).inv := by
  have hC : cupAt s (𝟙_ C) x ≫ (s ◁ (x ◁ (unitDualIso C).hom ≫ (ρ_ x).hom)) ▷ 𝟙_ C ≫
      (ρ_ (s ⊗ x)).hom = 𝟙 (s ⊗ x) := by
    simp only [cupAt, bulkEdge, coevaluationUnit]
    calc
      _ = 𝟙 _ ⊗≫ s ◁ x ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal
  have h := congrArg (· ⊵ₗ n) hC
  generalize (s ◁ (x ◁ (unitDualIso C).hom ≫ (ρ_ x).hom)) = g at h ⊢
  simp only [comp_actionHomLeft, id_actionHomLeft, whiskerRight_actionHomLeft,
    rightUnitor_actionHom, Category.assoc, Iso.inv_hom_id_assoc] at h
  simp only [outInsert, actionHom_def, Category.assoc, h, Category.comp_id]

/-- A loop right of a bulk edge that leaves the boundary. -/
private theorem out_right (φ : m ⟶ x ⊙ₗ n) :
    (λₗ m).inv ≫ outInsert (𝟙_ C) s φ ≫ ((λ_ (x ⊗ (sᘁ : C))).hom ⊙ₗₘ 𝟙 (s ⊙ₗ n)) =
      φ ≫ x ⊴ₗ ((λₗ n).inv ≫ loopCap s ⊵ₗ n ≫ (αₗ (sᘁ : C) s n).hom) ≫
        (αₗ x (sᘁ : C) (s ⊙ₗ n)).inv := by
  have hC : (λ_ x).inv ≫ cupAt (𝟙_ C) s x ≫ (λ_ (x ⊗ (sᘁ : C))).hom ▷ s =
      (ρ_ x).inv ≫ x ◁ pivotalCoevaluation s ≫ (α_ x (sᘁ : C) s).inv := by
    simp only [cupAt, bulkEdge]
    monoidal
  have h := congrArg (fun g => φ ≫ g ⊵ₗ n ≫ (αₗ (x ⊗ (sᘁ : C)) s n).hom) hC
  generalize (λ_ (x ⊗ (sᘁ : C))).hom = g at h ⊢
  simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft,
    associator_inv_actionHomLeft, leftUnitorInv_action, rightUnitorInv_action, Category.assoc,
    Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id] at h
  simp only [outInsert, actionHom_id, loopCap_eq_pivotalCoevaluation,
    Category.assoc, actionHomRight_comp]
  rw [← h, reassoc_of% (actionUnitIso_inv_naturality φ)]

/-- A loop on both sides of a bulk edge that leaves the boundary. -/
private theorem out_both (φ : m ⟶ x ⊙ₗ n) :
    outInsert s s φ =
      s ⊴ₗ (φ ≫ x ⊴ₗ ((λₗ n).inv ≫ loopCap s ⊵ₗ n ≫ (αₗ (sᘁ : C) s n).hom) ≫
        (αₗ x (sᘁ : C) (s ⊙ₗ n)).inv) ≫ (αₗ s (x ⊗ (sᘁ : C)) (s ⊙ₗ n)).inv := by
  have hC : cupAt s s x = s ◁ ((ρ_ x).inv ≫ x ◁ pivotalCoevaluation s ≫
      (α_ x (sᘁ : C) s).inv) ≫ (α_ s (x ⊗ (sᘁ : C)) s).inv := by
    simp only [cupAt, bulkEdge]
    monoidal
  simp only [outInsert, hC, loopCap_eq_pivotalCoevaluation, comp_actionHomLeft,
    whiskerLeft_actionHomLeft, associator_inv_actionHomLeft, rightUnitorInv_action,
    actionHomRight_comp, Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
    actionHomRight_inv_hom_assoc]

/-- No loop at a bulk edge that leaves the boundary. -/
private theorem out_away (φ : m ⟶ x ⊙ₗ n) :
    (λₗ m).inv ≫ outInsert (𝟙_ C) (𝟙_ C) φ ≫ ((bulkUnit x).hom ⊙ₗₘ (λₗ n).hom) = φ := by
  rw [actionHom_def, outInsert_unit, Iso.inv_hom_id_assoc]

omit [PivotalCategoryB C] in
/-- A loop left of a bulk edge that comes into the boundary. -/
private theorem in_left (φ : x ⊙ₗ m ⟶ n) :
    ((s ◁ ((ρ_ x).inv ≫ x ◁ (unitDualIso C).inv)) ⊙ₗₘ (λₗ m).inv) ≫ inInsert s (𝟙_ C) φ =
      (αₗ s x m).hom ≫ s ⊴ₗ φ := by
  have hC : (ρ_ (s ⊗ x)).inv ≫ (s ◁ ((ρ_ x).inv ≫ x ◁ (unitDualIso C).inv)) ▷ 𝟙_ C ≫
      capAt s (𝟙_ C) x = 𝟙 (s ⊗ x) := by
    simp only [capAt, bulkEdge, ← unitDualIso_hom_whiskerRight_comp]
    calc
      _ = 𝟙 _ ⊗≫ s ◁ x ◁ ((unitDualIso C).inv ≫ (unitDualIso C).hom) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal
  have h := congrArg (· ⊵ₗ m) hC
  generalize (s ◁ ((ρ_ x).inv ≫ x ◁ (unitDualIso C).inv)) = g at h ⊢
  simp only [comp_actionHomLeft, id_actionHomLeft, whiskerRight_actionHomLeft,
    rightUnitorInv_action, Category.assoc, Iso.inv_hom_id_assoc] at h
  simp only [inInsert, actionHom_def', Category.assoc]
  rw [reassoc_of% h]

omit [PivotalCategoryB C] in
/-- A loop right of a bulk edge that comes into the boundary. -/
private theorem in_right (φ : x ⊙ₗ m ⟶ n) :
    ((λ_ (x ⊗ (sᘁ : C))).inv ⊙ₗₘ 𝟙 (s ⊙ₗ m)) ≫ inInsert (𝟙_ C) s φ ≫ (λₗ n).hom =
      ((αₗ x (sᘁ : C) (s ⊙ₗ m)).hom ≫
        x ⊴ₗ ((αₗ (sᘁ : C) s m).inv ≫ ε_ s (sᘁ : C) ⊵ₗ m ≫ (λₗ m).hom)) ≫ φ := by
  have hC : (λ_ (x ⊗ (sᘁ : C))).inv ▷ s ≫ capAt (𝟙_ C) s x ≫ (λ_ x).hom =
      (α_ x (sᘁ : C) s).hom ≫ x ◁ ε_ s (sᘁ : C) ≫ (ρ_ x).hom := by
    simp only [capAt, bulkEdge]
    monoidal
  have h := congrArg (fun g => (αₗ (x ⊗ (sᘁ : C)) s m).inv ≫ g ⊵ₗ m ≫ φ) hC
  generalize (λ_ (x ⊗ (sᘁ : C))).inv = g at h ⊢
  simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft,
    associator_hom_actionHomLeft, leftUnitor_actionHom, rightUnitor_actionHom, Category.assoc,
    Iso.inv_hom_id_assoc] at h
  simp only [inInsert, actionHom_id, Category.assoc, actionHomRight_comp]
  rw [← h, ← actionUnitIso_hom_naturality]

omit [PivotalCategoryB C] in
/-- A loop on both sides of a bulk edge that comes into the boundary. -/
private theorem in_both (φ : x ⊙ₗ m ⟶ n) :
    inInsert s s φ = (αₗ s (x ⊗ (sᘁ : C)) (s ⊙ₗ m)).hom ≫ s ⊴ₗ (((αₗ x (sᘁ : C) (s ⊙ₗ m)).hom ≫
        x ⊴ₗ ((αₗ (sᘁ : C) s m).inv ≫ ε_ s (sᘁ : C) ⊵ₗ m ≫ (λₗ m).hom)) ≫ φ) := by
  have hC : capAt s s x = (α_ s (x ⊗ (sᘁ : C)) s).hom ≫ s ◁ ((α_ x (sᘁ : C) s).hom ≫
      x ◁ ε_ s (sᘁ : C) ≫ (ρ_ x).hom) := by
    simp only [capAt, bulkEdge]
    monoidal
  simp only [inInsert, hC, comp_actionHomLeft, whiskerLeft_actionHomLeft,
    associator_hom_actionHomLeft, rightUnitor_actionHom, actionHomRight_comp, Category.assoc,
    Iso.inv_hom_id_assoc, actionHomRight_inv_hom_assoc]

omit [PivotalCategoryB C] in
/-- No loop at a bulk edge that comes into the boundary. -/
private theorem in_away (φ : x ⊙ₗ m ⟶ n) :
    ((bulkUnit x).inv ⊙ₗₘ (λₗ m).inv) ≫ inInsert (𝟙_ C) (𝟙_ C) φ ≫ (λₗ n).hom = φ := by
  rw [← cancel_epi ((bulkUnit x).hom ⊙ₗₘ (λₗ m : 𝟙_ C ⊙ₗ m ≅ m).hom),
    ← actionHom_comp_assoc,
    Iso.hom_inv_id, Iso.hom_inv_id, actionHom_id, id_actionHomLeft, Category.id_comp,
    inInsert_unit, actionHom_def, Category.assoc]

end Insertion

variable [Preadditive C] (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [PivotalCategoryB C]

/-- A loop `s` in all the corners of a vertex that splits, the plaquette being given by its sides of
the single, the left and the right edge. -/
def splitCorner (s a b c : C) (q₀ q₁ q₂ : EdgeSides) :
    (a ⟶ b ⊗ c) →ₗ[k] (pulled q₀ s a ⟶ pulled q₁ s b ⊗ pulled q₂ s c) :=
  splitLeft k s _ _ _ q₀.1 q₁.1 ∘ₗ splitMiddle k s _ _ _ q₁.2 q₂.1 ∘ₗ
    splitRight k s a b c q₀.2 q₂.2

/-- A loop `s` in all the corners of a vertex that merges, the plaquette being given as for
`StringNet.splitCorner`. -/
def mergeCorner (s a b c : C) (q₀ q₁ q₂ : EdgeSides) :
    (b ⊗ c ⟶ a) →ₗ[k] (pulled q₁ s b ⊗ pulled q₂ s c ⟶ pulled q₀ s a) :=
  mergeLeft k s _ _ _ q₀.1 q₁.1 ∘ₗ mergeMiddle k s _ _ _ q₁.2 q₂.1 ∘ₗ
    mergeRight k s a b c q₀.2 q₂.2

/-- A loop at the corners of a splitting vertex is an insertion. -/
theorem splitCorner_eq_splitInsert {s a b c : C} (l m r : Bool) (φ : a ⟶ b ⊗ c) :
    splitCorner k s a b c (l, r) (l, m) (m, r) φ = (pulledIso (l, r) s a).hom ≫
      splitInsert (sideColour l s) (sideColour m s) (sideColour r s) φ ≫
        ((pulledIso (l, m) s b).inv ⊗ₘ (pulledIso (m, r) s c).inv) :=
  match l, m, r with
  | true, false, false => (split_left φ).symm
  | false, false, true => (split_right φ).symm
  | false, true, false => (split_middle φ).symm
  | true, false, true => ((Category.id_comp _).trans (split_left_right φ)).symm
  | true, true, false => (split_left_middle φ).symm
  | false, true, true => (split_middle_right φ).symm
  | true, true, true => ((Category.id_comp _).trans ((congrArg (splitInsert s s s φ ≫ ·)
      (id_tensorHom_id _ _)).trans ((Category.comp_id _).trans (split_all φ)))).symm
  | false, false, false => (split_away φ).symm

omit [PivotalCategoryB C] in
/-- A loop at the corners of a merging vertex is an insertion. -/
theorem mergeCorner_eq_mergeInsert {s a b c : C} (l m r : Bool) (φ : b ⊗ c ⟶ a) :
    mergeCorner k s a b c (l, r) (l, m) (m, r) φ =
      ((pulledIso (l, m) s b).hom ⊗ₘ (pulledIso (m, r) s c).hom) ≫
        mergeInsert (sideColour l s) (sideColour m s) (sideColour r s) φ ≫
          (pulledIso (l, r) s a).inv :=
  match l, m, r with
  | true, false, false => (merge_left φ).symm
  | false, false, true => (merge_right φ).symm
  | false, true, false => (merge_middle φ).symm
  | true, false, true => ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (merge_left_right φ)).symm
  | true, true, false => (merge_left_middle φ).symm
  | false, true, true => (merge_middle_right φ).symm
  | true, true, true => ((congrArg₂ (· ≫ ·) (id_tensorHom_id _ _) (Category.comp_id _)).trans
      ((Category.id_comp _).trans (merge_all φ))).symm
  | false, false, false => (merge_away φ).symm

section Boundary

variable [Preadditive M] [Linear k M] [ActionLinear k C M]

/-- A loop `s` in both corners of a boundary vertex from which the bulk edge leaves, the plaquette
being given by its sides of the bulk edge and by whether it is next to the boundary edges that come
in and go out. -/
def boundarySplitCorner (s x : C) (m n : M) (q : EdgeSides) (b₁ b₂ : Bool) :
    (m ⟶ x ⊙ₗ n) →ₗ[k] (boundaryPulled b₁ s m ⟶ pulled q s x ⊙ₗ boundaryPulled b₂ s n) :=
  boundarySplitLeft k s _ m _ b₁ q.1 ∘ₗ boundarySplitRight k s x m n q.2 b₂

/-- A loop `s` in both corners of a boundary vertex into which the bulk edge comes, the plaquette
being given as for `StringNet.boundarySplitCorner`. -/
def boundaryMergeCorner (s x : C) (m n : M) (q : EdgeSides) (b₁ b₂ : Bool) :
    (x ⊙ₗ m ⟶ n) →ₗ[k] (pulled q s x ⊙ₗ boundaryPulled b₁ s m ⟶ boundaryPulled b₂ s n) :=
  boundaryMergeLeft k s _ _ n q.1 b₂ ∘ₗ boundaryMergeRight k s x m n q.2 b₁

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A loop at the corners of a boundary vertex from which the bulk edge leaves is an insertion. -/
theorem boundarySplitCorner_eq_outInsert {s x : C} {m n : M} (l r : Bool) (φ : m ⟶ x ⊙ₗ n) :
    boundarySplitCorner k s x m n (l, r) l r φ = (boundaryPulledIso l s m).hom ≫
      outInsert (sideColour l s) (sideColour r s) φ ≫
        ((pulledIso (l, r) s x).inv ⊙ₗₘ (boundaryPulledIso r s n).inv) :=
  match l, r with
  | true, false => ((Category.id_comp _).trans (out_left φ)).symm
  | false, true => (out_right φ).symm
  | true, true => ((Category.id_comp _).trans ((congrArg (outInsert s s φ ≫ ·)
      ((actionHom_id _ _).trans (id_actionHomLeft _ _))).trans
        ((Category.comp_id _).trans (out_both φ)))).symm
  | false, false => (out_away φ).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- A loop at the corners of a boundary vertex into which the bulk edge comes is an insertion. -/
theorem boundaryMergeCorner_eq_inInsert {s x : C} {m n : M} (l r : Bool) (φ : x ⊙ₗ m ⟶ n) :
    boundaryMergeCorner k s x m n (l, r) r l φ =
      ((pulledIso (l, r) s x).hom ⊙ₗₘ (boundaryPulledIso r s m).hom) ≫
        inInsert (sideColour l s) (sideColour r s) φ ≫ (boundaryPulledIso l s n).inv :=
  match l, r with
  | true, false => ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (in_left φ)).symm
  | false, true => (in_right φ).symm
  | true, true => ((congrArg₂ (· ≫ ·) ((actionHom_id _ _).trans (id_actionHomLeft _ _))
      (Category.comp_id _)).trans ((Category.id_comp _).trans (in_both φ))).symm
  | false, false => (in_away φ).symm

end Boundary

end StringNet
