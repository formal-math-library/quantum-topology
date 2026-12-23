/-
The objects of labelled edges under a renumbering of the vertices.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.FlipStates
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RenumberEdges
import Canon.Lemmas.StringNet.Decoration
import Canon.Lemmas.StringNet.LoopCompose
import Canon.Lemmas.StringNet.LoopStrandSlide
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# Labels of a renumbered complex

When the vertices are renumbered, an edge that changes its direction gets the dual label, and the
objects of the directed edges stay the same up to the chosen isomorphisms of the representative of
a dual class with the dual of the representative.  These carry the coevaluations along.

## Main definitions

* `renumberLabels`: the labels after a renumbering.
* `dualOutIso`: the chosen isomorphism at a reversed edge.
* `renumberIso`: the isomorphisms of the objects of the directed edges.
-/

universe w v u x y

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum StringNet

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  [IsSpherical C] in
/-- The representative of a dual class is the dual of the representative. -/
theorem nonempty_dualOutIso (j : SimpleClass C) :
    Nonempty ((SimpleClass.dual k j).out ≅ (j.outᘁ : C)) := by
  have h := nonempty_out_iso_rightDual_out_dual k ‹IsFusion k C› (SimpleClass.dual k j)
  rwa [SimpleClass.dual_dual] at h

/-- A chosen isomorphism of the representative of a dual class with the dual of the
representative. -/
def dualOutIso (j : SimpleClass C) : (SimpleClass.dual k j).out ≅ (j.outᘁ : C) :=
  Classical.choice (nonempty_dualOutIso k j)

/-- The dual of that representative, identified with the representative. -/
def dualOutIso' (j : SimpleClass C) : ((SimpleClass.dual k j).outᘁ : C) ≅ j.out :=
  signedIso false (dualOutIso k j) ≪≫ (PivotalCategoryB.pivotalIso j.out).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] in
/-- The coevaluation of a reversed edge is carried along. -/
theorem pivotalCoevaluation_dualOutIso (j : SimpleClass C) :
    pivotalCoevaluation (SimpleClass.dual k j).out ≫
        ((dualOutIso' k j).hom ⊗ₘ (dualOutIso k j).hom) =
      η_ j.out (j.outᘁ : C) := by
  show pivotalCoevaluation _ ≫
    (((dualOutIso k j).invᘁ ≫ (PivotalCategoryB.pivotalIso j.out).inv) ⊗ₘ
      (dualOutIso k j).hom) = _
  simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]
  rw [← Category.assoc (pivotalCoevaluation _), pivotalCoevaluation_dinatural, Category.assoc,
    whisker_exchange_assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
    Category.comp_id, pivotalCoevaluation_rightDual, Category.assoc,
    hom_inv_whiskerRight, Category.comp_id]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] in
/-- The coevaluation of a reversed edge, seen from the other end, is carried along. -/
theorem coevaluation_dualOutIso (j : SimpleClass C) :
    η_ (SimpleClass.dual k j).out ((SimpleClass.dual k j).outᘁ : C) ≫
        ((dualOutIso k j).hom ⊗ₘ (dualOutIso' k j).hom) = pivotalCoevaluation j.out := by
  show η_ _ _ ≫ ((dualOutIso k j).hom ⊗ₘ
    ((dualOutIso k j).invᘁ ≫ (PivotalCategoryB.pivotalIso j.out).inv)) = _
  simp only [pivotalCoevaluation, MonoidalCategory.tensorHom_def', whiskerLeft_comp,
    Category.assoc]
  rw [← Category.assoc (η_ _ _), coevaluation_comp_rightAdjointMate, Category.assoc,
    ← whisker_exchange_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    Category.comp_id]

variable {V : Type x} [LinearOrder V] {V' : Type y} [LinearOrder V'] (f : V ≃ V')
  (χ : V → V → SimpleClass C)

/-- The labels after a renumbering: a reversed edge gets the dual label. -/
def renumberLabels (a b : V') : SimpleClass C :=
  if f.symm a < f.symm b then χ (f.symm a) (f.symm b)
  else SimpleClass.dual k (χ (f.symm b) (f.symm a))

variable {f χ}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [LinearOrder V'] in
/-- An edge that keeps its direction keeps its label. -/
theorem renumberLabels_apply_of_lt {a b : V} (h : a < b) :
    renumberLabels k f χ (f a) (f b) = χ a b := by
  simp [renumberLabels, h]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [LinearOrder V'] in
/-- A reversed edge gets the dual label. -/
theorem renumberLabels_apply_of_gt {a b : V} (h : b < a) :
    renumberLabels k f χ (f a) (f b) = SimpleClass.dual k (χ b a) := by
  simp [renumberLabels, not_lt.2 h.le]

variable (f χ)

/-- The objects of the directed edges after a renumbering, pulled back. -/
abbrev renumberEdges : EdgeObjects (scalarTraceForm k (C := C)) V :=
  edgesComap (modelEdges k (renumberLabels k f χ)) f.injective

variable {f χ}

/-- The object of an edge along both orders. -/
theorem renumberObj_lt_lt {a b : V} (h : a < b) (h' : f a < f b) :
    (renumberEdges k f χ).obj a b = (modelEdges k χ).obj a b := by
  show (modelEdges k (renumberLabels k f χ)).obj (f a) (f b) = _
  rw [modelObj_of_lt k _ h', modelObj_of_lt k _ h, renumberLabels_apply_of_lt k h]

/-- The object of an edge against both orders. -/
theorem renumberObj_gt_gt {a b : V} (h : b < a) (h' : f b < f a) :
    (renumberEdges k f χ).obj a b = (modelEdges k χ).obj a b := by
  show (modelEdges k (renumberLabels k f χ)).obj (f a) (f b) = _
  rw [modelObj_of_gt k _ h', modelObj_of_gt k _ h, renumberLabels_apply_of_lt k h]

/-- The object of an edge along the old order and against the new one. -/
theorem renumberObj_lt_gt {a b : V} (h : a < b) (h' : f b < f a) :
    (renumberEdges k f χ).obj a b = ((SimpleClass.dual k (χ a b)).outᘁ : C) := by
  show (modelEdges k (renumberLabels k f χ)).obj (f a) (f b) = _
  rw [modelObj_of_gt k _ h', renumberLabels_apply_of_gt k h]

/-- The object of an edge against the old order and along the new one. -/
theorem renumberObj_gt_lt {a b : V} (h : b < a) (h' : f a < f b) :
    (renumberEdges k f χ).obj a b = (SimpleClass.dual k (χ b a)).out := by
  show (modelEdges k (renumberLabels k f χ)).obj (f a) (f b) = _
  rw [modelObj_of_lt k _ h', renumberLabels_apply_of_gt k h]

variable (f χ)

/-- The isomorphism at a directed edge: an equality unless the direction changes. -/
def renumberObjIso (a b : V) : (renumberEdges k f χ).obj a b ≅ (modelEdges k χ).obj a b :=
  if h : a < b then
    if h' : f a < f b then eqToIso (renumberObj_lt_lt k h h')
    else eqToIso (renumberObj_lt_gt k h
        ((f.injective.ne h.ne').lt_of_le (not_lt.1 h'))) ≪≫ dualOutIso' k (χ a b) ≪≫
      eqToIso (modelObj_of_lt k χ h).symm
  else if hab : a = b then eqToIso (by
    subst hab
    show (modelEdges k (renumberLabels k f χ)).obj (f a) (f a) = _
    simp [modelEdges, labelledEdges, edgeObject])
  else
    if h' : f b < f a then
      eqToIso (renumberObj_gt_gt k (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hab)) h')
    else eqToIso (renumberObj_gt_lt k (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hab))
        ((f.injective.ne hab).lt_of_le (not_lt.1 h'))) ≪≫ dualOutIso k (χ b a) ≪≫
      eqToIso (modelObj_of_gt k χ (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hab))).symm

variable {f χ}

/-- An edge that keeps its direction has an equality. -/
theorem renumberObjIso_of_agree {a b : V}
    (h : (a < b ↔ f a < f b))
    (H : (renumberEdges k f χ).obj a b = (modelEdges k χ).obj a b) :
    renumberObjIso k f χ a b = eqToIso H := by
  unfold renumberObjIso
  split_ifs with h₁ h₂ h₃ h₄
  · rfl
  · exact absurd (h.1 h₁) h₂
  · rfl
  · rfl
  · exact absurd (h.2 ((f.injective.ne h₃).lt_of_le (not_lt.1 h₄))) h₁

variable (f χ)

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] [MonoidalLinear k C] in
/-- Duality data along equalities have the transported coevaluation. -/
theorem η_ofEq [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {A A' B B' : C}
    (h : A = B) (h' : A' = B') (D : TraceDual tr A A') :
    (D.ofEq h h').η = D.η ≫ (eqToHom h ⊗ₘ eqToHom h') := by
  subst h h'
  simp [TraceDual.ofEq]

omit [IsFusion k C] in
/-- The coevaluation along the order. -/
theorem η_modelEdges_lt {W : Type*} [LinearOrder W] (ξ : W → W → SimpleClass C) {a b : W}
    (h : a < b) :
    ((modelEdges k ξ).dual a b h.ne).η = η_ (ξ a b).out ((ξ a b).outᘁ : C) ≫
      (eqToHom (modelObj_of_lt k ξ h).symm ⊗ₘ eqToHom (modelObj_of_gt k ξ h).symm) := by
  simp only [modelEdges, labelledEdges, dif_pos h, η_ofEq, traceDualOfIso_η, Iso.refl_inv,
    whiskerLeft_id, Category.comp_id]

omit [IsFusion k C] in
/-- The coevaluation against the order. -/
theorem η_modelEdges_gt {W : Type*} [LinearOrder W] (ξ : W → W → SimpleClass C) {a b : W}
    (h : a < b) :
    ((modelEdges k ξ).dual b a h.ne').η = pivotalCoevaluation (ξ a b).out ≫
      (eqToHom (modelObj_of_gt k ξ h).symm ⊗ₘ eqToHom (modelObj_of_lt k ξ h).symm) := by
  simp only [modelEdges, labelledEdges, dif_neg (lt_asymm h), η_ofEq, TraceDual.symm,
    traceDualOfIso_η', Iso.refl_inv, id_whiskerRight, Category.comp_id, pivotalCoevaluation]

variable {f χ}

/-- An edge turned from along to against the order has the chosen isomorphism. -/
theorem renumberObjIso_lt_gt {a b : V} (h : a < b) (h' : f b < f a) :
    renumberObjIso k f χ a b = eqToIso (renumberObj_lt_gt k h h') ≪≫ dualOutIso' k (χ a b) ≪≫
      eqToIso (modelObj_of_lt k χ h).symm := by
  rw [renumberObjIso, dif_pos h, dif_neg (lt_asymm h')]

/-- An edge turned from against to along the order has the chosen isomorphism. -/
theorem renumberObjIso_gt_lt {a b : V} (h : b < a) (h' : f a < f b) :
    renumberObjIso k f χ a b = eqToIso (renumberObj_gt_lt k h h') ≪≫ dualOutIso k (χ b a) ≪≫
      eqToIso (modelObj_of_gt k χ h).symm := by
  rw [renumberObjIso, dif_neg (lt_asymm h), dif_neg h.ne', dif_neg (lt_asymm h')]

variable (f χ)

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] [MonoidalLinear k C] in
/-- A square of morphisms out of the unit, along equalities of the objects. -/
theorem conj_eqToHom {P Q R S A B A' B' : C} {z : 𝟙_ C ⟶ P ⊗ Q} {z' : 𝟙_ C ⟶ R ⊗ S}
    (eA : P = A) (eB : Q = B) (eA' : R = A') (eB' : S = B') {g : P ⟶ R} {g' : Q ⟶ S}
    (hz : z ≫ (g ⊗ₘ g') = z') {a : A ⟶ A'} {b : B ⟶ B'}
    (ha : eqToHom eA ≫ a = g ≫ eqToHom eA') (hb : eqToHom eB ≫ b = g' ≫ eqToHom eB') :
    (z ≫ (eqToHom eA ⊗ₘ eqToHom eB)) ≫ (a ⊗ₘ b) = z' ≫ (eqToHom eA' ⊗ₘ eqToHom eB') := by
  subst eA eB eA' eB'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ha hb
  subst ha hb
  simpa using hz

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] [MonoidalLinear k C] in
/-- A composite with equalities at both ends, regrouped. -/
theorem eqToHom_regroup {P Q R S T : C} (p : P = Q) (q : Q = R) (r : P = R) (d : R ⟶ S)
    (s : S = T) : eqToHom p ≫ eqToHom q ≫ d ≫ eqToHom s = (eqToHom r ≫ d) ≫ eqToHom s := by
  subst p q s
  simp

/-- **The isomorphisms at the directed edges carry the coevaluations along.** -/
def renumberIso : EdgeIso (renumberEdges k f χ) (modelEdges k χ) where
  iso := renumberObjIso k f χ
  η_comp a b hab := by
    show ((modelEdges k (renumberLabels k f χ)).dual (f a) (f b) (f.injective.ne hab)).η ≫ _ = _
    rcases hab.lt_or_gt with h | h <;> rcases (f.injective.ne hab).lt_or_gt with h' | h'
    · rw [η_modelEdges_lt k _ h', η_modelEdges_lt k _ h,
        renumberObjIso_of_agree k (iff_of_true h h') (renumberObj_lt_lt k h h'),
        renumberObjIso_of_agree k (iff_of_false (lt_asymm h) (lt_asymm h'))
          (renumberObj_gt_gt k h h')]
      have e := renumberLabels_apply_of_lt k (f := f) (χ := χ) h
      refine conj_eqToHom _ _ _ _ (g := eqToHom (congrArg SimpleClass.out e))
        (g' := eqToHom (congrArg (fun j : SimpleClass C => (j.outᘁ : C)) e)) ?_ ?_ ?_
      · generalize renumberLabels k f χ (f a) (f b) = j at e ⊢
        subst e
        simp
      · exact (eqToHom_trans _ (renumberObj_lt_lt k h h')).trans (eqToHom_trans _ _).symm
      · exact (eqToHom_trans _ (renumberObj_gt_gt k h h')).trans (eqToHom_trans _ _).symm
    · rw [η_modelEdges_gt k _ h', η_modelEdges_lt k _ h, renumberObjIso_lt_gt k h h',
        renumberObjIso_gt_lt k h h']
      have e := renumberLabels_apply_of_gt k (f := f) (χ := χ) h
      refine conj_eqToHom _ _ _ _
        (g := eqToHom (congrArg (fun j : SimpleClass C => (j.outᘁ : C)) e) ≫
          (dualOutIso' k (χ a b)).hom)
        (g' := eqToHom (congrArg SimpleClass.out e) ≫ (dualOutIso k (χ a b)).hom) ?_ ?_ ?_
      · generalize renumberLabels k f χ (f b) (f a) = j at e ⊢
        subst e
        simpa using pivotalCoevaluation_dualOutIso k (χ a b)
      · exact eqToHom_regroup _ (renumberObj_lt_gt k h h') _ _ _
      · exact eqToHom_regroup _ (renumberObj_gt_lt k h h') _ _ _
    · rw [η_modelEdges_lt k _ h', η_modelEdges_gt k _ h, renumberObjIso_gt_lt k h h',
        renumberObjIso_lt_gt k h h']
      have e := renumberLabels_apply_of_gt k (f := f) (χ := χ) h
      refine conj_eqToHom _ _ _ _
        (g := eqToHom (congrArg SimpleClass.out e) ≫ (dualOutIso k (χ b a)).hom)
        (g' := eqToHom (congrArg (fun j : SimpleClass C => (j.outᘁ : C)) e) ≫
          (dualOutIso' k (χ b a)).hom) ?_ ?_ ?_
      · generalize renumberLabels k f χ (f a) (f b) = j at e ⊢
        subst e
        simpa using coevaluation_dualOutIso k (χ b a)
      · exact eqToHom_regroup _ (renumberObj_gt_lt k h h') _ _ _
      · exact eqToHom_regroup _ (renumberObj_lt_gt k h h') _ _ _
    · rw [η_modelEdges_gt k _ h', η_modelEdges_gt k _ h,
        renumberObjIso_of_agree k (iff_of_false (lt_asymm h) (lt_asymm h'))
          (renumberObj_gt_gt k h h'),
        renumberObjIso_of_agree k (iff_of_true h h') (renumberObj_lt_lt k h h')]
      have e := renumberLabels_apply_of_lt k (f := f) (χ := χ) h
      refine conj_eqToHom _ _ _ _
        (g := eqToHom (congrArg (fun j : SimpleClass C => (j.outᘁ : C)) e))
        (g' := eqToHom (congrArg SimpleClass.out e)) ?_ ?_ ?_
      · generalize renumberLabels k f χ (f b) (f a) = j at e ⊢
        subst e
        simp
      · exact (eqToHom_trans _ (renumberObj_gt_gt k h h')).trans (eqToHom_trans _ _).symm
      · exact (eqToHom_trans _ (renumberObj_lt_lt k h h')).trans (eqToHom_trans _ _).symm

end ShortProofs.TuraevViroExtended
