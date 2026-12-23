/-
The invariance of the renormalised invariant under the moves on the sphere.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.Drawing
import Canon.Lemmas.Pivotal.NormalizedOrthogonality

/-!
# Invariance on the sphere

The renormalised invariant of a stable drawing, for a pairwise ambidextrous family, is not
changed by the moves of drawings on the sphere, which keep the drawing stable. For the passage of
a strand over the removed point both sides are computed as the trace `t(g ≫ f)` of the strand cut
at a coloured row, by the compatibility of the trace with the two partial traces; sphericity is
not used.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w' w t v u

/-- Closing the right factor of an evaluation followed by a coevaluation gives the identity. -/
theorem Pivotal.rightPartialTrace_evaluation_comp_coevaluation {C : Type u} [Category.{v} C]
    [MonoidalCategory C] (V W : C) [ExactPairing V W] [ExactPairing W V] :
    Pivotal.rightPartialTrace W V (ε_ W V ≫ η_ V W : V ⊗ W ⟶ V ⊗ W) = 𝟙 V := by
  dsimp only [Pivotal.rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (V ◁ η_ W V ⊗≫ ε_ W V ▷ V) ⊗≫ (η_ V W ▷ V ⊗≫ V ◁ ε_ V W) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'', ExactPairing.coevaluation_evaluation'']
      monoidal

namespace ModifiedTrace

open PivotalCategoryB TensorCat

variable {k : Type w'} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}
  {L : Type t} {obj : L → C} {X : Type w} {K : X → SignedCoupon obj}

attribute [local instance] leftDualPairing

omit [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
/-- A vertex alone has only its two rows. -/
theorem hasColoredRow_vertexLayer (a : List (L × Bool)) (φ : 𝟙_ C ⟶ rowObj (endRow obj a)) :
    HasColoredRow A (vertexLayer K a φ) ↔ IsColoredRow obj A a :=
  (hasColoredRow_map_of _).trans (or_iff_right not_isColoredRow_nil)

omit [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
/-- A turning point alone is coloured with its strand. -/
theorem hasColoredRow_turn (x : L) (b : Bool) :
    (HasColoredRow (K := K) A (cupRight K x b) ↔ A (obj x)) ∧
      (HasColoredRow (K := K) A (cupLeft K x b) ↔ A (obj x)) ∧
      (HasColoredRow (K := K) A (capRight K x b) ↔ A (obj x)) ∧
      (HasColoredRow (K := K) A (capLeft K x b) ↔ A (obj x)) := by
  refine ⟨(hasColoredRow_map_of _).trans ?_, (hasColoredRow_map_of _).trans ?_,
    (hasColoredRow_map_of _).trans ?_, (hasColoredRow_map_of _).trans ?_⟩ <;>
    simp [IsColoredRow, drawingRow]

omit [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
/-- A zigzag is coloured with its strand. -/
theorem hasColoredRow_zigzag (x : L) (b : Bool)
    (h : HasColoredRow (K := K) A (withRight [(x, b)] (cupRight K x b) ≫
      withLeft [(x, b)] (capLeft K x b))) : IsColoredRow obj A [(x, b)] := by
  rw [hasColoredRow_comp, hasColoredRow_withRight, hasColoredRow_withLeft,
    (hasColoredRow_turn x b).1, (hasColoredRow_turn x b).2.2.2, isColoredRow_singleton] at h
  rw [isColoredRow_singleton]
  tauto

omit [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
/-- The other zigzag is coloured with its strand. -/
theorem hasColoredRow_zagzig (x : L) (b : Bool)
    (h : HasColoredRow (K := K) A (withLeft [(x, b)] (cupLeft K x b) ≫
      withRight [(x, b)] (capRight K x b))) : IsColoredRow obj A [(x, b)] := by
  rw [hasColoredRow_comp, hasColoredRow_withRight, hasColoredRow_withLeft,
    (hasColoredRow_turn x b).2.1, (hasColoredRow_turn x b).2.2.1, isColoredRow_singleton] at h
  rw [isColoredRow_singleton]
  tauto

omit [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
/-- A vertex with its first edge carried round is coloured with the edges at the vertex. -/
theorem hasColoredRow_bendVertex (x : L) (b : Bool) (l : List (L × Bool))
    (φ : 𝟙_ C ⟶ rowObj (endRow obj ((x, b) :: l)))
    (h : HasColoredRow (K := K) A (bendVertex K x b l φ)) :
    IsColoredRow obj A (l ++ [(x, b)]) := by
  change HasColoredRow A (cupLeft K x b ≫
    withLeft [(x, !b)] (withRight [(x, b)] (vertexLayer K ((x, b) :: l) φ)) ≫
      withRight (l ++ [(x, b)]) (capLeft K x b)) at h
  rw [hasColoredRow_comp, hasColoredRow_comp, hasColoredRow_withLeft, hasColoredRow_withRight,
    hasColoredRow_withRight, hasColoredRow_vertexLayer, (hasColoredRow_turn x b).2.1,
    (hasColoredRow_turn x b).2.2.2] at h
  simp only [IsColoredRow, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    exists_eq_left, or_and_right, exists_or] at h ⊢
  aesop

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The closing turning points on the right, with their partial trace. -/
theorem rightPartialTrace_capRight_comp_cupRight (x : L) (b : Bool) :
    Pivotal.rightPartialTrace (signedEnd obj (x, !b)) (signedEnd obj (x, !b))ᘁ
      ((denote K).map (capRight K x b) ≫ (denote K).map (cupRight K x b) :
        signedEnd obj (x, b) ⊗ signedEnd obj (x, !b) ⟶
          signedEnd obj (x, b) ⊗ signedEnd obj (x, !b)) = 𝟙 (signedEnd obj (x, b)) := by
  cases b
  · rw [(denote_map_turn_false (K := K) x).1, (denote_map_turn_false (K := K) x).2.2.2]
    exact Pivotal.rightPartialTrace_evaluation_comp_coevaluation (obj x)ᘁ (obj x)
  · rw [denote_map_capRight_true, denote_map_cupRight_true]
    exact (Pivotal.rightPartialTrace_eq_of_matesAgree _ (obj x) _
      (matesAgree_id_rightDual (obj x)) _).symm.trans
      (Pivotal.rightPartialTrace_evaluation_comp_coevaluation (obj x) (obj x)ᘁ)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The closing turning points on the left, with their partial trace. -/
theorem leftPartialTrace_capLeft_comp_cupLeft (x : L) (b : Bool) :
    Pivotal.leftPartialTrace (signedEnd obj (x, !b)) (signedEnd obj (x, !b))ᘁ
      ((denote K).map (capLeft K x b) ≫ (denote K).map (cupLeft K x b) :
        signedEnd obj (x, !b) ⊗ signedEnd obj (x, b) ⟶
          signedEnd obj (x, !b) ⊗ signedEnd obj (x, b)) = 𝟙 (signedEnd obj (x, b)) := by
  cases b
  · rw [(denote_map_turn_false (K := K) x).2.1, (denote_map_turn_false (K := K) x).2.2.1]
    exact Pivotal.leftPartialTrace_evaluation_comp_coevaluation (obj x) (obj x)ᘁ
  · rw [denote_map_capLeft_true, denote_map_cupLeft_true]
    exact (Pivotal.leftPartialTrace_eq_of_matesAgree _ (obj x) _
      (matesAgree_id_rightDual (obj x)) _).symm.trans
      (Pivotal.leftPartialTrace_evaluation_comp_coevaluation (obj x)ᘁ (obj x))

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  [MonoidalPreadditive C] in
private theorem cut_aux {P Q R Z : C} (i : P ≅ Q) (g : Q ⟶ R) (u : R ⟶ Z) (v : Z ⟶ R)
    (f : R ⟶ Q) (j : R ≅ R) (hj : j = Iso.refl R) :
    ((i.hom ≫ g ≫ j.inv) ≫ u) ≫ v ≫ j.hom ≫ f ≫ i.inv =
      i.hom ≫ (g ≫ (u ≫ v) ≫ f) ≫ i.inv := by
  subst hj
  simp

omit [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
/-- A strand closed on either side has the coloured rows of the strand. -/
theorem hasColoredRow_close (x : L) (b : Bool)
    (g : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]) :
    (HasColoredRow A (closeRight K x b g) ↔ HasColoredRow A g) ∧
      (HasColoredRow A (closeLeft K x b g) ↔ HasColoredRow A g) := by
  have hx : A (obj x) → HasColoredRow A g := fun hx =>
    hasColoredRow_of_left (isColoredRow_singleton.2 hx) g
  constructor
  · change HasColoredRow A (cupRight K x b ≫ withRight [(x, !b)] g ≫ capRight K x b) ↔ _
    rw [hasColoredRow_comp, hasColoredRow_comp, hasColoredRow_withRight,
      (hasColoredRow_turn x b).1, (hasColoredRow_turn x b).2.2.1, isColoredRow_singleton]
    tauto
  · change HasColoredRow A (cupLeft K x b ≫ withLeft [(x, !b)] g ≫ capLeft K x b) ↔ _
    rw [hasColoredRow_comp, hasColoredRow_comp, hasColoredRow_withLeft,
      (hasColoredRow_turn x b).2.1, (hasColoredRow_turn x b).2.2.2, isColoredRow_singleton]
    tauto

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The moves on the sphere do not change whether a drawing has a coloured row. -/
theorem hasColoredRow_iff_of_sphereMove {D D' : drawingRow K [] ⟶ drawingRow K []}
    (hm : SphereMove K D D') : HasColoredRow A D ↔ HasColoredRow A D' := by
  obtain ⟨a, a', c, c', g, e, hd⟩ | ⟨x, b, hd⟩ | ⟨x, b, hd⟩ | ⟨x, b, l, φ, hd⟩ |
    ⟨x, b, g, rfl, rfl⟩ := hm
  · exact hasColoredRow_iff_of_exchange g e hd
  · exact hasColoredRow_iff_of_differBy hd (fun hg => .inl (hasColoredRow_zigzag x b hg))
      fun hg => .inl (hasColoredRow_id.1 hg)
  · exact hasColoredRow_iff_of_differBy hd (fun hg => .inl (hasColoredRow_zagzig x b hg))
      fun hg => .inl (hasColoredRow_id.1 hg)
  · exact hasColoredRow_iff_of_differBy hd
      (fun hg => .inr (hasColoredRow_bendVertex x b l φ hg))
      fun hg => .inr ((hasColoredRow_vertexLayer _ _).1 hg)
  · exact (hasColoredRow_close x b g).1.trans (hasColoredRow_close x b g).2.symm

variable (h : IsPairwiseAmbidextrous k A d)

/-- A stable strand closed on the right: the trace at any coloured row of the part. -/
theorem IsPairwiseAmbidextrous.renormalizedValue_closeRight {x : L} {b : Bool}
    {r : List (L × Bool)} (hr : IsColoredRow obj A r)
    (hP : IsPresented A ((denote K).obj (drawingRow K r)))
    (f : drawingRow K [(x, b)] ⟶ drawingRow K r) (g : drawingRow K r ⟶ drawingRow K [(x, b)])
    (hs : ¬HasColoredRow (IsUnstable A d) (closeRight K x b (f ≫ g))) :
    h.renormalizedValue (closeRight K x b (f ≫ g)) =
      h.presentedTrace hP ((denote K).map g ≫ (denote K).map f) := by
  change ¬HasColoredRow _ (cupRight K x b ≫ withRight [(x, !b)] (f ≫ g) ≫ capRight K x b) at hs
  change h.renormalizedValue
    (cupRight K x b ≫ withRight [(x, !b)] (f ≫ g) ≫ capRight K x b) = _
  have e : cupRight K x b ≫ withRight [(x, !b)] (f ≫ g) ≫ capRight K x b =
      (cupRight K x b ≫ withRight [(x, !b)] f) ≫ withRight [(x, !b)] g ≫ capRight K x b := by
    simp only [withRight_comp, Category.assoc]
  have hr' : IsColoredRow obj A (r ++ [(x, !b)]) := isColoredRow_append.2 (.inl hr)
  rw [h.renormalizedValue_eq hr' (h.isPresented_of_eq_comp hr' hs e) _ _ e]
  obtain ⟨hP', hPtr⟩ := h.presentedTrace_tensorRight hP (rowObj (endRow obj [(x, !b)]))
  have hi : (rightObjIso (K := K) [(x, !b)] (drawingRow K [(x, b)])) = Iso.refl _ :=
    Iso.ext (Category.id_comp _)
  dsimp only [IsPairwiseAmbidextrous.cutTrace]
  rw [Functor.map_comp, Functor.map_comp,
    show (denote K).map (withRight [(x, !b)] g) = _ from denote_map_rightStrands [(x, !b)] g,
    show (denote K).map (withRight [(x, !b)] f) = _ from denote_map_rightStrands [(x, !b)] f]
  refine Eq.trans (congrArg _ ?_)
    ((h.presentedTrace_conj hP' _ (rightObjIso [(x, !b)] (drawingRow K r))
      ((denote K).map g ▷ _ ≫
        ((denote K).map (capRight K x b) ≫ (denote K).map (cupRight K x b)) ≫
        (denote K).map f ▷ _)).trans ?_)
  · exact cut_aux _ _ _ _ _ _ hi
  · rw [hPtr]
    erw [Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_comp_right,
      rightPartialTrace_capRight_comp_cupRight, Category.id_comp]

/-- A stable strand closed on the left: the trace at any coloured row of the part. -/
theorem IsPairwiseAmbidextrous.renormalizedValue_closeLeft {x : L} {b : Bool}
    {r : List (L × Bool)} (hr : IsColoredRow obj A r)
    (hP : IsPresented A ((denote K).obj (drawingRow K r)))
    (f : drawingRow K [(x, b)] ⟶ drawingRow K r) (g : drawingRow K r ⟶ drawingRow K [(x, b)])
    (hs : ¬HasColoredRow (IsUnstable A d) (closeLeft K x b (f ≫ g))) :
    h.renormalizedValue (closeLeft K x b (f ≫ g)) =
      h.presentedTrace hP ((denote K).map g ≫ (denote K).map f) := by
  change ¬HasColoredRow _ (cupLeft K x b ≫ withLeft [(x, !b)] (f ≫ g) ≫ capLeft K x b) at hs
  change h.renormalizedValue
    (cupLeft K x b ≫ withLeft [(x, !b)] (f ≫ g) ≫ capLeft K x b) = _
  have e : cupLeft K x b ≫ withLeft [(x, !b)] (f ≫ g) ≫ capLeft K x b =
      (cupLeft K x b ≫ withLeft [(x, !b)] f) ≫ withLeft [(x, !b)] g ≫ capLeft K x b := by
    simp only [withLeft_comp, Category.assoc]
  have hr' : IsColoredRow obj A ([(x, !b)] ++ r) := isColoredRow_append.2 (.inr hr)
  have hx : ¬IsColoredRow obj (IsUnstable A d) [(x, !b)] := fun hu =>
    hs ⟨_, _, _, e, isColoredRow_append.2 (.inl hu)⟩
  rw [h.renormalizedValue_eq hr' (h.isPresented_of_eq_comp hr' hs e) _ _ e]
  obtain ⟨hP', hPtr⟩ := h.presentedTrace_tensorLeft (h.isLeftStable_rowObj hx) hP
  have hi : (leftObjIso (K := K) [(x, !b)] (drawingRow K [(x, b)])) = Iso.refl _ :=
    Iso.ext (Category.id_comp _)
  dsimp only [IsPairwiseAmbidextrous.cutTrace]
  rw [Functor.map_comp, Functor.map_comp,
    show (denote K).map (withLeft [(x, !b)] g) = _ from denote_map_leftStrands [(x, !b)] g,
    show (denote K).map (withLeft [(x, !b)] f) = _ from denote_map_leftStrands [(x, !b)] f]
  refine Eq.trans (congrArg _ ?_)
    ((h.presentedTrace_conj hP' _ (leftObjIso [(x, !b)] (drawingRow K r))
      (_ ◁ (denote K).map g ≫
        ((denote K).map (capLeft K x b) ≫ (denote K).map (cupLeft K x b)) ≫
        _ ◁ (denote K).map f)).trans ?_)
  · exact cut_aux _ _ _ _ _ _ hi
  · rw [hPtr]
    erw [Pivotal.leftPartialTrace_comp_left, Pivotal.leftPartialTrace_comp_right,
      leftPartialTrace_capLeft_comp_cupLeft, Category.id_comp]

/-- The moves on the sphere do not change the renormalised invariant of a stable drawing. -/
theorem IsPairwiseAmbidextrous.renormalizedValue_eq_of_sphereMove
    {D D' : drawingRow K [] ⟶ drawingRow K []} (hm : SphereMove K D D')
    (hs : ¬HasColoredRow (IsUnstable A d) D) :
    h.renormalizedValue D = h.renormalizedValue D' := by
  obtain ⟨a, a', c, c', g, e, hd⟩ | ⟨x, b, hd⟩ | ⟨x, b, hd⟩ | ⟨x, b, l, φ, hd⟩ |
    ⟨x, b, g, rfl, rfl⟩ := hm
  · exact h.renormalizedValue_eq_of_exchange g e hd hs
  · refine h.renormalizedValue_eq_of_differBy hd ?_
      (fun hg => .inl (hasColoredRow_zigzag x b hg)) (fun hg => .inl (hasColoredRow_id.1 hg)) hs
    exact (denote_map_zigzag x b).trans ((denote K).map_id (drawingRow K [(x, b)])).symm
  · refine h.renormalizedValue_eq_of_differBy hd ?_
      (fun hg => .inl (hasColoredRow_zagzig x b hg)) (fun hg => .inl (hasColoredRow_id.1 hg)) hs
    exact (denote_map_zagzig x b).trans ((denote K).map_id (drawingRow K [(x, b)])).symm
  · exact h.renormalizedValue_eq_of_differBy hd (denote_map_vertexLayer _ _).symm
      (fun hg => .inr (hasColoredRow_bendVertex x b l φ hg))
      (fun hg => .inr ((hasColoredRow_vertexLayer _ _).1 hg)) hs
  · change h.renormalizedValue (closeRight K x b g) = h.renormalizedValue (closeLeft K x b g)
    change ¬HasColoredRow _ (closeRight K x b g) at hs
    by_cases hg : HasColoredRow A g
    · obtain ⟨r, f₁, f₂, rfl, hr⟩ := hg
      have hsg := mt (hasColoredRow_close x b (f₁ ≫ f₂)).1.2 hs
      have hP : IsPresented A ((denote K).obj (drawingRow K r)) :=
        h.isPresented_rowObj (fun hu => hsg ⟨r, f₁, f₂, rfl, hu⟩) hr
      rw [h.renormalizedValue_closeRight hr hP f₁ f₂ hs,
        h.renormalizedValue_closeLeft hr hP f₁ f₂ (mt (hasColoredRow_close x b _).2.1 hsg)]
    · rw [h.renormalizedValue_eq_zero (mt (hasColoredRow_close x b g).1.1 hg),
        h.renormalizedValue_eq_zero (mt (hasColoredRow_close x b g).2.1 hg)]

end ModifiedTrace
