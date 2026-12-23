/-
The renormalised invariant of drawings coloured by a pairwise ambidextrous family.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.ColoredRows
import Canon.Lemmas.ModifiedTrace.Pairwise.TwoSided

/-!
# The renormalised invariant of drawings on the sphere

Let `A` be a pairwise ambidextrous family. A drawing is stable when every colour in it and the
dual of that colour are stable on the left (`IsLeftStable`); with shifts every drawing is stable,
and so is every drawing with all colours in `A`. A row of a stable drawing that is coloured by
`A` is presented, so a closed stable drawing that is cut at such a row has the trace of the
endomorphism so obtained. By cyclicity this number does not depend on the row
(`IsPairwiseAmbidextrous.renormalizedValue_eq`), and it is invariant under the moves of drawings
on the sphere (`IsPairwiseAmbidextrous.renormalizedValue_eq_of_sphereMove`). The category is not
assumed to be spherical.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w' w t v u

namespace ModifiedTrace

open PivotalCategoryB TensorCat

variable {k : Type w'} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}

attribute [local instance] leftDualPairing

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] in
/-- An object isomorphic to a presented one is presented. -/
theorem IsPresented.of_iso {P Q : C} (hP : IsPresented A P) (i : Q ≅ P) : IsPresented A Q :=
  ⟨RightPresentation.sum (Q := fun _ : Unit => P) (fun _ => i.hom) (fun _ => i.inv) (by simp)
    fun _ => hP.some⟩

/-- The trace of a conjugate is the trace. -/
theorem IsPairwiseAmbidextrous.presentedTrace_conj (h : IsPairwiseAmbidextrous k A d) {P Q : C}
    (hP : IsPresented A P) (hQ : IsPresented A Q) (i : Q ≅ P) (f : P ⟶ P) :
    h.presentedTrace hQ (i.hom ≫ f ≫ i.inv) = h.presentedTrace hP f := by
  rw [h.presentedTrace_comp_comm hQ hP, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Not both the object and its dual are stable on the left. -/
def IsUnstable (A : ObjectProperty C) (d : C → k) : ObjectProperty C :=
  fun c => ¬(IsLeftStable A d c ∧ IsLeftStable A d (cᘁ : C))

/-- A member is not unstable. -/
theorem IsPairwiseAmbidextrous.not_isUnstable (h : IsPairwiseAmbidextrous k A d) {c : C}
    (hc : A c) : ¬IsUnstable A d c :=
  fun hu => hu ⟨h.isLeftStable_of_mem hc, h.isLeftStable_of_mem (h.dual_mem hc)⟩

variable {L : Type t} {obj : L → C} {X : Type w} {K : X → SignedCoupon obj}

/-- With shifts no drawing has an unstable colour. -/
theorem IsPairwiseAmbidextrous.not_hasColoredRow_isUnstable (h : IsPairwiseAmbidextrous k A d)
    (hA : HasShifts A) {a b : Drawings K} (D : a ⟶ b) :
    ¬HasColoredRow (IsUnstable A d) D :=
  fun ⟨_, _, _, _, _, _, he⟩ =>
    he ⟨h.isLeftStable_of_hasShifts hA _, h.isLeftStable_of_hasShifts hA _⟩

/-- A row without unstable colour is stable on the left. -/
theorem IsPairwiseAmbidextrous.isLeftStable_rowObj (h : IsPairwiseAmbidextrous k A d)
    {r : List (L × Bool)} (hr : ¬IsColoredRow obj (IsUnstable A d) r) :
    IsLeftStable A d (rowObj (endRow obj r)) := by
  induction r with
  | nil => exact h.isLeftStable_unit
  | cons e r ih =>
    rw [← List.singleton_append, isColoredRow_append, isColoredRow_singleton, not_or] at hr
    have he : IsLeftStable A d (signedEnd obj e) := by
      obtain ⟨x, b⟩ := e
      have hx : IsLeftStable A d (obj x) ∧ IsLeftStable A d ((obj x)ᘁ : C) := not_not.1 hr.1
      cases b
      exacts [hx.2, hx.1]
    cases r with
    | nil => exact he
    | cons e' r => exact he.tensor (ih hr.2)

/-- A coloured row without unstable colour is presented. -/
theorem IsPairwiseAmbidextrous.isPresented_rowObj (h : IsPairwiseAmbidextrous k A d)
    {r : List (L × Bool)} (hs : ¬IsColoredRow obj (IsUnstable A d) r)
    (hr : IsColoredRow obj A r) : IsPresented A ((denote K).obj (drawingRow K r)) := by
  obtain ⟨e, he, hAe⟩ := hr
  obtain ⟨p, q, rfl⟩ := List.append_of_mem he
  have hse : A (signedEnd obj e) := by
    obtain ⟨x, _ | _⟩ := e
    · exact h.dual_mem hAe
    · exact hAe
  obtain ⟨h₁, -⟩ := h.presentedTrace_tensorRight ⟨RightPresentation.single hse⟩
    (rowObj (endRow obj q))
  obtain ⟨h₂, -⟩ := h.presentedTrace_tensorLeft
    (h.isLeftStable_rowObj fun hp => hs (isColoredRow_append.2 (.inl hp)))
    (h₁.of_iso (rowAppend [signedEnd obj e] (endRow obj q)))
  exact h₂.of_iso (eqToIso (congrArg rowObj List.map_append) ≪≫
    rowAppend (endRow obj p) (endRow obj (e :: q)))

/-- The trace of a closed drawing cut at a presented row. -/
noncomputable def IsPairwiseAmbidextrous.cutTrace (h : IsPairwiseAmbidextrous k A d)
    {r : List (L × Bool)} (hr : IsPresented A ((denote K).obj (drawingRow K r)))
    (pre : drawingRow K [] ⟶ drawingRow K r) (post : drawingRow K r ⟶ drawingRow K []) : k :=
  h.presentedTrace hr ((denote K).map post ≫ (denote K).map pre)

variable (h : IsPairwiseAmbidextrous k A d)

/-- A morphism may be slid over the cut. -/
theorem IsPairwiseAmbidextrous.cutTrace_eq_of_slide {r r' : List (L × Bool)}
    (hr : IsPresented A ((denote K).obj (drawingRow K r)))
    (hr' : IsPresented A ((denote K).obj (drawingRow K r')))
    {pre : drawingRow K [] ⟶ drawingRow K r} {post : drawingRow K r ⟶ drawingRow K []}
    {pre' : drawingRow K [] ⟶ drawingRow K r'} {post' : drawingRow K r' ⟶ drawingRow K []}
    (m : drawingRow K r ⟶ drawingRow K r')
    (hpost : (denote K).map post = (denote K).map (m ≫ post'))
    (hpre : (denote K).map (pre ≫ m) = (denote K).map pre') :
    h.cutTrace hr pre post = h.cutTrace hr' pre' post' := by
  dsimp only [IsPairwiseAmbidextrous.cutTrace]
  rw [hpost, Functor.map_comp, Category.assoc,
    h.presentedTrace_comp_comm _ hr', Category.assoc, ← Functor.map_comp, hpre]

/-- The trace does not depend on the row at which a drawing is cut. -/
theorem IsPairwiseAmbidextrous.cutTrace_eq {r r' : List (L × Bool)}
    (hr : IsPresented A ((denote K).obj (drawingRow K r)))
    (hr' : IsPresented A ((denote K).obj (drawingRow K r')))
    (pre : drawingRow K [] ⟶ drawingRow K r) (post : drawingRow K r ⟶ drawingRow K [])
    (pre' : drawingRow K [] ⟶ drawingRow K r') (post' : drawingRow K r' ⟶ drawingRow K [])
    (hD : pre ≫ post = pre' ≫ post') :
    h.cutTrace hr pre post = h.cutTrace hr' pre' post' := by
  obtain ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩ := Paths.comp_eq_comp pre post pre' post' hD
  · exact h.cutTrace_eq_of_slide hr hr' m rfl rfl
  · exact (h.cutTrace_eq_of_slide hr' hr m rfl rfl).symm

open Classical in
/-- The renormalised invariant of a closed drawing: the trace at any presented coloured row, and
zero when there is none. For a stable drawing every coloured row is presented. -/
noncomputable def IsPairwiseAmbidextrous.renormalizedValue
    (D : drawingRow K [] ⟶ drawingRow K []) : k :=
  if hD : ∃ (r : List (L × Bool)) (pre : drawingRow K [] ⟶ drawingRow K r)
      (post : drawingRow K r ⟶ drawingRow K []), D = pre ≫ post ∧ IsColoredRow obj A r ∧
        IsPresented A ((denote K).obj (drawingRow K r)) then
    h.cutTrace hD.choose_spec.choose_spec.choose_spec.2.2 hD.choose_spec.choose
      hD.choose_spec.choose_spec.choose
  else 0

/-- The renormalised invariant is the trace at every presented coloured row. -/
theorem IsPairwiseAmbidextrous.renormalizedValue_eq {r : List (L × Bool)}
    (hr : IsColoredRow obj A r) (hP : IsPresented A ((denote K).obj (drawingRow K r)))
    {D : drawingRow K [] ⟶ drawingRow K []}
    (pre : drawingRow K [] ⟶ drawingRow K r) (post : drawingRow K r ⟶ drawingRow K [])
    (hD : D = pre ≫ post) : h.renormalizedValue D = h.cutTrace hP pre post := by
  have hc : ∃ (r : List (L × Bool)) (pre : drawingRow K [] ⟶ drawingRow K r)
      (post : drawingRow K r ⟶ drawingRow K []), D = pre ≫ post ∧ IsColoredRow obj A r ∧
        IsPresented A ((denote K).obj (drawingRow K r)) := ⟨r, pre, post, hD, hr, hP⟩
  rw [IsPairwiseAmbidextrous.renormalizedValue, dif_pos hc]
  exact h.cutTrace_eq _ hP _ _ _ _ (hc.choose_spec.choose_spec.choose_spec.1.symm.trans hD)

/-- A drawing without coloured row has the value zero. -/
theorem IsPairwiseAmbidextrous.renormalizedValue_eq_zero {D : drawingRow K [] ⟶ drawingRow K []}
    (hD : ¬HasColoredRow A D) : h.renormalizedValue D = 0 :=
  dif_neg fun ⟨r, pre, post, e, hr, _⟩ => hD ⟨r, pre, post, e, hr⟩

include h in
/-- A coloured row at which a stable drawing factors is presented. -/
theorem IsPairwiseAmbidextrous.isPresented_of_eq_comp {r : List (L × Bool)}
    (hr : IsColoredRow obj A r) {D : drawingRow K [] ⟶ drawingRow K []}
    (hs : ¬HasColoredRow (IsUnstable A d) D) {pre : drawingRow K [] ⟶ drawingRow K r}
    {post : drawingRow K r ⟶ drawingRow K []} (hD : D = pre ≫ post) :
    IsPresented A ((denote K).obj (drawingRow K r)) :=
  h.isPresented_rowObj (fun hu => hs ⟨r, pre, post, hD, hu⟩) hr

/-- A part of a drawing with the strands `p` on its left and `q` on its right, as a drawing
between the two long rows. -/
def amongStrands (p q : List (L × Bool)) {a b : List (L × Bool)}
    (g : drawingRow K a ⟶ drawingRow K b) :
    drawingRow K (p ++ (a ++ q)) ⟶ drawingRow K (p ++ (b ++ q)) :=
  (leftStrands p).map ((rightStrands q).map g)

/-- A drawing with the strands `q` on its right, between the two long rows. -/
def withRight (q : List (L × Bool)) {a b : List (L × Bool)}
    (g : drawingRow K a ⟶ drawingRow K b) : drawingRow K (a ++ q) ⟶ drawingRow K (b ++ q) :=
  (rightStrands q).map g

/-- A drawing with the strands `p` on its left, between the two long rows. -/
def withLeft (p : List (L × Bool)) {a b : List (L × Bool)}
    (g : drawingRow K a ⟶ drawingRow K b) : drawingRow K (p ++ a) ⟶ drawingRow K (p ++ b) :=
  (leftStrands p).map g

omit [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
/-- Strands on the two sides respect composition. -/
theorem amongStrands_comp (p q : List (L × Bool)) {a b c : List (L × Bool)}
    (g : drawingRow K a ⟶ drawingRow K b) (g' : drawingRow K b ⟶ drawingRow K c) :
    amongStrands p q (g ≫ g') = amongStrands p q g ≫ amongStrands p q g' :=
  (congrArg (leftStrands p).map ((rightStrands q).map_comp g g')).trans
    ((leftStrands p).map_comp _ _)

omit [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
/-- Strands on the right respect composition. -/
theorem withRight_comp (q : List (L × Bool)) {a b c : List (L × Bool)}
    (g : drawingRow K a ⟶ drawingRow K b) (g' : drawingRow K b ⟶ drawingRow K c) :
    withRight q (g ≫ g') = withRight q g ≫ withRight q g' :=
  (rightStrands q).map_comp g g'

omit [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
/-- Strands on the left respect composition. -/
theorem withLeft_comp (p : List (L × Bool)) {a b c : List (L × Bool)}
    (g : drawingRow K a ⟶ drawingRow K b) (g' : drawingRow K b ⟶ drawingRow K c) :
    withLeft p (g ≫ g') = withLeft p g ≫ withLeft p g' :=
  (leftStrands p).map_comp g g'

omit [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
/-- The coloured rows of a part among strands. -/
theorem hasColoredRow_amongStrands (p q : List (L × Bool)) {a b : List (L × Bool)}
    (g : drawingRow K a ⟶ drawingRow K b) :
    HasColoredRow A (amongStrands p q g) ↔
      IsColoredRow obj A p ∨ HasColoredRow A g ∨ IsColoredRow obj A q :=
  (hasColoredRow_leftStrands p _).trans (or_congr Iff.rfl (hasColoredRow_rightStrands q g))

omit [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
/-- The coloured rows of a drawing with strands on its right. -/
theorem hasColoredRow_withRight (q : List (L × Bool)) {a b : List (L × Bool)}
    (g : drawingRow K a ⟶ drawingRow K b) :
    HasColoredRow A (withRight q g) ↔ HasColoredRow A g ∨ IsColoredRow obj A q :=
  hasColoredRow_rightStrands q g

omit [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
/-- The coloured rows of a drawing with strands on its left. -/
theorem hasColoredRow_withLeft (p : List (L × Bool)) {a b : List (L × Bool)}
    (g : drawingRow K a ⟶ drawingRow K b) :
    HasColoredRow A (withLeft p g) ↔ IsColoredRow obj A p ∨ HasColoredRow A g :=
  hasColoredRow_leftStrands p g

omit [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] in
/-- The coloured rows of a drawing through a part that has none besides its first and last row
lie below or above the part. -/
theorem hasColoredRow_amongStrands_comp (p q : List (L × Bool)) {a b : List (L × Bool)}
    (g : drawingRow K a ⟶ drawingRow K b)
    (hg : HasColoredRow A g → IsColoredRow obj A a ∨ IsColoredRow obj A b)
    {a₀ b₀ : Drawings K} (pre : a₀ ⟶ drawingRow K (p ++ (a ++ q)))
    (post : drawingRow K (p ++ (b ++ q)) ⟶ b₀) :
    HasColoredRow A (pre ≫ amongStrands p q g ≫ post) ↔
      HasColoredRow A pre ∨ HasColoredRow A post := by
  rw [hasColoredRow_comp, hasColoredRow_comp, hasColoredRow_amongStrands]
  refine ⟨?_, by tauto⟩
  rintro (h' | (hp | hg₀ | hq) | h')
  · exact .inl h'
  · exact .inl (hasColoredRow_of_right (isColoredRow_append.2 (.inl hp)) _)
  · obtain ha | hb := hg hg₀
    · exact .inl (hasColoredRow_of_right
        (isColoredRow_append.2 (.inr (isColoredRow_append.2 (.inl ha)))) _)
    · exact .inr (hasColoredRow_of_left
        (isColoredRow_append.2 (.inr (isColoredRow_append.2 (.inl hb)))) _)
  · exact .inl (hasColoredRow_of_right
      (isColoredRow_append.2 (.inr (isColoredRow_append.2 (.inr hq)))) _)
  · exact .inr h'

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Equal morphisms in a part give equal morphisms of the part among parallel strands. -/
theorem denote_map_amongStrands_congr (p q : List (L × Bool)) {a b : List (L × Bool)}
    {g g' : drawingRow K a ⟶ drawingRow K b} (hg : (denote K).map g = (denote K).map g') :
    (denote K).map (amongStrands p q g) = (denote K).map (amongStrands p q g') := by
  have hq : (denote K).map ((rightStrands q).map g) = (denote K).map ((rightStrands q).map g') :=
    (denote_map_rightStrands q g).trans
      ((congrArg (fun t => _ ≫ t ▷ _ ≫ _) hg).trans (denote_map_rightStrands q g').symm)
  exact (denote_map_leftStrands p _).trans
    ((congrArg (fun t => _ ≫ _ ◁ t ≫ _) hq).trans (denote_map_leftStrands p _).symm)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The exchange of heights among parallel strands. -/
theorem denote_map_exchange_amongStrands (p q : List (L × Bool)) {a a' c c' : List (L × Bool)}
    (g : drawingRow K a ⟶ drawingRow K a') (e : drawingRow K c ⟶ drawingRow K c') :
    (denote K).map (amongStrands p q (withRight c g) ≫ amongStrands p q (withLeft a' e)) =
      (denote K).map (amongStrands p q (withLeft a e) ≫ amongStrands p q (withRight c' g)) := by
  rw [← amongStrands_comp, ← amongStrands_comp]
  exact denote_map_amongStrands_congr p q (denote_map_exchange g e)

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- A part that has no coloured row besides its first and last row may be changed without
changing whether the drawing has one. -/
theorem hasColoredRow_iff_of_differBy {D D' : drawingRow K [] ⟶ drawingRow K []}
    {a b : List (L × Bool)} {g g' : drawingRow K a ⟶ drawingRow K b}
    (hD : DifferBy K D D' g g')
    (h₁ : HasColoredRow A g → IsColoredRow obj A a ∨ IsColoredRow obj A b)
    (h₂ : HasColoredRow A g' → IsColoredRow obj A a ∨ IsColoredRow obj A b) :
    HasColoredRow A D ↔ HasColoredRow A D' := by
  obtain ⟨p, q, pre, post, rfl, rfl⟩ := hD
  change HasColoredRow A (pre ≫ amongStrands p q g ≫ post) ↔
    HasColoredRow A (pre ≫ amongStrands p q g' ≫ post)
  exact (hasColoredRow_amongStrands_comp p q g h₁ pre post).trans
    (hasColoredRow_amongStrands_comp p q g' h₂ pre post).symm

/-- A change of a part of a stable drawing that has no coloured row besides its first and last
row. -/
theorem IsPairwiseAmbidextrous.renormalizedValue_eq_of_differBy
    {D D' : drawingRow K [] ⟶ drawingRow K []} {a b : List (L × Bool)}
    {g g' : drawingRow K a ⟶ drawingRow K b} (hD : DifferBy K D D' g g')
    (hg : (denote K).map g = (denote K).map g')
    (h₁ : HasColoredRow A g → IsColoredRow obj A a ∨ IsColoredRow obj A b)
    (h₂ : HasColoredRow A g' → IsColoredRow obj A a ∨ IsColoredRow obj A b)
    (hs : ¬HasColoredRow (IsUnstable A d) D) :
    h.renormalizedValue D = h.renormalizedValue D' := by
  obtain ⟨p, q, pre, post, rfl, rfl⟩ := hD
  change ¬HasColoredRow _ (pre ≫ amongStrands p q g ≫ post) at hs
  change h.renormalizedValue (pre ≫ amongStrands p q g ≫ post) =
    h.renormalizedValue (pre ≫ amongStrands p q g' ≫ post)
  have hm := denote_map_amongStrands_congr p q hg
  by_cases hc : HasColoredRow A pre ∨ HasColoredRow A post
  · obtain ⟨r, f₁, f₂, rfl, hr⟩ | ⟨r, f₁, f₂, rfl, hr⟩ := hc
    · have hP := h.isPresented_of_eq_comp hr hs (Category.assoc _ _ _)
      rw [h.renormalizedValue_eq hr hP f₁ _ (Category.assoc _ _ _),
        h.renormalizedValue_eq hr hP f₁ _ (Category.assoc _ _ _)]
      refine h.cutTrace_eq_of_slide hP hP (𝟙 _) ?_ (by rw [Category.comp_id])
      simp only [Category.id_comp, Functor.map_comp, hm]
    · have hP := h.isPresented_of_eq_comp hr hs (pre := pre ≫ amongStrands p q g ≫ f₁)
        (post := f₂) (by simp only [Category.assoc])
      rw [h.renormalizedValue_eq hr hP (pre ≫ amongStrands p q g ≫ f₁) f₂
          (by simp only [Category.assoc]),
        h.renormalizedValue_eq hr hP (pre ≫ amongStrands p q g' ≫ f₁) f₂
          (by simp only [Category.assoc])]
      refine h.cutTrace_eq_of_slide hP hP (𝟙 _) (by rw [Category.id_comp]) ?_
      simp only [Category.comp_id, Functor.map_comp, hm]
  · rw [h.renormalizedValue_eq_zero (mt (hasColoredRow_amongStrands_comp p q g h₁ pre post).1 hc),
      h.renormalizedValue_eq_zero (mt (hasColoredRow_amongStrands_comp p q g' h₂ pre post).1 hc)]

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- The coloured rows of two parts side by side, in either order of heights. -/
theorem hasColoredRow_exchange {a a' c c' : List (L × Bool)}
    (g : drawingRow K a ⟶ drawingRow K a') (e : drawingRow K c ⟶ drawingRow K c') :
    (HasColoredRow A (withRight c g ≫ withLeft a' e) ↔ HasColoredRow A g ∨ HasColoredRow A e) ∧
      (HasColoredRow A (withLeft a e ≫ withRight c' g) ↔
        HasColoredRow A g ∨ HasColoredRow A e) := by
  constructor <;> rw [hasColoredRow_comp, hasColoredRow_withRight, hasColoredRow_withLeft]
  · have hc : IsColoredRow obj A c → HasColoredRow A e := fun hc => hasColoredRow_of_left hc e
    have ha : IsColoredRow obj A a' → HasColoredRow A g := fun ha => hasColoredRow_of_right ha g
    tauto
  · have hc : IsColoredRow obj A c' → HasColoredRow A e := fun hc => hasColoredRow_of_right hc e
    have ha : IsColoredRow obj A a → HasColoredRow A g := fun ha => hasColoredRow_of_left ha g
    tauto

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- The exchange of heights does not change whether a drawing has a coloured row. -/
theorem hasColoredRow_iff_of_exchange {D D' : drawingRow K [] ⟶ drawingRow K []}
    {a a' c c' : List (L × Bool)}
    (g : drawingRow K a ⟶ drawingRow K a') (e : drawingRow K c ⟶ drawingRow K c')
    (hD : DifferBy K D D' (a := a ++ c) (b := a' ++ c')
      ((rightStrands c).map g ≫ (leftStrands a').map e)
      ((leftStrands a).map e ≫ (rightStrands c').map g)) :
    HasColoredRow A D ↔ HasColoredRow A D' := by
  obtain ⟨p, q, pre, post, rfl, rfl⟩ := hD
  change HasColoredRow A (pre ≫ amongStrands p q (withRight c g ≫ withLeft a' e) ≫ post) ↔
    HasColoredRow A (pre ≫ amongStrands p q (withLeft a e ≫ withRight c' g) ≫ post)
  simp only [hasColoredRow_comp pre, hasColoredRow_comp (amongStrands p q _),
    hasColoredRow_amongStrands, (hasColoredRow_exchange g e).1, (hasColoredRow_exchange g e).2]

/-- The exchange of the heights of two parts of a stable drawing. -/
theorem IsPairwiseAmbidextrous.renormalizedValue_eq_of_exchange
    {D D' : drawingRow K [] ⟶ drawingRow K []} {a a' c c' : List (L × Bool)}
    (g : drawingRow K a ⟶ drawingRow K a') (e : drawingRow K c ⟶ drawingRow K c')
    (hD : DifferBy K D D' (a := a ++ c) (b := a' ++ c')
      ((rightStrands c).map g ≫ (leftStrands a').map e)
      ((leftStrands a).map e ≫ (rightStrands c').map g))
    (hs : ¬HasColoredRow (IsUnstable A d) D) :
    h.renormalizedValue D = h.renormalizedValue D' := by
  by_cases hge : HasColoredRow A g ∨ HasColoredRow A e
  swap
  · exact h.renormalizedValue_eq_of_differBy hD (denote_map_exchange g e)
      (fun h' => absurd ((hasColoredRow_exchange g e).1.1 h') hge)
      (fun h' => absurd ((hasColoredRow_exchange g e).2.1 h') hge) hs
  have hs' := mt (hasColoredRow_iff_of_exchange g e hD).2 hs
  obtain ⟨p, q, pre, post, rfl, rfl⟩ := hD
  change ¬HasColoredRow _
    (pre ≫ amongStrands p q (withRight c g ≫ withLeft a' e) ≫ post) at hs
  change ¬HasColoredRow _
    (pre ≫ amongStrands p q (withLeft a e ≫ withRight c' g) ≫ post) at hs'
  change h.renormalizedValue (pre ≫ amongStrands p q (withRight c g ≫ withLeft a' e) ≫ post) =
    h.renormalizedValue (pre ≫ amongStrands p q (withLeft a e ≫ withRight c' g) ≫ post)
  obtain ⟨r, f₁, f₂, rfl, hr⟩ | ⟨r, f₁, f₂, rfl, hr⟩ := hge
  · have hrow : ∀ s : List (L × Bool), IsColoredRow obj A (p ++ ((r ++ s) ++ q)) := fun s =>
      isColoredRow_append.2 (.inr (isColoredRow_append.2 (.inl (isColoredRow_append.2 (.inl hr)))))
    have e₁ : pre ≫ amongStrands p q (withRight c (f₁ ≫ f₂) ≫ withLeft a' e) ≫ post =
        (pre ≫ amongStrands p q (withRight c f₁)) ≫
          (amongStrands p q (withRight c f₂) ≫ amongStrands p q (withLeft a' e)) ≫ post := by
      simp only [withRight_comp, amongStrands_comp, Category.assoc]
    have e₂ : pre ≫ amongStrands p q (withLeft a e ≫ withRight c' (f₁ ≫ f₂)) ≫ post =
        (pre ≫ amongStrands p q (withLeft a e) ≫ amongStrands p q (withRight c' f₁)) ≫
          amongStrands p q (withRight c' f₂) ≫ post := by
      simp only [withRight_comp, amongStrands_comp, Category.assoc]
    rw [h.renormalizedValue_eq (hrow c) (h.isPresented_of_eq_comp (hrow c) hs e₁) _ _ e₁,
      h.renormalizedValue_eq (hrow c') (h.isPresented_of_eq_comp (hrow c') hs' e₂) _ _ e₂]
    refine h.cutTrace_eq_of_slide _ _ (amongStrands p q (withLeft r e)) ?_ ?_
    · rw [← Category.assoc, Functor.map_comp, denote_map_exchange_amongStrands,
        ← Functor.map_comp]
    · rw [Category.assoc, Functor.map_comp, denote_map_exchange_amongStrands, ← Functor.map_comp]
  · have hrow : ∀ s : List (L × Bool), IsColoredRow obj A (p ++ ((s ++ r) ++ q)) := fun s =>
      isColoredRow_append.2 (.inr (isColoredRow_append.2 (.inl (isColoredRow_append.2 (.inr hr)))))
    have e₁ : pre ≫ amongStrands p q (withRight c g ≫ withLeft a' (f₁ ≫ f₂)) ≫ post =
        (pre ≫ amongStrands p q (withRight c g) ≫ amongStrands p q (withLeft a' f₁)) ≫
          amongStrands p q (withLeft a' f₂) ≫ post := by
      simp only [withLeft_comp, amongStrands_comp, Category.assoc]
    have e₂ : pre ≫ amongStrands p q (withLeft a (f₁ ≫ f₂) ≫ withRight c' g) ≫ post =
        (pre ≫ amongStrands p q (withLeft a f₁)) ≫
          (amongStrands p q (withLeft a f₂) ≫ amongStrands p q (withRight c' g)) ≫ post := by
      simp only [withLeft_comp, amongStrands_comp, Category.assoc]
    rw [h.renormalizedValue_eq (hrow a') (h.isPresented_of_eq_comp (hrow a') hs e₁) _ _ e₁,
      h.renormalizedValue_eq (hrow a) (h.isPresented_of_eq_comp (hrow a) hs' e₂) _ _ e₂]
    refine (h.cutTrace_eq_of_slide _ _ (amongStrands p q (withRight r g)) ?_ ?_).symm
    · rw [← Category.assoc, Functor.map_comp, ← denote_map_exchange_amongStrands,
        ← Functor.map_comp]
    · rw [Category.assoc, Functor.map_comp, ← denote_map_exchange_amongStrands, ← Functor.map_comp]

end ModifiedTrace
