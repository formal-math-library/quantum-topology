/-
Based data of an extension with central structure.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyBased
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyModel
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyUnit
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Swap

/-!
# Based data of an extension with central structure

The components of an extension with central structure, the trivial one being replaced by the unit
frame, and their products give based data of the Picard 2-group on the one-object groupoid.

* `TensorCat.ModuleGluingData.isPicardBased_toNerveData`: when the data are based.
* `TensorCat.GradedExtension.CentralStructure.exists_based_modelIn`: based data with a model in
  the extension.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory SemisimpleModuleCat Published5

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]

namespace SemisimpleModuleCat

variable {M N P M' N' P' : SemisimpleModuleCat k C}

theorem swapComposite_heq {c : FinBimodCat.Composite M.revBimod N.revBimod P.revBimod}
    {c' : FinBimodCat.Composite M'.revBimod N'.revBimod P'.revBimod} (hM : M = M') (hN : N = N')
    (hP : P = P') (h : HEq c c') :
    HEq (@swapComposite k _ C (reverseBraiding C.carrier) M N P c)
      (@swapComposite k _ C (reverseBraiding C.carrier) M' N' P' c') := by
  subst hM hN hP
  obtain rfl := eq_of_heq h
  rfl

variable {M₁ M₂ M₃ M₁₂ M₂₃ X M₁' M₂' M₃' M₁₂' M₂₃' X' : SemisimpleModuleCat k C}
  {cP : FinBimodCat.Composite M₁.revBimod M₂.revBimod M₁₂.revBimod}
  {cX : FinBimodCat.Composite M₁₂.revBimod M₃.revBimod X.revBimod}
  {cQ : FinBimodCat.Composite M₂.revBimod M₃.revBimod M₂₃.revBimod}
  {cY : FinBimodCat.Composite M₁.revBimod M₂₃.revBimod X.revBimod}
  {cP' : FinBimodCat.Composite M₁'.revBimod M₂'.revBimod M₁₂'.revBimod}
  {cX' : FinBimodCat.Composite M₁₂'.revBimod M₃'.revBimod X'.revBimod}
  {cQ' : FinBimodCat.Composite M₂'.revBimod M₃'.revBimod M₂₃'.revBimod}
  {cY' : FinBimodCat.Composite M₁'.revBimod M₂₃'.revBimod X'.revBimod}

theorem swapAssocIso_heq {a : BimodClass.AssocIso cP cX cQ cY}
    {a' : BimodClass.AssocIso cP' cX' cQ' cY'} (h₁ : M₁ = M₁') (h₂ : M₂ = M₂') (h₃ : M₃ = M₃')
    (h₁₂ : M₁₂ = M₁₂') (h₂₃ : M₂₃ = M₂₃') (hX : X = X') (kP : HEq cP cP') (kX : HEq cX cX')
    (kQ : HEq cQ cQ') (kY : HEq cY cY') (h : HEq a a') :
    HEq (@swapAssocIso k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _ _ _ _ a)
      (@swapAssocIso k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _ _ _ _ a') := by
  subst h₁ h₂ h₃ h₁₂ h₂₃ hX
  obtain rfl := eq_of_heq kP
  obtain rfl := eq_of_heq kX
  obtain rfl := eq_of_heq kQ
  obtain rfl := eq_of_heq kY
  obtain rfl := eq_of_heq h
  rfl

end SemisimpleModuleCat

variable {G : Type t} [Group G]

namespace ModuleGluingData

variable [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]

/-- Data that are constant in degree one give based data of the Picard 2-group. -/
theorem isPicardBased_toNerveData (D : ModuleGluingData C G) (h : D.module 1 = self C)
    (hc : HEq (D.product (one_mul 1)) (swapComposite (selfComposite (self C))))
    (ha : HEq (D.assoc (one_mul 1) (one_mul 1) (one_mul 1) (one_mul 1))
      (swapAssocIso (selfAssocIso C))) :
    (toNerveData D).IsPicardBased (SingleObj.star G) :=
  BimodClass.NerveData.isPicardBased_of (Subtype.ext h) (swapComposite_heq h h h hc)
    (swapAssocIso_heq h h h h h h hc hc hc hc ha)

end ModuleGluingData

namespace GradedExtension

variable {E : GradedExtension C G}

/-- A comparison of lifts to components, for the functors into the extension. -/
def Comparison.ofComponentLift {M N Q : FinBimodCat k C C} {c : FinBimodCat.Composite M N Q}
    {a : M ⟶ E.toBimod} {b : N ⟶ E.toBimod} {q : Q ⟶ E.toBimod} {g₁ g₂ g : G}
    {ha : ∀ u, E.grading.component g₁ ((intoTotal a).obj u)}
    {hb : ∀ v, E.grading.component g₂ ((intoTotal b).obj v)}
    {hq : ∀ x, E.grading.component g ((intoTotal q).obj x)}
    (K : Comparison c (GradedExtension.componentLift a ha ≫ E.componentIncl g₁)
      (GradedExtension.componentLift b hb ≫ E.componentIncl g₂)
      (GradedExtension.componentLift q hq ≫ E.componentIncl g)) : Comparison c a b q where
  iso := K.iso
  naturality_left := K.naturality_left
  naturality_right := K.naturality_right
  balancing u β v := by
    rw [← leftLineator_componentLift b hb, ← rightLineator_componentLift a ha]
    exact K.balancing u β v
  left d u v := by
    rw [← leftLineator_componentLift q hq, ← leftLineator_componentLift a ha]
    exact K.left d u v
  right u v d := by
    rw [← rightLineator_componentLift q hq, ← rightLineator_componentLift b hb]
    exact K.right u v d

namespace CentralStructure

section Pieces

variable [IsSemisimple C.carrier] (κ : E.CentralStructure)

/-- An invertible module category with a fully faithful frame. -/
structure Piece where
  /-- The module category. -/
  obj : SemisimpleModuleCat k C
  /-- Its frame. -/
  comp : obj.revBimod ⟶ E.toBimod
  /-- It is invertible. -/
  isInvertible : @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ obj
  /-- The frame is full. -/
  full : (intoTotal comp).Full
  /-- The frame is faithful. -/
  faithful : (intoTotal comp).Faithful
  /-- It is a frame. -/
  isFrame : κ.IsFrame comp

variable {κ}

/-- A composite of three pieces with a comparison. -/
abbrev Piece.Link (P Q R : κ.Piece) :=
  (c : FinBimodCat.Composite P.obj.revBimod Q.obj.revBimod R.obj.revBimod) ×
    Comparison c P.comp Q.comp R.comp

/-- The associativity isomorphism of four links. -/
abbrev Piece.assoc {P Q S PQ QS X : κ.Piece} (a : Piece.Link P Q PQ) (b : Piece.Link PQ S X)
    (c : Piece.Link Q S QS) (d : Piece.Link P QS X) :=
  haveI := X.full
  haveI := X.faithful
  Comparison.assocIso a.2 b.2 c.2 d.2

variable (κ)

theorem Piece.assoc_heq_of_unit {hinv : @SemisimpleModuleCat.IsInvertible k _ C
      (reverseBraiding C.carrier) _ (self C)} {P Q S PQ QS X : κ.Piece}
    {a : Piece.Link P Q PQ} {b : Piece.Link PQ S X} {c : Piece.Link Q S QS}
    {d : Piece.Link P QS X}
    (h : ∀ Y ∈ [P, Q, S, PQ, QS, X],
      Y = ⟨self C, κ.unitFrame, hinv, inferInstance, inferInstance, κ.isFrame_unitFrame⟩)
    (ha : HEq a (⟨_, κ.unitComparison⟩ : Piece.Link (κ := κ)
      ⟨self C, κ.unitFrame, hinv, inferInstance, inferInstance, κ.isFrame_unitFrame⟩
      ⟨self C, κ.unitFrame, hinv, inferInstance, inferInstance, κ.isFrame_unitFrame⟩
      ⟨self C, κ.unitFrame, hinv, inferInstance, inferInstance, κ.isFrame_unitFrame⟩))
    (hb : HEq b a) (hc : HEq c a) (hd : HEq d a) :
    HEq (Piece.assoc a b c d) (swapAssocIso (selfAssocIso C)) := by
  obtain rfl := h P (by simp)
  obtain rfl := h Q (by simp)
  obtain rfl := h S (by simp)
  obtain rfl := h PQ (by simp)
  obtain rfl := h QS (by simp)
  obtain rfl := h X (by simp)
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hd
  exact heq_of_eq κ.assocIso_unitComparison

end Pieces

variable (κ : E.CentralStructure) [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]

/-- An extension with central structure has a model of based data. -/
theorem exists_based_modelIn :
    ∃ D : (picardTwoGroup k C).NerveData (SingleObj G), D.IsPicardBased (SingleObj.star G) ∧
      Nonempty ((ModuleGluingData.ofNerveData D).ModelIn κ) := by
  classical
  let U : κ.Piece := ⟨self C, κ.unitFrame, @isInvertible_self k _ C (reverseBraiding C.carrier) _,
    inferInstance, inferInstance, κ.isFrame_unitFrame⟩
  have hU : ∀ x, E.grading.component 1 x ↔ (intoTotal κ.unitFrame).essImage x := fun x =>
    componentFunctor_essImage E.ιBimod E.ι_isEquivalence x
  let Q : ∀ g, {P : κ.Piece // ∀ x, E.grading.component g x ↔ (intoTotal P.comp).essImage x} :=
    fun g => if h : g = 1 then ⟨U, h ▸ hU⟩ else
      ⟨⟨E.componentModule g, κ.comp g, κ.isInvertible_componentModule g, inferInstance,
        inferInstance, κ.isFrame_comp g⟩, κ.comp_essImage g⟩
  have hQ : ∀ {g}, g = 1 → (Q g).1 = U := fun h => congrArg Subtype.val (dif_pos h)
  let P := fun g => (Q g).1
  have hmem : ∀ g u, E.grading.component g ((intoTotal (P g).comp).obj u) := fun g u =>
    ((Q g).2 _).2 ⟨u, ⟨Iso.refl _⟩⟩
  have hex : ∀ {g h m : G} (_ : g * h = m), ∃ l : Piece.Link (P g) (P h) (P m),
      g = 1 → h = 1 → HEq l (⟨_, κ.unitComparison⟩ : Piece.Link U U U) := by
    intro g h m p
    by_cases hgh : g = 1 ∧ h = 1
    · have hm : m = 1 := by rw [← p, hgh.1, hgh.2, one_mul]
      rw [show P g = U from hQ hgh.1, show P h = U from hQ hgh.2, show P m = U from hQ hm]
      exact ⟨⟨_, κ.unitComparison⟩, fun _ _ => HEq.rfl⟩
    · have he : ∀ g, (componentLift (P g).comp (hmem g)).toFunctor.IsEquivalence := fun g =>
        haveI := (P g).full
        haveI := (P g).faithful
        isEquivalence_componentLift _ _ fun x => ((Q g).2 x).1
      obtain ⟨c, ⟨K⟩⟩ := exists_composite_comparison p _ (he g) _ (he h) _ (he m)
      exact ⟨⟨c, K.ofComponentLift⟩, fun hg hh => absurd ⟨hg, hh⟩ hgh⟩
  choose L hL using @hex
  let D : ModuleGluingData C G :=
    { module := fun g => (P g).obj
      isInvertible := fun g => (P g).isInvertible
      product := fun e => (L e).1
      product_isModuleComposite := fun {g h m} e =>
        haveI := (P m).faithful
        isModuleComposite_of_comparison (P g).isFrame (P h).isFrame (P m).isFrame (L e).2
      assoc := fun p q p' q' => Piece.assoc (L p) (L p') (L q) (L q')
      pentagon := fun {g h l n gh hl ln ghl hln m} p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ a b c d =>
        haveI := (P gh).full; haveI := (P gh).faithful
        haveI := (P ghl).full; haveI := (P ghl).faithful
        haveI := (P hln).full; haveI := (P hln).faithful
        haveI := (P m).full; haveI := (P m).faithful
        Comparison.assocIso_pentagon (L p₁).2 (L p₂).2 (L p₃).2 (L p₄).2 (L p₅).2 (L p₆).2
          (L p₇).2 (L p₈).2 (L p₉).2 (L p₁₀).2 a b c d }
  have m : D.ModelIn κ :=
    { comp := fun g => (P g).comp
      comp_full := fun g => (P g).full
      comp_faithful := fun g => (P g).faithful
      comp_essImage := fun g => (Q g).2
      isFrame := fun g => (P g).isFrame
      comparison := fun e => (L e).2
      assocMap_eq := fun _ _ _ _ _ _ _ => rfl }
  refine ⟨D.toNerveData, ?_, ⟨m⟩⟩
  have h1 : P 1 = U := hQ rfl
  have hl := hL (one_mul (1 : G)) rfl rfl
  refine ModuleGluingData.isPicardBased_toNerveData D (congrArg Piece.obj h1) ?_ ?_
  · change HEq (L (one_mul (1 : G))).1 _
    revert hl
    generalize L (one_mul (1 : G)) = l
    revert l
    rw [h1]
    rintro l hl
    exact heq_of_eq (congrArg Sigma.fst (eq_of_heq hl))
  · refine Piece.assoc_heq_of_unit κ (hinv := U.isInvertible) ?_ hl HEq.rfl HEq.rfl HEq.rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro Y (h | h | h | h | h | h) <;> exact h.trans h1

end CentralStructure

end GradedExtension

end TensorCat

end
