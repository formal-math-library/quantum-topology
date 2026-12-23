import Canon.Lemmas.StringNet.LabelSlide
import Canon.Lemmas.StringNet.UnitLabel

/-!
# Morphisms on the sides of faces

Pairs of morphisms between two labels act on the strands across the sides of a face, one pair on
every side.  The pairing of the two orientations of the face and the evaluation of graphs on the
sphere see only the composites of the morphisms on a strand.

## Main definitions

* `StringNet.actWord`: the action on the word of a face.

## Main results

* `StringNet.faceDuality_actWord`: the action on one factor of the pairing is an action on the
  other.
* `StringNet.graphEvaluation_actWord`: morphisms slide along the strands of a graph on the sphere.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Word

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) {X Y Z : E → C}

/-- Pairs of morphisms between two labels of the edges, one pair for every dart, act on the word of
a face. -/
noncomputable def actWord (α : D → ∀ e, X e ⟶ Y e) (γ : D → ∀ e, Y e ⟶ X e) (f : F) :
    boundaryWord M o base X f ⟶ boundaryWord M o base Y f :=
  listMap (fun d => signedMap (o.1 d) (α d (M.edge d)) (γ d (M.edge d))) (walk M (base f))

/-- Actions on a word compose. -/
theorem actWord_comp (α : D → ∀ e, X e ⟶ Y e) (γ : D → ∀ e, Y e ⟶ X e) (α' : D → ∀ e, Y e ⟶ Z e)
    (γ' : D → ∀ e, Z e ⟶ Y e) (f : F) :
    actWord M o base α γ f ≫ actWord M o base α' γ' f =
      actWord M o base (fun d e => α d e ≫ α' d e) (fun d e => γ' d e ≫ γ d e) f :=
  (listMap_comp _ _ _).symm.trans
    (congrArg (fun g => listMap g (walk M (base f))) (funext fun _ => signedMap_comp _ _ _ _ _))

/-- Identities act trivially on a word. -/
theorem actWord_id (f : F) :
    actWord M o base (fun _ e => 𝟙 (X e)) (fun _ e => 𝟙 (X e)) f = 𝟙 _ :=
  (congrArg (fun g => listMap g (walk M (base f))) (funext fun _ => signedMap_id _ _)).trans
    (listMap_id (o := leg M o X) (walk M (base f)))

end Word

variable [PivotalCategoryB C]

/-- A morphism on one side of a cap acts on the other side. -/
theorem signedMap_evaluation_left : ∀ (b : Bool) {X Y : C} (β : X ⟶ Y) (γ : Y ⟶ X),
    (𝟙 (signed (!b) Y) ⊗ₘ signedMap b β γ) ≫ (signedDuality b Y).evaluation =
      (signedMap (!b) γ β ⊗ₘ 𝟙 (signed b X)) ≫ (signedDuality b X).evaluation
  | true, X, Y, β, _ => by
    change (𝟙 (Yᘁ : C) ⊗ₘ β) ≫ ε_ Y (Yᘁ : C) = (βᘁ ⊗ₘ 𝟙 X) ≫ ε_ X (Xᘁ : C)
    rw [id_tensorHom, tensorHom_id, rightAdjointMate_comp_evaluation]
  | false, X, Y, _, γ => by
    change (𝟙 Y ⊗ₘ γᘁ) ≫ pivotalEvaluation Y = (γ ⊗ₘ 𝟙 (Xᘁ : C)) ≫ pivotalEvaluation X
    rw [id_tensorHom, tensorHom_id, whiskerRight_comp_pivotalEvaluation']

section Face

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) {X Y : E → C}

/-- The evaluation of a face after morphisms of the letters depends only on the caps of the
letters. -/
theorem wordDuality_evaluation_congr {a a' : D → C} (s : ∀ d, a d ⟶ leg M o Y d)
    (s' : ∀ d, a' d ⟶ leg M.mirror (mirrorOrientation M o) Y d) (r : ∀ d, a d ⟶ leg M o X d)
    (r' : ∀ d, a' d ⟶ leg M.mirror (mirrorOrientation M o) X d)
    (h : ∀ d, (s' (M.flip d) ⊗ₘ s d) ≫ (legDuality M o Y d).evaluation =
      (r' (M.flip d) ⊗ₘ r d) ≫ (legDuality M o X d).evaluation) (f : F) :
    (listMap s' (walk M.mirror ((mirrorBase M base).1 f)) ⊗ₘ listMap s (walk M (base.1 f))) ≫
        (wordDuality M o Y base f).evaluation =
      (listMap r' (walk M.mirror ((mirrorBase M base).1 f)) ⊗ₘ listMap r (walk M (base.1 f))) ≫
        (wordDuality M o X base f).evaluation := by
  have hw : walk M.mirror ((mirrorBase M base).1 f) = (walk M (base.1 f)).reverse.map M.flip :=
    walk_mirror_rot M (M' := M.mirror) rfl rfl _
  have key : ∀ {T T' A : C} (h : T = T') (ε : T' ⊗ A ⟶ 𝟙_ C),
      HEq ((eqToIso h).hom ▷ A ≫ ε) ε := by
    rintro T T' A rfl ε
    simp
  have hcomp : ∀ {A B A' B' R W : C} (_ : A = A') (_ : B = B') {p : A ⟶ B} {p' : A' ⟶ B'}
      (_ : HEq p p') (c : R ⟶ W) {ε : B ⊗ W ⟶ 𝟙_ C} {ε' : B' ⊗ W ⟶ 𝟙_ C} (_ : HEq ε ε'),
      HEq ((p ⊗ₘ c) ≫ ε) ((p' ⊗ₘ c) ≫ ε') := by
    rintro A B _ _ R W rfl rfl p p' hp c ε ε' hε
    rw [eq_of_heq hp, eq_of_heq hε]
  have hA : listObj a' (walk M.mirror ((mirrorBase M base).1 f)) =
      listObj (fun d => a' (M.flip d)) (walk M (base.1 f)).reverse := by
    rw [hw, listObj_map]
  have hm : ∀ {Z : E → C} (q : ∀ d, a' d ⟶ leg M.mirror (mirrorOrientation M o) Z d),
      HEq (listMap q (walk M.mirror ((mirrorBase M base).1 f)))
        (listMap (fun d => q (M.flip d)) (walk M (base.1 f)).reverse) := fun q =>
    (congr_arg_heq (listMap q) hw).trans (heq_listMap_map M.flip q _)
  refine eq_of_heq ((hcomp hA (boundaryWord_mirror M o Y base f) (hm s') _
    (key (boundaryWord_mirror M o Y base f) _)).trans (HEq.trans ?_
      (hcomp hA (boundaryWord_mirror M o X base f) (hm r') _
        (key (boundaryWord_mirror M o X base f) _)).symm))
  exact heq_of_eq (listMap_wordEval_congr s (fun d => s' (M.flip d)) r (fun d => r' (M.flip d)) h _)

/-- Morphisms on the sides of a face act on the other factor of its evaluation. -/
theorem actWord_wordDuality_evaluation (α : D → ∀ e, X e ⟶ Y e) (γ : D → ∀ e, Y e ⟶ X e) (f : F) :
    (𝟙 _ ⊗ₘ actWord M o base.1 α γ f) ≫ (wordDuality M o Y base f).evaluation =
      (actWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 (fun d => γ (M.flip d))
        (fun d => α (M.flip d)) f ⊗ₘ 𝟙 _) ≫ (wordDuality M o X base f).evaluation := by
  have h := wordDuality_evaluation_congr M o base (X := X) (Y := Y)
    (fun d => signedMap (o.1 d) (α d (M.edge d)) (γ d (M.edge d)))
    (fun d => 𝟙 (leg M.mirror (mirrorOrientation M o) Y d)) (fun d => 𝟙 (leg M o X d))
    (fun d => signedMap (o.1 d) (γ (M.flip d) (M.mirror.edge d)) (α (M.flip d) (M.mirror.edge d)))
    (fun d => ?_) f
  · rw [listMap_id, listMap_id] at h
    exact h
  · have key : ∀ {b b' : Bool} (hb : b' = !b) {e e' : E} (he : e' = e) (p : ∀ e, X e ⟶ Y e)
        (q : ∀ e, Y e ⟶ X e),
        (𝟙 (signed b' (Y e')) ⊗ₘ signedMap b (p e) (q e)) ≫
            (eqToIso (congrArg₂ signed hb (congrArg Y he))).hom ▷ signed b (Y e) ≫
              (signedDuality b (Y e)).evaluation =
          (signedMap b' (q e') (p e') ⊗ₘ 𝟙 (signed b (X e))) ≫
            (eqToIso (congrArg₂ signed hb (congrArg X he))).hom ▷ signed b (X e) ≫
              (signedDuality b (X e)).evaluation := by
      rintro b _ rfl e _ rfl p q
      simp only [eqToIso_refl, Iso.refl_hom, id_whiskerRight, Category.id_comp]
      exact signedMap_evaluation_left b _ _
    rw [M.flip_flip]
    exact key (o.2 d) (M.edge_flip_eq d) (α d) (γ d)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [IsFusion k C]

/-- The action on one factor of the pairing of the two orientations of a face is an action on the
other. -/
theorem faceDuality_actWord (α : D → ∀ e, X e ⟶ Y e) (γ : D → ∀ e, Y e ⟶ X e) (f : F)
    (χ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 Y f)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    faceDuality M o k Y base f χ (ψ ≫ actWord M o base.1 α γ f) =
      faceDuality M o k X base f (χ ≫ actWord M.mirror (mirrorOrientation M o)
        (mirrorBase M base).1 (fun d => γ (M.flip d)) (fun d => α (M.flip d)) f) ψ := by
  refine smul_id_injective k
    (id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C))) ?_
  change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
  have h := actWord_wordDuality_evaluation M o base α γ f
  have key : ∀ {A B A' B' : C} (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B) (p : A ⟶ A') (q : B ⟶ B')
      (ε : A' ⊗ B' ⟶ 𝟙_ C), (a ⊗ₘ b) ≫ (p ⊗ₘ q) ≫ ε = (a ≫ p ⊗ₘ b ≫ q) ≫ ε := fun a b p q ε => by
    rw [tensorHom_comp_tensorHom_assoc]
  rw [← faceDuality_spec, ← faceDuality_spec]
  refine congrArg _ ?_
  have h₁ := key χ ψ (𝟙 _) (actWord M o base.1 α γ f) (wordDuality M o Y base f).evaluation
  have h₂ := key χ ψ (actWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1
    (fun d => γ (M.flip d)) (fun d => α (M.flip d)) f) (𝟙 _) (wordDuality M o X base f).evaluation
  rw [Category.comp_id] at h₁ h₂
  rw [← h₁, ← h₂, h]

omit [IsFusion k C] in
/-- **Morphisms slide along the strands of a coloured graph.**  The morphisms that act at the two
ends of a strand matter only through their composites. -/
theorem mk_actWord [MonoidalPreadditive C] [MonoidalLinear k C] (base : F → D) {Z : E → C}
    (g : ∀ e, Y e ⟶ Z e) {α : D → ∀ e, X e ⟶ Y e} {γ : D → ∀ e, Y e ⟶ X e}
    {α' : D → ∀ e, X e ⟶ Z e} {γ' : D → ∀ e, Z e ⟶ X e}
    (hα : ∀ d, o.1 d = true → α d (M.edge d) ≫ g (M.edge d) = α' d (M.edge d))
    (hγ : ∀ d, o.1 d = false → g (M.edge d) ≫ γ' d (M.edge d) = γ d (M.edge d))
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) :
    mk k M o base Y (fun f => ψ f ≫ actWord M o base α γ f) =
      mk k M o base Z fun f => ψ f ≫ actWord M o base α' γ' f := by
  let aux : ∀ (b : Bool) {X Y Z : C} (_ : X ⟶ Y) (_ : Z ⟶ X), signed b X ⟶ mixed b Y Z :=
    fun b {X Y Z} p q => match b with
    | true => p
    | false => rightAdjointMate q
  let t : ∀ d, leg M o X d ⟶ mixed (o.1 d) (Y (M.edge d)) (Z (M.edge d)) := fun d =>
    aux (o.1 d) (α d (M.edge d)) (γ' d (M.edge d))
  have h := mk_slide (k := k) (M := M) (o := o) (base := base) g
    (fun f => ψ f ≫ listMap t (walk M (base f)))
  have hs : ∀ d, t d ≫ toSource (o.1 d) (g (M.edge d)) =
      signedMap (o.1 d) (α d (M.edge d)) (γ d (M.edge d)) := fun d => by
    have h := hγ d
    simp only [t, aux, leg]
    cases hd : o.1 d
    · exact comp_rightAdjointMate.symm.trans (congrArg _ (h hd))
    · exact Category.comp_id _
  have ht : ∀ d, t d ≫ toTarget (o.1 d) (g (M.edge d)) =
      signedMap (o.1 d) (α' d (M.edge d)) (γ' d (M.edge d)) := fun d => by
    have h := hα d
    simp only [t, aux, leg]
    cases hd : o.1 d
    · exact Category.comp_id _
    · exact h hd
  simp only [Category.assoc, ← listMap_comp, hs, ht] at h
  exact h

end Face

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type} [Finite D] (M : CombinatorialMapB D V E F)

/-- **Morphisms slide along the strands of a graph on the sphere.**  Morphisms that act at the ends
of the strands matter only through their composites on every strand. -/
theorem graphEvaluation_actWord (hM : M.HasGenus 0) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) {X Y Z : E → C} {α : D → ∀ e, X e ⟶ Y e}
    {γ : D → ∀ e, Y e ⟶ X e} {α' : D → ∀ e, X e ⟶ Z e} {γ' : D → ∀ e, Z e ⟶ X e}
    (h : ∀ d, α d (M.edge d) ≫ γ (M.flip d) (M.edge d) =
      α' d (M.edge d) ≫ γ' (M.flip d) (M.edge d))
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    graphEvaluation k M hM o base Y (fun f => ψ f ≫ actWord M o base.1 α γ f) =
      graphEvaluation k M hM o base Z fun f => ψ f ≫ actWord M o base.1 α' γ' f := by
  have hd : ∀ e, ∃ d, M.edge d = e ∧ o.1 d = false := fun e => by
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    cases hd : o.1 d
    · exact ⟨d, rfl, hd⟩
    · exact ⟨M.flip d, M.edge_flip_eq d, by rw [o.2, hd]; rfl⟩
  choose n hn hno using hd
  have hn' : ∀ d, o.1 d = false → n (M.edge d) = d := fun d hd => by
    obtain h | h := (M.edge_eq_iff _ _).1 (hn (M.edge d)).symm
    · exact h
    · have := hno (M.edge d)
      rw [h, o.2, hd] at this
      cases this
  have hn'' : ∀ d, o.1 d = true → n (M.edge d) = M.flip d := fun d hd => by
    rw [← M.edge_flip_eq d]
    exact hn' _ (by rw [o.2, hd]; rfl)
  have key : ∀ {W : E → C} (α : D → ∀ e, X e ⟶ W e) (γ : D → ∀ e, W e ⟶ X e),
      graphEvaluation k M hM o base W (fun f => ψ f ≫ actWord M o base.1 α γ f) =
        graphEvaluation k M hM o base X fun f => ψ f ≫ actWord M o base.1
          (fun d e => α d e ≫ γ (M.flip d) e) (fun _ _ => 𝟙 _) f := fun α γ =>
    congrArg (fun z => sphereEvaluation k M hM o base (toClosed k C M o base.1 z))
      (mk_actWord M o k base.1 (fun e => γ (n e) e) (fun d hd => by rw [hn'' d hd])
        (fun d hd => by rw [hn' d hd, Category.comp_id]) ψ)
  refine (key α γ).trans (Eq.trans (congrArg _ (funext fun f => congrArg _ ?_)) (key α' γ').symm)
  exact congrArg (fun g => listMap g (walk M (base.1 f)))
    (funext fun d => congrArg (signedMap (o.1 d) · _) (h d))

end StringNet
