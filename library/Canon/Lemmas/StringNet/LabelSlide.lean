import Canon.Lemmas.StringNet.LabelNatural

/-!
# The pairing of the two orientations of a face is natural in the labels

A family of morphisms of the labels, not assumed invertible, acts on a mixed word of a face from
either side, as in the sliding relation of string nets. The pairing of the colours of the two
orientations of the face does not see on which side the morphisms act: the pairing is natural in
the labels.

## Main results

* `StringNet.listMap_wordEval_congr`: nested caps agree when the caps of every letter agree.
* `StringNet.faceDuality_slide`: the duality of colours is natural in all morphisms of labels.
* `StringNet.eq_faceDuality`: the duality is the only map with the scalars of the evaluation.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [RightRigidCategory C] in
/-- Nested caps after morphisms of the letters agree when the cap of every letter does. -/
theorem listMap_wordEval_congr {L : Type t} {a a' g g' h h' : L → C}
    {p : ∀ x, ExactPairing (g x) (g' x)} {q : ∀ x, ExactPairing (h x) (h' x)}
    (s : ∀ x, a x ⟶ g x) (s' : ∀ x, a' x ⟶ g' x) (r : ∀ x, a x ⟶ h x) (r' : ∀ x, a' x ⟶ h' x)
    (hcap : ∀ x, (s' x ⊗ₘ s x) ≫ (p x).evaluation = (r' x ⊗ₘ r x) ≫ (q x).evaluation) :
    ∀ w : List L, (listMap s' w.reverse ⊗ₘ listMap s w) ≫ wordEval g g' p w =
      (listMap r' w.reverse ⊗ₘ listMap r w) ≫ wordEval h h' q w
  | [] => rfl
  | x :: w => by
    have key : ∀ {g g' : L → C} (p : ∀ x, ExactPairing (g x) (g' x)) (s : ∀ x, a x ⟶ g x)
        (s' : ∀ x, a' x ⟶ g' x),
        (listMap s' (x :: w).reverse ⊗ₘ listMap s (x :: w)) ≫ wordEval g g' p (x :: w) =
          (listObjReverseCons a' x w).hom ▷ (a x ⊗ listObj a w) ≫
            nestCap ((s' x ⊗ₘ s x) ≫ (p x).evaluation)
              ((listMap s' w.reverse ⊗ₘ listMap s w) ≫ wordEval g g' p w) := by
      intro g g' p s s'
      rw [wordEval_cons, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        listMap_reverseCons, Category.comp_id, listMap_cons, ← tensorHom_id]
      rw [← Category.id_comp (s x ⊗ₘ listMap s w), ← tensorHom_comp_tensorHom, Category.assoc,
        tensorHom_nestCap]
    rw [key p s s', key q r r', hcap, listMap_wordEval_congr s s' r r' hcap w]

variable [PivotalCategoryB C]

/-- The cap of a signed strand does not see from which side a morphism of its colour acts. -/
theorem toTarget_evaluation : ∀ (b : Bool) {X Y : C} (g : X ⟶ Y),
    (toTarget (!b) g ⊗ₘ toTarget b g) ≫ (signedDuality b Y).evaluation =
      (toSource (!b) g ⊗ₘ toSource b g) ≫ (signedDuality b X).evaluation
  | true, X, Y, g => by
    change (𝟙 _ ⊗ₘ g) ≫ ε_ Y (Yᘁ : C) = (gᘁ ⊗ₘ 𝟙 X) ≫ ε_ X (Xᘁ : C)
    rw [id_tensorHom, tensorHom_id, rightAdjointMate_comp_evaluation]
  | false, X, Y, g => by
    change (g ⊗ₘ 𝟙 _) ≫ pivotalEvaluation Y = (𝟙 X ⊗ₘ gᘁ) ≫ pivotalEvaluation X
    rw [tensorHom_id, id_tensorHom, whiskerRight_comp_pivotalEvaluation']

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- The evaluation of a face does not see from which side morphisms of the labels act on the
mixed words of the face and of the opposite face. -/
theorem toTarget_wordDuality_evaluation {X Y : E → C} (g : ∀ e, X e ⟶ Y e) (f : F) :
    (listMap (fun d => toTarget ((mirrorOrientation M o).1 d) (g (M.mirror.edge d)))
        (walk M.mirror ((mirrorBase M base).1 f)) ⊗ₘ
      listMap (fun d => toTarget (o.1 d) (g (M.edge d))) (walk M (base.1 f))) ≫
        (wordDuality M o Y base f).evaluation =
      (listMap (fun d => toSource ((mirrorOrientation M o).1 d) (g (M.mirror.edge d)))
          (walk M.mirror ((mirrorBase M base).1 f)) ⊗ₘ
        listMap (fun d => toSource (o.1 d) (g (M.edge d))) (walk M (base.1 f))) ≫
          (wordDuality M o X base f).evaluation := by
  have hg : ∀ Z : E → C, (fun d => leg M o Z (M.flip d)) =
      fun d => signed (!o.1 d) (Z (M.edge d)) := fun Z => funext fun d =>
    congrArg₂ signed (o.2 d) (congrArg Z (M.edge_flip_eq d))
  have key : ∀ {T T' A : C} (h : T = T') (ε : T' ⊗ A ⟶ 𝟙_ C),
      HEq ((eqToIso h).hom ▷ A ≫ ε) ε := by
    rintro T T' A rfl ε
    simp
  have hsd : ∀ {b : Bool} {Z : C} {T : C} (h : T = signed (!b) Z),
      HEq ((eqToIso h).hom ▷ signed b Z ≫ (signedDuality b Z).evaluation)
        (signedDuality b Z).evaluation := by
    rintro b Z T rfl
    simp
  have hε : ∀ Z : E → C, HEq (wordDuality M o Z base f).evaluation
      (wordEval (fun d => signed (o.1 d) (Z (M.edge d))) (fun d => signed (!o.1 d) (Z (M.edge d)))
        (fun d => signedDuality (o.1 d) (Z (M.edge d))) (walk M (base.1 f))) := fun Z => by
    refine (key (boundaryWord_mirror _ _ _ _ _) _).trans ?_
    have h := heq_wordEval_congr id (legDuality M o Z) rfl (hg Z)
      (p := fun d => signedDuality (o.1 d) (Z (M.edge d))) (fun d => hsd _) (walk M (base.1 f))
    rw [List.map_id] at h
    exact h
  have hl : walk M.mirror ((mirrorBase M base).1 f) = (walk M (base.1 f)).reverse.map M.flip :=
    walk_mirror_rot M (M' := M.mirror) rfl rfl _
  have hmix : (fun d => mixed ((mirrorOrientation M o).1 (M.flip d)) (X (M.mirror.edge (M.flip d)))
      (Y (M.mirror.edge (M.flip d)))) =
      fun d => mixed (!o.1 d) (X (M.edge d)) (Y (M.edge d)) := funext fun d => by
    change mixed (o.1 (M.flip d)) (X (M.edge (M.flip d))) (Y (M.edge (M.flip d))) = _
    rw [o.2, M.edge_flip_eq]
  have hm : ∀ (Z : E → C) (t : ∀ b : Bool, ∀ e : E, mixed b (X e) (Y e) ⟶ signed b (Z e)),
      HEq (listMap (fun d => t ((mirrorOrientation M o).1 d) (M.mirror.edge d))
          (walk M.mirror ((mirrorBase M base).1 f)))
        (listMap (fun d => t (!o.1 d) (M.edge d)) (walk M (base.1 f)).reverse) := by
    intro Z t
    refine (congr_arg_heq (listMap fun d => t ((mirrorOrientation M o).1 d) (M.mirror.edge d))
      hl).trans ?_
    refine (heq_listMap_map M.flip _ _).trans (heq_listMap_congr hmix (hg Z) (fun d => ?_) _)
    change HEq (t (o.1 (M.flip d)) (M.edge (M.flip d))) _
    rw [o.2, M.edge_flip_eq]
  have hB : ∀ Z : E → C,
      boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 Z f =
        listObj (fun d => signed (!o.1 d) (Z (M.edge d))) (walk M (base.1 f)).reverse :=
    fun Z => by rw [boundaryWord_mirror, hg]
  have hA : listObj (fun d => mixed ((mirrorOrientation M o).1 d) (X (M.mirror.edge d))
      (Y (M.mirror.edge d))) (walk M.mirror ((mirrorBase M base).1 f)) =
      listObj (fun d => mixed (!o.1 d) (X (M.edge d)) (Y (M.edge d)))
        (walk M (base.1 f)).reverse := by
    rw [hl, listObj_map, hmix]
  have hcomp : ∀ {A B A' B' R W : C} (_ : A = A') (_ : B = B') {a : A ⟶ B} {a' : A' ⟶ B'}
      (_ : HEq a a') (c : R ⟶ W) {ε : B ⊗ W ⟶ 𝟙_ C} {ε' : B' ⊗ W ⟶ 𝟙_ C} (_ : HEq ε ε'),
      HEq ((a ⊗ₘ c) ≫ ε) ((a' ⊗ₘ c) ≫ ε') := by
    rintro A B _ _ R W rfl rfl a a' ha c ε ε' hε
    rw [eq_of_heq ha, eq_of_heq hε]
  refine eq_of_heq (((hcomp hA (hB Y) (hm Y fun b e => toTarget b (g e)) _ (hε Y)).trans ?_).trans
    (hcomp hA (hB X) (hm X fun b e => toSource b (g e)) _ (hε X)).symm)
  exact heq_of_eq (listMap_wordEval_congr
    (fun d => toTarget (o.1 d) (g (M.edge d))) (fun d => toTarget (!o.1 d) (g (M.edge d)))
    (fun d => toSource (o.1 d) (g (M.edge d))) (fun d => toSource (!o.1 d) (g (M.edge d)))
    (fun d => toTarget_evaluation (o.1 d) (g (M.edge d))) _)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [IsFusion k C]

/-- **The duality of colours is natural in all morphisms of the labels.** Morphisms `g` of the
labels act on colours with mixed legs from either side, as in the sliding relation of string
nets, and the pairings are the same. -/
theorem faceDuality_slide {X Y : E → C} (g : ∀ e, X e ⟶ Y e) (f : F)
    (χ : 𝟙_ C ⟶ listObj (fun d => mixed ((mirrorOrientation M o).1 d) (X (M.mirror.edge d))
      (Y (M.mirror.edge d))) (walk M.mirror ((mirrorBase M base).1 f)))
    (ψ : 𝟙_ C ⟶ listObj (fun d => mixed (o.1 d) (X (M.edge d)) (Y (M.edge d)))
      (walk M (base.1 f))) :
    faceDuality M o k Y base f
        (χ ≫ listMap (fun d => toTarget ((mirrorOrientation M o).1 d) (g (M.mirror.edge d))) _)
        (ψ ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _) =
      faceDuality M o k X base f
        (χ ≫ listMap (fun d => toSource ((mirrorOrientation M o).1 d) (g (M.mirror.edge d))) _)
        (ψ ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _) := by
  have h1 : 𝟙 (𝟙_ C) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C))
  refine smul_id_injective k h1 ?_
  change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
  rw [← faceDuality_spec, ← faceDuality_spec, ← tensorHom_comp_tensorHom, Category.assoc,
    ← tensorHom_comp_tensorHom, Category.assoc, toTarget_wordDuality_evaluation M o base g f]

/-- **No choice is left in the duality**: a map that gives every pair of colours the scalar of
their evaluation is the duality. -/
theorem eq_faceDuality (X : E → C) (f : F)
    (e : (𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f) ≃ₗ[k]
      Module.Dual k (𝟙_ C ⟶ boundaryWord M o base.1 X f))
    (he : ∀ φ ψ, (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ (wordDuality M o X base f).evaluation =
      e φ ψ • 𝟙 (𝟙_ C)) : e = faceDuality M o k X base f :=
  LinearEquiv.ext fun φ => LinearMap.ext fun ψ => smul_id_injective k
    (id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C)))
    ((he φ ψ).symm.trans (faceDuality_spec M o k X base f φ ψ))

end StringNet
