import Canon.Lemmas.StringNet.CylinderCells
import Canon.Lemmas.StringNet.WordPairing
import Canon.StringNet.FaceDuality
import Canon.StringNet.SphereEvaluation

/-!
# Isomorphic labels give the same pairings and the same evaluation

An isomorphism of the labels induces isomorphisms of the words of a map and of its mirror image;
they keep the nested pairing and the class of a coloured graph.

## Main definitions

* `StringNet.wordMap`: the isomorphism of the words of the faces.

## Main results

* `StringNet.faceDuality_wordMap`, `StringNet.graphEvaluation_wordMap`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [RightRigidCategory C] in
/-- Products of morphisms that agree letter by letter. -/
theorem heq_listMap_congr {L : Type t} {g g' h h' : L → C} (hg : g = g') (hh : h = h')
    {a : ∀ x, g x ⟶ h x} {a' : ∀ x, g' x ⟶ h' x} (ha : ∀ x, HEq (a x) (a' x)) (w : List L) :
    HEq (listMap a w) (listMap a' w) := by
  subst hg hh
  rw [show a = a' from funext fun x => eq_of_heq (ha x)]

omit [RightRigidCategory C] in
/-- The product over the image of a word. -/
theorem heq_listMap_map {L : Type t} {L' : Type*} (φ : L → L') {g h : L' → C}
    (a : ∀ x, g x ⟶ h x) : ∀ w : List L,
    HEq (listMap a (w.map φ)) (listMap (fun x => a (φ x)) w)
  | [] => HEq.rfl
  | x :: w => by
    have ih := heq_listMap_map φ a w
    have key : ∀ {A B A' B' : C} (hA : A = A') (hB : B = B') {f : A ⟶ B} {f' : A' ⟶ B'},
        HEq f f' → HEq (a (φ x) ⊗ₘ f) (a (φ x) ⊗ₘ f') := by
      rintro A B _ _ rfl rfl f f' hf
      rw [eq_of_heq hf]
    exact key (listObj_map _ _ w) (listObj_map _ _ w) ih

omit [RightRigidCategory C] in
/-- Products of morphisms pass the reversal of a word with a first entry. -/
theorem listMap_reverseCons {L : Type t} {g h : L → C} (a : ∀ x, g x ⟶ h x) (x : L) (w : List L) :
    listMap a (x :: w).reverse ≫ (listObjReverseCons h x w).hom =
      (listObjReverseCons g x w).hom ≫ (listMap a w.reverse ⊗ₘ a x) := by
  simp only [listObjReverseCons, Iso.trans_hom, whiskerLeftIso_hom]
  rw [← Category.assoc, ← castIso_hom_listMap, Category.assoc, Category.assoc, ← Category.assoc
    (listMap a (w.reverse ++ [x])), listMap_append, Category.assoc, Category.assoc]
  refine congrArg _ (congrArg _ ?_)
  simp only [listMap_cons, listMap_nil]
  monoidal

variable [PivotalCategoryB C]

/-- An isomorphism keeps the duality of signed objects. -/
theorem signedMap_evaluation : ∀ (b : Bool) {X Y : C} (e : X ≅ Y),
    (signedMap (!b) e.hom e.inv ⊗ₘ signedMap b e.hom e.inv) ≫ (signedDuality b Y).evaluation =
      (signedDuality b X).evaluation
  | true, X, Y, e => by
    change (rightAdjointMate e.inv ⊗ₘ e.hom) ≫ ε_ Y (Yᘁ : C) = ε_ X (Xᘁ : C)
    rw [tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  | false, X, Y, e => by
    change (e.hom ⊗ₘ rightAdjointMate e.inv) ≫ pivotalEvaluation Y = pivotalEvaluation X
    rw [tensorHom_def', Category.assoc, whiskerRight_comp_pivotalEvaluation',
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_rightAdjointMate, Iso.hom_inv_id,
      rightAdjointMate_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Isomorphisms keep nested caps. -/
theorem listMap_wordEval {L : Type t} (s : L → Bool) {X Y : L → C} (e : ∀ x, X x ≅ Y x) :
    ∀ w : List L,
      (listMap (fun x => signedMap (!s x) (e x).hom (e x).inv) w.reverse ⊗ₘ
          listMap (fun x => signedMap (s x) (e x).hom (e x).inv) w) ≫
        wordEval (fun x => signed (s x) (Y x)) (fun x => signed (!s x) (Y x))
          (fun x => signedDuality (s x) (Y x)) w =
      wordEval (fun x => signed (s x) (X x)) (fun x => signed (!s x) (X x))
          (fun x => signedDuality (s x) (X x)) w
  | [] => by
    change (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) ≫ _ = _
    rw [id_tensorHom_id]
    exact Category.id_comp _
  | x :: w => by
    rw [wordEval_cons, wordEval_cons, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      listMap_reverseCons, Category.comp_id, listMap_cons, ← tensorHom_id]
    rw [← Category.id_comp (signedMap (s x) (e x).hom (e x).inv ⊗ₘ listMap _ w), ← tensorHom_comp_tensorHom,
      Category.assoc, tensorHom_nestCap, signedMap_evaluation, listMap_wordEval s e w]

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)

/-- The map that isomorphisms of the labels induce on the word of a face. -/
noncomputable def wordMap (base : F → D) {X Y : E → C} (e : ∀ i, X i ≅ Y i) (f : F) :
    boundaryWord M o base X f ⟶ boundaryWord M o base Y f :=
  listMap (fun d => signedMap (o.1 d) (e (M.edge d)).hom (e (M.edge d)).inv) (walk M (base f))

/-- Isomorphisms of labels keep the evaluation of a face. -/
theorem wordMap_evaluation (base : {b : F → D // ∀ f, M.face (b f) = f}) {X Y : E → C}
    (e : ∀ i, X i ≅ Y i) (f : F) :
    (wordMap M.mirror (mirrorOrientation M o) (mirrorBase M base).1 e f ⊗ₘ
        wordMap M o base.1 e f) ≫ (wordDuality M o Y base f).evaluation =
      (wordDuality M o X base f).evaluation := by
  have key : ∀ {T T' A : C} (h : T = T') (ε : T' ⊗ A ⟶ 𝟙_ C),
      HEq ((eqToIso h).hom ▷ A ≫ ε) ε := by
    rintro T T' A rfl ε
    simp
  have hsd : ∀ {b : Bool} {Z : C} {T : C} (h : T = signed (!b) Z),
      HEq ((eqToIso h).hom ▷ signed b Z ≫ (signedDuality b Z).evaluation)
        (signedDuality b Z).evaluation := by
    rintro b Z T rfl
    simp
  have hg : ∀ X : E → C, (fun d => leg M o X (M.flip d)) =
      fun d => signed (!o.1 d) (X (M.edge d)) := fun X => funext fun d =>
    congrArg₂ signed (o.2 d) (congrArg X (M.edge_flip_eq d))
  have hε : ∀ X : E → C, HEq (wordDuality M o X base f).evaluation
      (wordEval (fun d => signed (o.1 d) (X (M.edge d))) (fun d => signed (!o.1 d) (X (M.edge d)))
        (fun d => signedDuality (o.1 d) (X (M.edge d))) (walk M (base.1 f))) := fun X => by
    refine (key (boundaryWord_mirror _ _ _ _ _) _).trans ?_
    have h := heq_wordEval_congr id (legDuality M o X) rfl (hg X)
      (p := fun d => signedDuality (o.1 d) (X (M.edge d))) (fun d => hsd _) (walk M (base.1 f))
    rw [List.map_id] at h
    exact h
  have hB : ∀ X : E → C,
      boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f =
        listObj (fun d => signed (!o.1 d) (X (M.edge d))) (walk M (base.1 f)).reverse := fun X => by
    rw [boundaryWord_mirror, hg]
  have hm : HEq (wordMap M.mirror (mirrorOrientation M o) (mirrorBase M base).1 e f)
      (listMap (fun d => signedMap (!o.1 d) (e (M.edge d)).hom (e (M.edge d)).inv) (walk M (base.1 f)).reverse) := by
    have h : walk M.mirror ((mirrorBase M base).1 f) = (walk M (base.1 f)).reverse.map M.flip :=
      walk_mirror_rot M (M' := M.mirror) rfl rfl _
    refine (congr_arg_heq (listMap fun d => signedMap ((mirrorOrientation M o).1 d)
      (e (M.mirror.edge d)).hom (e (M.mirror.edge d)).inv) h).trans ?_
    refine (heq_listMap_map M.flip _ _).trans (heq_listMap_congr (hg X) (hg Y) (fun d => ?_) _)
    change HEq (signedMap (o.1 (M.flip d)) (e (M.edge (M.flip d))).hom (e (M.edge (M.flip d))).inv) _
    rw [o.2, M.edge_flip_eq]
  have hcomp : ∀ {A B A' B' R : C} (hA : A = A') (hB : B = B') {a : A ⟶ B} {a' : A' ⟶ B'}
      (ha : HEq a a') (c : R ⟶ listObj (fun d => signed (o.1 d) (Y (M.edge d)))
        (walk M (base.1 f))) {ε : B ⊗ _ ⟶ 𝟙_ C} {ε' : B' ⊗ _ ⟶ 𝟙_ C} (hε : HEq ε ε'),
      HEq ((a ⊗ₘ c) ≫ ε) ((a' ⊗ₘ c) ≫ ε') := by
    rintro A B _ _ R rfl rfl a a' ha c ε ε' hε
    rw [eq_of_heq ha, eq_of_heq hε]
  refine eq_of_heq ((hcomp (hB X) (hB Y) hm _ (hε Y)).trans ?_)
  rw [show wordMap M o base.1 e f =
    listMap (fun d => signedMap (o.1 d) (e (M.edge d)).hom (e (M.edge d)).inv) (walk M (base.1 f)) from rfl,
    listMap_wordEval o.1 (fun d => e (M.edge d)) (walk M (base.1 f))]
  exact (hε X).symm

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [IsFusion k C]

/-- Isomorphisms of labels keep the duality of colours. -/
theorem faceDuality_wordMap (base : {b : F → D // ∀ f, M.face (b f) = f}) {X Y : E → C}
    (e : ∀ i, X i ≅ Y i) (f : F)
    (χ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    faceDuality M o k Y base f
        (χ ≫ wordMap M.mirror (mirrorOrientation M o) (mirrorBase M base).1 e f)
        (ψ ≫ wordMap M o base.1 e f) =
      faceDuality M o k X base f χ ψ := by
  have h1 : 𝟙 (𝟙_ C) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := k) (C := C))
  refine smul_id_injective k h1 ?_
  change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
  rw [← faceDuality_spec, ← faceDuality_spec, ← tensorHom_comp_tensorHom, Category.assoc,
    wordMap_evaluation]

omit [IsFusion k C] in
/-- Isomorphisms of labels keep the class of a coloured graph. -/
theorem mk_wordMap [MonoidalPreadditive C] [MonoidalLinear k C] (base : F → D)
    {X Y : E → C} (e : ∀ i, X i ≅ Y i)
    (φ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) :
    mk k M o base Y (fun f => φ f ≫ wordMap M o base e f) = mk k M o base X φ := by
  let aux : ∀ (b : Bool) {Z W : C} (_ : Z ≅ W), signed b Z ⟶ mixed b Z W := fun b {Z W} g =>
    match b with
    | true => 𝟙 Z
    | false => rightAdjointMate g.inv
  let a : ∀ d, leg M o X d ⟶ mixed (o.1 d) (X (M.edge d)) (Y (M.edge d)) := fun d =>
    aux (o.1 d) (e (M.edge d))
  have hs : ∀ d, a d ≫ toSource (o.1 d) (e (M.edge d)).hom = 𝟙 (leg M o X d) := fun d => by
    simp only [a, aux, leg]
    cases o.1 d
    · refine comp_rightAdjointMate.symm.trans ?_
      rw [Iso.hom_inv_id]
      exact rightAdjointMate_id
    · exact Category.comp_id _
  have ht : ∀ d, a d ≫ toTarget (o.1 d) (e (M.edge d)).hom =
      signedMap (o.1 d) (e (M.edge d)).hom (e (M.edge d)).inv := fun d => by
    simp only [a, aux, leg]
    cases o.1 d
    · exact Category.comp_id _
    · exact Category.id_comp _
  have h := mk_slide (k := k) (M := M) (o := o) (base := base) (fun i => (e i).hom)
    (fun f => φ f ≫ listMap a (walk M (base f)))
  simp only [Category.assoc, ← listMap_comp, hs, ht, listMap_id, Category.comp_id] at h
  exact h.symm

end StringNet

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type} [Finite D] (M : CombinatorialMapB D V E F)

/-- Isomorphisms of labels keep the evaluation on the sphere. -/
theorem graphEvaluation_wordMap (hM : M.HasGenus 0) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) {X Y : E → C} (e : ∀ i, X i ≅ Y i)
    (φ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    graphEvaluation k M hM o base Y (fun f => φ f ≫ wordMap M o base.1 e f) =
      graphEvaluation k M hM o base X φ :=
  congrArg (fun z => sphereEvaluation k M hM o base (toClosed k C M o base.1 z))
    (mk_wordMap M o k base.1 e φ)

end StringNet
