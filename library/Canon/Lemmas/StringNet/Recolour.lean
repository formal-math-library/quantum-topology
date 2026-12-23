/-
The colours of the vertices of a graph for other choices.
-/
import Canon.Lemmas.StringNet.FaceDualityReorient
import Canon.Lemmas.StringNet.FaceDualityTurn
import Canon.Lemmas.StringNet.Planar.Rebase
import Canon.Lemmas.StringNet.SphereReorient
import Canon.Lemmas.StringNet.TurnLetters

/-!
# The colours of a graph for other choices

The colours of the vertices of a graph dual to a cell decomposition are written with an orientation
of the edges, a first side of every face and labels of the edges. They can be read for other
choices and isomorphic labels, and neither the duality of the colours of a face nor the evaluation
of the graph on the sphere changes.

## Main definitions

* `StringNet.recolour`: the colours of a vertex for other choices.

## Main results

* `StringNet.heq_recolour`: the change depends only on the letters of the face.
* `StringNet.faceDuality_recolour`, `StringNet.graphEvaluation_recolour`.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

/-- A product of morphisms that are identities is the identity. -/
theorem heq_listMap_id {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type*} {A B : L → C}
    (a : ∀ x, A x ⟶ B x) : ∀ w : List L, (∀ x ∈ w, A x = B x ∧ HEq (a x) (𝟙 (A x))) →
      listObj A w = listObj B w ∧ HEq (listMap a w) (𝟙 (listObj A w))
  | [], _ => ⟨rfl, .rfl⟩
  | x :: w, h => by
    have key : ∀ {P P' Q Q' : C} (_ : P = P') (_ : Q = Q') {f : P ⟶ P'} {g : Q ⟶ Q'}
        (_ : HEq f (𝟙 P)) (_ : HEq g (𝟙 Q)), P ⊗ Q = P' ⊗ Q' ∧ HEq (f ⊗ₘ g) (𝟙 (P ⊗ Q)) := by
      rintro P _ Q _ rfl rfl f g hf hg
      rw [eq_of_heq hf, eq_of_heq hg, id_tensorHom_id]
      exact ⟨rfl, .rfl⟩
    have hw := heq_listMap_id a w fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact key (h x (by simp)).1 hw.1 (h x (by simp)).2 hw.2

section Leg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
  {o o' : Orientation M}

/-- The strand across a dart for another orientation of the edges and isomorphic labels. -/
noncomputable def legChange {X Y : E → C} (φ : ∀ e, reverseColour M o o' X e ≅ Y e) (d : D) :
    leg M o X d ≅ leg M o' Y d :=
  reverseLegIso M o o' X d ≪≫ signedIso (o'.1 d) (φ (M.edge d))

variable {J : Type*} {Z W : J → C} {A : J → Bool} {ι : E → J}

omit [PivotalCategoryB C] in
variable {M} in
/-- The strand across a dart for the other choices is given by the letter of the dart. -/
theorem leg_eq_letter (hA : ∀ e, agree M o o' e = A (ι e)) (d : D) :
    leg M o' (fun e => W (ι e)) d = signed (o.1 d == A (ι (M.edge d))) (W (ι (M.edge d))) := by
  have h := beq_eq_agree M o o' d
  rw [hA] at h
  rw [← h, leg]
  cases o.1 d <;> cases o'.1 d <;> rfl

variable (φ : ∀ j, cond (A j) (Z j) ((Z j)ᘁ : C) ≅ W j)

/-- A letter, that is a strand with a sign, for another orientation of the edges and isomorphic
labels. -/
def letterChange (x : Bool × J) : signed x.1 (Z x.2) ⟶ signed (x.1 == A x.2) (W x.2) :=
  (reverseLeg x.1 (x.1 == A x.2) (A x.2) (by cases x.1 <;> cases A x.2 <;> rfl) (Z x.2)).hom ≫
    signedHom (x.1 == A x.2) (φ x.2)

variable {M} in
/-- The strand across a dart changes like its letter. -/
theorem heq_legChange (hA : ∀ e, agree M o o' e = A (ι e))
    {ψ : ∀ e, reverseColour M o o' (fun e => Z (ι e)) e ≅ W (ι e)}
    (hψ : ∀ e, HEq (ψ e) (φ (ι e))) (d : D) :
    HEq (legChange M ψ d).hom (letterChange φ (o.1 d, ι (M.edge d))) := by
  have key : ∀ (b b' t t' : Bool) (h : (b == b') = t) {X Y : C} (_ : t = t')
      (f : cond t X (Xᘁ : C) ≅ Y) (g : cond t' X (Xᘁ : C) ≅ Y) (_ : HEq f g)
      (h' : (b == (b == t')) = t'),
      HEq ((reverseLeg b b' t h X).hom ≫ signedHom b' f)
        ((reverseLeg b (b == t') t' h' X).hom ≫ signedHom (b == t') g) := by
    rintro b b' t _ h X Y rfl f g hfg h'
    obtain rfl := eq_of_heq hfg
    obtain rfl : b' = (b == t) := by
      subst h
      cases b <;> cases b' <;> rfl
    rfl
  exact key _ _ _ _ _ (hA _) _ _ (hψ _) _

end Leg

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

section Colour

variable [RightRigidCategory C] [PivotalCategoryB C] {D V E F : Type t} [Finite D]
  (M : CombinatorialMapB D V E F) {o o' : Orientation M} {X Y : E → C}
  (φ : ∀ e, reverseColour M o o' X e ≅ Y e) (base base' : {b : F → D // ∀ f, M.face (b f) = f})

/-- The colours of the vertex in a face for another orientation of the edges, another first side of
the face and isomorphic labels. -/
noncomputable def recolour (f : F) :
    (𝟙_ C ⟶ boundaryWord M o base.1 X f) ≃ₗ[k] (𝟙_ C ⟶ boundaryWord M o' base'.1 Y f) :=
  (turnWalkLinear k (leg M o X) ((base.2 f).trans (base'.2 f).symm)).trans
    (Linear.homCongr k (Iso.refl (𝟙_ C)) (listIso (legChange M φ) (walk M (base'.1 f))))

/-- The colour is turned to the new first side and then its legs are changed. -/
theorem recolour_eq (f : F) (ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    recolour k M φ base base' f ψ =
      turnWalk M (leg M o X) ((base.2 f).trans (base'.2 f).symm) ψ ≫
        listMap (fun d => (legChange M φ d).hom) (walk M (base'.1 f)) := by
  refine (Linear.homCongr_apply k _ _ _).trans ?_
  rw [Iso.refl_inv, Category.id_comp]
  rfl

/-- The colour is turned to the new first side, read for the new orientation, and its labels are
identified with the new ones. -/
theorem recolour_apply (f : F) (ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    recolour k M φ base base' f ψ =
      (turnWalk M (leg M o X) ((base.2 f).trans (base'.2 f).symm) ψ ≫
        listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base'.1 f))) ≫
          wordMap M o' base'.1 φ f := by
  have hs : ∀ (b : Bool) {Z W : C} (e : Z ≅ W), signedHom b e = signedMap b e.hom e.inv := by
    rintro (_ | _) Z W e <;> rfl
  rw [recolour_eq, Category.assoc, wordMap]
  refine congrArg (_ ≫ ·) (Eq.trans ?_ (listMap_comp _ _ _))
  exact congrArg (fun a => listMap a _) (funext fun d => congrArg (_ ≫ ·) (hs _ _))

/-- The duality of the colours of a face does not depend on the choices. -/
theorem faceDuality_recolour [IsSpherical C] [IsFusion k C] (f : F)
    (χ : 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f)
    (ψ : 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    faceDuality M o' k Y base' f
        (recolour k M.mirror (o := mirrorOrientation M o) (o' := mirrorOrientation M o') φ
          (mirrorBase M base) (mirrorBase M base') f χ)
        (recolour k M φ base base' f ψ) =
      faceDuality M o k X base f χ ψ := by
  refine (congrArg₂ (fun χ ψ => faceDuality M o' k Y base' f χ ψ)
    (recolour_apply k M.mirror φ (mirrorBase M base) (mirrorBase M base') f χ)
    (recolour_apply k M φ base base' f ψ)).trans ?_
  refine (faceDuality_wordMap M o' k base' φ f _ _).trans ?_
  refine (faceDuality_reverseLeg M o o' k X base' f _ _).trans ?_
  exact faceDuality_turnWalk M o k X base base' f χ ψ

end Colour

section Letters

variable [RightRigidCategory C] [PivotalCategoryB C] {D V E F D' V' E' F' J : Type t} [Finite D]
  [Finite D'] {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o p : Orientation M} {o' p' : Orientation M'} {base c : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' c' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Z W : J → C} {A : J → Bool} {ι : E → J}
  {ι' : E' → J} (φ : ∀ j, cond (A j) (Z j) ((Z j)ᘁ : C) ≅ W j)

/-- **The colours of two vertices with the same letters change alike.** -/
theorem heq_recolour (hA : ∀ e, agree M o p e = A (ι e)) (hA' : ∀ e, agree M' o' p' e = A (ι' e))
    {φ₁ : ∀ e, reverseColour M o p (fun e => Z (ι e)) e ≅ W (ι e)}
    {φ₂ : ∀ e, reverseColour M' o' p' (fun e => Z (ι' e)) e ≅ W (ι' e)}
    (hφ : ∀ e, HEq (φ₁ e) (φ (ι e))) (hφ' : ∀ e, HEq (φ₂ e) (φ (ι' e))) {f : F} {f' : F'}
    (hw : (walk M (base.1 f)).map (fun d => (o.1 d, ι (M.edge d))) =
      (walk M' (base'.1 f')).map fun d => (o'.1 d, ι' (M'.edge d)))
    (hi : walkIndex M (base.1 f) (c.1 f) = walkIndex M' (base'.1 f') (c'.1 f'))
    {ψ : 𝟙_ C ⟶ boundaryWord M o base.1 (fun e => Z (ι e)) f}
    {ψ' : 𝟙_ C ⟶ boundaryWord M' o' base'.1 (fun e => Z (ι' e)) f'} (hψ : HEq ψ ψ') :
    HEq (recolour k M φ₁ base c f ψ) (recolour k M' φ₂ base' c' f' ψ') := by
  have h : M.face (base.1 f) = M.face (c.1 f) := (base.2 f).trans (c.2 f).symm
  have h' : M'.face (base'.1 f') = M'.face (c'.1 f') := (base'.2 f').trans (c'.2 f').symm
  have hv := map_walk_eq h h' hw hi
  have hm : ∀ {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o p : Orientation M}
      {ι : E → J} (_ : ∀ e, agree M o p e = A (ι e))
      {φ₁ : ∀ e, reverseColour M o p (fun e => Z (ι e)) e ≅ W (ι e)}
      (_ : ∀ e, HEq (φ₁ e) (φ (ι e))) (w : List D),
      HEq (listMap (fun d => (legChange M φ₁ d).hom) w)
        (listMap (letterChange φ) (w.map fun d => (o.1 d, ι (M.edge d)))) := by
    intro D V E F _ M o p ι hA φ₁ hφ w
    refine HEq.trans ?_ (heq_listMap_map (fun d => (o.1 d, ι (M.edge d))) (letterChange φ) w).symm
    exact heq_listMap_congr rfl (funext (leg_eq_letter hA)) (heq_legChange φ hA hφ) w
  have hl := fun B : Bool × J → C =>
    (listObj_map B (fun d => (o.1 d, ι (M.edge d))) (walk M (c.1 f))).symm.trans
      ((congrArg (listObj B) hv).trans (listObj_map B _ _))
  rw [recolour_eq, recolour_eq]
  refine heq_comp rfl (hl fun x => signed x.1 (Z x.2)) ?_
    (heq_turnWalk (fun x : Bool × J => signed x.1 (Z x.2)) h h' hw hi hψ)
    ((hm hA hφ _).trans ((congr_arg_heq _ hv).trans (hm hA' hφ' _).symm))
  exact (congrArg (fun g => listObj g _) (funext (leg_eq_letter hA))).trans
    ((hl fun x => signed (x.1 == A x.2) (W x.2)).trans
      (congrArg (fun g => listObj g _) (funext (leg_eq_letter hA'))).symm)

end Letters

section Evaluation

variable [IsAlgClosed k] [CharZero k] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  [IsFusion k C] {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F}
  {o o' : Orientation M} {X Y : E → C} (φ : ∀ e, reverseColour M o o' X e ≅ Y e)
  (base base' : {b : F → D // ∀ f, M.face (b f) = f})

/-- The evaluation of a graph on the sphere does not depend on the choices. -/
theorem graphEvaluation_recolour (hM : M.HasGenus 0)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    graphEvaluation k M hM o' base' Y (fun f => recolour k M φ base base' f (ψ f)) =
      graphEvaluation k M hM o base X ψ := by
  simp only [recolour_apply]
  rw [graphEvaluation_wordMap, graphEvaluation_reverseLeg, graphEvaluation_turnWalk]

end Evaluation

end StringNet
