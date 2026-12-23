import Canon.Lemmas.StringNet.FaceDuality
import Canon.Lemmas.StringNet.LoopUnit
import Canon.Lemmas.StringNet.MatchedPair
import Canon.Lemmas.TensorCat.PivotalRotation
import Canon.TensorCat.SphericalFusion

/-!
# The pairing of the two colour spaces of a 2-cell is symmetric

Pairing `φ` with `ψ` from one side of a 2-cell gives the number that pairing `ψ` with `φ` from the
other side gives. An evaluation `B ⊗ A ⟶ 𝟙` and one `A ⊗ B ⟶ 𝟙` are matched when they are the
two evaluations of `A` with its dual, for one identification of `B` with the dual; matched pairs
give equal pairings, and nested caps keep pairs matched.

## Main results

* `StringNet.IsMatchedPair.pairing_eq`: matched evaluations pair vectors symmetrically.
* `StringNet.isMatchedPair_wordEval`: the nested caps of a word from its two sides are matched.
* `StringNet.backEval_eq`: the caps from the other side are the nested caps of the reversed word.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The evaluation of the unit object with itself is matched with itself. -/
theorem isMatchedPair_unit :
    IsMatchedPair (A := 𝟙_ C) (B := 𝟙_ C) (ρ_ (𝟙_ C)).hom (ρ_ (𝟙_ C)).hom := by
  refine ⟨(unitDualIso C).symm, ?_, ?_⟩
  · rw [← unitDualIso_hom_whiskerRight_comp, Iso.symm_hom, ← comp_whiskerRight_assoc,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  · rw [pivotalEvaluation_unit, Iso.symm_hom, leftUnitor_naturality_assoc, Iso.inv_hom_id,
      Category.comp_id, unitors_equal]

/-- **Matched evaluations pair two vectors symmetrically.** -/
theorem IsMatchedPair.pairing_eq [Preadditive C] {k : Type w} [Field k] [Linear k C]
    (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) [MonoidalPreadditive C]
    [MonoidalLinear k C] {A B : C} {e : B ⊗ A ⟶ 𝟙_ C} {e' : A ⊗ B ⟶ 𝟙_ C}
    (h : IsMatchedPair e e') (φ : 𝟙_ C ⟶ B) (ψ : 𝟙_ C ⟶ A) :
    (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ e = (λ_ (𝟙_ C)).inv ≫ (ψ ⊗ₘ φ) ≫ e' := by
  obtain ⟨θ, rfl, rfl⟩ := h
  obtain ⟨r, hr⟩ : ∃ r : A ⟶ 𝟙_ C,
      η_ A (Aᘁ : C) ≫ r ▷ (Aᘁ : C) ≫ (λ_ (Aᘁ : C)).hom = φ ≫ θ.hom := by
    refine ⟨(λ_ A).inv ≫ (φ ≫ θ.hom) ▷ A ≫ ε_ A (Aᘁ : C), ?_⟩
    calc
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ A (Aᘁ : C) ≫ (φ ≫ θ.hom) ▷ (A ⊗ (Aᘁ : C))) ⊗≫
          ε_ A (Aᘁ : C) ▷ (Aᘁ : C) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (φ ≫ θ.hom) ⊗≫ ((Aᘁ : C) ◁ η_ A (Aᘁ : C) ⊗≫ ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ⊗≫
          𝟙 _ := by
        rw [whisker_exchange]
        monoidal
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']
        monoidal
  have h1 : (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ θ.hom ▷ A ≫ ε_ A (Aᘁ : C) = ψ ≫ r := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, ← hr]
    exact TensorCat.mate_tensorHom_comp_evaluation ψ r
  have hA : rightTrace (r ≫ ψ) = (λ_ (𝟙_ C)).inv ≫ (ψ ⊗ₘ φ) ≫ A ◁ θ.hom ≫ pivotalEvaluation A := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, ← hr]
    simp only [rightTrace, pivotalEvaluation, tensorHom_def']
    calc
      _ = η_ A (Aᘁ : C) ≫ r ▷ (Aᘁ : C) ≫ ψ ▷ (Aᘁ : C) ≫ (pivotalIso A).hom ▷ (Aᘁ : C) ≫
          ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) := by
        monoidal
      _ = _ := by
        monoidal
  have hone : rightTrace (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) := by
    have h0 := coevaluation_comp_unitDualIso_hom (C := C)
    have h2 : rightTrace (𝟙 (𝟙_ C)) =
        η_ (𝟙_ C) (unitDual C) ≫ pivotalEvaluation (𝟙_ C) := by
      unfold rightTrace pivotalEvaluation
      rw [Category.id_comp]
    rw [h2, pivotalEvaluation_unit, ← leftUnitor_naturality, ← Category.assoc, h0,
      unitors_equal, Iso.inv_hom_id]
  obtain ⟨c, hc⟩ := exists_smul_id_eq hunit (ψ ≫ r)
  rw [h1, ← hA, rightTrace_comp_comm, ← hc]
  have hs : rightTrace (c • 𝟙 (𝟙_ C)) = c • rightTrace (𝟙 (𝟙_ C)) := by
    unfold rightTrace
    simp only [Linear.smul_comp, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
  rw [hs, hone]

section Words

variable {L : Type t} (g g' : L → C) (p : ∀ x, ExactPairing (g x) (g' x))
  (q : ∀ x, ExactPairing (g' x) (g x))

/-- The nested caps of a word, innermost cap at the first letter. -/
def wordEval (w : List L) : listObj g' w.reverse ⊗ listObj g w ⟶ 𝟙_ C :=
  (listObjPairing g g' p w).evaluation

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The recursion of the nested caps. -/
theorem wordEval_cons (x : L) (w : List L) :
    wordEval g g' p (x :: w) = (listObjReverseCons g' x w).hom ▷ (g x ⊗ listObj g w) ≫
      nestCap ((p x).evaluation) (wordEval g g' p w) :=
  rfl

/-- The caps of a word seen from the other side, innermost cap at the last letter. -/
def backEval : ∀ w : List L, listObj g w ⊗ listObj g' w.reverse ⟶ 𝟙_ C
  | [] => (ρ_ (𝟙_ C)).hom
  | x :: w => (g x ⊗ listObj g w) ◁ (listObjReverseCons g' x w).hom ≫
      nestCap (backEval w) ((q x).evaluation)

/-- If the caps of every letter are matched, the caps of a word are matched. -/
theorem isMatchedPair_wordEval
    (h : ∀ x, IsMatchedPair (p x).evaluation (q x).evaluation) :
    ∀ w : List L, IsMatchedPair (wordEval g g' p w) (backEval g g' q w)
  | [] => isMatchedPair_unit
  | x :: w => by
    have h' := ((h x).nest (isMatchedPair_wordEval h w)).congr (Iso.refl (g x ⊗ listObj g w))
      (listObjReverseCons g' x w)
    rw [Iso.refl_hom, tensorHom_id, id_tensorHom] at h'
    exact h'

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A morphism under two nested caps may pass the middle cap. -/
theorem nest_exchange {X Y R T G G' A B : C} (t : T ⟶ R ⊗ Y) (a : A ⟶ B ⊗ G')
    (e : R ⊗ B ⟶ 𝟙_ C) (ex : X ⊗ G' ⟶ 𝟙_ C) (ey : Y ⊗ G ⟶ 𝟙_ C) :
    (X ◁ t ≫ (α_ X R Y).inv) ▷ (G ⊗ A) ≫ nestCap ey ((X ⊗ R) ◁ a ≫ nestCap e ex) =
      (X ⊗ T) ◁ (G ◁ a ≫ (α_ G B G').inv) ≫
        nestCap (t ▷ (G ⊗ B) ≫ nestCap ey e) ex := by
  simp only [nestCap]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ ((t ▷ G ⊗≫ R ◁ ey ⊗≫ 𝟙 R) ▷ A ≫ R ◁ a) ⊗≫ X ◁ e ▷ G' ⊗≫ ex := by
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A cap put inside two nested caps is the same from either association of the lists. -/
theorem nest_reverseCons (g : L → C) {R R₀ T T₀ : List L} {x y : L} (h : R = x :: R₀)
    (hT : T = R ++ [y]) (hT₀ : T₀ = R₀ ++ [y]) (hTx : T = x :: T₀) {A B G G' : C}
    (a : A ⟶ B ⊗ G') (e : listObj g R₀ ⊗ B ⟶ 𝟙_ C) (ex : g x ⊗ G' ⟶ 𝟙_ C)
    (ey : g y ⊗ G ⟶ 𝟙_ C) :
    (castIso g hT ≪≫ appIso g R [y] ≪≫ whiskerLeftIso _ (ρ_ (g y))).hom ▷ (G ⊗ A) ≫
        nestCap ey (((castIso g h).hom ⊗ₘ a) ≫ nestCap e ex) =
      ((castIso g hTx).hom ⊗ₘ (G ◁ a ≫ (α_ G B G').inv)) ≫
        nestCap ((castIso g hT₀ ≪≫ appIso g R₀ [y] ≪≫ whiskerLeftIso _ (ρ_ (g y))).hom ▷ (G ⊗ B) ≫
          nestCap ey e) ex := by
  subst h hT₀ hT
  have h' := nest_exchange (X := g x) ((appIso g R₀ [y]).hom ≫ listObj g R₀ ◁ (ρ_ (g y)).hom)
    a e ex ey
  simp only [castIso_refl, Iso.refl_trans, Iso.trans_hom, whiskerLeftIso_hom, appIso_cons_hom,
    Iso.refl_hom, id_tensorHom] at h' ⊢
  refine Eq.trans ?_ (h'.trans ?_)
  · congr 1
    congr 1
    monoidal
  · rfl

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The nested caps of a word with a last letter: the cap of that letter is the outermost one. -/
theorem wordEval_append_singleton (x : L) : ∀ u : List L,
    wordEval g' g q (u ++ [x]) =
      ((castIso g (show (u ++ [x]).reverse = x :: u.reverse by simp)).hom ⊗ₘ
        ((appIso g' u [x]).hom ≫ listObj g' u ◁ (ρ_ (g' x)).hom)) ≫
          nestCap (wordEval g' g q u) ((q x).evaluation)
  | [] => by
    change (listObjReverseCons g x []).hom ▷ (g' x ⊗ 𝟙_ C) ≫
      nestCap ((q x).evaluation) ((ρ_ (𝟙_ C)).hom) = _
    change (𝟙 (g x ⊗ 𝟙_ C) ≫ (λ_ (g x ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ (g x)).hom) ▷ (g' x ⊗ 𝟙_ C) ≫
      nestCap ((q x).evaluation) ((ρ_ (𝟙_ C)).hom) =
        (𝟙 (g x ⊗ 𝟙_ C) ⊗ₘ ((λ_ (g' x ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ (g' x)).hom)) ≫
          nestCap ((ρ_ (𝟙_ C)).hom) ((q x).evaluation)
    simp only [nestCap, tensorHom_def]
    monoidal
  | y :: u => by
    change (listObjReverseCons g y (u ++ [x])).hom ▷ (g' y ⊗ listObj g' (u ++ [x])) ≫
      nestCap ((q y).evaluation) (wordEval g' g q (u ++ [x])) = _
    rw [wordEval_append_singleton x u, wordEval_cons]
    refine (nest_reverseCons g (show (u ++ [x]).reverse = x :: u.reverse by simp) List.reverse_cons
      List.reverse_cons (show (y :: (u ++ [x])).reverse = x :: (y :: u).reverse by simp)
      ((appIso g' u [x]).hom ≫ listObj g' u ◁ (ρ_ (g' x)).hom)
      (wordEval g' g q u) (q x).evaluation (q y).evaluation).trans ?_
    congr 2
    rw [appIso_cons_hom]
    dsimp only [listObj]
    monoidal

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The identifications of equal lists pass through two nested caps. -/
theorem nest_castIso {g g' : L → C} {w W S T T' : List L} {x : L} (hW : w = W) (hS : S = x :: W)
    (hT : x :: w = S) (hT' : T' = T) {B G : C} (a : listObj g' T ⟶ B ⊗ G)
    (e : listObj g W ⊗ B ⟶ 𝟙_ C) (ex : g x ⊗ G ⟶ 𝟙_ C) :
    (g x ⊗ listObj g w) ◁ ((castIso g' hT').hom ≫ a) ≫
        nestCap ((castIso g hW).hom ▷ B ≫ e) ex =
      (g x ⊗ listObj g w) ◁ (castIso g' hT').hom ≫
        ((castIso g hT).hom ▷ listObj g' T ≫
          ((castIso g hS).hom ⊗ₘ a) ≫ nestCap e ex) := by
  subst hW hS hT'
  simp only [castIso_refl, Iso.refl_hom, Category.id_comp, id_whiskerRight, id_tensorHom,
    MonoidalCategory.whiskerLeft_id]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The caps from the other side are the nested caps of the reversed word. -/
theorem backEval_eq : ∀ w : List L,
    backEval g g' q w =
      (castIso g w.reverse_reverse.symm).hom ▷ listObj g' w.reverse ≫
        wordEval g' g q w.reverse
  | [] => by
    simp only [backEval, castIso, eqToIso.hom]
    exact ((congrArg (fun f => f ≫ (ρ_ (𝟙_ C)).hom) (id_whiskerRight _ _)).trans
      (Category.id_comp _)).symm
  | x :: w => by
    rw [backEval, backEval_eq w]
    have key : ∀ (T : List L) (h : (x :: w).reverse = T),
        (g x ⊗ listObj g w) ◁ (castIso g' h).hom ≫
            ((castIso g (show x :: w = T.reverse by simp [← h])).hom ▷ listObj g' T ≫
              wordEval g' g q T) =
          (castIso g (x :: w).reverse_reverse.symm).hom ▷ _ ≫
              wordEval g' g q (x :: w).reverse := by
      rintro T rfl
      simp
    rw [← key (w.reverse ++ [x]) List.reverse_cons, wordEval_append_singleton]
    exact nest_castIso w.reverse_reverse.symm (by simp) (by simp) List.reverse_cons
      ((appIso g' w.reverse [x]).hom ≫ listObj g' w.reverse ◁ (ρ_ (g' x)).hom) _ _

end Words

end StringNet
