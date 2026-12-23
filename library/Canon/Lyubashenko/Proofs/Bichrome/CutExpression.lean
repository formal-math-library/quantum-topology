import Canon.Lyubashenko.Proofs.Bichrome.CutArcs
import Canon.Lyubashenko.Proofs.Bichrome.CutContraction

/-!
# The word of a cut graph

Every expression from the bottom row of a cut graph to the cut edge has the bracketed class of
the expression of a word.  If its Reshetikhin–Turaev value is the legs of the coend followed by a
morphism, so is the value of the word.

## Main results

* `Lyubashenko.Bichrome.exists_word_of_cutExpression`: the word and its value.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory TensorCat
open RibbonDiagramB.OtherBridge (BracketedColour rowsReading forgetWord lineRow_eq sliced lineIso
  evalFunctor evaluation_map_sliced sliced_eq_of_rowsValue_eq)

noncomputable section

namespace Lyubashenko.Bichrome

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Every expression from the bottom row to the cut edge has the class of that of a word. -/
theorem exists_rowsValue_cutExpression {n : ℕ} {X : Fin n → C} {V : C}
    (T : RibbonDiagramB C (bottomRow n X V) (.of (V, true))) :
    ∃ W : SlicedTangle C (BracketedColour C) (redPairs (List.ofFn X) ++ [(V, true)]) [(V, true)],
      rowsReading.value T = rowsReading.value (cutExpression W) := by
  obtain ⟨W, hW⟩ := Quotient.exists_rep
    (eqToHom (lineRow_eq (ends_bottomRow n X V)).symm ≫
      (show _ ⟶ (⟨[(V, true)]⟩ : DiagramCategory C (BracketedColour C)) from rowsReading.value T))
  refine ⟨W, ?_⟩
  refine Eq.trans ?_ ((RibbonDiagramB.OtherBridge.value_conj (fun {_ _} box => box) _ _ _
    (homMk (X := ⟨redPairs (List.ofFn X) ++ [(V, true)]⟩) (Y := ⟨[(V, true)]⟩) W)
    (lineRow_eq (ends_bottomRow n X V)) rfl
    (lineRow_eq (RibbonDiagramB.OtherBridge.ends_nest _))
    (lineRow_eq (RibbonDiagramB.OtherBridge.ends_nest _))
    (RibbonDiagramB.OtherBridge.rowsValue_rowsExpression W)).trans
      (congrArg (_ ≫ ·) (Category.comp_id _))).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) hW.symm)
  exact ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm

end Lyubashenko.Bichrome

namespace Lyubashenko.Bichrome

open Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- The class of sliced diagrams of the expression of a word from the bottom row. -/
theorem sliced_cutExpression {n : ℕ} {X : Fin n → C} {V : C}
    (W : SlicedTangle C (BracketedColour C) (redPairs (List.ofFn X) ++ [(V, true)]) [(V, true)]) :
    sliced (cutExpression W) = eqToHom (lineRow_eq (ends_bottomRow n X V)) ≫
      homMk (X := (⟨redPairs (List.ofFn X) ++ [(V, true)]⟩ :
        DiagramCategory C (CouponColour C))) (Y := ⟨[(V, true)]⟩) (forgetWord W) := by
  rw [← RibbonDiagramB.OtherBridge.value_forgetReading]
  refine (RibbonDiagramB.OtherBridge.value_conj _ _ _ _
    (homMk (X := (⟨redPairs (List.ofFn X) ++ [(V, true)]⟩ :
      DiagramCategory C (CouponColour C))) (Y := ⟨[(V, true)]⟩) (forgetWord W))
    (lineRow_eq (ends_bottomRow n X V)) rfl
    (lineRow_eq (RibbonDiagramB.OtherBridge.ends_nest _))
    (lineRow_eq (RibbonDiagramB.OtherBridge.ends_nest _)) ?_).trans
      (congrArg (_ ≫ ·) (Category.comp_id _))
  rw [RibbonDiagramB.OtherBridge.value_forgetReading]
  exact RibbonDiagramB.OtherBridge.sliced_rowsExpression W

variable {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)

omit [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C] in
/-- The coherence of one pair of the bottom row. -/
theorem pair_coherence {A B R R' P T V : C} (u : R ⟶ P) (b : P ⟶ T ⊗ V) (t : A ⊗ B ⟶ F)
    {e : R' ⟶ R} {e' : R ⟶ R'} (he : e' ≫ e = 𝟙 R) :
    (((A ◁ (B ◁ (λ_ R).inv ≫ (α_ B (𝟙_ C) R).inv)) ≫ (α_ A (B ⊗ 𝟙_ C) R).inv) ≫
        (((A ◁ (λ_ (B ⊗ 𝟙_ C)).inv) ≫ (α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).inv) ≫
          ((ρ_ A).hom ≫ 𝟙 A ⊗ₘ (ρ_ B).hom ≫ 𝟙 B) ⊗ₘ u)) ≫
      (t ▷ P ≫ F ◁ b) ≫ (α_ F T V).inv =
      A ◁ (B ◁ e') ≫ (α_ A B R').inv ≫ (t ▷ R' ≫ F ◁ (e ≫ u ≫ b)) ≫ (α_ F T V).inv := by
  have h₁ : (A ⊗ B) ◁ u ≫ t ▷ P = t ▷ R ≫ F ◁ u := whisker_exchange t u
  have h₂ : t ▷ R' ≫ F ◁ e = (A ⊗ B) ◁ e ≫ t ▷ R := (whisker_exchange t e).symm
  calc _ = (α_ A B R).inv ≫ ((A ⊗ B) ◁ u ≫ t ▷ P) ≫ F ◁ b ≫ (α_ F T V).inv := by monoidal
    _ = (α_ A B R).inv ≫ (t ▷ R ≫ F ◁ u) ≫ F ◁ b ≫ (α_ F T V).inv := by rw [h₁]
    _ = (A ◁ (B ◁ (e' ≫ e))) ≫ (α_ A B R).inv ≫ t ▷ R ≫ F ◁ u ≫ F ◁ b ≫ (α_ F T V).inv := by
      simp [he]
    _ = A ◁ (B ◁ e') ≫ (α_ A B R').inv ≫ ((A ⊗ B) ◁ e ≫ t ▷ R) ≫ F ◁ u ≫ F ◁ b ≫
        (α_ F T V).inv := by monoidal
    _ = _ := by rw [← h₂]; monoidal

/-- The legs on the bottom row are the legs on its line. -/
theorem lineIso_comp_bottomLegs : ∀ (n : ℕ) (X : Fin n → C) (V : C),
    eqToHom (congrArg lineObj ((RibbonDiagramB.OtherBridge.ends_lineRow
          (K := CouponColour C) (bottomRow n X V)).trans (ends_bottomRow n X V)).symm) ≫
        (lineIso (bottomRow n X V)).hom ≫ bottomLegs i n X V =
      legsLine (toRightCoendLeg i) (List.ofFn X) [(V, true)] ≫
        (eqToHom (congrArg (BraidRep.tensorPow F) List.length_ofFn) ⊗ₘ (ρ_ V).hom)
  | 0, X, V => by
    change 𝟙 (V ⊗ 𝟙_ C) ≫ ((ρ_ V).hom ≫ 𝟙 V) ≫ (λ_ V).inv =
      (λ_ (V ⊗ 𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (ρ_ V).hom)
    monoidal
  | n + 1, X, V => by
    have ih := lineIso_comp_bottomLegs n (fun l => X l.succ) V
    set L := (RibbonDiagramB.OtherBridge.line (bottomRow n (fun l => X l.succ) V)).ends with hL
    set rest := redPairs (List.ofFn fun l => X l.succ) ++ [((V, true) : TangleEnd C)] with hrest
    have e : rest = L := ((RibbonDiagramB.OtherBridge.ends_lineRow
          (K := CouponColour C) (bottomRow n (fun l => X l.succ) V)).trans
            (ends_bottomRow n (fun l => X l.succ) V)).symm
    have he : ∀ (cs : List C) (h : cs = X 0 :: List.ofFn fun l => X l.succ)
        (p : redPairs cs ++ [((V, true) : TangleEnd C)] = (X 0, false) :: (X 0, true) :: L)
        (q : cs.length = n + 1),
        legsLine (toRightCoendLeg i) cs [(V, true)] ≫
            (eqToHom (congrArg (BraidRep.tensorPow F) q) ⊗ₘ (ρ_ V).hom) =
          eqToHom (congrArg lineObj p) ≫ ((X 0)ᘁ : C) ◁ (X 0 ◁ eqToHom (congrArg lineObj e.symm)) ≫
            (α_ _ _ _).inv ≫ (toRightCoendLeg i (X 0) ⊗ₘ
              legsLine (toRightCoendLeg i) (List.ofFn fun l => X l.succ) [(V, true)] ≫
                (eqToHom (congrArg (BraidRep.tensorPow F) List.length_ofFn) ⊗ₘ (ρ_ V).hom)) ≫
              (α_ F (BraidRep.tensorPow F n) V).inv := by
      rintro _ rfl p q
      rw [show eqToHom (congrArg lineObj p) =
          ((X 0)ᘁ : C) ◁ (X 0 ◁ eqToHom (congrArg lineObj e)) from
        (endObject_whiskerLeft_eqToHom (X 0, false) (congrArg ((X 0, true) :: ·) e)).trans
          (congrArg _ (endObject_whiskerLeft_eqToHom (X 0, true) e))]
      have hq : ∀ (m : ℕ) (h : m = n) (h' : m + 1 = n + 1),
          eqToHom (congrArg (BraidRep.tensorPow F) h') =
            F ◁ eqToHom (congrArg (BraidRep.tensorPow F) h) := by
        rintro _ rfl _
        exact (MonoidalCategory.whiskerLeft_id _ _).symm
      refine Eq.trans (congrArg (fun z => legsLine (toRightCoendLeg i) _ _ ≫ (z ⊗ₘ _))
        (hq _ List.length_ofFn q)) ?_
      change ((α_ _ _ _).inv ≫ (toRightCoendLeg i (X 0) ⊗ₘ _) ≫ (α_ _ _ _).inv) ≫
          (F ◁ eqToHom _ ⊗ₘ (ρ_ V).hom) =
        ((X 0)ᘁ : C) ◁ (X 0 ◁ eqToHom _) ≫ ((X 0)ᘁ : C) ◁ (X 0 ◁ eqToHom _) ≫ _
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
        eqToHom_trans, eqToHom_refl, MonoidalCategory.whiskerLeft_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc, Category.assoc,
        ← id_tensorHom, ← associator_inv_naturality]
      erw [tensorHom_comp_tensorHom_assoc, Category.comp_id]
      rfl
    refine Eq.trans ?_ (he _ List.ofFn_succ
      (by rw [List.ofFn_succ]; exact congrArg ((X 0, false) :: (X 0, true) :: ·) e)
      List.length_ofFn).symm
    rw [← ih]
    change eqToHom _ ≫ (((tensorListAppendIso (endObject (id : C → C))
        [(X 0, false), (X 0, true)] L).hom ≫
      (((tensorListAppendIso (endObject (id : C → C)) [(X 0, false)] [(X 0, true)]).hom ≫
        (((ρ_ ((X 0)ᘁ : C)).hom ≫ 𝟙 _) ⊗ₘ ((ρ_ (X 0)).hom ≫ 𝟙 _))) ⊗ₘ
          (lineIso (bottomRow n (fun l => X l.succ) V)).hom)) ≫
      ((toRightCoendLeg i (X 0) ⊗ₘ bottomLegs i n (fun l => X l.succ) V) ≫
        (α_ F (BraidRep.tensorPow F n) V).inv)) = _
    congr 1
    rw [MonoidalCategory.tensorHom_def (toRightCoendLeg i (X 0)),
      MonoidalCategory.tensorHom_def (toRightCoendLeg i (X 0))]
    exact pair_coherence _ _ _ ((eqToHom_trans _ _).trans (eqToHom_refl _ _))

/-- **The word of a cut graph.** An expression whose value is the legs followed by `f` has the
class of a word whose value is the legs on its line followed by `f`. -/
theorem exists_word_of_cutExpression {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : ∀ X : C, θ.hom.app X = (Canon.RibbonCategory.twist X).hom) {n : ℕ} {X : Fin n → C}
    {V : C} {T : RibbonDiagramB C (bottomRow n X V) (.of (V, true))}
    {f : BraidRep.tensorPow F n ⊗ V ⟶ V}
    (hf : bottomLegs i n X V ≫ f = RibbonDiagramB.eval θ T) :
    ∃ W : SlicedTangle C (BracketedColour C) (redPairs (List.ofFn X) ++ [(V, true)]) [(V, true)],
      rowsReading.value T = rowsReading.value (cutExpression W) ∧
      evalPath id boxMap (forgetWord W).slices (forgetWord W).isPath =
        legsLine (toRightCoendLeg i) (List.ofFn X) [(V, true)] ≫
          (eqToHom (congrArg (BraidRep.tensorPow F) List.length_ofFn) ⊗ₘ (ρ_ V).hom) ≫ f ≫
            (ρ_ V).inv := by
  obtain ⟨W, hW⟩ := exists_rowsValue_cutExpression T
  refine ⟨W, hW, ?_⟩
  have e := evaluation_map_sliced θ hθ T
  rw [sliced_eq_of_rowsValue_eq hW, sliced_cutExpression] at e
  erw [Functor.map_comp, eqToHom_map, Category.assoc, ← hf] at e
  rw [← reassoc_of% lineIso_comp_bottomLegs i n X V]
  erw [Category.assoc]
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·)
    ((congrArg (fun z => z ≫ (ρ_ V).inv) e).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))
  erw [Category.assoc, Category.assoc]
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h : ((ρ_ V).hom ≫ 𝟙 V) ≫ (ρ_ V).inv = 𝟙 _ := by simp
  exact ((congrArg (evalPath id boxMap (forgetWord W).slices _ ≫ ·) h).trans
    (Category.comp_id _)).symm

end Lyubashenko.Bichrome

end
