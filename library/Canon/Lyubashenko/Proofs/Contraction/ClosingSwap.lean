import Canon.Lemmas.Lyubashenko.ClosingPoint
import Canon.Lyubashenko.Proofs.Contraction.Value

/-!
# Two neighbouring minima on one arc

Two neighbouring minima lie on one arc that closes on itself, their strands nested.  It makes no
difference which of them is taken to close the arc.

## Main results

* `Lyubashenko.Contraction.closeV_swap`
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]

/-- A word between two bunches of strands pulls back by its value between identities. -/
theorem pullW_whisker {w : List (Sl C)} {s t : List (TangleEnd C)} (h : IsPath s w t)
    (l r : List (TangleEnd C)) (K : Val C) :
    pullW (w.map (Slice.whisker · l r)) K (l ++ (s ++ r)) =
      padEnds id l r (evalPath id boxMap w h) ≫ K (l ++ (t ++ r)) := by
  rw [pullW_of_isPath (h.whisker l r), evalPath_whisker id boxMap l r h]

/-- Four nested ends. -/
abbrev fourLine (A V V' B : C) : List (TangleEnd C) :=
  [(A, true), (V, false), (V', true), (B, false)]

/-- The object of four nested ends. -/
def fourIso (A V V' B : C) :
    lineObj (fourLine A V V' B) ≅ A ⊗ ((Vᘁ : C) ⊗ (V' ⊗ (Bᘁ : C))) :=
  whiskerLeftIso A (whiskerLeftIso (Vᘁ : C) (whiskerLeftIso V' (ρ_ (Bᘁ : C))))

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- It does not matter which of two nested minima on one arc closes it. -/
theorem closeV_swap (hj : IsRightDualCoend F j) (l r : List (TangleEnd C)) (K K₁ K₂ : Val C)
    (hU : ∀ ⦃A B : C⦄ (f : A ⟶ B) (V : C),
      pullW [upS l ((V, false) :: (V, true) :: (B, false) :: r) f] K
          (l ++ (fourLine A V V B ++ r)) =
        pullW [downS (l ++ [(A, true), (V, false), (V, true)]) r f] K
          (l ++ (fourLine A V V B ++ r)))
    (hV : ∀ (U : C) ⦃A B : C⦄ (f : A ⟶ B),
      pullW [downS (l ++ [(U, true)]) ((A, true) :: (U, false) :: r) f] K
          (l ++ (fourLine U B A U ++ r)) =
        pullW [upS (l ++ [(U, true), (B, false)]) ((U, false) :: r) f] K
          (l ++ (fourLine U B A U ++ r)))
    (h₁ : ∀ X : C, K₁ (l ++ (pairLine true X X ++ r)) =
      pullW [⟨l ++ [(X, true), (X, false)], .cup (X, true), r⟩] K (l ++ (pairLine true X X ++ r)))
    (h₂ : ∀ X : C, K₂ (l ++ (pairLine true X X ++ r)) =
      pullW [⟨l, .cup (X, true), (X, true) :: (X, false) :: r⟩] K (l ++ (pairLine true X X ++ r)))
    {H₁ H₂ : Val C} (hH₁ : IsLift j l r true K₁ H₁) (hH₂ : IsLift j l r true K₂ H₂) :
    closeV j α l.length true K₁ (l ++ r) = closeV j α l.length true K₂ (l ++ r) := by
  let P := lineObj l
  let Q := lineObj r
  let e := fun W : C => sidesEquiv P Q (𝟙_ C) W
  have he : ∀ {W W' : C} (f : W ⟶ W') (h : P ⊗ (W' ⊗ Q) ⟶ 𝟙_ C),
      e W (P ◁ (f ▷ Q) ≫ h) = f ≫ e W' h := fun f h => sidesEquiv_comp P Q (𝟙_ C) f h
  let φ (A V V' B : C) : lineObj (l ++ (fourLine A V V' B ++ r)) ≅
      P ⊗ ((A ⊗ ((Vᘁ : C) ⊗ (V' ⊗ (Bᘁ : C)))) ⊗ Q) :=
    padIso l r _ ≪≫ whiskerLeftIso P (whiskerRightIso (fourIso A V V' B) Q)
  let pr (X : C) : lineObj (pairLine true X X) ≅ X ⊗ (Xᘁ : C) :=
    whiskerLeftIso X (ρ_ (Xᘁ : C))
  let χ (X : C) : lineObj (l ++ (pairLine true X X ++ r)) ≅ P ⊗ ((X ⊗ (Xᘁ : C)) ⊗ Q) :=
    padIso l r _ ≪≫ whiskerLeftIso P (whiskerRightIso (pr X) Q)
  let ψ : lineObj (l ++ (F, true) :: r) ≅ P ⊗ (F ⊗ Q) :=
    padIso l r [(F, true)] ≪≫ whiskerLeftIso P (whiskerRightIso (ρ_ F) Q)
  let k (U V : C) : U ⊗ ((Vᘁ : C) ⊗ (V ⊗ (Uᘁ : C))) ⟶ ((Pᘁ : C) ⊗ 𝟙_ C) ⊗ (Qᘁ : C) :=
    e _ ((φ U V V U).inv ≫ K _)
  let ℓ (X : C) : X ⊗ (Xᘁ : C) ⟶ F :=
    (twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ j X
  -- a word between the sides, curried
  have key : ∀ {s t : List (TangleEnd C)} {W W' : C} {w : List (Sl C)} (h : IsPath s w t)
      (a : lineObj s ≅ W) (b : lineObj t ≅ W') (f : W ⟶ W')
      (_ : evalPath id boxMap w h ≫ b.hom = a.hom ≫ f) (G : Val C),
      f ≫ e W' ((padIso l r t ≪≫ whiskerLeftIso P (whiskerRightIso b Q)).inv ≫
          G (l ++ (t ++ r))) =
        e W ((padIso l r s ≪≫ whiskerLeftIso P (whiskerRightIso a Q)).inv ≫
          pullW (w.map (Slice.whisker · l r)) G (l ++ (s ++ r))) := by
    intro s t W W' w h a b f hf G
    rw [← he, pullW_whisker h, padEnds_eq_padIso]
    have : evalPath id boxMap w h = a.hom ≫ f ≫ b.inv := by rw [← reassoc_of% hf]; simp
    simp [this, P, Q]
  have dU : ∀ ⦃A B : C⦄ (f : A ⟶ B) (V : C),
      f ▷ ((Vᘁ : C) ⊗ (V ⊗ (Bᘁ : C))) ≫ k B V = A ◁ (Vᘁ : C) ◁ V ◁ (fᘁ) ≫ k A V := by
    intro A B f V
    refine (key (show IsPath (fourLine A V V B)
        [upS [] [(V, false), (V, true), (B, false)] f] (fourLine B V V B) from ⟨rfl, rfl⟩)
      (fourIso A V V B) (fourIso B V V B) _ ?_ K).trans (Eq.trans ?_
      (key (show IsPath (fourLine A V V B)
        [downS [(A, true), (V, false), (V, true)] [] f] (fourLine A V V A) from ⟨rfl, rfl⟩)
      (fourIso A V V B) (fourIso A V V A) _ ?_ K).symm)
    · change (𝟙 (endsObject id (fourLine A V V B)) ≫
          Slice.eval id boxMap (upS [] [(V, false), (V, true), (B, false)] f) ≫
          𝟙 (endsObject id (fourLine B V V B))) ≫ _ = _
      simp only [upS, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
        Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons, fourIso,
        tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
        Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
      dsimp [endObject]; simp only [whiskerLeftIso_hom]
      monoidal
    · refine congrArg _ (congrArg _ ?_)
      simpa [upS, downS, arrowS, Slice.whisker] using hU f V
    · change (𝟙 (endsObject id (fourLine A V V B)) ≫
          Slice.eval id boxMap (downS [(A, true), (V, false), (V, true)] [] f) ≫
          𝟙 (endsObject id (fourLine A V V A))) ≫ _ = _
      simp only [downS, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
        Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons, fourIso,
        tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
        Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
      dsimp [endObject]; simp only [whiskerLeftIso_hom]
      monoidal
  have dV : ∀ (U : C) ⦃A B : C⦄ (f : A ⟶ B),
      U ◁ (fᘁ) ▷ (A ⊗ (Uᘁ : C)) ≫ k U A = U ◁ (Bᘁ : C) ◁ f ▷ (Uᘁ : C) ≫ k U B := by
    intro U A B f
    refine (key (show IsPath (fourLine U B A U)
        [downS [(U, true)] [(A, true), (U, false)] f] (fourLine U A A U) from ⟨rfl, rfl⟩)
      (fourIso U B A U) (fourIso U A A U) _ ?_ K).trans (Eq.trans ?_
      (key (show IsPath (fourLine U B A U)
        [upS [(U, true), (B, false)] [(U, false)] f] (fourLine U B B U) from ⟨rfl, rfl⟩)
      (fourIso U B A U) (fourIso U B B U) _ ?_ K).symm)
    · change (𝟙 (endsObject id (fourLine U B A U)) ≫
          Slice.eval id boxMap (downS [(U, true)] [(A, true), (U, false)] f) ≫
          𝟙 (endsObject id (fourLine U A A U))) ≫ _ = _
      simp only [downS, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
        Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons, fourIso,
        tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
        Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
      dsimp [endObject]; simp only [whiskerLeftIso_hom]
      monoidal
    · refine congrArg _ (congrArg _ ?_)
      simpa [upS, downS, arrowS, Slice.whisker] using hV U f
    · change (𝟙 (endsObject id (fourLine U B A U)) ≫
          Slice.eval id boxMap (upS [(U, true), (B, false)] [(U, false)] f) ≫
          𝟙 (endsObject id (fourLine U B B U))) ≫ _ = _
      simp only [upS, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
        Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons, fourIso,
        tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
        Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
      dsimp [endObject]; simp only [whiskerLeftIso_hom]
      monoidal
  -- the legs on `X ⊗ Xᘁ`
  let t (A B : C) : A ⊗ (Bᘁ : C) ≅ (Bᘁ : C) ⊗ A :=
    whiskerRightIso (twist A) (Bᘁ : C) ≪≫ β_ A (Bᘁ : C)
  have hℓ : ∀ (R : C) {Z : C} (g : ∀ X : C, (X ⊗ (Xᘁ : C)) ⊗ R ⟶ Z),
      (∀ ⦃A B : C⦄ (f : A ⟶ B), f ▷ (Bᘁ : C) ▷ R ≫ g B = (A ◁ (fᘁ)) ▷ R ≫ g A) →
        ∃ h : F ⊗ R ⟶ Z, ∀ X : C, ℓ X ▷ R ≫ h = g X := by
    intro R Z g hg
    obtain ⟨a, ha, -⟩ := existsUnique_whisker_comp hj (𝟙_ C) R
      (fun X => (λ_ _).hom ≫ (t X X).inv ▷ R ≫ g X) fun A B f => by
        have h₁ : ((fᘁ) ▷ A) ≫ (t A A).inv = (t A B).inv ≫ A ◁ (fᘁ) := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
          simp [t]
          exact whisker_exchange _ _
        have h₂ : ((Bᘁ : C) ◁ f) ≫ (t B B).inv = (t A B).inv ≫ f ▷ (Bᘁ : C) := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
          simp [t]
          rw [← whiskerLeft_comp, ← whiskerLeft_comp, twist_naturality]
        simp only [leftUnitor_naturality_assoc, ← comp_whiskerRight_assoc, h₁, h₂]
        simp only [comp_whiskerRight, Category.assoc, hg f]
    refine ⟨(λ_ _).inv ≫ a, fun X => ?_⟩
    rw [leftUnitor_inv_naturality_assoc]
    have : ℓ X = (t X X).hom ≫ j X := by simp [ℓ, t]
    rw [this, comp_whiskerRight, whiskerLeft_comp, Category.assoc, ha]
    simp
  have hext : ∀ (R : C) {Z : C} (g h : F ⊗ R ⟶ Z),
      (∀ X : C, ℓ X ▷ R ≫ g = ℓ X ▷ R ≫ h) → g = h := by
    intro R Z g h hgh
    refine (cancel_epi (λ_ (F ⊗ R)).hom).1 (whisker_hom_ext hj _ _ fun X => ?_)
    have : ℓ X = (t X X).hom ≫ j X := by simp [ℓ, t]
    have h' := hgh X
    rw [this, comp_whiskerRight, Category.assoc, Category.assoc, cancel_epi] at h'
    simp [h']
  have hleg : ∀ (X : C) (H : Val C) (G : Val C), IsLift j l r true G H →
      ℓ X ≫ e F (ψ.inv ≫ H (l ++ (F, true) :: r)) =
        e _ ((χ X).inv ≫ G (l ++ (pairLine true X X ++ r))) := by
    intro X H G hH
    rw [← hH X]
    refine key (show IsPath (pairLine true X X) [legS j [] [] true X] [(F, true)] from ⟨rfl, rfl⟩)
      (pr X) (ρ_ F) _ ?_ H |>.trans ?_
    · change (𝟙 (endsObject id (pairLine true X X)) ≫
          Slice.eval id boxMap (legS j [] [] true X) ≫ 𝟙 (endsObject id [(F, true)])) ≫ _ = _
      simp only [legS, legBox, pairIso, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
        Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons, ℓ, pr,
        tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
        Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
      dsimp [endObject]; simp only [whiskerLeftIso_hom, whiskerRightIso_hom]
      monoidal
    · simp [legS, Slice.whisker, χ]
  have main := Lyubashenko.closingPoint k ℓ hℓ hext dU dV α
    (e F (ψ.inv ≫ H₁ (l ++ (F, true) :: r))) (e F (ψ.inv ≫ H₂ (l ++ (F, true) :: r)))
    (fun X => by
      rw [hleg X H₁ K₁ hH₁, h₁]
      refine Eq.trans ?_ ((key (show IsPath (pairLine true X X)
          [(⟨[(X, true), (X, false)], .cup (X, true), []⟩ : Sl C)] (fourLine X X X X) from
            ⟨rfl, rfl⟩) (pr X) (fourIso X X X X)
          (𝟙 _ ⊗≫ (X ⊗ (Xᘁ : C)) ◁ η_ X (Xᘁ : C) ⊗≫ 𝟙 _) ?_ K).symm.trans ?_)
      · simp [Slice.whisker, χ]
      · change (𝟙 (endsObject id (pairLine true X X)) ≫
            Slice.eval id boxMap ⟨[(X, true), (X, false)], .cup (X, true), []⟩ ≫
            𝟙 (endsObject id (fourLine X X X X))) ≫ _ = _
        simp only [Slice.eval, padEnds, Generator.eval, cupMap, Generator.src,
          Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons, fourIso,
          pr, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
          Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
        dsimp [endObject, TangleEnd.flip]; simp only [whiskerLeftIso_hom]
        monoidal
      · monoidal)
    (fun X => by
      rw [hleg X H₂ K₂ hH₂, h₂]
      refine Eq.trans ?_ ((key (show IsPath (pairLine true X X)
          [(⟨[], .cup (X, true), [(X, true), (X, false)]⟩ : Sl C)] (fourLine X X X X) from
            ⟨rfl, rfl⟩) (pr X) (fourIso X X X X)
          (𝟙 _ ⊗≫ η_ X (Xᘁ : C) ▷ (X ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _) ?_ K).symm.trans ?_)
      · simp [Slice.whisker, χ]
      · change (𝟙 (endsObject id (pairLine true X X)) ≫
            Slice.eval id boxMap ⟨[], .cup (X, true), [(X, true), (X, false)]⟩ ≫
            𝟙 (endsObject id (fourLine X X X X))) ≫ _ = _
        simp only [Slice.eval, padEnds, Generator.eval, cupMap, Generator.src,
          Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons, fourIso,
          pr, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil,
          Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_inv]
        dsimp [endObject, TangleEnd.flip]; simp only [whiskerLeftIso_hom]
        monoidal
      · monoidal)
  have hp : ∀ H : Val C, pullW [pointS l r α] H (l ++ r) =
      (padIso l r []).hom ≫ (e (𝟙_ C)).symm (α ≫ e F (ψ.inv ≫ H (l ++ (F, true) :: r))) := by
    intro H
    rw [← he, Equiv.symm_apply_apply]
    refine (pullW_singleton_src (pointS l r α) H).trans ?_
    have k : ∀ {A A' B V W P Q : C} (p : A ≅ P ⊗ (V ⊗ Q)) (q : B ≅ P ⊗ (A' ⊗ Q)) (a : V ⟶ W)
        (u : A' ≅ W) (x : B ⟶ 𝟙_ C),
        (p.hom ≫ P ◁ ((a ≫ u.inv) ▷ Q) ≫ q.inv) ≫ x =
          p.hom ≫ P ◁ (a ▷ Q) ≫ (q ≪≫ whiskerLeftIso P (whiskerRightIso u Q)).inv ≫ x := by
      intros; simp
    exact (congrArg (· ≫ _) (padEnds_eq_padIso l r (α ≫ (ρ_ F).inv : Box C [] [(F, true)]))).trans
      (k (padIso l r []) (padIso l r [(F, true)]) α (ρ_ F) _)
  rw [closeV_eq hj hH₁, closeV_eq hj hH₂, hp, hp, main]

end Lyubashenko.Contraction
