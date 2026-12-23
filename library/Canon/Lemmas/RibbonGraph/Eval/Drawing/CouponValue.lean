/-
The value of the drawing of a coupon.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.CouponWord
import Canon.Lemmas.RibbonGraph.Eval.Drawing.PlugWord
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Structure
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Words
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingVal
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.EvalLaws.RecolourValue

/-!
# The value of the drawing of a coupon

Cut along its tail, the drawing of a coupon reads as the nested caps of the word of its bottom
base. Below nested caps the plug of a coupon is its colour again, so the value of the drawing is
the colour of the coupon.

* `RibbonGraphB.eq_capsWord_of_isPath`: a word of caps with the lengths of nested caps is a word
  of nested caps.
* `RibbonDiagramB.hasValue_coupon`: the value of the drawing of a coupon.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB Autonomous Autonomous.WordCat

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u}

/-- **The word of nested caps is determined by the number of strands to the left of each
cap.** -/
theorem eq_capsWord_of_isPath (w : List (V × Bool)) (L R v' : List Bool) (W : List (Slab sig))
    (hl : List.Forall₂ (fun k s => s.left.length = L.length + k ∧ ∃ b, s.gen = Gen.cap b)
      (List.range w.length).reverse W)
    (h : IsPath (L ++ ((w.map fun x => !x.2) ++ ((w.map Prod.snd).reverse ++ R))) W v') :
    W = capsWord w L R ∧ v' = L ++ R := by
  induction w generalizing L R W v' with
  | nil =>
    cases hl
    exact ⟨rfl, (show L ++ R = v' from h).symm⟩
  | cons x w ih =>
    rw [show (List.range (x :: w).length).reverse =
      (List.range w.length).reverse.map (· + 1) ++ [0] by
        simp [List.range_succ_eq_map, List.map_reverse]] at hl
    obtain ⟨W₁, W₂, h1, h2, rfl⟩ : ∃ W₁ W₂, List.Forall₂ _ _ W₁ ∧ List.Forall₂ _ [0] W₂ ∧
        W = W₁ ++ W₂ :=
      ⟨_, _, List.forall₂_take_append _ _ _ (List.Forall₂.flip hl) |>.flip,
        List.forall₂_drop_append _ _ _ (List.Forall₂.flip hl) |>.flip,
        (List.take_append_drop _ W).symm⟩
    obtain ⟨s, rfl⟩ : ∃ s, W₂ = [s] := List.length_eq_one_iff.1 h2.length_eq.symm
    obtain ⟨⟨hs, b, hb⟩, -⟩ := List.forall₂_cons.1 h2
    obtain ⟨m, hm₁, hm₂, hm₃⟩ := isPath_append_iff.1 h
    have h1' : List.Forall₂
        (fun k s => s.left.length = (L ++ [!x.2]).length + k ∧ ∃ b, s.gen = Gen.cap b)
        (List.range w.length).reverse W₁ := by
      refine (List.forall₂_map_left_iff.1 h1).imp fun k s hk => ⟨?_, hk.2⟩
      rw [hk.1]
      simp only [List.length_append, List.length_singleton]
      ring
    obtain ⟨rfl, rfl⟩ := ih (L ++ [!x.2]) (x.2 :: R) m W₁ h1' (by simpa using hm₁)
    have hsrc : L ++ ([!x.2, x.2] ++ R) = s.left ++ ([!b, b] ++ s.right) := by
      have e : L ++ [!x.2] ++ x.2 :: R = s.left ++ (s.gen.dom ++ s.right) := hm₂
      rw [hb] at e
      simpa [Gen.dom] using e
    obtain ⟨hL, hrest⟩ := List.append_inj hsrc (by rw [hs, add_zero])
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrest
    obtain ⟨-, hbx, hR⟩ := hrest
    obtain ⟨left, gen, right⟩ := s
    simp only at hb hL hR
    subst hb hL hR hbx
    exact ⟨rfl, (show L ++ ([] ++ R) = v' from hm₃).symm.trans (by simp)⟩

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- A morphism put in to the right of a word and followed by a family of morphisms between
products: equal words give the same morphism, up to the comparisons of the products. -/
theorem plugged_cast {P P' T T' F : List (V × Bool)} (eP : P = P') (eT : T = T')
    (q : 𝟙_ V ⟶ listObj signedObj F)
    (G : ∀ vb vt : List (V × Bool), listObj signedObj vb ⟶ listObj signedObj vt) :
    (ρ_ _).inv ≫ listObj signedObj P ◁ q ≫ (appIso signedObj P F).inv ≫ G (P ++ F) T =
      (castIso signedObj eP).hom ≫ ((ρ_ _).inv ≫ listObj signedObj P' ◁ q ≫
        (appIso signedObj P' F).inv ≫ G (P' ++ F) T') ≫ (castIso signedObj eT).inv := by
  subst eP eT
  simp

end RibbonGraphB

namespace RibbonDiagramB

open TangleB.RibbonCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : FreeMonoidalCategory (C × Bool)} (f : obj X ⟶ obj Y)
  (c : Fin (couponDrawing f).graph.coupons)

/-- The opposite of the word of the bottom base of the coupon is the row below it. -/
theorem flipWord_baseWord_couponDrawing :
    flipWord ((couponDrawing f).baseWord c false) = ends X := by
  show (((legList X Y false).map fun z => (legEquivFin X Y z.1, z.2)).map _).map _ = _
  simp only [legList, Bool.false_eq_true, if_false]
  erw [List.map_ofFn, List.map_ofFn, List.map_ofFn]
  refine (congrArg List.ofFn (funext fun j => ?_)).trans (List.ofFn_getElem (xs := ends X))
  show (legCol ((legEquivFin X Y).symm (legEquivFin X Y (Sum.inl j))),
    !((true == legDir ((legEquivFin X Y).symm (legEquivFin X Y (Sum.inl j)))) == false)) = _
  rw [Equiv.symm_apply_apply]
  exact Prod.ext rfl (by
    cases h : legDir (Sum.inl j : Leg X Y) <;> simpa [legDir, rowEnd] using h.symm)

/-- The word of the top base of the coupon is the row above it. -/
theorem baseWord_true_couponDrawing : (couponDrawing f).baseWord c true = ends Y := by
  show ((legList X Y true).map fun z => (legEquivFin X Y z.1, z.2)).map _ = _
  simp only [legList, if_true]
  erw [List.map_ofFn, List.map_ofFn]
  refine (congrArg List.ofFn (funext fun j => ?_)).trans (List.ofFn_getElem (xs := ends Y))
  show (legCol ((legEquivFin X Y).symm (legEquivFin X Y (Sum.inr j))),
    (false == legDir ((legEquivFin X Y).symm (legEquivFin X Y (Sum.inr j)))) == false) = _
  rw [Equiv.symm_apply_apply]
  exact Prod.ext rfl (by
    cases h : legDir (Sum.inr j : Leg X Y) <;> simpa [legDir, rowEnd] using h.symm)

/-- The colour of the coupon between the products of its words is the morphism, between the
comparisons of the objects of the rows with the products. -/
theorem couponHom_couponDrawing (eX : ends X = flipWord ((couponDrawing f).baseWord c false))
    (eY : ends Y = (couponDrawing f).baseWord c true) :
    (rowListIso X).hom ≫ ((castIso TangleB.RibbonCat.signedObj eX).hom ≫
      (couponDrawing f).couponHom c ≫
      (castIso TangleB.RibbonCat.signedObj eY).inv) ≫ (rowListIso Y).inv = f := by
  have key : ∀ {l l' : List (C × Bool)} {L₁ L₂ : List C} {S : C} (el : l = l')
      (e₁ : L₁ = l.map TangleB.RibbonCat.signedObj) (e₂ : l'.map TangleB.RibbonCat.signedObj = L₂)
      (e₃ : tensorList L₂ = S) (e₄ : S = tensorList L₁),
      eqToHom (congrArg tensorList e₁) ≫ (tensorListIso TangleB.RibbonCat.signedObj l).hom ≫
        (castIso TangleB.RibbonCat.signedObj el).hom ≫
          (tensorListIso TangleB.RibbonCat.signedObj l').inv ≫
          eqToHom (congrArg tensorList e₂) ≫ eqToHom e₃ ≫ eqToHom e₄ = 𝟙 (tensorList L₁) := by
    intro l l' L₁ L₂ S el e₁ e₂ e₃ e₄
    subst el e₁ e₂ e₃
    simp
  have key' : ∀ {l l' : List (C × Bool)} {L₁ L₂ : List C} (el : l = l')
      (e₁ : L₁ = l.map TangleB.RibbonCat.signedObj) (e₂ : L₂ = l'.map TangleB.RibbonCat.signedObj)
      (e₃ : tensorList L₁ = tensorList L₂),
      eqToHom e₃ ≫ eqToHom (congrArg tensorList e₂) ≫
        (tensorListIso TangleB.RibbonCat.signedObj l').hom ≫
          (castIso TangleB.RibbonCat.signedObj el).inv ≫
            (tensorListIso TangleB.RibbonCat.signedObj l).inv ≫
              eqToHom (congrArg tensorList e₁.symm) =
        𝟙 (tensorList L₁) := by
    intro l l' L₁ L₂ el e₁ e₂ e₃
    subst el e₁ e₂
    simp
  have h1 := key eX (endObjs_eq_map' X)
    ((couponDrawing f).map_signedObj_flipWord_baseWord c) rfl (couponGraph_baseColour X Y c false)
  have h2 := key' eY (endObjs_eq_map' Y)
    ((couponDrawing f).map_signedObj_baseWord_true c).symm
    (couponGraph_baseColour X Y c true).symm
  show ((rowIso X).inv ≫ eqToHom (congrArg tensorList (endObjs_eq_map' X)) ≫
      (tensorListIso TangleB.RibbonCat.signedObj (ends X)).hom) ≫
    ((castIso TangleB.RibbonCat.signedObj eX).hom ≫
      ((tensorListIso TangleB.RibbonCat.signedObj _).inv ≫
      eqToHom (congrArg tensorList ((couponDrawing f).map_signedObj_flipWord_baseWord c)) ≫
        (eqToHom (couponGraph_baseColour X Y c false) ≫ ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) ≫
          eqToHom (couponGraph_baseColour X Y c true).symm) ≫
        eqToHom (congrArg tensorList ((couponDrawing f).map_signedObj_baseWord_true c).symm) ≫
          (tensorListIso TangleB.RibbonCat.signedObj _).hom) ≫
      (castIso TangleB.RibbonCat.signedObj eY).inv) ≫
    (((tensorListIso TangleB.RibbonCat.signedObj (ends Y)).inv ≫
      eqToHom (congrArg tensorList (endObjs_eq_map' Y)).symm) ≫ (rowIso Y).hom) = f
  simp only [eqToHom_refl, Category.id_comp] at h1 h2
  simp only [Category.assoc]
  rw [reassoc_of% h1, Iso.inv_hom_id_assoc]
  refine (congrArg (f ≫ (rowIso Y).inv ≫ ·) ((reassoc_of% h2) _)).trans ?_
  simp

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The drawing of a coupon has the morphism as value.** -/
theorem hasValue_coupon (hθ : TensorCat.IsRibbon θ) :
    HasValue θ (fun hA hB D => D.presentedVal hθ hA hB) (RibbonDiagramB.coupon X Y f) := by
  intro E hE
  show E.presentedVal hθ _ _ = (rowEval X).hom ≫ f ≫ (rowEval Y).inv
  have hann : ∀ r, (couponDrawing f).graph.annular r = false := fun _ => rfl
  rw [Diagram.presentedVal_eq_of_figure_eq hθ _ _ (hE.trans (figure_couponDrawing f).symm),
    Diagram.presentedVal_eq_val hθ _ _ hann,
    Diagram.val_eq_cutting_val hθ hann _ _ (couponCutting f),
    Diagram.Cutting.val_eq_cval hθ (couponCutting f) _ (isCentred_boundary X)
      (isCentred_boundary Y)]
  set c : Fin (couponDrawing f).graph.coupons := (0 : Fin 1)
  set D := couponDrawing f
  set w := D.baseWord c false with hw
  set t := D.baseWord c true with ht
  have eX : ends X = flipWord w := (flipWord_baseWord_couponDrawing f c).symm
  have eY : ends Y = t := (baseWord_true_couponDrawing f c).symm
  have hF : D.footWords [c] = w.reverse ++ t := (List.append_nil _)
  obtain ⟨W, hW, hlen⟩ := exists_isMorseWord_couponCutting f c
  obtain ⟨hp, hcls⟩ := (inCentrePlane_couponCutting f).exists_tangleClass_eq_wordClass
    (couponCutting_coupons f) (isCentred_couponCutting_bottom f) (isCentred_boundary Y)
    (couponCutting_annular f) hW
  have hbot : (couponCutting f).bottom.signs =
      (flipWord w ++ (w.reverse ++ t)).map Prod.snd := by
    rw [(isCentred_couponCutting_bottom f).signs_eq]
    refine congrArg (List.map Prod.snd) ((couponCutting f).colWord_bottom.trans ?_)
    exact congrArg₂ (· ++ ·) ((colWord_boundary X).trans eX) hF
  have htop : (boundary Y).signs = t.map Prod.snd := by rw [signs_boundary, eY]
  have hn : (D.graph.legs c false).length = w.length := (List.length_map _).symm
  obtain ⟨rfl, -⟩ := eq_capsWord_of_isPath w [] (t.map Prod.snd) _ W
    (by rw [hn] at hlen; simpa using hlen) (by
      have h := hbot ▸ hp
      simpa [flipWord, List.map_reverse, Function.comp_def] using h)
  have key : ∀ {b b' s s' : List Bool} (hb : b = b') (hs : s = s')
      (h : IsPath b (capsWord w [] (t.map Prod.snd)) s), ∃ h' : IsPath b'
        (capsWord w [] (t.map Prod.snd)) s', ∀ vb vt,
      (TangleB.FramedHom.stacking.wordClass _ h).cval hθ vb vt =
        (TangleB.FramedHom.stacking.wordClass _ h').cval hθ vb vt ∧
      ((TangleB.FramedHom.stacking.wordClass _ h).NoCircles →
        (TangleB.FramedHom.stacking.wordClass _ h').NoCircles) := by
    intro b b' s s' hb hs h
    subst hb hs
    exact ⟨h, fun _ _ => ⟨rfl, fun h => h⟩⟩
  obtain ⟨hp', hpv⟩ := key hbot htop hp
  have hc : (TangleB.FramedHom.stacking.wordClass _ hp').NoCircles := by
    refine ((hpv [] []).2 ?_)
    rw [← hcls]
    exact Diagram.noCircles_tangleClass _ _ _ _ (couponCutting_annular f)
  have hplug := plug_comp_cval_capsWord hθ w t (D.couponHom c) hp' hc
  set G : ∀ vb vt : List (C × Bool),
      listObj TangleB.RibbonCat.signedObj vb ⟶ listObj TangleB.RibbonCat.signedObj vt :=
    fun vb vt => ((couponCutting f).diagram.tangleClass (couponCutting f).isCut.coupons_eq_zero
      ((couponCutting f).isCut.isCentred (isCentred_boundary X))
        (isCentred_boundary Y)).cval hθ vb vt with hG
  show (boundary X).evalObjIso.hom ≫ (ρ_ _).inv ≫ _ ◁ D.plugs (D.plug θ) [c] ≫
    (appIso TangleB.RibbonCat.signedObj _ (D.footWords [c])).inv ≫ G _ _ ≫ _ = _
  have hconj := evalObjIso_conj_boundary (X := X) (Y := Y) fun vb vt =>
    (ρ_ _).inv ≫ listObj TangleB.RibbonCat.signedObj vb ◁ D.plugs (D.plug θ) [c] ≫
      (appIso TangleB.RibbonCat.signedObj vb (D.footWords [c])).inv ≫ G (vb ++ D.footWords [c]) vt
  simp only [Category.assoc] at hconj
  refine hconj.trans ?_
  refine Eq.trans (by simp only [Category.assoc]) (congrArg
    (fun m => (rowEval X).hom ≫ m ≫ (rowEval Y).inv) (a₁ := (rowListIso X).hom ≫ ((ρ_ _).inv ≫
      listObj TangleB.RibbonCat.signedObj (ends X) ◁ D.plugs (D.plug θ) [c] ≫
        (appIso TangleB.RibbonCat.signedObj (ends X) (D.footWords [c])).inv ≫
          G (ends X ++ D.footWords [c]) (ends Y)) ≫ (rowListIso Y).inv) ?_)
  rw [plugged_cast eX eY (D.plugs (D.plug θ) [c]) G]
  refine Eq.trans ?_ (couponHom_couponDrawing f c eX eY)
  congr 3
  -- the plug below the nested caps
  have key2 : ∀ {F : List (C × Bool)} (q : 𝟙_ C ⟶ listObj TangleB.RibbonCat.signedObj F)
      (q' : 𝟙_ C ⟶ listObj TangleB.RibbonCat.signedObj (w.reverse ++ t)) (e : F = w.reverse ++ t),
      q ≫ (castIso TangleB.RibbonCat.signedObj e).hom = q' →
      (ρ_ _).inv ≫ listObj TangleB.RibbonCat.signedObj (flipWord w) ◁ q ≫
        (appIso TangleB.RibbonCat.signedObj (flipWord w) F).inv ≫ G (flipWord w ++ F) t =
      (ρ_ _).inv ≫ listObj TangleB.RibbonCat.signedObj (flipWord w) ◁ q' ≫
        (appIso TangleB.RibbonCat.signedObj (flipWord w) (w.reverse ++ t)).inv ≫
          G (flipWord w ++ (w.reverse ++ t)) t := by
    intro F q q' e h
    subst e h
    simp
  rw [key2 _ _ hF (D.plugs_singleton (D.plug θ) c (List.append_nil _)), hG]
  simp only [hcls]
  rw [(hpv _ _).1]
  exact congrArg (fun m => m ≫ _) hplug

end RibbonDiagramB

end
