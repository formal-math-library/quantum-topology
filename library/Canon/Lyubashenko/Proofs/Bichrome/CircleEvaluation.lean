import Canon.Lyubashenko.Proofs.Bichrome.CircleAlgebra
import Canon.Lyubashenko.Proofs.Contraction.Legs
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Diagram

/-!
# A kinked circle round a bundle as a coupon on a leg of the coend

A form on the coend beside the line of a bundle that restricts on every leg to the body of a
kinked circle gives, as a coupon on the leg, the words of that circle, and at an element of the
coend the full turn of the bundle.

## Main results

* `Lyubashenko.Bichrome.same_form_leg`: a closed strand with any body.
* `Lyubashenko.Bichrome.same_circleForm_leg`: the circle for every colour.
* `Lyubashenko.Bichrome.same_circleForm_point`: the element put in.
-/

open CategoryTheory MonoidalCategory ExactPairing
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Canon.Skein.RibbonLevel Generator

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] {F : C}

/-- The form of a circle, as a coupon from the bundle beside the coend to the bundle. -/
def formBox (s : List (TangleEnd C)) (Φ : lineObj s ⊗ F ⟶ lineObj s) :
    Box C (s ++ [(F, true)]) s :=
  (endsSnocIso id s (F, true)).hom ≫ Φ

/-- A strand that passes the bundle twice with a curl. -/
def circleBodyDiagram (o : Bool) (s : List (TangleEnd C)) (X : C) :
    SlicedTangle C (Box C) (s ++ [(X, true)]) (s ++ [(X, true)]) :=
  ((⟨braidWord o s [(X, true)], isPath_braidWord o s [(X, true)]⟩ :
      SlicedTangle C (Box C) _ _).comp
    ⟨braidWord o [(X, true)] s, isPath_braidWord o [(X, true)] s⟩).comp
      ((⟨curlWord (X, true) o, isPath_curlWord (X, true) o⟩ :
        SlicedTangle C (Box C) [(X, true)] [(X, true)]).whiskerLeft s)

theorem eval_circleBodyDiagram (o : Bool) (s : List (TangleEnd C)) (X : C) :
    (circleBodyDiagram o s X).eval id boxMap = (endsSnocIso id s (X, true)).hom ≫
      circleBody o (lineObj s) X ≫ (endsSnocIso id s (X, true)).inv := by
  have hk : (⟨curlWord (X, true) o, isPath_curlWord (X, true) o⟩ :
      SlicedTangle C (Box C) [(X, true)] [(X, true)]).eval id boxMap = kinkMap o X ▷ 𝟙_ C :=
    evalPath_kinkWord o X
  rw [circleBodyDiagram, eval_comp, eval_comp, eval_crossingDiagram, eval_crossingDiagram,
    eval_whiskerLeft, hk, circleBody]
  have k : ∀ {A W P Q : C} (i : P ≅ A ⊗ (W ⊗ 𝟙_ C)) (q : Q ≅ (W ⊗ 𝟙_ C) ⊗ A)
      (f : A ⊗ (W ⊗ 𝟙_ C) ⟶ (W ⊗ 𝟙_ C) ⊗ A) (g : (W ⊗ 𝟙_ C) ⊗ A ⟶ A ⊗ (W ⊗ 𝟙_ C))
      (h : W ⟶ W),
      (i ≪≫ whiskerLeftIso A (ρ_ W)).inv ≫
          ((i.hom ≫ f ≫ q.inv) ≫ q.hom ≫ g ≫ i.inv) ≫ (i.hom ≫ A ◁ (h ▷ 𝟙_ C) ≫ i.inv) =
        ((A ◁ (ρ_ W).inv ≫ f ≫ g ≫ A ◁ (ρ_ W).hom) ≫ A ◁ h) ≫
          (i ≪≫ whiskerLeftIso A (ρ_ W)).inv := by
    intro A W P Q i q f g h
    have e : A ◁ (ρ_ W).hom ≫ A ◁ h ≫ A ◁ (ρ_ W).inv = A ◁ (h ▷ 𝟙_ C) := by monoidal
    simp
  rw [← cancel_epi (endsSnocIso id s (X, true)).inv, Iso.inv_hom_id_assoc]
  refine (k (tensorListAppendIso (endObject id) s [(X, true)])
    (tensorListAppendIso (endObject id) [(X, true)] s) _ _ (kinkMap o X)).trans ?_
  refine congrArg (· ≫ _) ?_
  refine (congrArg (· ≫ lineObj s ◁ kinkMap o X) (overUnder_singleton (lineObj s) X o)).trans ?_
  simp only [Category.assoc]

/-- A form that restricts on a leg to a body `g` of a closed strand is, as a coupon on the leg,
every word for `g` closed up by a maximum. -/
theorem same_form_leg {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} (s : List (TangleEnd C)) {X : C}
    (D : SlicedTangle C (Box C) (s ++ [(X, true)]) (s ++ [(X, true)]))
    {g : lineObj s ⊗ X ⟶ lineObj s ⊗ X}
    (hD : D.eval id boxMap =
      (endsSnocIso id s (X, true)).hom ≫ g ≫ (endsSnocIso id s (X, true)).inv)
    {Φ : lineObj s ⊗ F ⟶ lineObj s}
    (hΦ : lineObj s ◁ ((twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ j X) ≫ Φ =
      (α_ (lineObj s) X (Xᘁ : C)).inv ≫ g ▷ (Xᘁ : C) ≫
        (α_ (lineObj s) X (Xᘁ : C)).hom ≫ lineObj s ◁ pivotalEvaluation X ≫
          (ρ_ (lineObj s)).hom) :
    Same [legS j s [] true X, (⟨[], .coupon (formBox s Φ), []⟩ : Sl C)]
      (D.slices.map (Slice.whisker · [] [(X, false)]) ++ [⟨s, .cap (X, true), []⟩]) := by
  let D₁ : SlicedTangle C (Box C) (s ++ [(X, true), (X, false)]) s :=
    ((couponDiagram (legBox j true X)).whiskerLeft s).comp (couponDiagram (formBox s Φ))
  let D₂ : SlicedTangle C (Box C) (s ++ [(X, true), (X, false)]) s :=
    (((D.whiskerRight [(X, false)]).copy
      (List.append_assoc s [(X, true)] [(X, false)]) (List.append_assoc s [(X, true)] [(X, false)]))
      ).comp
        (((ofGenerator (cap (X, true))).whiskerLeft s).copy
          (by simp [Generator.src, TangleEnd.flip]) (by simp [Generator.tgt]))
  have h₁ : D₁.slices = [legS j s [] true X, ⟨[], .coupon (formBox s Φ), []⟩] := by
    simp [D₁, SlicedTangle.comp, SlicedTangle.whiskerLeft, ofGenerator, legS,
      Slice.whisker]
  have h₂ : D₂.slices =
      D.slices.map (Slice.whisker · [] [(X, false)]) ++ [⟨s, .cap (X, true), []⟩] := by
    simp [D₂, SlicedTangle.comp, SlicedTangle.copy, SlicedTangle.whiskerLeft,
      SlicedTangle.whiskerRight, ofGenerator, Slice.whisker]
  refine ⟨s ++ [(X, true), (X, false)], s, h₁ ▸ D₁.isPath, h₂ ▸ D₂.isPath, ?_⟩
  refine (evalPath_heq_eq id boxMap h₁ D₁.isPath).trans
    (Eq.trans ?_ (evalPath_heq_eq id boxMap h₂ D₂.isPath).symm)
  show D₁.eval id boxMap = D₂.eval id boxMap
  have e₁ : D₁.eval id boxMap = (tensorListAppendIso (endObject id) s [(X, true), (X, false)]).hom ≫
      lineObj s ◁ (X ◁ (ρ_ (Xᘁ : C)).hom) ≫
        lineObj s ◁ ((twist X).hom ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ j X) ≫ Φ := by
    refine (eval_comp id boxMap _ _).trans ((congrArg₂ (· ≫ ·)
      ((eval_whiskerLeft id boxMap s _).trans (congrArg (padLeft id s)
        (eval_couponDiagram id boxMap (legBox j true X))))
      (eval_couponDiagram id boxMap (formBox s Φ))).trans ?_)
    simp only [padLeft, formBox, endsSnocIso, Iso.trans_hom, whiskerLeftIso_hom]
    simp [boxMap, legBox, pairIso, tensorListSingletonIso, endObject]
    erw [Iso.inv_hom_id_assoc]
    simp
  simp only [e₁, D₂]
  rw [hΦ, eval_comp, eval_copy, eval_copy, eval_whiskerRight, eval_whiskerLeft,
    eval_ofGenerator, hD]
  have k : ∀ {A W W' L B B' S₀ : C} (i : L ≅ A ⊗ (W ⊗ 𝟙_ C)) (j : B ≅ L ⊗ (W' ⊗ 𝟙_ C))
      (m : B' ≅ A ⊗ (W ⊗ (W' ⊗ 𝟙_ C))) (e : B' = B) (n : S₀ ≅ A ⊗ 𝟙_ C) (q : A = S₀)
      (g : A ⊗ W ⟶ A ⊗ W) (ε : W ⊗ W' ⟶ 𝟙_ C),
      j.hom ≫ i.hom ▷ (W' ⊗ 𝟙_ C) = eqToHom e.symm ≫ m.hom ≫
          A ◁ (W ◁ (λ_ (W' ⊗ 𝟙_ C)).inv ≫ (α_ W (𝟙_ C) (W' ⊗ 𝟙_ C)).inv) ≫ (α_ _ _ _).inv →
      eqToHom q ≫ n.hom = (ρ_ A).inv →
      m.hom ≫ A ◁ (W ◁ (ρ_ W').hom) ≫ (α_ A W W').inv ≫ g ▷ W' ≫ (α_ A W W').hom ≫ A ◁ ε ≫
          (ρ_ A).hom =
        (eqToHom e ≫ (j.hom ≫ ((i ≪≫ whiskerLeftIso A (ρ_ W)).hom ≫ g ≫
          (i ≪≫ whiskerLeftIso A (ρ_ W)).inv) ▷ (W' ⊗ 𝟙_ C) ≫ j.inv) ≫ eqToHom e.symm) ≫
          eqToHom rfl ≫ (m.hom ≫ A ◁ (W ◁ (ρ_ W').hom ≫ ε) ≫ n.inv) ≫ eqToHom q.symm := by
    intro A W W' L B B' S₀ i j m e n q g ε h₁ h₂
    subst e q
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₁ h₂ ⊢
    obtain rfl : n = (ρ_ A).symm := Iso.ext h₂
    have h₃ : i.inv ▷ (W' ⊗ 𝟙_ C) ≫ j.inv = (α_ _ _ _).hom ≫
        A ◁ ((α_ W (𝟙_ C) (W' ⊗ 𝟙_ C)).hom ≫ W ◁ (λ_ (W' ⊗ 𝟙_ C)).hom) ≫ m.inv := by
      have := congrArg Iso.inv (Iso.ext h₁ : j ≪≫ whiskerRightIso i _ =
        m ≪≫ whiskerLeftIso A (whiskerLeftIso W (λ_ (W' ⊗ 𝟙_ C)).symm ≪≫ (α_ _ _ _).symm) ≪≫
          (α_ _ _ _).symm)
      simpa only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv,
        whiskerLeft_comp, Category.assoc] using this
    simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      comp_whiskerRight, Category.assoc]
    rw [reassoc_of% h₁, reassoc_of% h₃]
    simp only [Iso.inv_hom_id_assoc, Iso.symm_inv]
    monoidal
  simp only [padLeft, padRight, Category.assoc]
  refine (k (tensorListAppendIso (endObject id) s [(X, true)])
    (tensorListAppendIso (endObject id) (s ++ [(X, true)]) [(X, false)])
    (tensorListAppendIso (endObject id) s [(X, true), (X, false)])
    (congrArg lineObj (by simp)) (tensorListAppendIso (endObject id) s [])
    (congrArg lineObj (List.append_nil s).symm) g
    (pivotalEvaluation X) ?_ ?_).trans ?_
  · exact tensorListAppendIso_assoc (endObject id) s [(X, true)] [(X, false)]
  · rw [tensorListAppendIso_nil_right]
    simp
  · simp only [Category.assoc, pivotalEvaluation_eq_leftEvaluation]
    rfl

/-- The form of the circle on a leg is the kinked circle of that colour. -/
theorem same_circleForm_leg {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} (o : Bool) (s : List (TangleEnd C))
    {Φ : lineObj s ⊗ F ⟶ lineObj s}
    (hΦ : ∀ U : C, lineObj s ◁ ((twist U).hom ▷ (Uᘁ : C) ≫ (β_ U (Uᘁ : C)).hom ≫ j U) ≫ Φ =
      (α_ (lineObj s) U (Uᘁ : C)).inv ≫ circleBody o (lineObj s) U ▷ (Uᘁ : C) ≫
        (α_ (lineObj s) U (Uᘁ : C)).hom ≫ lineObj s ◁ pivotalEvaluation U ≫
          (ρ_ (lineObj s)).hom) (X : C) :
    Same [legS j s [] true X, (⟨[], .coupon (formBox s Φ), []⟩ : Sl C)]
      ((braidWord o s [(X, true)]).map (Slice.whisker · [] [(X, false)]) ++
        ((braidWord o [(X, true)] s).map (Slice.whisker · [] [(X, false)]) ++
          ((curlWord (X, true) o).map (Slice.whisker · s [(X, false)]) ++
            [⟨s, .cap (X, true), []⟩]))) := by
  have e : (circleBodyDiagram o s X).slices.map (Slice.whisker · [] [(X, false)]) =
      (braidWord o s [(X, true)]).map (Slice.whisker · [] [(X, false)]) ++
        ((braidWord o [(X, true)] s).map (Slice.whisker · [] [(X, false)]) ++
          (curlWord (X, true) o).map (Slice.whisker · s [(X, false)])) := by
    simp [circleBodyDiagram, SlicedTangle.comp, SlicedTangle.whiskerLeft, Slice.whisker]
  have h := same_form_leg s _ (eval_circleBodyDiagram o s X) (hΦ X)
  rw [e] at h
  simpa using h

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The coupon of a scalar. -/
def scalarBox (δ : k) : Box C [] [] := δ • 𝟙 (lineObj ([] : List (TangleEnd C)))

/-- The form of the circle at the element put in is the full turn of the bundle with the scalar
of the circle. -/
theorem same_circleForm_point {α : 𝟙_ C ⟶ F} (o : Bool) (s : List (TangleEnd C))
    {Φ : lineObj s ⊗ F ⟶ lineObj s} {δ : k}
    (hα : lineObj s ◁ α ≫ Φ = δ • ((ρ_ (lineObj s)).hom ≫ kinkMap (!o) (lineObj s))) :
    Same [pointS s [] α, (⟨[], .coupon (formBox s Φ), []⟩ : Sl C)]
      ((⟨[], .coupon (scalarBox δ), s⟩ : Sl C) :: fullTurnWord (!o) s) := by
  let p : Box C [] [(F, true)] := α ≫ (ρ_ F).inv
  let D₁ : SlicedTangle C (Box C) s s :=
    (((couponDiagram p).whiskerLeft s).copy (List.append_nil s) rfl).comp
      (couponDiagram (formBox s Φ))
  let D₂ : SlicedTangle C (Box C) s s :=
    ((couponDiagram (scalarBox (C := C) δ)).whiskerRight s).comp
      ⟨fullTurnWord (!o) s, isPath_fullTurnWord (!o) s⟩
  have h₁ : D₁.slices = [pointS s [] α, ⟨[], .coupon (formBox s Φ), []⟩] := by
    simp [D₁, p, SlicedTangle.comp, SlicedTangle.copy, SlicedTangle.whiskerLeft, ofGenerator,
      pointS, Slice.whisker]
  have h₂ : D₂.slices = (⟨[], .coupon (scalarBox δ), s⟩ : Sl C) :: fullTurnWord (!o) s := by
    simp [D₂, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator, Slice.whisker]
  refine ⟨s, s, h₁ ▸ D₁.isPath, h₂ ▸ D₂.isPath, ?_⟩
  refine (evalPath_heq_eq id boxMap h₁ D₁.isPath).trans
    (Eq.trans ?_ (evalPath_heq_eq id boxMap h₂ D₂.isPath).symm)
  show D₁.eval id boxMap = D₂.eval id boxMap
  have ht : (⟨fullTurnWord (!o) s, isPath_fullTurnWord (!o) s⟩ :
      SlicedTangle C (Box C) s s).eval id boxMap = kinkMap (!o) (lineObj s) := by
    cases o
    · exact eval_fullTurn_pos id boxMap s
    · exact eval_fullTurn_neg id boxMap s
  refine ((eval_comp id boxMap _ _).trans (congrArg₂ (· ≫ ·)
    ((eval_copy id boxMap _ _ _).trans (congrArg
      (fun f => eqToHom _ ≫ f ≫ eqToHom _)
      ((eval_whiskerLeft id boxMap s _).trans (congrArg (padLeft id s)
        (eval_couponDiagram id boxMap p)))))
    (eval_couponDiagram id boxMap (formBox s Φ)))).trans
      (Eq.trans ?_ ((eval_comp id boxMap _ _).trans (congrArg₂ (· ≫ ·)
        ((eval_whiskerRight id boxMap _ s).trans (congrArg (padRight id · s)
          (eval_couponDiagram id boxMap (scalarBox (C := C) δ)))) ht)).symm)
  simp only [p, boxMap, padLeft, padRight, formBox, scalarBox, endsSnocIso]
  have hn : (tensorListAppendIso (endObject id) s []).hom =
      eqToHom (congrArg lineObj (List.append_nil s)) ≫ (ρ_ (lineObj s)).inv := by
    rw [tensorListAppendIso_nil_right]
  simp [hn, endObject, tensorListSingletonIso]
  erw [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  simp
  erw [hα]
  simp
  erw [MonoidalLinear.smul_whiskerRight]
  simp

end Lyubashenko.Bichrome
