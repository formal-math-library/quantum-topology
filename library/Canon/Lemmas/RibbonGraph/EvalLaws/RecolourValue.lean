/-
The value of a coupon between two ribbons: the value of the diagram with the coupon coloured by
an identity, followed by the colour of the coupon.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.SingleCoupon
import Canon.Lemmas.RibbonGraph.EvalLaws.ThroughRibbon
import Canon.Lemmas.RibbonGraph.EvalLaws.PlugUnit
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingExists
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingVal
import Canon.Lemmas.Tangle.Coloured.NaturalityPlug

/-!
# The value of a coupon between two ribbons

Let `D` be a ribbon diagram that consists of one coupon `c`, a ribbon from the bottom of the cube
to the bottom base of `c` and a ribbon from the top base of `c` to the top of the cube. A cutting
of `D` is a cutting of the diagram `h.mark` on the same embedded graph in which the coupon is
coloured by an identity (`RibbonGraphB.Diagram.IsSingleCoupon.markCutting`), and its value is the
value of that cutting followed by the colour of the coupon
(`RibbonGraphB.Diagram.IsSingleCoupon.val_eq_mark`): the two cut diagrams have a common tangle,
in which the upper ribbon is a string from the foot of the top leg to the top, and the value of
a coloured tangle is natural in the colour of such a string.

* `RibbonGraphB.Diagram.Cutting.val_eq_cval`: the value of a cutting in terms of the value of
  the class of the tangles of its cut diagram.
* `RibbonGraphB.Diagram.IsSingleCoupon.val_eq_val_mark`: the same for the values of the two
  diagrams.
* `RibbonGraphB.Diagram.IsSingleCoupon.arrow_val_eq_of_mark`,
  `RibbonGraphB.Diagram.IsSingleCoupon.arrow_val_eq_of_val_mark`: if the value of the diagram
  with the coupon coloured by an identity is an identity, the value of the diagram is, as an
  arrow, the colour of the coupon.
-/

open CategoryTheory MonoidalCategory Set Autonomous

universe v u

noncomputable section

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The comparison of the two products of a word with one letter of the sign `true`. -/
private theorem tensorListIso_singleton_true_hom (Z : V) :
    (tensorListIso signedObj [(Z, true)]).hom =
      eqToHom (show tensorList (List.map signedObj [(Z, true)]) = signedObj (Z, true) from rfl) ≫
        (ρ_ (signedObj (Z, true))).inv := by
  rw [tensorListIso_singleton_hom]
  exact (Category.id_comp _).symm

omit [Preadditive V] [MonoidalPreadditive V] in
/-- The plug of a coupon with one leg on its top base, of the sign `true`, in terms of the plug
of the coupon with the same bottom base that is coloured by an identity: they differ by the
colour of the coupon at the last letter. -/
private theorem plug_comp_letterMap_aux (θ : 𝟭 V ≅ 𝟭 V) {w t w' t' : List (V × Bool)}
    {S T S' T' : V}
    (e₁ : tensorList ((flipWord w).map signedObj) = S) (e₂ : T = tensorList (t.map signedObj))
    (φ : S ⟶ T) (e₁' : tensorList ((flipWord w').map signedObj) = S')
    (e₂' : T' = tensorList (t'.map signedObj)) (hST : S' = T') {X₁ Y₁ : V} (hw' : w' = w)
    (ht : t = [(Y₁, true)]) (ht' : t' = [(X₁, true)])
    (hF : w.reverse ++ t = w.reverse ++ (Y₁, true) :: [])
    (hF' : w'.reverse ++ t' = w.reverse ++ (X₁, true) :: []) :
    ∃ (e : signedObj (X₁, true) = S) (e' : T = signedObj (Y₁, true)),
      ((wordPairing θ w).coevaluation' ≫ listObj signedObj w.reverse ◁
          ((tensorListIso signedObj (flipWord w)).inv ≫ eqToHom e₁ ≫ φ ≫ eqToHom e₂ ≫
            (tensorListIso signedObj t).hom) ≫
          (appIso signedObj w.reverse t).inv) ≫ (castIso signedObj hF).hom =
      ((wordPairing θ w').coevaluation' ≫ listObj signedObj w'.reverse ◁
          ((tensorListIso signedObj (flipWord w')).inv ≫ eqToHom e₁' ≫ eqToHom hST ≫
            eqToHom e₂' ≫ (tensorListIso signedObj t').hom) ≫
          (appIso signedObj w'.reverse t').inv) ≫ (castIso signedObj hF').hom ≫
        letterMap signedObj w.reverse (x := (X₁, true)) (y := (Y₁, true))
          (eqToHom e ≫ φ ≫ eqToHom e') [] := by
  subst hw' ht ht'
  have q₁ : tensorList (List.map signedObj [(X₁, true)]) = signedObj (X₁, true) := rfl
  have q₂ : tensorList (List.map signedObj [(Y₁, true)]) = signedObj (Y₁, true) := rfl
  refine ⟨q₁.symm.trans (e₂'.symm.trans (hST.symm.trans (e₁'.symm.trans e₁))), e₂.trans q₂, ?_⟩
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp, Category.assoc]
  rw [letterMap_eq]
  simp only [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  congr 2
  rw [tensorListIso_singleton_true_hom, tensorListIso_singleton_true_hom]
  congr 1
  have hn : (ρ_ (signedObj (X₁, true))).inv ≫
      (eqToHom (q₁.symm.trans (e₂'.symm.trans (hST.symm.trans (e₁'.symm.trans e₁)))) ≫ φ ≫
        eqToHom (e₂.trans q₂)) ▷ listObj signedObj ([] : List (V × Bool)) =
      (eqToHom (q₁.symm.trans (e₂'.symm.trans (hST.symm.trans (e₁'.symm.trans e₁)))) ≫ φ ≫
        eqToHom (e₂.trans q₂)) ≫ (ρ_ (signedObj (Y₁, true))).inv :=
    (rightUnitor_inv_naturality _).symm
  simp only [Category.assoc]
  rw [hn]
  simp only [Category.assoc, eqToHom_trans_assoc]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- Two morphisms into the evaluations of boundaries with one point each that differ by a
morphism at the one letter, between the products of the words, differ by that morphism between
the evaluations. -/
private theorem comp_evalObjIso_inv_aux {E E' S T Z : V} {x y : V × Bool}
    {R R' : List (V × Bool)} (i : E ≅ listObj signedObj R) (i' : E' ≅ listObj signedObj R')
    (hR : R = [y]) (hR' : R' = [x]) (a : E = signedObj y) (a' : E' = signedObj x)
    (hi : i.hom ≫ (castIso signedObj hR).hom = eqToHom a ≫ (ρ_ (signedObj y)).inv)
    (hi' : i'.hom ≫ (castIso signedObj hR').hom = eqToHom a' ≫ (ρ_ (signedObj x)).inv)
    (e₀ : signedObj x = S) (e₀' : T = signedObj y) (φ : S ⟶ T) (e : E' = S) (e' : T = E)
    (K : Z ⟶ listObj signedObj R) (K' : Z ⟶ listObj signedObj R')
    (hK : K ≫ (castIso signedObj hR).hom = K' ≫ (castIso signedObj hR').hom ≫
      (eqToHom e₀ ≫ φ ≫ eqToHom e₀') ▷ 𝟙_ V) :
    K ≫ i.inv = (K' ≫ i'.inv) ≫ eqToHom e ≫ φ ≫ eqToHom e' := by
  subst hR hR' a a' e₀ e₀'
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp, eqToHom_refl]
    at hi hi' hK ⊢
  have h1 : i.inv = (ρ_ (signedObj y)).hom := by
    rw [← cancel_epi i.hom, Iso.hom_inv_id, hi]
    exact (Iso.inv_hom_id _).symm
  have h2 : i'.inv = (ρ_ (signedObj x)).hom := by
    rw [← cancel_epi i'.hom, Iso.hom_inv_id, hi']
    exact (Iso.inv_hom_id _).symm
  rw [h1, h2, hK, Category.assoc, Category.assoc]
  congr 1
  exact rightUnitor_naturality φ

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The product of the morphisms put in at the feet of a list that consists of one coupon, for
words given up to equality. -/
private theorem plugs_comp_castIso_of_eq_singleton
    (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) {σ : List (Fin D.graph.coupons)}
    {c : Fin D.graph.coupons} (hσ : σ = [c]) {W : List (V × Bool)} (hW : D.footWords σ = W)
    (hF : D.footWord c = W) :
    D.plugs p σ ≫ (castIso signedObj hW).hom = p c ≫ (castIso signedObj hF).hom := by
  subst hσ hW
  rw [← D.plugs_singleton p c hF.symm, Category.assoc, castIso_hom_trans]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The foot of a leg of the top base of a coupon, in the list of the feet of the coupon. -/
theorem TailSystem.footList_getElem?_top (τ : D.TailSystem) (c : Fin D.graph.coupons)
    (i : Fin (D.graph.legs c true).length) :
    (τ.footList c)[(D.graph.legs c false).length + i]? = some (τ.foot ⟨c, true, i⟩) := by
  rw [TailSystem.footList, List.getElem?_append_right (by simp)]
  simp

variable {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The value of a cutting in terms of the class of its cut diagram**: the plugs of the
coupons, put in to the right of the word of the bottom, followed by the value of the class of
the tangles of the cut diagram, between the comparisons of the evaluations of the bottom and of
the top. -/
theorem Cutting.val_eq_cval (X : D.Cutting)
    (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (hA : A.IsCentred) (hB : B.IsCentred) :
    X.val hθ p hA hB = A.evalObjIso.hom ≫ (ρ_ _).inv ≫
      listObj signedObj A.colWord ◁ D.plugs p X.order ≫
        (appIso signedObj A.colWord (D.footWords X.order)).inv ≫
          (X.diagram.tangleClass X.isCut.coupons_eq_zero (X.isCut.isCentred hA) hB).cval hθ
            (A.colWord ++ D.footWords X.order) B.colWord ≫ B.evalObjIso.inv := by
  rw [Cutting.val_eq, plugInsert, freeVal]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [TangleB.FramedHom.castIso_hom_comp_cval_assoc]

namespace IsSingleCoupon

variable {c : Fin D.graph.coupons} {r r' : Fin D.graph.ribbons} (h : D.IsSingleCoupon c r r')

include h

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The evaluation of the top with the colour of `r` is the colour of the bottom base of the
coupon. -/
theorem evalObj_recolour_top :
    (B.recolour fun _ => D.colouring.ribbon r).evalObj =
      D.graph.baseColour D.colouring.ribbon c false := by
  obtain ⟨b, hB, -, -, hdir⟩ := h.exists_top
  have hB' : (B.recolour fun _ => D.colouring.ribbon r).pts =
      {(b.1, b.2.1, D.colouring.ribbon r, b.2.2.2)} := by
    show (fun a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool => (a.1, a.2.1, D.colouring.ribbon r, a.2.2.2)) ''
      B.pts = _
    rw [hB, image_singleton]
  rw [Boundary.evalObj_of_pts_eq_singleton hB' hdir, RibbonGraphB.baseColour, h.legs_bot]
  simp [tensorList, RibbonGraphB.legColour, RibbonGraphB.upward, h.dir_bot]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The colour of the top base of the coupon is the evaluation of the top. -/
theorem baseColour_top : D.graph.baseColour D.colouring.ribbon c true = B.evalObj := by
  obtain ⟨b, hB, -, hcol, hdir⟩ := h.exists_top
  rw [Boundary.evalObj_of_pts_eq_singleton hB hdir, hcol, RibbonGraphB.baseColour, h.legs_top]
  simp [tensorList, RibbonGraphB.legColour, RibbonGraphB.upward, h.dir_top]

/-- A cutting of the diagram, as a cutting of the diagram with the coupon coloured by an
identity: along the same tails. -/
def markCutting (X : D.Cutting) : h.mark.Cutting :=
  X.recolour h.markColouring (Boundary.exists_mem_of_mem_recolour_top _) h.mark_free

/-- **The value of a coupon between two ribbons.** The value of a cutting of the diagram is
the value of the same cutting of the diagram with the coupon coloured by an identity, followed
by the colour of the coupon. -/
theorem val_eq_mark (X : D.Cutting) (hA : A.IsCentred) (hB : B.IsCentred) :
    X.val hθ (D.plug θ) hA hB =
      (h.markCutting X).val hθ (h.mark.plug θ) hA (hB.recolour _) ≫
        eqToHom h.evalObj_recolour_top ≫ D.colouring.coupon c ≫ eqToHom h.baseColour_top := by
  obtain ⟨b₀, hBpts, hsb₀, hcolb, hdirb⟩ := h.exists_top
  obtain ⟨q, w, Yb, s⟩ := b₀
  simp only at hsb₀ hcolb hdirb
  subst hcolb hdirb
  -- the recoloured diagram and its cutting
  have hB' : (B.recolour fun _ => D.colouring.ribbon r).IsCentred := hB.recolour _
  have hB'pts : (B.recolour fun _ => D.colouring.ribbon r).pts =
      {(q, w, D.colouring.ribbon r, true)} := by
    show (fun a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool => (a.1, a.2.1, D.colouring.ribbon r, a.2.2.2)) ''
      B.pts = _
    rw [hBpts, image_singleton]
  -- the words
  have hR : B.colWord = [(D.colouring.ribbon r', true)] :=
    Boundary.colWord_of_pts_eq_singleton hBpts
  have hR' : (B.recolour fun _ => D.colouring.ribbon r).colWord =
      [(D.colouring.ribbon r, true)] :=
    Boundary.colWord_of_pts_eq_singleton hB'pts
  have hF : D.footWord c = (D.baseWord c false).reverse ++ [(D.colouring.ribbon r', true)] := by
    rw [footWord, h.baseWord_top]
  have hF' : h.mark.footWord c =
      (D.baseWord c false).reverse ++ [(D.colouring.ribbon r, true)] := by
    have h1 : h.mark.footWord c = (h.mark.baseWord c false).reverse ++ h.mark.baseWord c true :=
      rfl
    rw [h1, h.isSingleCoupon_mark.baseWord_top, h.isSingleCoupon_mark.baseWord_bot,
      h.baseWord_bot]
    rfl
  have hW : D.footWords X.order =
      (D.baseWord c false).reverse ++ [(D.colouring.ribbon r', true)] := by
    rw [h.order_eq X]
    exact (List.append_nil _).trans hF
  have hW' : h.mark.footWords (h.markCutting X).order =
      (D.baseWord c false).reverse ++ [(D.colouring.ribbon r, true)] := by
    rw [h.isSingleCoupon_mark.order_eq (h.markCutting X)]
    exact (List.append_nil _).trans hF'
  -- the common class of tangles of the two cut diagrams
  obtain ⟨δ, η, hf, hcls, hcls'⟩ := X.exists_isClassOf_recolour h.markColouring
    (Boundary.exists_mem_of_mem_recolour_top _) h.mark_free hA hB hA hB'
  have hA₁ : X.bottom.IsCentred := X.isCut.isCentred hA
  have hcls₂ : ∀ vb vt : List (V × Bool),
      ((h.markCutting X).diagram.tangleClass (h.markCutting X).isCut.coupons_eq_zero
        ((h.markCutting X).isCut.isCentred hA) hB').cval hθ vb vt =
      ((X.tails.cutDiagram X.isClear.isSeparated hf X.bottom X.isCut.pts_eq).tangleClass rfl
        hA₁ hB).cval hθ vb vt :=
    fun vb vt => TangleB.FramedHom.cval_eq_of_isClassOf hθ hcls'
      (TangleB.FramedHom.isClassOf_mk _ _) vb vt
  have hann : ∀ ρ, (X.tails.cutDiagram X.isClear.isSeparated hf X.bottom
      X.isCut.pts_eq).graph.annular ρ = false := fun ρ => h.annular_eq ρ
  have hc := (X.tails.cutDiagram X.isClear.isSeparated hf X.bottom
    X.isCut.pts_eq).noCircles_tangleClass rfl hA₁ hB hann
  -- the upper ribbon is a string from the foot of the top leg to the top
  have hl : X.bottom.colWord = (A.colWord ++ (D.baseWord c false).reverse) ++
      (D.colouring.ribbon r', true) :: [] := by
    rw [X.colWord_bottom, hW, List.append_assoc]
  have ha : X.bottom.pointList[(A.colWord ++ (D.baseWord c false).reverse).length]? =
      some (X.tails.foot h.topLeg) := by
    rw [X.tails.pointList_eq X.isFootOrder X.isRightFooted X.isCut.pts_eq, h.order_eq X]
    have h1 : (A.colWord ++ (D.baseWord c false).reverse).length =
        A.pointList.length + ((D.graph.legs c false).length + 0) := by
      simp [Boundary.colWord, baseWord]
    rw [h1, List.flatMap_singleton, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    exact X.tails.footList_getElem?_top c ⟨0, _⟩
  have hb : B.pointList[([] : List (V × Bool)).length]? =
      some (q, w, D.colouring.ribbon r', true) := by
    rw [Boundary.pointList_of_pts_eq_singleton hBpts]
    rfl
  have hsa : (X.tails.cutDiagram X.isClear.isSeparated hf X.bottom X.isCut.pts_eq).strand r'
      (level false) = ((X.tails.foot h.topLeg).1.1, (X.tails.foot h.topLeg).1.2, level false) := by
    have h1 := TailSystem.cutStrand_level_legEnd hf h.topLeg
    rw [h.legEnd_topLeg] at h1
    exact h1.trans (by simp [TailSystem.foot, level])
  have hsb : (X.tails.cutDiagram X.isClear.isSeparated hf X.bottom X.isCut.pts_eq).strand r'
      (level (!false)) = (q.1, q.2, level true) := by
    have h1 := TailSystem.cutStrand_level_of_none (τ := X.tails) hf.pos h.legOf_top
    have h2 : D.strand r' (level true) = (q.1, q.2, level true) := by simpa [level] using hsb₀
    exact h1.trans h2
  have hAdm := (X.tails.cutDiagram X.isClear.isSeparated hf X.bottom
    X.isCut.pts_eq).admits_none_tangleClass rfl hA₁ hB (hann r') hl (l₂ := []) (r₁ := [])
      (r₂ := []) hR ha hb hsa hsb
  have hv : ((A.colWord ++ (D.baseWord c false).reverse) ++
      (D.colouring.ribbon r, true) :: []).map Prod.snd = X.bottom.signs := by
    rw [hA₁.signs_eq, hl]
    simp
  have hw : (([] : List (V × Bool)) ++ (D.colouring.ribbon r, true) :: []).map Prod.snd =
      B.signs := by
    rw [hB.signs_eq, hR]
    rfl
  -- the plugs of the two diagrams differ by the colour of the coupon at the last foot
  obtain ⟨e, e', hplug⟩ := plug_comp_letterMap_aux θ
    (congrArg tensorList (D.map_signedObj_flipWord_baseWord c))
    (congrArg tensorList (D.map_signedObj_baseWord_true c).symm) (D.colouring.coupon c)
    (congrArg tensorList (h.mark.map_signedObj_flipWord_baseWord c))
    (congrArg tensorList (h.mark.map_signedObj_baseWord_true c).symm)
    ((h.baseColour_const _ c false).trans (h.baseColour_const _ c true).symm)
    (X₁ := D.colouring.ribbon r) (Y₁ := D.colouring.ribbon r')
    (h.isSingleCoupon_mark.baseWord_bot.trans h.baseWord_bot.symm) h.baseWord_top
    h.isSingleCoupon_mark.baseWord_top hF hF'
  have hplug' : D.plug θ c ≫ (castIso signedObj hF).hom =
      h.mark.plug θ c ≫ (castIso signedObj hF').hom ≫
        letterMap signedObj (D.baseWord c false).reverse (x := (D.colouring.ribbon r, true))
          (y := (D.colouring.ribbon r', true))
          (eqToHom e ≫ D.colouring.coupon c ≫ eqToHom e') [] := hplug
  have hP : D.plugs (D.plug θ) X.order ≫ (castIso signedObj hW).hom =
      h.mark.plugs (h.mark.plug θ) (h.markCutting X).order ≫ (castIso signedObj hW').hom ≫
        letterMap signedObj (D.baseWord c false).reverse (x := (D.colouring.ribbon r, true))
          (y := (D.colouring.ribbon r', true))
          (eqToHom e ≫ D.colouring.coupon c ≫ eqToHom e') [] := by
    have h1 := plugs_comp_castIso_of_eq_singleton (D.plug θ) (h.order_eq X) hW hF
    have h2 := plugs_comp_castIso_of_eq_singleton (h.mark.plug θ)
      (h.isSingleCoupon_mark.order_eq (h.markCutting X)) hW' hF'
    rw [h1, hplug', reassoc_of% h2]
  -- naturality of the value of the common class in the colour of the upper ribbon
  have key := TangleB.FramedHom.cval_plug_comp_letterMap_of_eq hθ hc (wA := A.colWord)
    (F₁ := (D.baseWord c false).reverse) (F₂ := []) (r₁ := []) (r₂ := [])
    (eqToHom e ≫ D.colouring.coupon c ≫ eqToHom e') hW hW' hR hR' hAdm hv hw
    (D.plugs (D.plug θ) X.order) (h.mark.plugs (h.mark.plug θ) (h.markCutting X).order) hP
  have hfin := comp_evalObjIso_inv_aux B.evalObjIso
    (B.recolour fun _ => D.colouring.ribbon r).evalObjIso hR hR' _ _
    (Boundary.evalObjIso_hom_of_pts_eq_singleton hBpts)
    (Boundary.evalObjIso_hom_of_pts_eq_singleton hB'pts) e e' (D.colouring.coupon c)
    h.evalObj_recolour_top h.baseColour_top _ _ key
  rw [X.val_eq_cval hθ (D.plug θ) hA hB,
    (h.markCutting X).val_eq_cval hθ (h.mark.plug θ) hA hB', hcls, hcls₂]
  simp only [Category.assoc] at hfin ⊢
  rw [hfin]
  rfl

/-- **The value of a coupon between two ribbons, for the values of the diagrams.** The value
of the diagram is the value of the diagram with the coupon coloured by an identity, followed by
the colour of the coupon. -/
theorem val_eq_val_mark (hA : A.IsCentred) (hB : B.IsCentred) :
    D.val hθ hA hB = h.mark.val hθ hA (hB.recolour _) ≫
      eqToHom h.evalObj_recolour_top ≫ D.colouring.coupon c ≫ eqToHom h.baseColour_top := by
  obtain ⟨X⟩ := D.nonempty_cutting
  rw [val_eq_cutting_val hθ h.annular_eq hA hB X,
    val_eq_cutting_val hθ h.isSingleCoupon_mark.annular_eq hA (hB.recolour _) (h.markCutting X)]
  exact h.val_eq_mark hθ X hA hB

/-- The value of a coupon between two ribbons, as an arrow: if the value of a cutting of the
diagram with the coupon coloured by an identity is an identity of equal objects, the value of
that cutting of the diagram is, as an arrow, the colour of the coupon. -/
theorem arrow_val_eq_of_mark (X : D.Cutting) (hA : A.IsCentred) (hB : B.IsCentred)
    (e₀ : A.evalObj = (B.recolour fun _ => D.colouring.ribbon r).evalObj)
    (hm : (h.markCutting X).val hθ (h.mark.plug θ) hA (hB.recolour _) = eqToHom e₀) :
    Arrow.mk (X.val hθ (D.plug θ) hA hB) = Arrow.mk (D.colouring.coupon c) := by
  rw [h.val_eq_mark hθ X hA hB, hm, eqToHom_trans_assoc]
  exact arrow_mk_eqToHom_comp _ _ _

/-- The value of a coupon between two ribbons, as an arrow, for the values of the diagrams: if
the value of the diagram with the coupon coloured by an identity is an identity of equal
objects, the value of the diagram is, as an arrow, the colour of the coupon. -/
theorem arrow_val_eq_of_val_mark (hA : A.IsCentred) (hB : B.IsCentred)
    (e₀ : A.evalObj = (B.recolour fun _ => D.colouring.ribbon r).evalObj)
    (hm : h.mark.val hθ hA (hB.recolour _) = eqToHom e₀) :
    Arrow.mk (D.val hθ hA hB) = Arrow.mk (D.colouring.coupon c) := by
  rw [h.val_eq_val_mark hθ hA hB, hm, eqToHom_trans_assoc]
  exact arrow_mk_eqToHom_comp _ _ _

end IsSingleCoupon

end Diagram

end RibbonGraphB
