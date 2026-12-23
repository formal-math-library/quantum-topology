/-
The plugs of the coupons of a stack of two ribbon diagrams.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.PlugSplit
import Canon.Lemmas.RibbonGraph.EvalLaws.StackHalf
import Canon.Lemmas.RibbonGraph.EvalLaws.RelabelCut

/-!
# The plugs of a stack

Let `H` be a stack of two ribbon diagrams `F` and `G` coloured by a ribbon category. A coupon of
a part of a diagram has in the diagram the same words of its bases, the same word of its feet and
the same plug. Putting in the plugs of the coupons of the stack, those of `F` first and those of
`G` after them, and then applying a morphism to the bottom of `F` with the feet of its coupons,
is putting in the plugs of `F`, applying the morphism, and putting in the plugs of `G`.

* `RibbonGraphB.Diagram.CouponMap.baseWord_eq`, `RibbonGraphB.Diagram.CouponMap.footWord_eq`,
  `RibbonGraphB.Diagram.CouponMap.plug_eq`: the words and the plug of a coupon of a part.
* `RibbonGraphB.Diagram.plugs_append`: the product of the morphisms of a concatenation of two
  lists of coupons.
* `RibbonGraphB.Diagram.plugs_map`: the product of the morphisms of a list of coupons seen in
  another diagram.
* `RibbonGraphB.Diagram.plugInsert_stack`: the plugs of a stack.
-/

open CategoryTheory MonoidalCategory Set Autonomous

universe v u w

noncomputable section

namespace Autonomous

variable {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] (o : L → D)

/-- Two morphisms from the unit put in side by side on the right of an object: the second is put
in first, then the first between the object and the second. -/
theorem rightUnitor_inv_whiskerLeft_tensorHom (X : D) {Y Z : D} (p : 𝟙_ D ⟶ Y) (q : 𝟙_ D ⟶ Z) :
    (ρ_ X).inv ≫ X ◁ ((λ_ (𝟙_ D)).inv ≫ (p ⊗ₘ q)) ≫ (α_ X Y Z).inv =
      (ρ_ X).inv ≫ X ◁ q ≫ ((ρ_ X).inv ≫ X ◁ p) ▷ Z := by
  rw [tensorHom_def']
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_middle, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc]
  monoidal

/-- A morphism from the unit put in on the right after a morphism is the morphism with the
new factor on its right after the morphism from the unit put in. -/
theorem comp_rightUnitor_inv_whiskerLeft {X Y Z : D} (g : X ⟶ Y) (q : 𝟙_ D ⟶ Z) :
    g ≫ (ρ_ Y).inv ≫ Y ◁ q = (ρ_ X).inv ≫ X ◁ q ≫ g ▷ Z := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange]

/-- **Two morphisms from the unit on the right of a word, and a morphism of the word with the
first.** Let `p`, `q` be morphisms from the unit object into the products of the words `x`, `y`
and `f` a morphism from the product of `a ++ x` to the product of `b`. Putting `p ⊗ q` in on the
right of the product of `a` and applying `f` to the factors of `a ++ x` is putting in `p`,
applying `f`, and putting in `q` on the right of the product of `b`. -/
theorem stack_words (a b x y : List L) (p : 𝟙_ D ⟶ listObj o x) (q : 𝟙_ D ⟶ listObj o y)
    (f : listObj o (a ++ x) ⟶ listObj o b) :
    (ρ_ _).inv ≫ listObj o a ◁ ((λ_ (𝟙_ D)).inv ≫ (p ⊗ₘ q) ≫ (appIso o x y).inv) ≫
        (appIso o a (x ++ y)).inv ≫ (castIso o (List.append_assoc a x y).symm).hom ≫
        (appIso o (a ++ x) y).hom ≫ f ▷ listObj o y ≫ (appIso o b y).inv =
      (ρ_ _).inv ≫ listObj o a ◁ p ≫ (appIso o a x).inv ≫ f ≫ (ρ_ _).inv ≫
        listObj o b ◁ q ≫ (appIso o b y).inv := by
  -- the comparison of the two bracketings of the three words
  have hassoc : (appIso o a (x ++ y)).inv ≫ (castIso o (List.append_assoc a x y).symm).hom ≫
      (appIso o (a ++ x) y).hom =
      listObj o a ◁ (appIso o x y).hom ≫ (α_ _ _ _).inv ≫ (appIso o a x).inv ▷ listObj o y := by
    rw [← cancel_mono ((appIso o a x).hom ▷ listObj o y ≫ (α_ _ _ _).hom)]
    simp only [Category.assoc]
    rw [appIso_assoc]
    simp
  have hg := comp_rightUnitor_inv_whiskerLeft
    ((ρ_ _).inv ≫ listObj o a ◁ p ≫ (appIso o a x).inv ≫ f) q
  simp only [Category.assoc] at hg
  rw [reassoc_of% hg, reassoc_of% hassoc]
  have h1 := rightUnitor_inv_whiskerLeft_tensorHom (listObj o a) p q
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc] at h1 ⊢
  rw [whiskerLeft_inv_hom_assoc, reassoc_of% h1]

/-- The tensor product of three morphisms from the unit object does not depend on the
bracketing. -/
theorem tensorHom_unit_assoc {X Y Z : D} (p : 𝟙_ D ⟶ X) (P : 𝟙_ D ⟶ Y) (Q : 𝟙_ D ⟶ Z) :
    (λ_ (𝟙_ D)).inv ≫ (((λ_ (𝟙_ D)).inv ≫ (p ⊗ₘ P)) ⊗ₘ Q) ≫ (α_ X Y Z).hom =
      (λ_ (𝟙_ D)).inv ≫ (p ⊗ₘ ((λ_ (𝟙_ D)).inv ≫ (P ⊗ₘ Q))) := by
  monoidal

/-- The product of three morphisms from the unit object into the products of three words does
not depend on the bracketing, up to the comparisons of the products of the concatenations. -/
theorem tensorHom_appIso_inv_assoc (w x y z : List L) (hz : x ++ y = z)
    (h' : (w ++ x) ++ y = w ++ z) (pc : 𝟙_ D ⟶ listObj o w) (P : 𝟙_ D ⟶ listObj o x)
    (Q : 𝟙_ D ⟶ listObj o y) :
    (λ_ (𝟙_ D)).inv ≫ (pc ⊗ₘ ((λ_ (𝟙_ D)).inv ≫ (P ⊗ₘ Q) ≫ (appIso o x y).inv ≫
        (castIso o hz).hom)) ≫ (appIso o w z).inv =
      (λ_ (𝟙_ D)).inv ≫ (((λ_ (𝟙_ D)).inv ≫ (pc ⊗ₘ P) ≫ (appIso o w x).inv) ⊗ₘ Q) ≫
        (appIso o (w ++ x) y).inv ≫ (castIso o h').hom := by
  subst hz
  have hassoc : (appIso o (w ++ x) y).inv ≫ (castIso o h').hom =
      (appIso o w x).hom ▷ listObj o y ≫ (α_ _ _ _).hom ≫ listObj o w ◁ (appIso o x y).inv ≫
        (appIso o w (x ++ y)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv,
      ← cancel_mono (listObj o w ◁ (appIso o x y).hom)]
    simp only [Category.assoc]
    rw [whiskerLeft_inv_hom, Category.comp_id]
    exact (appIso_assoc o w x y).symm
  rw [hassoc]
  have h1 := tensorHom_unit_assoc pc P Q
  have e1 : pc ⊗ₘ ((λ_ (𝟙_ D)).inv ≫ (P ⊗ₘ Q) ≫ (appIso o x y).inv ≫
      (castIso o (rfl : x ++ y = x ++ y)).hom) =
      (pc ⊗ₘ ((λ_ (𝟙_ D)).inv ≫ (P ⊗ₘ Q))) ≫ listObj o w ◁ (appIso o x y).inv := by
    rw [castIso_refl, Iso.refl_hom, Category.comp_id, ← Category.assoc,
      ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have e2 : (((λ_ (𝟙_ D)).inv ≫ (pc ⊗ₘ P) ≫ (appIso o w x).inv) ⊗ₘ Q) ≫
      (appIso o w x).hom ▷ listObj o y = ((λ_ (𝟙_ D)).inv ≫ (pc ⊗ₘ P)) ⊗ₘ Q := by
    rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [e1, reassoc_of% e2, reassoc_of% h1, Category.assoc]

/-- The same with the words of the sources and targets given up to equalities. -/
theorem stack_words_cast {a b x y z wAF wAH wM wW : List L} (hAF : wAF = a ++ x)
    (hM : wM = b ++ y) (hAH : wAH = a ++ z) (hz : x ++ y = z) (hwA : wAH = wAF ++ wW)
    (hwB : wM = b ++ wW) (p : 𝟙_ D ⟶ listObj o x) (q : 𝟙_ D ⟶ listObj o y)
    (f : listObj o wAF ⟶ listObj o b) :
    (ρ_ _).inv ≫ listObj o a ◁ ((λ_ (𝟙_ D)).inv ≫ (p ⊗ₘ q) ≫ (appIso o x y).inv ≫
          (castIso o hz).hom) ≫
        (appIso o a z).inv ≫ (castIso o hAH.symm).hom ≫ (castIso o hwA).hom ≫
        (appIso o wAF wW).hom ≫ f ▷ listObj o wW ≫ (appIso o b wW).inv ≫
        (castIso o hwB).inv =
      (ρ_ _).inv ≫ listObj o a ◁ p ≫ (appIso o a x).inv ≫ (castIso o hAF.symm).hom ≫ f ≫
        (ρ_ _).inv ≫ listObj o b ◁ q ≫ (appIso o b y).inv ≫ (castIso o hM.symm).hom := by
  subst hAF hM hz
  obtain rfl : y = wW := List.append_cancel_left hwB
  subst hAH
  have h := stack_words o a b x y p q f
  simpa using h

end Autonomous

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B E A₁ B₁ : Boundary V}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A coupon of a part of a diagram has the same words of its bases in the diagram. -/
theorem CouponMap.baseWord_eq {D : Diagram A₁ B₁} {f L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {H : Diagram A B} (h : D.CouponMap f L H) (c : Fin D.graph.coupons) (top : Bool) :
    H.baseWord (h.coupon c) top = D.baseWord c top := by
  unfold baseWord
  refine List.ext_getElem (by rw [List.length_map, List.length_map, h.length_legs]) ?_
  intro i h1 h2
  rw [List.getElem_map, List.getElem_map]
  have hi : i < (D.graph.legs c top).length := by simpa using h2
  exact Prod.ext (h.colour_eq ⟨c, top, ⟨i, hi⟩⟩) (h.upward_eq ⟨c, top, ⟨i, hi⟩⟩)

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A coupon of a part of a diagram has the same word of its feet in the diagram. -/
theorem CouponMap.footWord_eq {D : Diagram A₁ B₁} {f L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {H : Diagram A B} (h : D.CouponMap f L H) (c : Fin D.graph.coupons) :
    H.footWord (h.coupon c) = D.footWord c := by
  unfold footWord
  rw [h.baseWord_eq, h.baseWord_eq]

omit [Preadditive V] [MonoidalPreadditive V] in
/-- A coupon of a part of a diagram has the same plug in the diagram. -/
theorem CouponMap.plug_eq {D : Diagram A₁ B₁} {f L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {H : Diagram A B} (h : D.CouponMap f L H) (θ : 𝟭 V ≅ 𝟭 V) (c : Fin D.graph.coupons) :
    H.plug θ (h.coupon c) =
      D.plug θ c ≫ (castIso signedObj (h.footWord_eq c).symm).hom :=
  plugOfHom_congr θ _ _ _ _ (h.baseWord_eq c false) (h.baseWord_eq c true) (h.arrow_eq c)

/-! ### The plugs of a concatenation of lists and of a list of renumbered coupons -/

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **The product of the morphisms of a concatenation of two lists of coupons** is the tensor
product of the products of the morphisms of the two lists. -/
theorem plugs_append (D : Diagram A B) (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (σ σ' : List (Fin D.graph.coupons)) :
    D.plugs p (σ ++ σ') =
      (λ_ (𝟙_ V)).inv ≫ (D.plugs p σ ⊗ₘ D.plugs p σ') ≫
        (appIso signedObj (D.footWords σ) (D.footWords σ')).inv ≫
          (castIso signedObj (D.footWords_append σ σ').symm).hom := by
  induction σ with
  | nil =>
    change D.plugs p σ' = (λ_ (𝟙_ V)).inv ≫ (𝟙 (𝟙_ V) ⊗ₘ D.plugs p σ') ≫ (λ_ _).hom ≫ 𝟙 _
    simp
  | cons c σ ih =>
    show (λ_ (𝟙_ V)).inv ≫ (p c ⊗ₘ D.plugs p (σ ++ σ')) ≫
        (appIso signedObj (D.footWord c) (D.footWords (σ ++ σ'))).inv =
      (λ_ (𝟙_ V)).inv ≫ (((λ_ (𝟙_ V)).inv ≫ (p c ⊗ₘ D.plugs p σ) ≫
        (appIso signedObj (D.footWord c) (D.footWords σ)).inv) ⊗ₘ D.plugs p σ') ≫
        (appIso signedObj (D.footWord c ++ D.footWords σ) (D.footWords σ')).inv ≫
          (castIso signedObj (D.footWords_append (c :: σ) σ').symm).hom
    rw [ih]
    exact tensorHom_appIso_inv_assoc signedObj _ _ _ _ _ _ (p c) (D.plugs p σ) (D.plugs p σ')

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The word of the feet of a list of coupons of a diagram, seen as coupons of another diagram
in which they have the same words of feet. -/
theorem footWords_map {F : Diagram A₁ B₁} {H : Diagram A B}
    (κ : Fin F.graph.coupons → Fin H.graph.coupons)
    (hw : ∀ c, H.footWord (κ c) = F.footWord c) (σ : List (Fin F.graph.coupons)) :
    H.footWords (σ.map κ) = F.footWords σ := by
  induction σ with
  | nil => rfl
  | cons c σ ih =>
    show H.footWord (κ c) ++ H.footWords (σ.map κ) = F.footWord c ++ F.footWords σ
    rw [ih, hw]

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The product of the morphisms of a list of coupons of a diagram, seen as coupons of another
diagram in which they have the same words of feet and the same morphisms. -/
theorem plugs_map {F : Diagram A₁ B₁} {H : Diagram A B}
    (κ : Fin F.graph.coupons → Fin H.graph.coupons)
    (hw : ∀ c, H.footWord (κ c) = F.footWord c)
    (pF : ∀ c, 𝟙_ V ⟶ listObj signedObj (F.footWord c))
    (pH : ∀ c, 𝟙_ V ⟶ listObj signedObj (H.footWord c))
    (hp : ∀ c, pH (κ c) = pF c ≫ (castIso signedObj (hw c).symm).hom)
    (σ : List (Fin F.graph.coupons)) :
    H.plugs pH (σ.map κ) =
      F.plugs pF σ ≫ (castIso signedObj (footWords_map κ hw σ).symm).hom := by
  induction σ with
  | nil => exact (Category.comp_id (𝟙 (𝟙_ V))).symm
  | cons c σ ih =>
    show (λ_ (𝟙_ V)).inv ≫ (pH (κ c) ⊗ₘ H.plugs pH (σ.map κ)) ≫
        (appIso signedObj (H.footWord (κ c)) (H.footWords (σ.map κ))).inv =
      ((λ_ (𝟙_ V)).inv ≫ (pF c ⊗ₘ F.plugs pF σ) ≫
        (appIso signedObj (F.footWord c) (F.footWords σ)).inv) ≫ _
    rw [ih, hp, ← tensorHom_comp_tensorHom, Category.assoc, castIso_tensorHom_appIso_inv]
    exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm

/-! ### The plugs of a stack -/

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **Plugs of a stack.** Let the coupons of `H` be those of `F` (along `κF`) and those of
`G` (along `κG`), with the same words of feet and the same plugs. Putting in the plugs of `H` in
the order `σF` then `σG`, and then applying a morphism `f` to the bottom of `F` with the feet of
`σF` while the feet of `σG` wait on the right, is putting in the plugs of `F`, applying `f`, and
putting in the plugs of `G`. -/
theorem plugInsert_stack {F : Diagram A B} {G : Diagram B E} {H : Diagram A E}
    (κF : Fin F.graph.coupons → Fin H.graph.coupons)
    (κG : Fin G.graph.coupons → Fin H.graph.coupons)
    (hwF : ∀ c, H.footWord (κF c) = F.footWord c) (hwG : ∀ c, H.footWord (κG c) = G.footWord c)
    (pF : ∀ c, 𝟙_ V ⟶ listObj signedObj (F.footWord c))
    (pG : ∀ c, 𝟙_ V ⟶ listObj signedObj (G.footWord c))
    (pH : ∀ c, 𝟙_ V ⟶ listObj signedObj (H.footWord c))
    (hpF : ∀ c, pH (κF c) = pF c ≫ (castIso signedObj (hwF c).symm).hom)
    (hpG : ∀ c, pH (κG c) = pG c ≫ (castIso signedObj (hwG c).symm).hom)
    (σF : List (Fin F.graph.coupons)) (σG : List (Fin G.graph.coupons))
    {AF AH M W : Boundary V}
    (hAF : AF.colWord = A.colWord ++ F.footWords σF)
    (hM : M.colWord = B.colWord ++ G.footWords σG)
    (hAH : AH.colWord = A.colWord ++ H.footWords (σF.map κF ++ σG.map κG))
    (hwA : AH.colWord = AF.colWord ++ W.colWord) (hwB : M.colWord = B.colWord ++ W.colWord)
    (f : listObj signedObj AF.colWord ⟶ listObj signedObj B.colWord) :
    H.plugInsert pH (σF.map κF ++ σG.map κG) hAH ≫ AH.evalObjIso.hom ≫
        (castIso signedObj hwA).hom ≫ (appIso signedObj AF.colWord W.colWord).hom ≫
        f ▷ listObj signedObj W.colWord ≫ (appIso signedObj B.colWord W.colWord).inv ≫
        (castIso signedObj hwB).inv ≫ M.evalObjIso.inv =
      F.plugInsert pF σF hAF ≫ AF.evalObjIso.hom ≫ f ≫ B.evalObjIso.inv ≫
        G.plugInsert pG σG hM := by
  have hz : F.footWords σF ++ G.footWords σG = H.footWords (σF.map κF ++ σG.map κG) := by
    rw [footWords_append, footWords_map κF hwF, footWords_map κG hwG]
  have hplugs : H.plugs pH (σF.map κF ++ σG.map κG) =
      (λ_ (𝟙_ V)).inv ≫ (F.plugs pF σF ⊗ₘ G.plugs pG σG) ≫
        (appIso signedObj (F.footWords σF) (G.footWords σG)).inv ≫
          (castIso signedObj hz).hom := by
    have h3 := castIso_tensorHom_appIso_inv (V := V) (footWords_map κF hwF σF).symm
      (footWords_map κG hwG σG).symm
    rw [plugs_append, plugs_map κF hwF pF pH hpF, plugs_map κG hwG pG pH hpG,
      ← tensorHom_comp_tensorHom, Category.assoc, reassoc_of% h3, castIso_hom_trans]
  have h := stack_words_cast signedObj hAF hM hAH hz hwA hwB (F.plugs pF σF) (G.plugs pG σG) f
  unfold plugInsert
  rw [hplugs]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h]

end Diagram

end RibbonGraphB

end
