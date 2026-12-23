/-
Exchanging the feet of two neighbouring coupons: the values with plugs.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutValue
import Canon.Lemmas.RibbonGraph.EvalLaws.FreeLaws
import Canon.Lemmas.RibbonGraph.EvalLaws.PlugSplit
import Canon.Lemmas.Tangle.Coloured.ValueBlock

/-!
# Exchanging the feet of two neighbouring coupons

Let `V` be a ribbon category and `D` a `V`-coloured ribbon diagram. Let `E` and `E'` be diagrams
without coupons whose bottoms read as the bottom of `D` followed by the feet of the coupons of
`D`, in two orders that differ by the exchange of two neighbouring coupons `c` and `c'`. If the
class of `E'` is the class of `E` on top of the class of the word in which the strands of the
feet of `c'` cross over the strands of the feet of `c`, then the two diagrams have the same value
with plugs: the plug of `c` lets the strands of `c'` pass freely.

* `TangleB.FramedHom.insertMap_comp_cval_of_isComp_braidSlabs`: a morphism from the unit put in
  at a block lets a block of strands pass, for a class given as a composite up to equality.
* `RibbonGraphB.Diagram.plugVal_swap_of_isComp`: the values with plugs of the two diagrams agree.
-/

open CategoryTheory MonoidalCategory Set Autonomous Autonomous.WordCat

universe v u

noncomputable section

namespace TangleB.FramedHom

open RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **A block of strands passes a block with a morphism from the unit put in, for a class given
up to equality.** Let the class `H`, without closed components, be the class `G` on top of a
class `g` that is the class of the word in which the strands of the coloured block `Vc` cross
over the strands of the coloured block `Wc`, between the coloured passive strands `Lc` and `Rc`.
The value of `H` after a morphism from the unit object put in at the block `Wc`, behind `Vc`, is
the value of `G` after the morphism put in before `Vc`. -/
theorem insertMap_comp_cval_of_isComp_braidSlabs (hθ : TensorCat.IsRibbon θ)
    {u u' z : List Bool} {g : FramedHom u u'} {G : FramedHom u' z} {H : FramedHom u z}
    {l v w r : List Bool} (e₁ : u = l ++ (v ++ (w ++ r))) (e₂ : u' = l ++ (w ++ (v ++ r)))
    (hg : HEq g (FramedHom.stacking.wordClass (braidSlabs l v w r) (isPath_braidSlabs l v w r)))
    (hcomp : g.IsComp G H) (hc : H.NoCircles) (Lc Vc Wc Rc : List (C × Bool))
    (hl : Lc.map Prod.snd = l) (hv : Vc.map Prod.snd = v) (hw : Wc.map Prod.snd = w)
    (hr : Rc.map Prod.snd = r) {vb vb' vt : List (C × Bool)}
    (hvb : Lc ++ (Vc ++ (Wc ++ Rc)) = vb) (hvb' : Lc ++ (Wc ++ (Vc ++ Rc)) = vb')
    (hA : H.Admits (vb.map Prod.fst) (vt.map Prod.fst)) (hz : vt.map Prod.snd = z)
    (q : 𝟙_ C ⟶ listObj signedObj Wc) :
    listWhiskerLeft signedObj Lc (listWhiskerLeft signedObj Vc (insertMap signedObj q Rc)) ≫
        (castIso signedObj hvb).hom ≫ H.cval hθ vb vt =
      listWhiskerLeft signedObj Lc (insertMap signedObj q (Vc ++ Rc)) ≫
        (castIso signedObj hvb').hom ≫ G.cval hθ vb' vt := by
  subst e₁ e₂ hvb hvb'
  obtain rfl := eq_of_heq hg
  obtain rfl := (FramedHom.stacking.isComp_iff _ _ _).1 hcomp
  simp only [castIso_refl, Iso.refl_hom, Category.id_comp]
  exact insertMap_comp_cval_comp_wordClass_braidSlabs hθ (isPath_braidSlabs l v w r) G hc
    Lc Vc Wc Rc hl hv hw hr rfl hA hz q

end TangleB.FramedHom

namespace RibbonGraphB

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} (D : Diagram A B) {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **Exchanging the feet of two neighbouring coupons does not change the value with plugs.**
Let `E` and `E'` be diagrams without coupons between centred boundaries, `E'` without annular
ribbons, whose bottoms read as the bottom of `D` followed by the feet of the coupons of `D` in
the orders `l₁ ++ c :: c' :: l₂` and `l₁ ++ c' :: c :: l₂`. If the class of `E'` is the class of
`E` on top of a class `g` that is the class of the word in which the strands of the feet of `c'`
cross over the strands of the feet of `c`, all other strands being vertical, then `E'` and `E`
have the same value with the morphisms `p` from the unit put in at the feet. -/
theorem plugVal_swap_of_isComp (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c))
    (l₁ l₂ : List (Fin D.graph.coupons)) (c c' : Fin D.graph.coupons) {A₁ A₂ : Boundary V}
    {E : Diagram A₁ B} {E' : Diagram A₂ B} (h0 : E.graph.coupons = 0)
    (h0' : E'.graph.coupons = 0) (hE' : ∀ r, E'.graph.annular r = false) (hA₁ : A₁.IsCentred)
    (hA₂ : A₂.IsCentred) (hB : B.IsCentred)
    (hw : A₁.colWord = A.colWord ++ D.footWords (l₁ ++ c :: c' :: l₂))
    (hw' : A₂.colWord = A.colWord ++ D.footWords (l₁ ++ c' :: c :: l₂))
    {g : TangleB.FramedHom A₂.signs A₁.signs}
    (hg : HEq g (TangleB.FramedHom.stacking.wordClass
      (braidSlabs ((A.colWord ++ D.footWords l₁).map Prod.snd) ((D.footWord c').map Prod.snd)
        ((D.footWord c).map Prod.snd) ((D.footWords l₂).map Prod.snd))
      (isPath_braidSlabs _ _ _ _)))
    (hcomp : g.IsComp (E.tangleClass h0 hA₁ hB) (E'.tangleClass h0' hA₂ hB)) :
    D.plugVal hθ p (l₁ ++ c' :: c :: l₂) E' h0' hA₂ hB hw' =
      D.plugVal hθ p (l₁ ++ c :: c' :: l₂) E h0 hA₁ hB hw := by
  -- the words of the two bottoms
  have hb₁ : (A.colWord ++ D.footWords l₁) ++
      (D.footWord c ++ (D.footWord c' ++ D.footWords l₂)) = A₁.colWord := by
    rw [hw, footWords_append_cons, List.append_assoc]
    rfl
  have hb₂ : (A.colWord ++ D.footWords l₁) ++
      (D.footWord c' ++ (D.footWord c ++ D.footWords l₂)) = A₂.colWord := by
    rw [hw', footWords_append_cons, List.append_assoc]
    rfl
  -- the signs
  have e₁ : A₂.signs = (A.colWord ++ D.footWords l₁).map Prod.snd ++
      ((D.footWord c').map Prod.snd ++
        ((D.footWord c).map Prod.snd ++ (D.footWords l₂).map Prod.snd)) := by
    rw [hA₂.signs_eq, ← hb₂]
    simp only [List.map_append]
  have e₂ : A₁.signs = (A.colWord ++ D.footWords l₁).map Prod.snd ++
      ((D.footWord c).map Prod.snd ++
        ((D.footWord c').map Prod.snd ++ (D.footWords l₂).map Prod.snd)) := by
    rw [hA₁.signs_eq, ← hb₁]
    simp only [List.map_append]
  -- the plug of `c` lets the strands of the feet of `c'` pass
  have key := TangleB.FramedHom.insertMap_comp_cval_of_isComp_braidSlabs hθ e₁ e₂ hg hcomp
    (E'.noCircles_tangleClass h0' hA₂ hB hE') (A.colWord ++ D.footWords l₁) (D.footWord c')
    (D.footWord c) (D.footWords l₂) rfl rfl rfl rfl hb₂ hb₁ (E'.admits_tangleClass h0' hA₂ hB)
    hB.signs_eq.symm (p c)
  -- the plugs of the two orders, from the plugs of the other coupons
  have e₀ : A.colWord ++ D.footWords (l₁ ++ l₂) =
      (A.colWord ++ D.footWords l₁) ++ D.footWords l₂ := by
    rw [footWords_append, List.append_assoc]
  have ec : A.colWord ++ D.footWords (l₁ ++ c :: l₂) =
      (A.colWord ++ D.footWords l₁) ++ (D.footWord c ++ D.footWords l₂) := by
    rw [footWords_append_cons, List.append_assoc]
  have ec' : A.colWord ++ D.footWords (l₁ ++ c' :: l₂) =
      (A.colWord ++ D.footWords l₁) ++ (D.footWord c' ++ D.footWords l₂) := by
    rw [footWords_append_cons, List.append_assoc]
  have hc := D.whiskerLeft_plugs_append_cons p A.colWord l₁ c l₂ e₀ ec
  have hc' := D.whiskerLeft_plugs_append_cons p A.colWord l₁ c' l₂ e₀ ec'
  have hσ' : (ρ_ _).inv ≫ listObj signedObj A.colWord ◁ D.plugs p (l₁ ++ c' :: c :: l₂) ≫
      (appIso signedObj A.colWord (D.footWords (l₁ ++ c' :: c :: l₂))).inv ≫
        (castIso signedObj (hb₂.trans hw').symm).hom =
      ((ρ_ _).inv ≫ listObj signedObj A.colWord ◁ D.plugs p (l₁ ++ c :: l₂) ≫
        (appIso signedObj A.colWord (D.footWords (l₁ ++ c :: l₂))).inv ≫
          (castIso signedObj ec).hom) ≫
        listWhiskerLeft signedObj (A.colWord ++ D.footWords l₁)
          (insertMap signedObj (p c') (D.footWord c ++ D.footWords l₂)) :=
    D.whiskerLeft_plugs_append_cons p A.colWord l₁ c' (c :: l₂) ec (hb₂.trans hw').symm
  have hσ : (ρ_ _).inv ≫ listObj signedObj A.colWord ◁ D.plugs p (l₁ ++ c :: c' :: l₂) ≫
      (appIso signedObj A.colWord (D.footWords (l₁ ++ c :: c' :: l₂))).inv ≫
        (castIso signedObj (hb₁.trans hw).symm).hom =
      ((ρ_ _).inv ≫ listObj signedObj A.colWord ◁ D.plugs p (l₁ ++ c' :: l₂) ≫
        (appIso signedObj A.colWord (D.footWords (l₁ ++ c' :: l₂))).inv ≫
          (castIso signedObj ec').hom) ≫
        listWhiskerLeft signedObj (A.colWord ++ D.footWords l₁)
          (insertMap signedObj (p c) (D.footWord c' ++ D.footWords l₂)) :=
    D.whiskerLeft_plugs_append_cons p A.colWord l₁ c (c' :: l₂) ec' (hb₁.trans hw).symm
  rw [hc] at hσ'
  rw [hc'] at hσ
  -- the two ways of putting in the plugs of `c` and `c'`
  have hswap : listWhiskerLeft signedObj (A.colWord ++ D.footWords l₁)
        (insertMap signedObj (p c) (D.footWords l₂)) ≫
      listWhiskerLeft signedObj (A.colWord ++ D.footWords l₁)
        (insertMap signedObj (p c') (D.footWord c ++ D.footWords l₂)) =
      listWhiskerLeft signedObj (A.colWord ++ D.footWords l₁)
        (insertMap signedObj (p c') (D.footWords l₂)) ≫
      listWhiskerLeft signedObj (A.colWord ++ D.footWords l₁)
        (listWhiskerLeft signedObj (D.footWord c')
          (insertMap signedObj (p c) (D.footWords l₂))) := by
    rw [← listWhiskerLeft_comp, insertMap_naturality, listWhiskerLeft_comp]
  have aux : ∀ {X Y Z : List (V × Bool)}
      {T : listObj signedObj A.colWord ⟶ listObj signedObj Y}
      (S : listObj signedObj A.colWord ⟶ listObj signedObj X) (e : X = Y) (e' : Y = Z)
      (e'' : X = Z), S ≫ (castIso signedObj e).hom = T →
        S ≫ (castIso signedObj e'').hom = T ≫ (castIso signedObj e').hom := by
    intro X Y Z T S e e' e'' h
    rw [← h, Category.assoc, castIso_hom_trans]
  have hL := aux ((ρ_ _).inv ≫ listObj signedObj A.colWord ◁ D.plugs p (l₁ ++ c' :: c :: l₂) ≫
    (appIso signedObj A.colWord (D.footWords (l₁ ++ c' :: c :: l₂))).inv) _ hb₂ hw'.symm
    (by simpa only [Category.assoc] using hσ')
  have hR := aux ((ρ_ _).inv ≫ listObj signedObj A.colWord ◁ D.plugs p (l₁ ++ c :: c' :: l₂) ≫
    (appIso signedObj A.colWord (D.footWords (l₁ ++ c :: c' :: l₂))).inv) _ hb₁ hw.symm
    (by simpa only [Category.assoc] using hσ)
  rw [plugVal_eq, plugVal_eq, plugInsert, plugInsert, freeVal_eq, freeVal_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hL, reassoc_of% hR, reassoc_of% hswap, reassoc_of% key]

end Diagram

end RibbonGraphB

end
