import Canon.Bridge.Proofs.Skein.Ribbon.Labels
import Canon.RibbonGraph.CouponLabel

/-!
# Labels of the coupons of a ribbon graph

The official labels `RibbonGraphB.CouponLabel` of a coupon of a ribbon graph, whose ribbons carry
objects of a monoidal category with duals, are the morphisms from the product of the signed colours
at the bottom base to that at the top base.  A label in the sense of `Canon.CouponLabel`, taken for
the same colours and for the family `Canon.CouponColour` of morphisms, records the two rows of
signed colours as well.  So the official labels of a coupon are the labels of the second kind with
the ends of that coupon, and every label of the second kind is one of a coupon of some ribbon graph.

## Main results

* `Published3.Links.CouponLabel.labelEquiv`, `labelArrow_labelEquiv`: the labels of a coupon
  correspond to the labels of the second kind with its ends, and carry the same morphism.
* `Published3.Links.CouponLabel.exists_labelEquiv_eq`: all labels of the second kind arise so.
-/

open CategoryTheory MonoidalCategory RibbonSkein.OtherBridge

universe v u

noncomputable section

namespace Published3.Links.CouponLabel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The row of ends at a base of a coupon: the colours of the ribbons attached to it, in order, with
their directions at the coupon. -/
def baseEnds (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons) (top : Bool) :
    List (Canon.TangleEnd C) :=
  (Γ.legs c top).map fun b => (col b.1, (b.2 == Γ.dir b.1) != top)

/-- The object at the bottom base of a coupon is the product of its row of ends. -/
theorem lineObj_false (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons) :
    RibbonGraphB.tensorList ((Γ.legs c false).map fun b =>
      if b.2 == Γ.dir b.1 then col b.1 else (col b.1)ᘁ) = lineObj (baseEnds Γ col c false) := by
  rw [lineObj, baseEnds, List.map_map]
  refine congrArg _ (List.map_congr_left fun b _ => ?_)
  rw [Function.comp_apply]
  cases b.2 == Γ.dir b.1 <;> rfl

/-- The object at the top base of a coupon is the product of its row of ends. -/
theorem lineObj_true (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons) :
    RibbonGraphB.tensorList ((Γ.legs c true).map fun b =>
      if b.2 != Γ.dir b.1 then col b.1 else (col b.1)ᘁ) = lineObj (baseEnds Γ col c true) := by
  rw [lineObj, baseEnds, List.map_map]
  refine congrArg _ (List.map_congr_left fun b _ => ?_)
  rw [Function.comp_apply, bne]
  cases b.2 == Γ.dir b.1 <;> rfl

/-- **The labels of a coupon agree**: the official labels of a coupon of a ribbon graph are the
labels of the other kind whose rows of ends are those at the two bases of the coupon. -/
def labelEquiv (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons) :
    Γ.CouponLabel col c ≃ {a : Canon.CouponLabel C (Canon.CouponColour C) //
      a.bottom = baseEnds Γ col c false ∧ a.top = baseEnds Γ col c true} where
  toFun f := ⟨⟨baseEnds Γ col c false, baseEnds Γ col c true,
    (lineObjIso _).inv ≫ eqToHom (lineObj_false Γ col c).symm ≫ f ≫
      eqToHom (lineObj_true Γ col c) ≫ (lineObjIso _).hom⟩, rfl, rfl⟩
  invFun a := eqToHom ((lineObj_false Γ col c).trans (congrArg lineObj a.2.1.symm)) ≫
    labelColour a.1 ≫ eqToHom ((congrArg lineObj a.2.2).trans (lineObj_true Γ col c).symm)
  left_inv f := by simp [labelColour]
  right_inv := by
    rintro ⟨⟨s, t, f⟩, hs, ht⟩
    obtain rfl : s = _ := hs
    obtain rfl : t = _ := ht
    simp [labelColour]

/-- Labels that correspond carry the same morphism. -/
theorem labelArrow_labelEquiv (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons)
    (f : Γ.CouponLabel col c) : labelArrow (labelEquiv Γ col c f).1 = Arrow.mk f := by
  have key : ∀ {X X' Y Y' : C} (h : X' = X) (h' : Y = Y') (g : X ⟶ Y),
      Arrow.mk (eqToHom h ≫ g ≫ eqToHom h') = Arrow.mk g := by
    rintro X _ Y _ rfl rfl g
    simp
  refine Eq.trans (congrArg Arrow.mk ?_) (key (lineObj_false Γ col c).symm (lineObj_true Γ col c) f)
  show (lineObjIso _).hom ≫ ((lineObjIso _).inv ≫ eqToHom _ ≫ f ≫ eqToHom _ ≫ (lineObjIso _).hom) ≫
    (lineObjIso _).inv = _
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rfl

/-- A ribbon graph with one coupon, to which ribbons with directions `s i` and `t i` are attached
below and above. -/
def singleCoupon (s t : List (Canon.TangleEnd C)) : RibbonGraphB where
  ribbons := s.length + t.length
  coupons := 1
  dir _ := true
  annular _ := false
  legs _ top := bif top
    then List.ofFn fun i : Fin t.length => (Fin.natAdd s.length i, !(t.get i).2)
    else List.ofFn fun i : Fin s.length => (Fin.castAdd t.length i, (s.get i).2)
  legs_nodup c top := by
    cases top
    · exact List.nodup_ofFn.2 fun i j h => Fin.castAdd_injective _ _ (congrArg Prod.fst h)
    · exact List.nodup_ofFn.2 fun i j h => Fin.natAdd_injective _ _ (congrArg Prod.fst h)
  legs_disjoint c top c' top' h := by
    have key : ∀ b, b ∈ List.ofFn (fun i : Fin s.length => (Fin.castAdd t.length i, (s.get i).2)) →
        b ∉ List.ofFn fun i : Fin t.length => (Fin.natAdd s.length i, !(t.get i).2) := by
      intro b hb hb'
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hb
      obtain ⟨j, hj⟩ := (List.mem_ofFn' _ _).1 hb'
      have := congrArg (fun b => (b.1 : ℕ)) hj
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    have hc : c = c' := Subsingleton.elim _ _
    cases top <;> cases top'
    · exact absurd (congrArg (·, false) hc) h
    · exact fun b hb hb' => key b hb hb'
    · exact fun b hb hb' => key b hb' hb
    · exact absurd (congrArg (·, true) hc) h
  annular_not_leg _ _ _ _ h := by cases h

/-- Every label of the other kind is the label of a coupon of some ribbon graph. -/
theorem exists_labelEquiv_eq (a : Canon.CouponLabel C (Canon.CouponColour C)) :
    ∃ (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons) (f : Γ.CouponLabel col c),
      (labelEquiv Γ col c f).1 = a := by
  let Γ := singleCoupon a.bottom a.top
  let c : Fin Γ.coupons := (0 : Fin 1)
  let col : Fin Γ.ribbons → C :=
    Fin.addCases (m := a.bottom.length) (fun i => (a.bottom.get i).1) fun i => (a.top.get i).1
  have hl : ∀ i, col (Fin.castAdd a.top.length i) = (a.bottom.get i).1 := fun i => by
    simp only [col, Fin.addCases_left]
  have hr : ∀ i, col (Fin.natAdd a.bottom.length i) = (a.top.get i).1 := fun i => by
    simp only [col, Fin.addCases_right]
  have hb : a.bottom = baseEnds Γ col c false := by
    refine (List.ofFn_get a.bottom).symm.trans (Eq.trans ?_ List.map_ofFn.symm)
    refine congrArg List.ofFn (funext fun i => Prod.ext ?_ ?_)
    · exact (hl i).symm
    · show (a.bottom.get i).2 = (((a.bottom.get i).2 == true) != false)
      simp
  have ht : a.top = baseEnds Γ col c true := by
    refine (List.ofFn_get a.top).symm.trans (Eq.trans ?_ List.map_ofFn.symm)
    refine congrArg List.ofFn (funext fun i => Prod.ext ?_ ?_)
    · exact (hr i).symm
    · show (a.top.get i).2 = (((!(a.top.get i).2) == true) != true)
      simp
  exact ⟨Γ, col, c, (labelEquiv Γ col c).symm ⟨a, hb, ht⟩,
    congrArg Subtype.val ((labelEquiv Γ col c).apply_symm_apply _)⟩

end Published3.Links.CouponLabel
