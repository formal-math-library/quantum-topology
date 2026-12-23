/-
The labels of the coupons of a coloured ribbon graph and the places of the ends of its ribbons.
-/
import Canon.Bridge.Proofs.CGP.Graph.Realisation
import Canon.Bridge.Proofs.Skein.Ribbon.Combinatorics

/-!
# Labels and places of a coloured ribbon graph

A `RibbonGraphB` with a colouring has all that a `Canon.EmbeddedRibbonGraph` says about its pieces
without their positions: its annuli are the closed strands, its other ribbons the arcs, both run in
their directions, every coupon has a label with the ends on its two bases, and every end of an arc
is at a place of a coupon or free.

## Main definitions and results

* `Links5.SurfaceSkein.loopIndex`, `Links5.SurfaceSkein.edgeIndex`: the annuli and the other
  ribbons, numbered.
* `Links5.SurfaceSkein.couponLabel`: the label of a coupon.
* `Links5.SurfaceSkein.placeEquiv`: the places on the coupons are the legs.
* `Links5.SurfaceSkein.endpointEquiv`: where the ends of the arcs are.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (TangleEnd CouponColour CouponLabel)
open RibbonGraphB (portAt level)
open RibbonSkein.OtherBridge (lineObj lineObjIso labelArrow labelColour)

/-- The annuli of a ribbon graph, numbered. -/
def loopIndex (Γ : RibbonGraphB) :
    Fin (Fintype.card {r : Fin Γ.ribbons // Γ.annular r = true}) ≃
      {r : Fin Γ.ribbons // Γ.annular r = true} :=
  (Fintype.equivFin _).symm

/-- The ribbons of a ribbon graph that are not annuli, numbered. -/
def edgeIndex (Γ : RibbonGraphB) :
    Fin (Fintype.card {r : Fin Γ.ribbons // Γ.annular r = false}) ≃
      {r : Fin Γ.ribbons // Γ.annular r = false} :=
  (Fintype.equivFin _).symm

/-- Every base of a ribbon that is no annulus is attached at a leg or free. -/
def baseEquiv (Γ : RibbonGraphB) :
    {r : Fin Γ.ribbons // Γ.annular r = false} × Bool ≃ Γ.Leg ⊕ {b // Γ.IsFree b} :=
  (Equiv.ofBijective (Sum.elim
    (fun ℓ => (⟨(Γ.legEnd ℓ).1, Γ.annular_legEnd ℓ⟩, (Γ.legEnd ℓ).2))
    fun b => (⟨b.1.1, b.2.1⟩, b.1.2)) ⟨by
      have h : ∀ (ℓ : Γ.Leg) (b : {b // Γ.IsFree b}), Γ.legEnd ℓ ≠ b.1 := fun ℓ b e =>
        b.2.2 _ _ (e ▸ Γ.legEnd_mem ℓ)
      rintro (ℓ | b) (ℓ' | b') e
      · exact congrArg Sum.inl (Γ.legEnd_injective
          (Prod.ext (congrArg (fun x => x.1.1) e :) (congrArg Prod.snd e :)))
      · exact absurd (Prod.ext (congrArg (fun x => x.1.1) e :) (congrArg Prod.snd e :)) (h ℓ b')
      · exact absurd (Prod.ext (congrArg (fun x => x.1.1) e.symm :)
          (congrArg Prod.snd e.symm :)) (h ℓ' b)
      · exact congrArg Sum.inr (Subtype.ext
          (Prod.ext (congrArg (fun x => x.1.1) e :) (congrArg Prod.snd e :))), fun b => by
      by_cases hb : Γ.IsFree (b.1.1, b.2)
      · exact ⟨Sum.inr ⟨_, hb⟩, rfl⟩
      · simp only [RibbonGraphB.IsFree, b.1.2, true_and, not_forall, not_not] at hb
        obtain ⟨c, top, hm⟩ := hb
        obtain ⟨i, hi⟩ := Γ.exists_legEnd_eq hm
        exact ⟨Sum.inl ⟨c, top, i⟩,
          Prod.ext (Subtype.ext (congrArg Prod.fst hi)) (congrArg Prod.snd hi :)⟩⟩).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Γ : RibbonGraphB} (κ : Γ.Colouring C)

/-- The line of ends at a base of a coupon. -/
def lineAt (c : Fin Γ.coupons) (top : Bool) : List (TangleEnd C) :=
  (Γ.legs c top).map fun b => (κ.ribbon b.1, Γ.upward b !top)

/-- The object of a line of ends is the object carried by the base. -/
theorem lineObj_lineAt (c : Fin Γ.coupons) (top : Bool) :
    lineObj (lineAt κ c top) = Γ.baseColour κ.ribbon c top := by
  rw [lineObj, lineAt, RibbonGraphB.baseColour, List.map_map]
  refine congrArg RibbonGraphB.tensorList (List.map_congr_left fun b _ => ?_)
  simp only [Function.comp_apply, RibbonGraphB.legColour]
  cases Γ.upward b !top <;> rfl

/-- The label of a coupon: the ends on its two bases and its colour. -/
def couponLabel (c : Fin Γ.coupons) : CouponLabel C (CouponColour C) :=
  CouponLabel.mk (lineAt κ c false) (lineAt κ c true)
    ((lineObjIso _).inv ≫ eqToHom (lineObj_lineAt κ c false) ≫ κ.coupon c ≫
      eqToHom (lineObj_lineAt κ c true).symm ≫ (lineObjIso _).hom)

/-- The colour of a coupon with this label is the colour of the coupon. -/
theorem labelArrow_couponLabel (c : Fin Γ.coupons) :
    labelArrow (couponLabel κ c) = Arrow.mk (κ.coupon c) := by
  have e : labelColour (couponLabel κ c) = eqToHom (lineObj_lineAt κ c false) ≫ κ.coupon c ≫
      eqToHom (lineObj_lineAt κ c true).symm := by
    simp [labelColour, couponLabel]
  exact (congrArg Arrow.mk e).trans (RibbonSkein.OtherBridge.arrow_mk_eqToHom_comp _ _ _)

/-- The places on the coupons are the legs. -/
def placeEquiv : (Σ c, (couponLabel κ c).Port) ≃ Γ.Leg where
  toFun x := Sum.elim
    (fun j => ⟨x.1, false, j.cast (List.length_map _)⟩)
    (fun j => ⟨x.1, true, j.cast (List.length_map _)⟩) x.2
  invFun ℓ := ⟨ℓ.coupon, match ℓ with
    | ⟨_, false, j⟩ => Sum.inl (j.cast (List.length_map _).symm)
    | ⟨_, true, j⟩ => Sum.inr (j.cast (List.length_map _).symm)⟩
  left_inv := by rintro ⟨c, j | j⟩ <;> rfl
  right_inv := by rintro ⟨c, _ | _, j⟩ <;> rfl

variable {κ} {c : Fin Γ.coupons} (p : (couponLabel κ c).Port)

/-- The leg of a place is attached to the coupon of the place. -/
theorem coupon_placeEquiv : (placeEquiv κ ⟨c, p⟩).coupon = c := by
  rcases p with p | p <;> rfl

/-- The place on a coupon is the equidistant place of its leg. -/
theorem portPoint_eq : (couponLabel κ c).portPoint p = portAt (placeEquiv κ ⟨c, p⟩) := by
  have e : ∀ top, ((lineAt κ c top).length : ℝ) = (Γ.legs c top).length := fun top => by
    rw [lineAt, List.length_map]
  rcases p with p | p
  · show ((((p : ℕ) : ℝ) + 1) / ((lineAt κ c false).length + 1), (0 : ℝ)) =
      ((((p : ℕ) : ℝ) + 1) / ((Γ.legs c false).length + 1), level false)
    rw [e]
    rfl
  · show ((((p : ℕ) : ℝ) + 1) / ((lineAt κ c true).length + 1), (1 : ℝ)) =
      ((((p : ℕ) : ℝ) + 1) / ((Γ.legs c true).length + 1), level true)
    rw [e]
    rfl

/-- The end at a place of a coupon. -/
theorem portEnd_eq : (couponLabel κ c).portEnd p =
    (κ.ribbon (Γ.legEnd (placeEquiv κ ⟨c, p⟩)).1,
      Γ.upward (Γ.legEnd (placeEquiv κ ⟨c, p⟩)) !(placeEquiv κ ⟨c, p⟩).top) := by
  rcases p with p | p
  · exact List.getElem_map (l := Γ.legs c false) _ (h := p.isLt)
  · exact List.getElem_map (l := Γ.legs c true) _ (h := p.isLt)

/-- A strand arrives at a place exactly if its directed parameter ends there. -/
theorem arrives_eq : (couponLabel κ c).arrives p =
    ((Γ.legEnd (placeEquiv κ ⟨c, p⟩)).2 == Γ.dir (Γ.legEnd (placeEquiv κ ⟨c, p⟩)).1) := by
  have h := congrArg Prod.snd (portEnd_eq p)
  rcases p with p | p
  · exact h.trans (by simp [RibbonGraphB.upward, placeEquiv])
  · exact (congrArg Bool.not h).trans (by simp [RibbonGraphB.upward, placeEquiv])

variable (κ) in
/-- Where the ends of the arcs are: an arc is run in the direction of its ribbon. -/
def endpointEquiv :
    Fin (Fintype.card {r : Fin Γ.ribbons // Γ.annular r = false}) × Fin 2 ≃
      (Σ c, (couponLabel κ c).Port) ⊕ Fin (Nat.card {b // Γ.IsFree b}) :=
  (((edgeIndex Γ).prodCongr finTwoEquiv).trans
    ⟨fun x => (x.1, x.2 == Γ.dir x.1.1), fun x => (x.1, x.2 == Γ.dir x.1.1),
      fun x => Prod.ext rfl (by dsimp only; cases x.2 <;> cases Γ.dir x.1.1 <;> rfl),
      fun x => Prod.ext rfl (by dsimp only; cases x.2 <;> cases Γ.dir x.1.1 <;> rfl)⟩).trans
    ((baseEquiv Γ).trans ((placeEquiv κ).symm.sumCongr (Finite.equivFin _)))

variable {i : Fin (Fintype.card {r : Fin Γ.ribbons // Γ.annular r = false})} {b : Fin 2}

/-- The end of a ribbon at a given place of a coupon. -/
theorem legEnd_placeEquiv {x : Σ c, (couponLabel κ c).Port}
    (h : endpointEquiv κ (i, b) = Sum.inl x) : Γ.legEnd (placeEquiv κ x) =
      ((edgeIndex Γ i).1, finTwoEquiv b == Γ.dir (edgeIndex Γ i).1) := by
  have h' : Sum.map (placeEquiv κ).symm (Finite.equivFin _) (baseEquiv Γ
      (edgeIndex Γ i, finTwoEquiv b == Γ.dir (edgeIndex Γ i).1)) = Sum.inl x := h
  generalize hy : baseEquiv Γ (edgeIndex Γ i, finTwoEquiv b == Γ.dir (edgeIndex Γ i).1) = y at h'
  rcases y with ℓ | e
  · rw [← (placeEquiv κ).symm_apply_eq.1 (Sum.inl_injective h')]
    have e := (baseEquiv Γ).symm_apply_eq.2 hy.symm
    exact Prod.ext (congrArg (fun y => y.1.1) e :) (congrArg Prod.snd e :)
  · exact absurd h' Sum.inr_ne_inl

/-- A free end of an arc is a free base of its ribbon. -/
theorem isFree_of_endpointEquiv {e : Fin (Nat.card {b // Γ.IsFree b})}
    (h : endpointEquiv κ (i, b) = Sum.inr e) :
    Γ.IsFree ((edgeIndex Γ i).1, finTwoEquiv b == Γ.dir (edgeIndex Γ i).1) := by
  have h' : Sum.map (placeEquiv κ).symm (Finite.equivFin _) (baseEquiv Γ
      (edgeIndex Γ i, finTwoEquiv b == Γ.dir (edgeIndex Γ i).1)) = Sum.inr e := h
  generalize hy : baseEquiv Γ (edgeIndex Γ i, finTwoEquiv b == Γ.dir (edgeIndex Γ i).1) = y at h'
  rcases y with ℓ | ⟨y, hfree⟩
  · exact absurd h' Sum.inl_ne_inr
  · have e := (baseEquiv Γ).symm_apply_eq.2 hy.symm
    have e' : y = ((edgeIndex Γ i).1, finTwoEquiv b == Γ.dir (edgeIndex Γ i).1) :=
      Prod.ext (congrArg (fun y => y.1.1) e :) (congrArg Prod.snd e :)
    exact e' ▸ hfree

end Links5.SurfaceSkein

end
