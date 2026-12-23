import Canon.RibbonGraph.Graph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Card
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases

/-!
# Ribbon graphs: attachment of bases, reparametrisation of a ribbon, examples

Each base of a ribbon of a ribbon graph is of exactly one kind: free, a base of an annulus, or
attached at one place of one base of one coupon; the first section proves this and counts the
bases of each kind.

A ribbon is a copy of `[0, 1]` with a direction. Reading the copy from its other end exchanges
its two bases and the two directions `+` and `-`, and the ribbon runs as before between the same
places; the second section defines the resulting ribbon graph and shows that free bases and the
objects carried by the bases of coupons are the same for it.

The last section holds example graphs and colourings.

## Main definitions

* `RibbonGraphB.turnBase`, `RibbonGraphB.turnRibbon`: the bases of one ribbon exchanged, and the
  ribbon graph with that ribbon parametrised the other way.
* `RibbonGraphB.annulusGraph`: one ribbon closed to an annulus.
* `RibbonGraphB.sampleGraph`: an annulus and a coupon with a ribbon on each base.
* `RibbonGraphB.hookGraph`: a coupon with a ribbon that leaves and comes back to its bottom base.
* `RibbonGraphB.corolla`: a coupon with any number of ribbons on its two bases.
* `RibbonGraphB.hookColouring`, `RibbonGraphB.sampleColouring`: colourings of these graphs.

## Main results

* `RibbonGraphB.eq_of_mem_legs`: a base is attached to at most one base of one coupon.
* `RibbonGraphB.isFree_or_annular_or_mem_legs`: the three kinds exhaust the bases.
* `RibbonGraphB.ncard_isFree_add_two_mul_ncard_annular_add_sum_length_legs`: the count.
* `RibbonGraphB.turnRibbon_isFree`, `RibbonGraphB.turnRibbon_baseColour`: free bases correspond
  and the bases of coupons carry the same objects after a ribbon is parametrised the other way.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace RibbonGraphB

/-! ### Attachment of bases -/

section Attachment

variable (Γ : RibbonGraphB)

/-- A base of a ribbon is attached to at most one base of one coupon. -/
theorem eq_of_mem_legs {b : Fin Γ.ribbons × Bool} {c c' : Fin Γ.coupons} {top top' : Bool}
    (h : b ∈ Γ.legs c top) (h' : b ∈ Γ.legs c' top') : c = c' ∧ top = top' := by
  by_contra hne
  exact Γ.legs_disjoint c top c' top'
    (fun he => hne ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩) h h'

/-- A base of a ribbon is free, or a base of an annulus, or attached to a coupon. -/
theorem isFree_or_annular_or_mem_legs (b : Fin Γ.ribbons × Bool) :
    Γ.IsFree b ∨ Γ.annular b.1 = true ∨ ∃ c top, b ∈ Γ.legs c top := by
  by_cases ha : Γ.annular b.1 = true
  · exact Or.inr (Or.inl ha)
  · by_cases hl : ∃ c top, b ∈ Γ.legs c top
    · exact Or.inr (Or.inr hl)
    · exact Or.inl ⟨by simpa using ha, fun c top h => hl ⟨c, top, h⟩⟩

open Classical in
/-- The places of attachment of a ribbon graph are as many as the bases attached to coupons. -/
theorem sum_length_legs :
    ∑ c, ∑ top, (Γ.legs c top).length =
      (Finset.univ.filter fun b : Fin Γ.ribbons × Bool => ∃ c top, b ∈ Γ.legs c top).card := by
  have h1 : (Finset.univ.filter fun b : Fin Γ.ribbons × Bool => ∃ c top, b ∈ Γ.legs c top) =
      (Finset.univ : Finset (Fin Γ.coupons × Bool)).biUnion
        fun p => (Γ.legs p.1 p.2).toFinset := by
    ext b
    simp
  rw [h1, Finset.card_biUnion, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun top _ => ?_
    exact (List.toFinset_card_of_nodup (Γ.legs_nodup c top)).symm
  · intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb hb'
    rw [List.mem_toFinset] at hb hb'
    obtain ⟨h2, h3⟩ := Γ.eq_of_mem_legs hb hb'
    exact hpq (Prod.ext h2 h3)

/-- The free bases, two for each annulus, and the places of attachment of a ribbon graph are
together twice as many as its ribbons. -/
theorem ncard_isFree_add_two_mul_ncard_annular_add_sum_length_legs :
    {b | Γ.IsFree b}.ncard + 2 * {r | Γ.annular r = true}.ncard +
      ∑ c, ∑ top, (Γ.legs c top).length = 2 * Γ.ribbons := by
  classical
  rw [sum_length_legs]
  have hF : {b | Γ.IsFree b}.ncard = (Finset.univ.filter fun b => Γ.IsFree b).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext b; simp
  have hA : 2 * {r | Γ.annular r = true}.ncard =
      (Finset.univ.filter fun b : Fin Γ.ribbons × Bool => Γ.annular b.1 = true).card := by
    have h1 : {r | Γ.annular r = true}.ncard =
        (Finset.univ.filter fun r => Γ.annular r = true).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext b; simp
    have h2 : (Finset.univ.filter fun b : Fin Γ.ribbons × Bool => Γ.annular b.1 = true) =
        (Finset.univ.filter fun r => Γ.annular r = true) ×ˢ (Finset.univ : Finset Bool) := by
      ext b; simp
    rw [h1, h2, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  rw [hF, hA]
  have hd1 : Disjoint (Finset.univ.filter fun b => Γ.IsFree b)
      (Finset.univ.filter fun b : Fin Γ.ribbons × Bool => Γ.annular b.1 = true) := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hb'
    exact Bool.noConfusion (hb'.symm.trans hb.1)
  have hd2 : Disjoint ((Finset.univ.filter fun b => Γ.IsFree b) ∪
      (Finset.univ.filter fun b : Fin Γ.ribbons × Bool => Γ.annular b.1 = true))
      (Finset.univ.filter fun b : Fin Γ.ribbons × Bool => ∃ c top, b ∈ Γ.legs c top) := by
    rw [Finset.disjoint_left]
    intro b hb hb'
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hb hb'
    obtain ⟨c, top, h⟩ := hb'
    rcases hb with hb | hb
    · exact hb.2 c top h
    · exact Γ.annular_not_leg b.1 b.2 c top hb h
  rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
  have hu : ((Finset.univ.filter fun b => Γ.IsFree b) ∪
      (Finset.univ.filter fun b : Fin Γ.ribbons × Bool => Γ.annular b.1 = true)) ∪
      (Finset.univ.filter fun b : Fin Γ.ribbons × Bool => ∃ c top, b ∈ Γ.legs c top) =
      Finset.univ := by
    ext b
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases Γ.isFree_or_annular_or_mem_legs b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [hu, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

end Attachment

/-! ### Parametrising a ribbon the other way -/

section Turn

/-- Exchanges the two bases of the ribbon `r` and keeps the bases of the other ribbons. -/
def turnBase {n : ℕ} (r : Fin n) (b : Fin n × Bool) : Fin n × Bool :=
  if b.1 = r then (b.1, !b.2) else b

/-- Exchanging the bases of a ribbon keeps the ribbon of each base. -/
theorem turnBase_fst {n : ℕ} (r : Fin n) (b : Fin n × Bool) : (turnBase r b).1 = b.1 := by
  unfold turnBase
  split_ifs <;> rfl

/-- Exchanging the bases of a ribbon twice changes nothing. -/
theorem turnBase_turnBase {n : ℕ} (r : Fin n) (b : Fin n × Bool) :
    turnBase r (turnBase r b) = b := by
  obtain ⟨s, e⟩ := b
  by_cases h : s = r <;> simp [turnBase, h]

/-- Exchanging the bases of a ribbon is injective on bases. -/
theorem turnBase_injective {n : ℕ} (r : Fin n) : Function.Injective (turnBase r) :=
  Function.LeftInverse.injective (turnBase_turnBase r)

/-- The ribbon graph in which the ribbon `r` is parametrised the other way: its two bases are
exchanged and so are the two directions, so that the ribbon runs as before between the same
places. -/
abbrev turnRibbon (Γ : RibbonGraphB) (r : Fin Γ.ribbons) : RibbonGraphB where
  ribbons := Γ.ribbons
  coupons := Γ.coupons
  dir := Function.update Γ.dir r (!Γ.dir r)
  annular := Γ.annular
  legs c top := (Γ.legs c top).map (turnBase r)
  legs_nodup c top := (Γ.legs_nodup c top).map (turnBase_injective r)
  legs_disjoint c top c' top' h := by
    rw [List.disjoint_left]
    intro b hb hb'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    obtain ⟨a', ha', h'⟩ := List.mem_map.1 hb'
    have := turnBase_injective r h'
    subst this
    exact Γ.legs_disjoint c top c' top' h ha ha'
  annular_not_leg s e c top h hm := by
    obtain ⟨a, ha, h'⟩ := List.mem_map.1 hm
    have h1 : a.1 = s := by
      have := congrArg Prod.fst h'
      rwa [turnBase_fst] at this
    subst h1
    exact Γ.annular_not_leg a.1 a.2 c top h ha

/-- A base is free after the ribbon `r` is parametrised the other way exactly when the
corresponding base was free. -/
theorem turnRibbon_isFree (Γ : RibbonGraphB) (r : Fin Γ.ribbons) (b : Fin Γ.ribbons × Bool) :
    (Γ.turnRibbon r).IsFree (turnBase r b) ↔ Γ.IsFree b := by
  have h1 : (Γ.turnRibbon r).annular (turnBase r b).1 = Γ.annular b.1 := by
    rw [turnBase_fst]
  have h2 : ∀ c top, turnBase r b ∈ (Γ.turnRibbon r).legs c top ↔ b ∈ Γ.legs c top :=
    fun c top => List.mem_map_of_injective (turnBase_injective r)
  unfold IsFree
  rw [h1]
  simp only [h2]

/-- A ribbon is directed upwards at a base after the ribbon `r` is parametrised the other way
exactly when it was so at the corresponding base. -/
theorem turnRibbon_upward (Γ : RibbonGraphB) (r : Fin Γ.ribbons) (b : Fin Γ.ribbons × Bool)
    (below : Bool) : (Γ.turnRibbon r).upward (turnBase r b) below = Γ.upward b below := by
  obtain ⟨s, e⟩ := b
  by_cases h : s = r
  · subst h
    cases e <;> cases hd : Γ.dir s <;> simp [upward, turnBase, hd]
  · simp [upward, turnBase, h]

section Colouring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A base contributes the same object to a coupon after the ribbon `r` is parametrised the
other way as the corresponding base did. -/
theorem turnRibbon_legColour (Γ : RibbonGraphB) (r : Fin Γ.ribbons) (col : Fin Γ.ribbons → C)
    (below : Bool) (b : Fin Γ.ribbons × Bool) :
    (Γ.turnRibbon r).legColour col below (turnBase r b) = Γ.legColour col below b := by
  have h := Γ.turnRibbon_upward r b below
  have h1 : (turnBase r b).1 = b.1 := turnBase_fst r b
  unfold legColour
  rw [h]
  split_ifs
  · exact congrArg col h1
  · rw [h1]

/-- Parametrising a ribbon the other way changes the object carried by no base of a coupon. -/
theorem turnRibbon_baseColour (Γ : RibbonGraphB) (r : Fin Γ.ribbons) (col : Fin Γ.ribbons → C)
    (c : Fin Γ.coupons) (top : Bool) :
    (Γ.turnRibbon r).baseColour col c top = Γ.baseColour col c top := by
  unfold baseColour
  have h : (Γ.turnRibbon r).legs c top = (Γ.legs c top).map (turnBase r) := rfl
  rw [h, List.map_map]
  exact congrArg tensorList (List.map_congr_left fun b _ => Γ.turnRibbon_legColour r col (!top) b)

end Colouring

end Turn

/-! ### Examples -/

section Examples

/-- A single annulus of direction `d`. -/
def annulusGraph (d : Bool) : RibbonGraphB where
  ribbons := 1
  coupons := 0
  dir _ := d
  annular _ := true
  legs c _ := c.elim0
  legs_nodup c := c.elim0
  legs_disjoint c := c.elim0
  annular_not_leg _ _ c := c.elim0

/-- A ribbon graph made of an annulus and of a coupon with a ribbon on each base: the ribbon
`0` is an annulus; the ribbon `1`, of direction `+`, is attached by its top base to the bottom
base of the only coupon; the ribbon `2`, of direction `-`, is attached by its bottom base to the
top base of the coupon. -/
def sampleGraph : RibbonGraphB where
  ribbons := 3
  coupons := 1
  dir := ![true, true, false]
  annular := ![true, false, false]
  legs _ top := if top then [(2, false)] else [(1, true)]
  legs_nodup _ top := by cases top <;> simp
  legs_disjoint c top c' top' h := by
    have hc : c = c' := Subsingleton.elim c c'
    subst hc
    cases top <;> cases top' <;> simp_all
  annular_not_leg r e _ top h := by
    cases top <;> simp only [Bool.false_eq_true, if_false, if_true, List.mem_singleton,
      Prod.mk.injEq, not_and] <;> rintro rfl <;> simp at h

/-- A coupon with one ribbon of direction `+`, which leaves the bottom base of the coupon by its
bottom base and comes back to it by its top base. -/
def hookGraph : RibbonGraphB where
  ribbons := 1
  coupons := 1
  dir _ := true
  annular _ := false
  legs _ top := if top then [] else [(0, false), (0, true)]
  legs_nodup _ top := by cases top <;> simp
  legs_disjoint c top c' top' h := by
    have hc : c = c' := Subsingleton.elim c c'
    subst hc
    cases top <;> cases top' <;> simp_all
  annular_not_leg r e _ top h := by simp at h

/-- One coupon with `n` ribbons attached by their top bases to its bottom base and `m` ribbons
attached by their bottom bases to its top base, in order; the ribbon `i` below has the direction
`+` when `ε i = true` and the ribbon `j` above when `η j = true`. -/
def corolla {n m : ℕ} (ε : Fin n → Bool) (η : Fin m → Bool) : RibbonGraphB where
  ribbons := n + m
  coupons := 1
  dir := Fin.append ε η
  annular _ := false
  legs _ top := if top then (List.finRange m).map fun j => (Fin.natAdd n j, false)
    else (List.finRange n).map fun i => (Fin.castAdd m i, true)
  legs_nodup _ top := by
    cases top
    · exact (List.nodup_finRange n).map fun i j h => Fin.castAdd_injective n m (congrArg Prod.fst h)
    · exact (List.nodup_finRange m).map fun i j h => Fin.natAdd_injective m n (congrArg Prod.fst h)
  legs_disjoint c top c' top' h := by
    have hc : c = c' := Subsingleton.elim c c'
    subst hc
    cases top <;> cases top' <;> simp_all [List.disjoint_left]
  annular_not_leg r e _ top h := by simp at h

section Colouring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colouring of `hookGraph` by an object `X` and the evaluation `Xᘁ ⊗ X ⟶ 𝟙_ C`. -/
def hookColouring (X : C) : Colouring C hookGraph where
  ribbon _ := X
  coupon _ := ε_ X Xᘁ

/-- The colouring of `sampleGraph` by three objects and a morphism `Y ⟶ Zᘁ`. -/
def sampleColouring (X Y Z : C) (f : Y ⟶ Zᘁ) : Colouring C sampleGraph where
  ribbon := ![X, Y, Z]
  coupon _ := f

end Colouring

end Examples

end RibbonGraphB
