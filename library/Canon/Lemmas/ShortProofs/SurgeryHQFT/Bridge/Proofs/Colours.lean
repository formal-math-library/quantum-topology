/-
A ribbon graph of thickened pieces read as a ribbon graph coloured by a monoidal category.
-/
import Canon.FieldTheoryResults.SurgeryHQFT.RibbonGraph
import Canon.RibbonGraph.Graph

/-!
# Colours on a ribbon graph of thickened pieces

An arc of a `FieldTheoryResults.SurgeryHQFT.RibbonGraph` becomes a ribbon whose two bases are attached to the
coupons at its two ends, read upwards; a coupon goes from the colours of its inputs to those of
its outputs.

## Main definitions

* `ShortProofs.SurgeryHQFT.GraphColours`: colours of the arcs and morphisms of the coupons.
* `ShortProofs.SurgeryHQFT.combinatorialGraph`: the ribbon graph.
* `ShortProofs.SurgeryHQFT.GraphColours.colouring`: its colouring.
-/

open CategoryTheory MonoidalCategory FieldTheoryResults.SurgeryHQFT RibbonGraphB

noncomputable section

universe v u

namespace ShortProofs.SurgeryHQFT

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- Colours of the arcs of a ribbon graph by objects, and of its coupons by morphisms from the
product of the colours of the inputs to that of the outputs. -/
structure GraphColours (A : Type u) [Category.{v} A] [MonoidalCategory A] where
  /-- The colour of an arc. -/
  colour : Γ.Arc → A
  /-- The morphism of a coupon. -/
  hom : ∀ c, tensorList (List.ofFn fun i => colour ⟨c, i⟩) ⟶
    tensorList (List.ofFn fun j => colour (Γ.perm.symm ⟨c, j⟩))

/-- A number for every arc. -/
def arcIndex : Γ.Arc ≃ Fin (Fintype.card Γ.Arc) :=
  Fintype.equivFin _

/-- The bases of the ribbons at a base of a coupon, from the left: the starts of its arcs at the
bottom and the ends of the arcs at the top. -/
def arcLegs (c : Fin Γ.coupons) : Bool → List (Fin (Fintype.card Γ.Arc) × Bool)
  | false => List.ofFn fun i => (arcIndex Γ ⟨c, i⟩, true)
  | true => List.ofFn fun j => (arcIndex Γ (Γ.perm.symm ⟨c, j⟩), false)

theorem mem_arcLegs_false {c : Fin Γ.coupons} {b : Fin (Fintype.card Γ.Arc) × Bool} :
    b ∈ arcLegs Γ c false ↔ ∃ i, b = (arcIndex Γ ⟨c, i⟩, true) := by
  simp [arcLegs, List.mem_ofFn, eq_comm]

theorem mem_arcLegs_true {c : Fin Γ.coupons} {b : Fin (Fintype.card Γ.Arc) × Bool} :
    b ∈ arcLegs Γ c true ↔ ∃ j, b = (arcIndex Γ (Γ.perm.symm ⟨c, j⟩), false) := by
  simp [arcLegs, List.mem_ofFn, eq_comm]

/-- The ribbon graph of the arcs and coupons, the ribbons directed upwards. -/
abbrev combinatorialGraph : RibbonGraphB where
  ribbons := Fintype.card Γ.Arc
  coupons := Γ.coupons
  dir _ := true
  annular _ := false
  legs := arcLegs Γ
  legs_nodup c top := by
    cases top <;> refine List.nodup_ofFn.2 fun i j h => ?_
    · exact eq_of_heq (Sigma.mk.inj ((arcIndex Γ).injective (Prod.ext_iff.1 h).1)).2
    · exact eq_of_heq
        (Sigma.mk.inj (Γ.perm.symm.injective ((arcIndex Γ).injective (Prod.ext_iff.1 h).1))).2
  legs_disjoint c top c' top' h := by
    intro b hb hb'
    cases top <;> cases top' <;>
      simp only [mem_arcLegs_false, mem_arcLegs_true] at hb hb' <;>
      obtain ⟨i, rfl⟩ := hb <;> obtain ⟨j, hj⟩ := hb' <;>
      simp only [Prod.ext_iff, Bool.true_eq_false, Bool.false_eq_true, and_false, and_true] at hj
    · exact h (Prod.ext (Sigma.mk.inj ((arcIndex Γ).injective hj)).1 rfl)
    · exact h (Prod.ext
        (Sigma.mk.inj (Γ.perm.symm.injective ((arcIndex Γ).injective hj))).1 rfl)
  annular_not_leg _ _ _ _ h := by simp at h

/-- No base of a ribbon is free. -/
theorem not_isFree (b : Fin (Fintype.card Γ.Arc) × Bool) :
    ¬(combinatorialGraph Γ).IsFree b := by
  intro h
  obtain ⟨r, e⟩ := b
  obtain ⟨a, rfl⟩ := (arcIndex Γ).surjective r
  cases e
  · exact h.2 (Γ.perm a).1 true ((mem_arcLegs_true Γ).2 ⟨(Γ.perm a).2, by simp⟩)
  · exact h.2 a.1 false ((mem_arcLegs_false Γ).2 ⟨a.2, rfl⟩)

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [RightRigidCategory A] {Γ}

/-- The objects at the two bases of a coupon are the products of the colours of its inputs and
of its outputs. -/
theorem baseColour_combinatorialGraph (col : Γ.Arc → A) (c : Fin Γ.coupons) :
    (combinatorialGraph Γ).baseColour (fun r => col ((arcIndex Γ).symm r)) c false =
        tensorList (List.ofFn fun i => col ⟨c, i⟩) ∧
      (combinatorialGraph Γ).baseColour (fun r => col ((arcIndex Γ).symm r)) c true =
        tensorList (List.ofFn fun j => col (Γ.perm.symm ⟨c, j⟩)) := by
  constructor <;>
    simp [RibbonGraphB.baseColour, arcLegs, List.map_ofFn, Function.comp_def,
      RibbonGraphB.legColour, RibbonGraphB.upward]

/-- The colouring of the ribbon graph. -/
def GraphColours.colouring (γ : GraphColours Γ A) :
    (combinatorialGraph Γ).Colouring A where
  ribbon r := γ.colour ((arcIndex Γ).symm r)
  coupon c := eqToHom (baseColour_combinatorialGraph γ.colour c).1 ≫ γ.hom c ≫
    eqToHom (baseColour_combinatorialGraph γ.colour c).2.symm

omit [MonoidalCategory A] [RightRigidCategory A] in
/-- A morphism is the same arrow as the one between equal objects. -/
theorem arrow_mk_eqToHom_comp {a a' b b' : A} (h : a = a') (f : a' ⟶ b') (h' : b' = b) :
    Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f := by
  subst h h'
  simp

/-- The arrow of a coupon is the given morphism. -/
theorem GraphColours.arrow_coupon (γ : GraphColours Γ A) (c : Fin Γ.coupons) :
    Arrow.mk (γ.colouring.coupon c) = Arrow.mk (γ.hom c) :=
  arrow_mk_eqToHom_comp _ _ _

end ShortProofs.SurgeryHQFT

end
