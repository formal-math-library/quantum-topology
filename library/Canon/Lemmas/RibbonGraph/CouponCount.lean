/-
The number of coupons of a ribbon diagram is invariant under isotopy.
-/
import Canon.Lemmas.FurtherNotions.CouponTurn.Parameters
import Mathlib.Data.Set.Card

/-!
# The number of coupons under isotopy

An isotopy is injective on the points of a diagram, so it carries distinct coupons onto distinct
coupons: isomorphic diagrams have the same number of coupons.

## Main results

* `RibbonGraphB.Diagram.ncard_couponFigure`: the figure of a diagram has as many coloured squares
  as the diagram has coupons.
* `RibbonGraphB.Diagram.Isomorphic.coupons_eq`: isomorphic diagrams have the same number of
  coupons.
-/

open CategoryTheory MonoidalCategory Set FurtherNotions.CouponTurn
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- Distinct coupons of a diagram have distinct squares. -/
theorem couponFigure_injective (D : Diagram A B) :
    Function.Injective fun c : Fin D.graph.coupons =>
      (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c)) := by
  intro c c' h
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have h1 : D.plaque c (0, 0) = D.plaque c' (0, 0) :=
    congrFun (congrArg Prod.fst h) ⟨(0, 0), h0⟩
  exact (D.plaque_injective c c' _ _ h0 h0 h1).1

/-- The figure of a diagram has as many coloured squares as the diagram has coupons. -/
theorem ncard_couponFigure (D : Diagram A B) : D.couponFigure.ncard = D.graph.coupons := by
  rw [couponFigure, ← Nat.card_coe_set_eq, Nat.card_range_of_injective D.couponFigure_injective,
    Nat.card_fin]

/-- A map of space that is injective on a diagram and carries its figure onto the figure of a
second diagram keeps the number of coupons. -/
theorem coupons_eq_of_figure_eq_map {D D' : Diagram A B} {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hinj : InjOn h D.support) (hfig : D'.figure = D.figure.map h) :
    D.graph.coupons = D'.graph.coupons := by
  have h2 : D'.couponFigure =
      (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C => (h ∘ w.1, w.2)) '' D.couponFigure :=
    congrArg Prod.snd hfig
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have hg : InjOn (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C => (h ∘ w.1, w.2))
      D.couponFigure := by
    rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ hw
    have h1 : h (D.plaque c (0, 0)) = h (D.plaque c' (0, 0)) :=
      congrFun (congrArg Prod.fst hw) ⟨(0, 0), h0⟩
    have h3 : D.plaque c (0, 0) = D.plaque c' (0, 0) :=
      hinj (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ h0⟩))
        (Or.inr (mem_iUnion.2 ⟨c', mem_image_of_mem _ h0⟩)) h1
    rw [(D.plaque_injective c c' _ _ h0 h0 h3).1]
  rw [← D.ncard_couponFigure, ← D'.ncard_couponFigure, h2, hg.ncard_image]

/-- The parameters of the coupons do not matter for their number. -/
theorem coupons_le_of_forgetParameters_eq {D D' : Diagram A B}
    (h : forgetParameters D.figure = forgetParameters D'.figure) :
    D.graph.coupons ≤ D'.graph.coupons := by
  have h1 : ∀ c, ∃ (c' : Fin D'.graph.coupons) (ρ : unitSquare ≃ₜ unitSquare),
      ∀ q : unitSquare, D'.plaque c' q = D.plaque c (ρ q) := fun c => by
    obtain ⟨ρ, -, c', e⟩ := (forgetParameters_eq_iff.1 h).2.1 _ ⟨c, rfl⟩
    exact ⟨c', ρ, congrFun (congrArg Prod.fst e)⟩
  choose f ρ hf using h1
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  simpa using Fintype.card_le_of_injective f fun c c' e =>
    (D.plaque_injective c c' _ _ (ρ c ⟨_, h0⟩).2 (ρ c' ⟨_, h0⟩).2
      ((hf c _).symm.trans ((congrArg (D'.plaque · _) e).trans (hf c' _)))).1

/-- Isotopic diagrams have the same number of coupons. -/
theorem IsotopicB.coupons_eq {D D' : Diagram A B} (h : D.IsotopicB D') :
    D.graph.coupons = D'.graph.coupons := by
  obtain ⟨H, h⟩ | ⟨E, E', e, ⟨γ, ν, κ, -, -, -, -, -, h⟩, e'⟩ := h
  swap
  · have h1 : E'.graph = E.graph := congrArg Sigma.fst h
    calc
      _ = E.graph.coupons := by
        rw [← D.ncard_couponFigure, ← E.ncard_couponFigure]
        exact congrArg (fun x => x.2.ncard) e.symm
      _ = E'.graph.coupons := by rw [h1]
      _ = _ := by
        rw [← D'.ncard_couponFigure, ← E'.ncard_couponFigure]
        exact congrArg (fun x => x.2.ncard) e'
  obtain ⟨E, ⟨-, -, -, hstep, -⟩, hE, h⟩ := exists_image_of_isIsotopy h
  exact (coupons_eq_of_figure_eq_map (hstep 1 ⟨zero_le_one, le_rfl⟩).1 hE).trans
    (le_antisymm (coupons_le_of_forgetParameters_eq h) (coupons_le_of_forgetParameters_eq h.symm))

/-- Isomorphic diagrams have the same number of coupons. -/
theorem Isomorphic.coupons_eq {D D' : Diagram A B} (h : D.Isomorphic D') :
    D.graph.coupons = D'.graph.coupons := by
  induction h with
  | rel D D' h => exact h.coupons_eq
  | refl D => rfl
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

end Diagram

end RibbonGraphB
