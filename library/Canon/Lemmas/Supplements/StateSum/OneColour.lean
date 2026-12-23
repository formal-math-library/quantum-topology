/-
State sums of ribbon diagrams with one colour.
-/
import Canon.Lemmas.Supplements.StateSum.Coupon

/-!
# State sums with one colour

In a closed ribbon diagram in the category of finite matrices all ribbons have one colour and every
coupon has two ribbons at either base.  The value of the diagram is the sum, over all choices of an
index for every ribbon, of the products of the entries of the coupons.

## Main results

* `Supplements.StateSum.val_eq_of_colour`.
-/

open CategoryTheory MonoidalCategory SLnSkein DefectTQFT.RelationModel RibbonGraphB

noncomputable section

namespace Supplements.StateSum

attribute [local instance] braided rightRigid

/-- The entries of a coupon with two legs of one colour at either base. -/
theorem exists_entry_eq {X : HMat} {L M : List HMat} (hL : L = [X, X]) (hM : M = [X, X])
    {f : tensorList L ⟶ tensorList M} {g : X ⊗ X ⟶ X ⊗ X} (h : Arrow.mk f = Arrow.mk g)
    (p q : X.ι × X.ι) : ∃ i j, tensorLabels L i = [⟨X, p.1⟩, ⟨X, p.2⟩] ∧
      tensorLabels M j = [⟨X, q.1⟩, ⟨X, q.2⟩] ∧ f i j = g p q := by
  subst hL hM
  obtain rfl := Arrow.mk_injective _ _ h
  exact ⟨p, q, rfl, rfl, rfl⟩

variable {D : Diagram (Boundary.empty : Boundary HMat) Boundary.empty}

/-- **State sums with one colour.** -/
theorem val_eq_of_colour (hann : ∀ r, D.graph.annular r = false) {X : HMat}
    (hcol : ∀ r, D.colouring.ribbon r = X) {g : Fin D.graph.coupons → (X ⊗ X ⟶ X ⊗ X)}
    (hg : ∀ c, Arrow.mk (D.colouring.coupon c) = Arrow.mk (g c))
    {p : Fin D.graph.coupons → Bool → Fin D.graph.ribbons × Fin D.graph.ribbons}
    (hp : ∀ c top, (D.graph.legs c top).map Prod.fst = [(p c top).1, (p c top).2])
    (hup : ∀ c top, ∀ b ∈ D.graph.legs c top, D.graph.upward b (!top) = true) :
    D.val isRibbon_refl Boundary.isCentred_empty Boundary.isCentred_empty =
      (∑ l : Fin D.graph.ribbons → X.ι, ∏ c, g c (l (p c false).1, l (p c false).2)
        (l (p c true).1, l (p c true).2)) • 𝟙 _ := by
  let e : (∀ r, (D.colouring.ribbon r).ι) ≃ (Fin D.graph.ribbons → X.ι) :=
    Equiv.piCongrRight fun r => Equiv.cast (congrArg RMat.ι (hcol r))
  have he : ∀ l b, ribbonLabel D l b = ⟨X, e l b.1⟩ := fun l b =>
    Sigma.ext (hcol b.1) (cast_heq _ _).symm
  rw [val_eq hann]
  refine congrArg (· • 𝟙 _) (Fintype.sum_equiv e _ _ fun l => Finset.prod_congr rfl fun c _ => ?_)
  have hL : ∀ top, (D.graph.legs c top).map (D.graph.legColour D.colouring.ribbon !top) =
      [X, X] := fun top => by
    refine (List.map_congr_left fun b hb => ?_).trans
      ((List.map_map ..).symm.trans (congrArg (List.map fun _ => X) (hp c top)))
    rw [RibbonGraphB.legColour, if_pos (hup c top b hb), hcol]
    rfl
  have hl : ∀ top, (D.graph.legs c top).map (ribbonLabel D l) =
      [⟨X, e l (p c top).1⟩, ⟨X, e l (p c top).2⟩] := fun top => by
    have h := congrArg (List.map fun r => (⟨X, e l r⟩ : Label)) (hp c top)
    rw [List.map_map] at h
    exact (List.map_congr_left fun b _ => he l b).trans h
  obtain ⟨i, j, hi, hj, h⟩ := exists_entry_eq (hL false) (hL true) (hg c)
    (e l (p c false).1, e l (p c false).2) (e l (p c true).1, e l (p c true).2)
  exact (entryAt_plug D c l (hi.trans (hl false).symm) (hj.trans (hl true).symm)).trans h

end Supplements.StateSum

end
