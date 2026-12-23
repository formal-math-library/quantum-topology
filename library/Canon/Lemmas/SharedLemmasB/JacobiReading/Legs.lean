/-
The space of the diagrams with a leg in each component inside the space of all diagrams.
-/
import Canon.Lemmas.Checks.JacobiDiagrams.BoundaryConnectedPart
import Canon.Lemmas.Jacobi.BasedSpace
import Canon.Lemmas.Jacobi.TangleIso

/-!
# Diagrams with a leg in each component

The diagrams of `Jacobi.TangleSpace` have a leg in each component of their graph, and those of
`Jacobi.BasedSpace` need not.  Each relation between diagrams is one between diagrams with a leg in
each component or one between diagrams that have other components.  So the first space is a direct
summand of the second.

## Main statements

* `SharedLemmasB.JacobiReading.ofTangle_injective`: the map between the two spaces is injective.
-/

noncomputable section

namespace SharedLemmasB.JacobiReading

open Jacobi Checks.BoundaryConnectedPart

variable {X Y : Type} (k : Type*) [CommRing k] (closed : X → Bool)

open Classical in
/-- The diagrams with a component without legs go to zero, and the others to themselves. -/
def dropLegless : BasedSpace k closed Y →ₗ[k] TangleSpace k (BasedSpace.basedKinds closed Y) :=
  BasedSpace.lift k closed Y
    (fun E => if h : E.IsBoundaryConnected then TangleSpace.of k _ (toTangle E h) else 0)
    (fun D E h => by
      have h' : E.IsBoundaryConnected ↔ D.IsBoundaryConnected := by
        obtain ⟨f, g, hg, -⟩ := h
        rw [ListedDiagram.IsBoundaryConnected, hg]
        exact Diagram.forall_exists_linked_map_iff D.graph f g
      by_cases hD : D.IsBoundaryConnected
      · rw [dif_pos hD, dif_pos (h'.2 hD)]
        obtain ⟨f, g, hg, hx, hy⟩ := h
        refine TangleSpace.of_iso ⟨f, g, hg, fun s => ?_⟩
        rcases s with x | y
        · have := hx x
          unfold BasedSpace.basedKinds skeletonKinds
          rw [Sum.elim_inl]
          cases hc : closed x <;> rw [hc] at this
          exacts [this, this]
        · exact hy y
      · rw [dif_neg hD, dif_neg (mt h'.1 hD)])
    (fun E v i j hij => by
      have h' : (E.swapSlots v i j).IsBoundaryConnected ↔ E.IsBoundaryConnected :=
        ListedDiagram.forall_exists_linked_swapSlots_iff E v i j
      by_cases hE : E.IsBoundaryConnected
      · rw [dif_pos hE, dif_pos (h'.2 hE)]
        exact TangleSpace.of_swapSlots (toTangle E hE) v hij
      · rw [dif_neg hE, dif_neg (mt h'.1 hE), neg_zero])
    (fun E v w hvw hE => by
      have h₁ : (E.ihxH v w).IsBoundaryConnected ↔ E.IsBoundaryConnected :=
        ListedDiagram.forall_exists_linked_ihxH_iff E hE
      have h₂ : (E.ihxX v w).IsBoundaryConnected ↔ E.IsBoundaryConnected :=
        ListedDiagram.forall_exists_linked_ihxX_iff E hE
      by_cases h : E.IsBoundaryConnected
      · rw [dif_pos h, dif_pos (h₁.2 h), dif_pos (h₂.2 h)]
        have e := TangleSpace.of_ihx (k := k) (κ := BasedSpace.basedKinds closed Y)
          (toTangle E h) hE hvw
        have e₁ := TangleSpace.of_swapSlots (k := k) (κ := BasedSpace.basedKinds closed Y)
          ((toTangle E h).ihxSwap v w 1 hE (by decide)) w (i := 1) (j := 2) (by decide)
        have e₂ := TangleSpace.of_swapSlots (k := k) (κ := BasedSpace.basedKinds closed Y)
          ((toTangle E h).ihxSwap v w 2 hE (by decide)) v (i := 1) (j := 2) (by decide)
        have e₃ := TangleSpace.of_swapSlots (k := k) (κ := BasedSpace.basedKinds closed Y)
          (((toTangle E h).ihxSwap v w 2 hE (by decide)).swapSlots v 1 2) w
          (i := 1) (j := 2) (by decide)
        rw [e₂, neg_neg] at e₃
        rw [← neg_eq_iff_eq_neg.2 e₁, ← e₃, neg_add_eq_sub] at e
        exact e
      · rw [dif_neg h, dif_neg (mt h₁.1 h), dif_neg (mt h₂.1 h), sub_zero])
    (fun E x l₁ l₂ p q hpq hl => by
      have h₁ : (E.fuse p q hpq).IsBoundaryConnected ↔ E.IsBoundaryConnected :=
        ListedDiagram.forall_exists_linked_fuse_iff E hpq
      have h₂ : (E.permLegs (Equiv.swap p q)).IsBoundaryConnected ↔ E.IsBoundaryConnected := Iff.rfl
      by_cases h : E.IsBoundaryConnected
      · rw [dif_pos h, dif_pos (h₁.2 h), dif_pos (h₂.2 h)]
        refine TangleSpace.of_stu (toTangle E h) (s := .inl x) hpq ?_ hl
        unfold BasedSpace.basedKinds skeletonKinds
        cases hc : closed x <;> simp [hc]
      · rw [dif_neg h, dif_neg (mt h₁.1 h), dif_neg (mt h₂.1 h), sub_zero])

theorem dropLegless_ofTangle (a : TangleSpace k (BasedSpace.basedKinds closed Y)) :
    dropLegless k closed (BasedSpace.ofTangle k closed Y a) = a := by
  suffices h : dropLegless k closed ∘ₗ BasedSpace.ofTangle k closed Y = .id from
    LinearMap.congr_fun h a
  refine TangleSpace.hom_ext fun T => ?_
  rw [LinearMap.comp_apply, BasedSpace.ofTangle_of, dropLegless, BasedSpace.lift_of,
    dif_pos (show T.toSupport.IsBoundaryConnected from T.linked_leg)]
  rfl

/-- The space of the diagrams with a leg in each component is contained in the space of all
diagrams. -/
theorem ofTangle_injective : Function.Injective (BasedSpace.ofTangle k closed Y) :=
  Function.LeftInverse.injective (dropLegless_ofTangle k closed)

end SharedLemmasB.JacobiReading
