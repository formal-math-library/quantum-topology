/-
Operations on sliced diagrams of coloured tangles: the two forms agree.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.SlicedTangle
import Canon.Published3.Tangle.SlicedTangleOperations

/-!
# Operations on sliced diagrams

The correspondence `Published3.Links.slicedTangleEquiv` between the sliced diagrams
`Canon.SlicedTangle` and `Published3.SlicedTangle` respects identities, stacking, vertical strands
beside a diagram and juxtaposition; the elementary diagrams here are the generators there and the
single vertical strands.
-/

open Diagram.Layered

namespace Published3.Links

universe u v

/-- The ends of coloured tangles are the same. -/
theorem tangleEnd_eq (κ : Type u) : Canon.TangleEnd κ = TangleEnd κ :=
  rfl

/-- The opposite ends are the same. -/
theorem tangleEnd_flip_eq {κ : Type u} (a : TangleEnd κ) : Canon.TangleEnd.flip a = a.flip :=
  rfl

namespace SlicedOperations

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {s t r s' t' : List (TangleEnd κ)}

/-- Vertical strands alone correspond. -/
theorem slicedTangleEquiv_id (s : List (TangleEnd κ)) :
    slicedTangleEquiv (Canon.SlicedTangle.id s : Canon.SlicedTangle κ Coupon s s) =
      SlicedTangle.id s :=
  rfl

/-- Stacked diagrams correspond. -/
theorem slicedTangleEquiv_comp (d : Canon.SlicedTangle κ Coupon s t)
    (e : Canon.SlicedTangle κ Coupon t r) :
    slicedTangleEquiv (d.comp e) = (slicedTangleEquiv d).comp (slicedTangleEquiv e) :=
  Subtype.ext List.map_append

/-- A diagram with vertical strands on its left corresponds to a diagram of this form. -/
theorem slicedTangleEquiv_whiskerLeft (l : List (TangleEnd κ))
    (d : Canon.SlicedTangle κ Coupon s t) :
    slicedTangleEquiv (d.whiskerLeft l) = (slicedTangleEquiv d).whiskerLeft l := by
  refine Subtype.ext (List.map_map.trans ?_)
  exact (List.map_map (f := simpleEquiv) (g := Layer.whisker l [])).symm

/-- A diagram with vertical strands on its right corresponds to a diagram of this form. -/
theorem slicedTangleEquiv_whiskerRight (d : Canon.SlicedTangle κ Coupon s t)
    (l : List (TangleEnd κ)) :
    slicedTangleEquiv (d.whiskerRight l) = (slicedTangleEquiv d).whiskerRight l := by
  refine Subtype.ext (List.map_map.trans ?_)
  exact (List.map_map (f := simpleEquiv) (g := Layer.whisker [] l)).symm

/-- Diagrams placed side by side correspond. -/
theorem slicedTangleEquiv_tensor (d : Canon.SlicedTangle κ Coupon s t)
    (e : Canon.SlicedTangle κ Coupon s' t') :
    slicedTangleEquiv (d.tensor e) = (slicedTangleEquiv d).tensor (slicedTangleEquiv e) := by
  rw [Canon.SlicedTangle.tensor, SlicedTangle.tensor, slicedTangleEquiv_comp,
    slicedTangleEquiv_whiskerLeft, slicedTangleEquiv_whiskerRight]

/-- The diagrams of one elementary tangle have corresponding words of simple tangles. -/
theorem coe_slicedTangleEquiv_ofGenerator (g : Canon.SlicedTangle.Generator κ Coupon) :
    (slicedTangleEquiv (Canon.SlicedTangle.ofGenerator g)).1 =
      (SlicedTangle.ofElementary (bot := fun k : CouponName Coupon => k.1) (top := fun k => k.2.1)
        (elementaryEquiv g)).1 :=
  rfl

/-- **Elementary diagrams.** A diagram is elementary exactly if it is one vertical strand alone or
corresponds to a generator alone, and this generator is unique. -/
theorem isElementary_slicedTangleEquiv_iff (d : Canon.SlicedTangle κ Coupon s t) :
    (slicedTangleEquiv d).IsElementary ↔
      d.slices = [] ∧ s.length = 1 ∨
        ∃! g : Canon.SlicedTangle.Generator κ Coupon, d.slices = [⟨[], g, []⟩] := by
  have h (g : Canon.SlicedTangle.Generator κ Coupon) :
      (slicedTangleEquiv d).1 = [([], elementaryEquiv g, [])] ↔ d.slices = [⟨[], g, []⟩] :=
    (List.map_injective_iff.2 simpleEquiv.injective).eq_iff (b := [⟨[], g, []⟩])
  refine or_congr (and_congr_left' List.map_eq_nil_iff) ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    refine ⟨elementaryEquiv.symm g, (h _).1 (by rw [Equiv.apply_symm_apply, hg]), fun g' hg' => ?_⟩
    have h1 := (h g').2 hg'
    rw [hg] at h1
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, true_and] at h1
    rw [h1, Equiv.symm_apply_apply]
  · rintro ⟨g, hg, -⟩
    exact ⟨elementaryEquiv g, (h g).2 hg⟩

end SlicedOperations

end Published3.Links
