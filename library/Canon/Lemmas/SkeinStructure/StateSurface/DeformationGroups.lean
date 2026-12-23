/-
Fundamental groups and strong deformation retractions.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Fundamental groups and strong deformation retractions

A map with a left inverse `r`, such that following `r` by the map is homotopic to the identity
by a homotopy fixing the image, is bijective on fundamental groups at every point.

## Main results

* `SkeinStructure.bijective_map_of_deformation`
* `SkeinStructure.injective_map_of_homotopic`
-/

open scoped unitInterval

namespace SkeinStructure

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The inclusion of a strong deformation retract is bijective on fundamental groups. -/
theorem bijective_map_of_deformation (j : C(Y, X)) (r : C(X, Y)) (hr : ∀ y, r (j y) = y)
    (H : C(I × X, X)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) = j (r x))
    (hfix : ∀ t y, H (t, j y) = j y) (y : Y) :
    Function.Bijective (FundamentalGroup.map j y) := by
  constructor
  · intro a b hab
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath b)
    have h : ((γ.map j.continuous).Homotopic (δ.map j.continuous)) := Quotient.exact hab
    refine Quotient.sound ?_
    have h' := (h.map r).pathCast (hr y).symm (hr y).symm
    rwa [show ((γ.map j.continuous).map r.continuous).cast (hr y).symm (hr y).symm = γ from
        Path.ext (funext fun t => hr (γ t)),
      show ((δ.map j.continuous).map r.continuous).cast (hr y).symm (hr y).symm = δ from
        Path.ext (funext fun t => hr (δ t))] at h'
  · intro a
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
    have hend : ∀ t : I, (t = 0 ∨ t = 1) → ∀ s, H (s, γ t) = γ t := fun t ht s => by
      rcases ht with rfl | rfl
      · rw [γ.source, hfix]
      · rw [γ.target, hfix]
    refine ⟨Path.Homotopic.Quotient.mk ((γ.map r.continuous).cast (hr y).symm (hr y).symm),
      Quotient.sound (Path.Homotopic.symm ⟨⟨⟨⟨fun w => H (w.1, γ w.2), by fun_prop⟩,
        fun t => h0 _, fun t => h1 _⟩, ?_⟩⟩)⟩
    exact fun s t ht => hend t ht s

/-- A map is injective on fundamental groups when a further map makes it homotopic to a map
which is injective on fundamental groups. -/
theorem injective_map_of_homotopic {Z : Type*} [TopologicalSpace Z] (g : C(Y, Z)) (j : C(Z, X))
    {i : C(Y, X)} (h : i.Homotopic (j.comp g)) (y : Y)
    (hi : Function.Injective (FundamentalGroup.map i y)) :
    Function.Injective (FundamentalGroup.map g y) := by
  obtain ⟨H⟩ := h
  intro a b hab
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
  obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath b)
  have h' : ((γ.map g.continuous).map j.continuous).Homotopic
      ((δ.map g.continuous).map j.continuous) :=
    Path.Homotopic.map (Quotient.exact hab) j
  have key : ∀ ρ : Path y y, Path.Homotopic.Quotient.mk (ρ.map i.continuous) =
      ((Path.Homotopic.Quotient.mk (H.evalAt y)).trans
        (Path.Homotopic.Quotient.mk ((ρ.map g.continuous).map j.continuous))).trans
        (Path.Homotopic.Quotient.mk (H.evalAt y)).symm := fun ρ => by
    have e : Path.Homotopic.Quotient.mk ((ρ.map i.continuous).trans (H.evalAt y)) =
        Path.Homotopic.Quotient.mk ((H.evalAt y).trans (ρ.map (j.comp g).continuous)) :=
      Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H ρ)
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at e
    rw [show (ρ.map g.continuous).map j.continuous = ρ.map (j.comp g).continuous from rfl, ← e,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  refine hi ?_
  show Path.Homotopic.Quotient.mk (γ.map i.continuous) =
    Path.Homotopic.Quotient.mk (δ.map i.continuous)
  rw [key, key, Path.Homotopic.Quotient.eq.2 h']

end SkeinStructure
