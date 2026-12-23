import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscChange
import Mathlib.CategoryTheory.FiberedCategory.BasedCategory

/-!
# Chains of modifications at one point as loops

A chain of bundles on the disc of one moving point, identified off the point, is given in a
coordinate and in frames of the bundles, over the disc and off the point, by one loop for each
bundle.  Its isomorphisms are changes of the coordinate and of the frame off the point that take
the frames over the disc to each other up to arcs.  A part of the bundles is a chain again, so the
steps of a chain and their composites are restrictions.

## Main definitions

* `SatakeTheory.OneLabel.LoopChain k H C`: the category of chains of bundles indexed by `C`.
* `SatakeTheory.OneLabel.LoopChain.overAlgebras`: it lies over the algebras.
* `SatakeTheory.OneLabel.LoopChain.restrict`: the part with indices from a map to `C`.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry

namespace SatakeTheory.OneLabel

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- A family of loops over an algebra. -/
structure LoopChain (C : Type v) where
  /-- The algebra. -/
  base : CommAlgCat.{u} k
  /-- The frames over the disc in the frame off the point. -/
  loop : C → LoopGroup k H base

namespace LoopChain

variable {k H} {C : Type v} {D : Type w}

/-- A change of the coordinate and of the frame off the point that changes the frames over the
disc by arcs. -/
@[ext]
structure Hom (P Q : LoopChain k H C) where
  /-- The change of the coordinate. -/
  change : DiscChange P.base Q.base
  /-- The change of the frame off the point. -/
  shift : LoopGroup k H Q.base
  isArc (i : C) : (Q.loop i)⁻¹ * shift * change.loops H (P.loop i) ∈
    (ArcGroup.toLoopGroup k H Q.base).range

instance : Category (LoopChain k H C) where
  Hom := Hom
  id P :=
    { change := DiscChange.id P.base
      shift := 1
      isArc := fun i => by simp [one_mem] }
  comp {P Q R} f g :=
    { change := f.change.comp g.change
      shift := g.shift * g.change.loops H f.shift
      isArc := fun i => by
        obtain ⟨a, ha⟩ := f.isArc i
        have h := mul_mem (g.isArc i) (⟨_, (g.change.loops_toLoopGroup H a).symm⟩ :
          g.change.loops H (ArcGroup.toLoopGroup k H Q.base a) ∈
            (ArcGroup.toLoopGroup k H R.base).range)
        rw [ha, map_mul, map_mul, map_inv] at h
        rw [DiscChange.loops_comp]
        convert h using 1
        group }
  id_comp f := by
    refine Hom.ext rfl ?_
    exact (congrArg (f.shift * ·) (map_one (f.change.loops H))).trans (mul_one _)
  comp_id f := Hom.ext rfl (one_mul _)
  assoc f g h := by
    refine Hom.ext rfl ?_
    change h.shift * h.change.loops H (g.shift * g.change.loops H f.shift) =
      h.shift * h.change.loops H g.shift * (g.change.comp h.change).loops H f.shift
    rw [map_mul, mul_assoc]
    rfl

variable (k H C) in
/-- The chains over all algebras. -/
abbrev overAlgebras : BasedCategory (CommAlgCat.{u} k) :=
  BasedCategory.ofFunctor
    { obj := fun P : LoopChain k H C => P.base
      map := fun f => (Hom.change f).base }

/-- The part of a chain with some of its bundles. -/
def restrict (φ : D → C) : overAlgebras k H C ⥤ᵇ overAlgebras k H D where
  toFunctor :=
    { obj := fun P : LoopChain k H C => (⟨P.base, P.loop ∘ φ⟩ : LoopChain k H D)
      map := fun {P Q} (f : Hom P Q) => (⟨f.change, f.shift, fun i => f.isArc (φ i)⟩ :
        Hom ⟨P.base, P.loop ∘ φ⟩ ⟨Q.base, Q.loop ∘ φ⟩) }
  w := rfl

end LoopChain

end SatakeTheory.OneLabel
