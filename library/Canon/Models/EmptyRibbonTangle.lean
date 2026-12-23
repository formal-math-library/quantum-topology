import Canon.Topology.Knot.RibbonTangle.Core

noncomputable section

namespace EmptyRibbonTangleModel

universe w

/-- The empty ribbon tangle over the labels `Lab`: no bands, no annuli, empty source and target.
Every clause of `RibbonTangle` holds vacuously. It is the closed tangle whose Walker sum has no
surgery ribbon to label.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (p. 78).
-/
def emptyTangle (Lab : Type w) : RibbonTangle Lab where
  source := []
  target := []
  bands := 0
  annuli := 0
  toFun := ContinuousMap.const _ 0
  isEmbedding := by
    refine ⟨⟨?_⟩, fun x _ => isEmptyElim x⟩
    ext U
    constructor
    · intro _
      exact ⟨∅, isOpen_empty, Set.ext fun x => isEmptyElim x⟩
    · intro _
      exact isOpen_discrete U
  smooth_band b := b.elim0
  smooth_annulus j := j.elim0
  label x := isEmptyElim x
  slot :=
    { toFun := fun x => x.1.elim0
      invFun := fun y => by rcases y with k | k <;> exact k.elim0
      left_inv := fun x => x.1.elim0
      right_inv := fun y => by rcases y with k | k <;> exact k.elim0 }
  slot_spec b := b.elim0
  mem_Icc x := isEmptyElim x
  mem_Ioo x := isEmptyElim x
  straight := ⟨1, one_pos, fun b => b.elim0, fun x => isEmptyElim x⟩

end EmptyRibbonTangleModel
