import Canon.Other.Proofs.LinkHomology.Spectrum.Refinement

/-!
# Pullbacks of cube functors and refinements

A cube functor and a spatial refinement of it pull back along a strictly monotone map of cubes.
Restriction to a facet and renumbering of the coordinates are of this kind.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval

variable {n m : ℕ} (f : CubeVertex n → CubeVertex m) (hf : StrictMono f)

/-- The pullback of a cube functor along a strictly monotone map of cubes. -/
def BurnsideCubeFunctor.pullback (F : BurnsideCubeFunctor m) : BurnsideCubeFunctor n where
  obj v := F.obj (f v)
  hom u v h := F.hom (f u) (f v) (hf h)
  finite_obj v := F.finite_obj (f v)
  finite_hom _ _ _ := F.finite_hom _ _ _
  src := F.src
  tgt := F.tgt
  comp huv hvw := F.comp (hf huv) (hf hvw)
  src_comp _ _ := F.src_comp _ _
  tgt_comp _ _ := F.tgt_comp _ _
  comp_assoc _ _ _ := F.comp_assoc _ _ _

variable {f}

/-- Strictly monotone maps send chains to chains. -/
theorem IsChainBetween.map {u w : CubeVertex n} {p : ℕ} {c : Fin p → CubeVertex n}
    (hf : StrictMono f) (hc : IsChainBetween u c w) : IsChainBetween (f u) (f ∘ c) (f w) :=
  ⟨hf hc.1, fun i => hf (hc.2.1 i), fun i => hf (hc.2.2.1 i), fun i j h => hf (hc.2.2.2 i j h)⟩

variable (f)

/-- The pullback of a spatial refinement. -/
def SpatialRefinement.pullback {F : BurnsideCubeFunctor m} {k : ℕ} (r : SpatialRefinement F k) :
    SpatialRefinement (F.pullback f hf) k where
  boxes hc := r.boxes (hc.map hf)
  boxes_one hc i t ht a := r.boxes_one (hc.map hf) i t ht a
  boxes_zero hc i t ht a b hab := r.boxes_zero (hc.map hf) i t ht a b hab

end Canon.LinkHomology

end
