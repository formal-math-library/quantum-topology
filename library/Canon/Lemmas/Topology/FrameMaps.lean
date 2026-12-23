import Canon.Lemmas.Topology.FrameSpaces

/-!
# Maps of spaces of frames

A map of spaces of frames takes frames to frames of the same rank, compatibly with the restrictions
and with the order of the strata. Framings pull back along such maps.

## Main definitions

* `VectInj.FrameSpace.Hom`: the maps of spaces of frames
* `VectInj.FrameSpace.Framing.comap`: the pullback of a framing
-/

noncomputable section

namespace VectInj.FrameSpace

open Framed (Inj)

variable {D E F : FrameSpace} {k : ℕ}

/-- A map of spaces of frames. -/
@[ext]
structure Hom (E F : FrameSpace) where
  /-- The map of the frames of rank `m`. -/
  map : ∀ m, C(E.Frame m, F.Frame m)
  map_restrict : ∀ {l m : ℕ} (f : Inj l m) (x : E.Frame m),
    map l (E.restrict f x) = F.restrict f (map m x)
  stratum_mono : ∀ {m : ℕ} {x y : E.Frame m}, E.stratum x ≤ E.stratum y →
    F.stratum (map m x) ≤ F.stratum (map m y)

/-- Framings with the same values are equal. -/
theorem Framing.ext {φ ψ : E.Framing k} (h : ∀ m x, φ.map m x = ψ.map m x) : φ = ψ := by
  cases φ
  cases ψ
  congr
  exact funext fun m => ContinuousMap.ext (h m)

/-- The pullback of a framing along a map of spaces of frames. -/
def Framing.comap (φ : F.Framing k) (h : Hom E F) : E.Framing k where
  map m := (φ.map m).comp (h.map m)
  map_restrict f x := (congrArg (φ.map _) (h.map_restrict f x)).trans (φ.map_restrict f _)

end VectInj.FrameSpace
