/-
Curves outside the hole of a magnetic term as stable maps.
-/
import Canon.Geometry.SkeinCount.CurveSpace
import Canon.Lemmas.SkeinCount.FlatChain
import Canon.Lemmas.SkeinCount.Magnetic.Area

/-!
# Stable maps outside the hole

## Main result

* `SkeinsOnBranes.MagneticTerm.isCurveAt_lift`: curves of positive area with boundary in `ℝ³` are
  stable maps.
-/

open Set
open scoped Manifold ContDiff

namespace SkeinsOnBranes.MagneticTerm

variable {T : MagneticTerm} {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)} {hu : ∀ p, u.toFun p ∈ T.space}

/-- A point over `ℝ³` is on the brane at each time. -/
theorem mem_track {x : T.space} {s : ℝ} (h : x.1 ∈ range Flat.real) : (x, s) ∈ track T.brane.map :=
  h.imp fun _ h => Subtype.ext h

/-- **Curves of positive area are stable maps.** -/
theorem isCurveAt_lift [ConnectedSpace u.carrier] {A : T.brane.RelativeClass} {s : ℝ}
    (hb : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, u.toFun p ∈ range Flat.real)
    (he : ∀ p, s(p, p) ∈ u.nodes → u.toFun p ∈ range Flat.real)
    (h0 : ∀ q, 0 ≤ T.factor (u.toFun q) * T.flux ![u.partialDeriv q 1, u.partialDeriv q 0])
    (hpos : ∃ q, 0 < T.factor (u.toFun q) * T.flux ![u.partialDeriv q 1, u.partialDeriv q 0])
    (hA : (T.lift u hu).HasClass T.brane s A) :
    (T.lift u hu).IsCurveAt T.brane.toBraneFamily A s :=
  ⟨⟨{ T.lift u hu with
      mapsTo_boundary := fun p hp => (hb p hp).imp fun _ h => Subtype.ext h
      mapsTo_elliptic := fun p hp => (he p hp).imp fun _ h => Subtype.ext h
      isStable := fun p h => absurd h
        (componentArea_lift_pos (fun p hp => Flat.mem_range_real.1 (hb p hp)) h0 hpos p).ne' },
      rfl⟩,
    hA⟩

end SkeinsOnBranes.MagneticTerm
