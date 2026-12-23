import Canon.Lemmas.ClassicalLanglands.CurveBridge.DetFibre
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.FrameRank

/-!
# Invertible modules and modules of rank one

A module on a scheme is invertible exactly if it is locally free of rank one.

## Main results

* `StatementNotions.isInvertible_of_rank_one`.
* `StatementNotions.isLocallyFreeOfRank_one`.
-/

universe u

open AlgebraicGeometry Scheme.Modules

namespace StatementNotions

variable {X : Scheme.{u}} {N : X.Modules}

/-- A module of rank one is invertible. -/
theorem isInvertible_of_rank_one (hN : IsLocallyFreeOfRank 1 N) : N.IsInvertible :=
  isInvertible_of_frames fun x => by
    obtain ⟨U, hx, e, he⟩ := ClassicalLanglands.CurveBridge.exists_frame_fin hN x
    exact ⟨U, hx, e 0, (funext fun i => congrArg e (Subsingleton.elim i 0) : e = fun _ => e 0) ▸ he⟩

/-- An invertible module has rank one. -/
theorem isLocallyFreeOfRank_one (hN : N.IsInvertible) : IsLocallyFreeOfRank 1 N :=
  isLocallyFreeOfRank_of_frames fun x => by
    obtain ⟨U, hxU, e, he⟩ := hN.exists_isGenerator x
    exact ⟨U, _, hxU, isGenerator_iff_isFrame.1 he⟩

end StatementNotions
