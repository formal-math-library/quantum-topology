/-
The collars of a two-dimensional bordism are bands.
-/
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Skein.FiniteGeneration.TruncCut

/-!
# The collars of a bordism as bands

A collar `[0, ∞) × L → X` of an end of a two-dimensional bordism, read with a real first
coordinate (`BordismB.collarBand`), is a band over the positive levels: the level `s > 0` is the
circle at depth `s` of the collar.

## Main results

* `BordismB.isBand_collarBand`: an injective local diffeomorphism `[0, ∞) × L → X` gives a band
  over the levels `(0, ∞)`.
* `BordismB.isBand_collarBand_inCollar`, `BordismB.isBand_collarBand_outCollar`: the two collars
  of a bordism.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace BordismB

/-- An injective local diffeomorphism `[0, ∞) × L → X` into a surface, read with a real first
coordinate, is a band over the positive levels. -/
theorem isBand_collarBand {X L : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) L]
    {c : EuclideanHalfSpace 1 × L → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hi : Injective c) :
    Skein.IsBand (𝓡∂ 2) (collarBand c) (Ioi 0) where
  isOpen := isOpen_Ioi
  injOn := by
    rintro ⟨s, y⟩ ⟨hs, -⟩ ⟨s', y'⟩ ⟨hs', -⟩ h
    have hs0 : (0 : ℝ) < s := hs
    have hs0' : (0 : ℝ) < s' := hs'
    have h2 : (halfLineMk s, y) = (halfLineMk s', y') := hi h
    have h3 := congrArg halfLineCoord (Prod.mk.inj h2).1
    rw [halfLineCoord_mk_of_nonneg hs0.le, halfLineCoord_mk_of_nonneg hs0'.le] at h3
    exact Prod.ext h3 (Prod.mk.inj h2).2
  isLocalDiffeomorphAt := by
    intro p hp
    have hp0 : -(0 : ℝ) < p.1 := by simpa using hp
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
        (fun p : ℝ × L => (halfLineMk (0 + p.1), p.2)) p :=
      isLocalDiffeomorphAt_prod_halfLineMk_add (a := 0) hp0
    have h2 := h1.comp (𝓡∂ 2) X (hc _)
    have heq : collarBand c = c ∘ fun p : ℝ × L => (halfLineMk (0 + p.1), p.2) := by
      funext q
      simp [collarBand]
    rw [heq]
    exact h2

variable {M N : ClosedOrientedManifold 1} (W : BordismB M N)

/-- The collar of the incoming end of a two-dimensional bordism is a band over the positive
levels. -/
theorem isBand_collarBand_inCollar : Skein.IsBand (𝓡∂ 2) (collarBand W.inCollar) (Ioi 0) :=
  isBand_collarBand W.isLocalDiffeomorph_inCollar W.injective_inCollar

/-- The collar of the outgoing end of a two-dimensional bordism is a band over the positive
levels. -/
theorem isBand_collarBand_outCollar : Skein.IsBand (𝓡∂ 2) (collarBand W.outCollar) (Ioi 0) :=
  isBand_collarBand W.isLocalDiffeomorph_outCollar W.injective_outCollar

end BordismB
