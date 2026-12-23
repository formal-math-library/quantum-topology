/-
Least surfaces of good stages are normal.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutSides
import Canon.Lemmas.NormalSurfaces.Knottedness.CornerUnion
import Canon.Lemmas.NormalSurfaces.Knottedness.CurveSeparation
import Canon.Lemmas.NormalSurfaces.Knottedness.EdgeOnce
import Canon.Lemmas.NormalSurfaces.Knottedness.Finger

/-!
# Least surfaces are normal

The rules on the crossed edges of one curve, collected for the least surfaces of non-zero class
of a good stage.

## Main results

* `PatternedComplex.Pattern.IsLeastSurface.isNormal_of_not_parallelRun`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} {P : C.Pattern}

/-- The darts of the edges crossed by a curve are closed under reversal. -/
theorem flip_mem_curveDarts {p : Point P.count} {d : Fin C.size} (h : d ∈ P.curveDarts p) :
    C.flip d ∈ P.curveDarts p := by
  obtain ⟨i, hi⟩ := mem_curveDarts.1 h
  exact P.fst_flipPoint ⟨d, i⟩ ▸ fst_mem_curveDarts (hi.trans (P.sameCurve_flipPoint _))

/-- A curve crosses no cap. -/
theorem kind_ne_cap_of_mem_curveDarts {p : Point P.count} {d : Fin C.size}
    (h : d ∈ P.curveDarts p) : C.kind d ≠ .cap := fun e =>
  (mem_curveDarts.1 h).choose.pos.ne' (P.count_eq_zero_of_cap d e)

/-- **The rules on the edges crossed by a curve of a least surface**, but for parallel runs. -/
theorem IsLeastSurface.isNormal_of_not_parallelRun (h : P.IsLeastSurface) (hC : C.IsGoodStage)
    (hrun : ∀ p x n, ¬ C.IsParallelRun (P.curveDarts p) x n) : P.IsNormal where
  edge_once _ _ _ hs := h.eq_of_sameCurve hC.spherical hs
  isNormalCrossing p := {
    flip_mem := fun _ hx => flip_mem_curveDarts hx
    kind_ne_cap := fun _ hx => kind_ne_cap_of_mem_curveDarts hx
    lake_once := fun x hx y hy z hz hk hxy hxz => by
      by_contra hne
      simp only [not_or] at hne
      obtain ⟨i, hi⟩ := mem_curveDarts.1 hx
      obtain ⟨j, hj⟩ := mem_curveDarts.1 hy
      obtain ⟨k, hk'⟩ := mem_curveDarts.1 hz
      have e₁ := h.eq_arc_of_sameCurve hC.spherical (p := ⟨x, i⟩) (q := ⟨y, j⟩) hk hxy
        (fun e => hne.1 (congrArg Sigma.fst e)) (hi.symm.trans hj)
      have e₂ := h.eq_arc_of_sameCurve hC.spherical (p := ⟨x, i⟩) (q := ⟨z, k⟩) hk hxz
        (fun e => hne.2.1 (congrArg Sigma.fst e)) (hi.symm.trans hk')
      exact hne.2.2 (congrArg Sigma.fst (e₁.symm.trans e₂))
    finger := fun x hx hb hk hcross => by
      obtain ⟨u, hu, hreg⟩ := hcross
      obtain ⟨i, hi⟩ := mem_curveDarts.1 hx
      obtain ⟨j, hj⟩ := mem_curveDarts.1 hu
      exact h.not_finger hC hb hk (u := ⟨u, j⟩) hreg (hi.symm.trans hj)
    corner := fun d h₀ h₁ h₂ => h.not_crosses_corner hC p h₀ h₁ h₂
    separated := fun x hx _ _ h₁ h₂ hR =>
      crosses_of_sameRegion_ends hC.spherical hx h₁ h₂ hR
    not_parallelRun := hrun p }

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
