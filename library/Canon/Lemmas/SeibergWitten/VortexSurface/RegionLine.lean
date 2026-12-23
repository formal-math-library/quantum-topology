/-
Moving one-forms whose solutions with a given flux form a region.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLine

/-!
# Lines with a region of solutions

On the product of the line with a closed three-manifold the Seiberg-Witten equations are perturbed
by an exact one-form that moves for a bounded time. We consider the solutions whose curvature has
nearly a given flux through the velocity of the one-forms. If no such solution from one label to the
same label lies on the border of this region, its solutions are counted by a map of monopole Floer
homology. The given flux is the change of the levels of the monopoles, so the solutions in the
region have bounded energy.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLevelEnd`: the one-form at an end of a line.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegionLine`: moving one-forms with a region of
  solutions.
-/

open Filter MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum) {Λ : Type*} {A : Λ → ℝ}

/-- What is known of the exact one-form with the primitive `ξ`, at an end of a line. The monopoles
have labels up to the level `a`, and `h` times their value is this level, up to the constant `b`. If
the first Chern class is torsion, the value of monopoles with labels is at most `v`, and that of
reducible ones is at least `v'`. -/
structure IsLevelEnd (lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)) (h b a ε E v v' : ℝ)
    (ξ : D.Slice → Fin 3 → ℝ) : Prop where
  isClusterLabelling : D.IsClusterLabelling lab (fun _ => exactForm D.isLocalFrameOn ξ) h
    (fun _ => b) a ε E
  value_mem (hξ : IsTame D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ))
    {y : MonopoleFloer.Field D.Slice} : HasFlatConnection D.isLocalFrameOn D.field →
    IsStationary D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ) y →
      ((∃ m, y ∈ lab m ∧ A m.label ≤ a) → (D.perturb hξ).value y 0 ≤ v) ∧
        (y.2 = 0 → v' ≤ (D.perturb hξ).value y 0)

/-- The exact one-forms with the primitives `ξ t` move between the times `-S` and `S`. Labels up to
`l` do not rise along the trajectories for them whose flux is `φ` up to `R`. If both ends have the
label `l`, the difference is smaller than `R`. The flux `φ` is the change of the levels between the
ends, up to `E₀`, and values hardly rise. -/
structure IsRegionLine (lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)) (l : GradedLabel A)
    (R E₀ h a ε E C v α v' S : ℝ) (ξ : ℝ → D.Slice → Fin 3 → ℝ) (φ : ℝ) : Prop where
  nonneg : 0 ≤ S
  isSmooth : IsSmoothFunctionFamily ξ
  eq_left {t : ℝ} : t ≤ -S → ξ t = ξ (-S)
  eq_right {t : ℝ} : S ≤ t → ξ t = ξ S
  exists_isLevelEnd : ∃ b b', D.IsLevelEnd lab h b a ε E v v' (ξ (-S)) ∧
    D.IsLevelEnd lab h b' a ε E v v' (ξ S) ∧ (b' - b) / h + (φ - D.velocityFlux ξ 0) / 4 ≤ E₀
  exists_le {z : ℝ → MonopoleFloer.Field D.Slice} {m : GradedLabel A} :
    IsFlowOn D.isLocalFrameOn D.field (fun t => exactPerturbation D.isLocalFrameOn (ξ t)) univ z →
    (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ E) →
    |D.velocityFlux ξ z - φ| ≤ R → m ≤ l → (∀ᶠ t in atBot, z t ∈ lab m) →
      ∃ m' ≤ m, ∀ᶠ t in atTop, z t ∈ lab m'
  abs_sub_lt {z : ℝ → MonopoleFloer.Field D.Slice} :
    IsFlowOn D.isLocalFrameOn D.field (fun t => exactPerturbation D.isLocalFrameOn (ξ t)) univ z →
    (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ E) →
    |D.velocityFlux ξ z - φ| ≤ R → (∀ᶠ t in atBot, z t ∈ lab l) → (∀ᶠ t in atTop, z t ∈ lab l) →
      |D.velocityFlux ξ z - φ| < R
  add_integral_lt : HasFlatConnection D.isLocalFrameOn D.field →
    let u t := fieldNorm D.frame 0 (timeDeriv 1 (fun t => (ξ t, 0)) t)
    v + ∫ t, u t *
      (3 * u t + fieldNorm D.frame 0 (exactForm D.isLocalFrameOn (ξ t), 0) + C) < α

variable {D} {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {l : GradedLabel A}
  {R E₀ h a ε E C v α v' S φ : ℝ} {ξ : ℝ → D.Slice → Fin 3 → ℝ}

/-- The interval in which the one-forms move may be any larger one. -/
theorem IsRegionLine.mono (H : D.IsRegionLine lab l R E₀ h a ε E C v α v' S ξ φ) {S' : ℝ}
    (hS : S ≤ S') : D.IsRegionLine lab l R E₀ h a ε E C v α v' S' ξ φ where
  __ := H
  nonneg := H.nonneg.trans hS
  eq_left ht := by rw [H.eq_left (by linarith), H.eq_left (by linarith : -S' ≤ -S)]
  eq_right ht := by rw [H.eq_right (hS.trans ht), H.eq_right hS]
  exists_isLevelEnd := by
    rw [H.eq_left (by linarith : -S' ≤ -S), H.eq_right hS]
    exact H.exists_isLevelEnd

end FurtherProofs.MonopoleKnot.SliceDatum
