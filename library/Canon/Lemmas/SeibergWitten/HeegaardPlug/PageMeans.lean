/-
Exact lines of a plug that follow a disc in the mean.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscMeans
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Curves
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSet

/-!
# Lines that follow a disc in the mean

Means in the time of the curvature over the pages of a plug compare solutions of the Seiberg-Witten
equations with holomorphic discs.

## Main definitions

* `SeibergWitten.HeegaardPlug.discMeans`: the means of a disc.
* `SeibergWitten.HeegaardPlug.PlugField.pageMeans`: the means of a solution.
* `SeibergWitten.HeegaardPlug.PlugField.FollowDisc`: sequences of solutions whose means are near
  those of a disc.
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory MonopoleFloer Metric Set
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- The smooth functions on the pages over the strip with compact support away from the
basepoint. -/
def PageFunction (c : OpenPartialHomeomorph S ℂ) : Type _ :=
  {h : S × ℝ → ℝ // ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h ∧ HasCompactSupport h ∧
    tsupport h ⊆ (c.symm '' closedBall 0 1)ᶜ ×ˢ Ioo 1 2}

/-- The field of the plug on the pages, with the weight `h`. -/
def PlugField.pageField {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)
    (h : PageFunction c) (y : M) : Fin 3 → ℝ :=
  F.page.target.indicator (h.1 ∘ F.page.symm) y • F.field y

/-- The means in the time of the points of the disc `u`, which is run through backwards. The numbers
`C` belong to the vacuum. -/
def discMeans (C : PageFunction c → ℝ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (τ : ℝ) :
    Weight × PageFunction c → ℝ :=
  means fun t h => C h - 4 * π * discMean u h.1 (-(t + τ))

variable [MeasurableSpace M] [BorelSpace M]

namespace PlugField

variable {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L)

/-- The means in the time of the curvature of a path over the pages. -/
def pageMeans {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (u : (x : M) → TangentSpace (𝓡 3) x) (z : ℝ → MonopoleFloer.Field M) :
    Weight × PageFunction c → ℝ :=
  means fun t h => ∫ y, F.pageField h y ⬝ᵥ starCurvature hf u (z t).1 y ∂frameVolume f

/-- Exact lines `z i` of fields `P.strength i • v i`, where `v i` moves in the set `A`, with an
energy of at most `D` times the strength. Their early label is `y` and their late one is `x`, with
degrees that differ by at most one, and the lines follow the disc `u` in the sense of `V`. The paths
`P` are the same lines, run through backwards. -/
structure FollowDisc [T2Space M] [CompactSpace M] (A : Set M) (d : M → Fin 3 → ℝ) (ε c₀ D : ℝ)
    (E : ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ) {J : Type*}
    (q : J → SymmetricProductSpace S g) (C : PageFunction c → ℝ)
    (V : Set ((Weight × PageFunction c → ℝ) × (Weight × PageFunction c → ℝ)))
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)) (x y : J × ℕ) (P : PathSequence o) :
    Prop where
  field_eq (i : ℕ) : P.field i = F.toExactField
  direction_eq : P.direction = d
  exists_isFlowOn : ∃ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (κ : ℝ), ∀ i,
      ∃ (v : ℝ → M → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field M),
        F.IsMotion A f κ v ∧
        IsFlowOn hf (fun x => ∑ k, d x k • f k x) (fun t _ => (P.strength i • v t, 0)) univ z ∧
        (∀ t, P.path i t = (-(z (-t)).1, (√(P.strength i))⁻¹ • (z (-t)).2)) ∧
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm f 0 (timeDeriv 1 z t) ^ 2 ≤ D * P.strength i) ∧
        (∃ l m, l.label = y ∧ m.label = x ∧ l.degree ≤ m.degree + 1 ∧
          (∀ᶠ t in atBot, z t ∈ F.gradedSet d ε (P.strength i) c₀ (E (P.strength i)) q l) ∧
          ∀ᶠ t in atTop, z t ∈ F.gradedSet d ε (P.strength i) c₀ (E (P.strength i)) q m) ∧
        ∀ τ, (discMeans C u τ, F.pageMeans hf (fun x => ∑ k, d x k • f k x)
          fun t => z (t + τ)) ∈ V

end PlugField

end SeibergWitten.HeegaardPlug
