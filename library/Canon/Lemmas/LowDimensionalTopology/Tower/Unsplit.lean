/-
Polygons that no sphere separates, and sublinks.
-/
import Canon.Lemmas.Reidemeister.PolyCurve
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.Basic

/-!
# Unsplit polygons

Closed polygons in space are unsplit when no bicollared sphere in their complement has two of them
on different sides.  A family of some of the components of a polygon keeps being embedded and its
curves are those of the components.

## Main definitions

* `LowDimensionalTopology.Tower.IsUnsplit`.

## Main results

* `LowDimensionalTopology.Tower.isEmbedded_sublink`, `LowDimensionalTopology.Tower.polyCurve_sublink`.
-/

open Set Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k l m : ℕ}

/-- No bicollared sphere off the polygons has two of them on different sides. -/
def IsUnsplit (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → EuclideanSpace ℝ (Fin 3),
    Topology.IsOpenEmbedding c →
    (∀ i, ∀ x ∈ range (fun y => c (y, 0)), ∀ t, polyCurve v i t ≠ x) →
    ∀ i j, polyCurve v j 0 ∈
      connectedComponentIn (range fun y => c (y, 0))ᶜ (polyCurve v i 0)

/-- The curve of a component of a sublink is the curve of that component. -/
theorem polyCurve_sublink (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (σ : Fin l → Fin k)
    (i : Fin l) (t : ℝ) :
    polyCurve (fun a : Fin l × ZMod m => v (σ a.1, a.2)) i t = polyCurve v (σ i) t :=
  rfl

/-- A sublink of embedded polygons is embedded. -/
theorem isEmbedded_sublink {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    (hv : IsEmbedded (cyclicNext (Fin k) m) v) {σ : Fin l → Fin k} (hσ : Function.Injective σ) :
    IsEmbedded (cyclicNext (Fin l) m) fun a : Fin l × ZMod m => v (σ a.1, a.2) := by
  intro a b s hs t ht h
  obtain ⟨hab, hst⟩ := hv (σ a.1, a.2) (σ b.1, b.2) s hs t ht h
  exact ⟨Prod.ext (hσ (congrArg Prod.fst hab)) (congrArg Prod.snd hab :), hst⟩

end LowDimensionalTopology.Tower
