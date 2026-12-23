/-
The index of an instanton over a cobordism is the Fredholm index of its linearised operator.
-/
import Canon.Lemmas.InstantonFloer.FredholmFraming
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedEvaluations

/-!
# The index over a cobordism as a Fredholm index

`FarTopology.Excision.CobordismData.HasIndex` reads the index of an instanton off a framing of its
linearised operator.

* `FarTopology.Excision.CobordismData.hasIndex_iff_fredholm`: it is the difference of the dimensions
  of the kernel and the cokernel between the weighted Sobolev spaces.
-/

open scoped Manifold ContDiff Topology
open Filter Set InstantonWeb Module
open SingularInstanton (Border IsLinearOn)

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄}
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄} {d : ℤ}

/-- **The index of an instanton over a cobordism is the Fredholm index.**  It is `d` exactly when,
for all small weights `ε > 0`, the linearised operator is linear between the Sobolev spaces
`exp (-ε t) L²₅` and `exp (-ε t) L²₄`, and its kernel `N` and a complement `C` of its image have
finite dimensions with the difference `d`. -/
theorem hasIndex_iff_fredholm :
    E.HasIndex α β c d ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsLinearOn (E.linearised α β c) (E.variations c ε) (E.values c ε) ∧
        ∃ (N : Submodule ℝ (FrameOneForm E.atlas))
          (C : Submodule ℝ (FrameZeroForm E.atlas × FrameTwoForm E.atlas)),
          (∀ u, u ∈ N ↔ u ∈ E.variations c ε ∧ E.linearised α β c u = 0) ∧
            (C : Set _) ⊆ E.values c ε ∧
            (∀ v ∈ E.values c ε, ∃! w, w ∈ C ∧
              ∃ u ∈ E.variations c ε, E.linearised α β c u + w = v) ∧
            FiniteDimensional ℝ N ∧ FiniteDimensional ℝ C ∧
            (finrank ℝ N : ℤ) - finrank ℝ C = d := by
  refine eventually_congr (Eventually.of_forall fun ε => and_congr_right fun hlin => ?_)
  obtain ⟨⟨V, hV, hD⟩, F, hF⟩ := hlin
  rw [← hV, ← hF]
  exact Border.exists_isFraming_iff_kernel hD
    (fun q hq => ⟨fun u v => (isLinearMap_oneFormEvals hq).1 u v,
      fun r u => (isLinearMap_oneFormEvals hq).2 r u⟩)
    fun u hu => eq_zero_of_oneFormEvals (hV ▸ hu : u ∈ E.variations c ε)

end FarTopology.Excision.CobordismData
