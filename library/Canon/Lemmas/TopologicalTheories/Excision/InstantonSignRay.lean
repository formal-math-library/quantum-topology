/-
The sign of an instanton over a cobordism, by the orientations of determinant lines.
-/
import Canon.TopologicalTheories.Excision.Cobordism
import Canon.Lemmas.Supplements.DeterminantLine.Transport

/-!
# The sign of an instanton over a cobordism and determinant lines

## Main result

* `FarTopology.Excision.CobordismData.isInstantonSign_iff_exists_ray`: the sign of an instanton of
  index zero compares the orientation of a determinant line that the start gives, carried along the
  homotopy to the complex linear operator, with the one that the finish gives.
-/

open scoped Manifold ContDiff Topology
open Set Filter SingularInstanton InstantonWeb Supplements.DeterminantLine

noncomputable section

namespace FarTopology.Excision.CobordismData

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {X : CobordismData a b left right S₄ w₄ φ₄} {c : MarkedConnection X.atlas univ w₄}
  {p : a.OrientedPoint} {q : b.OrientedPoint}

/-- **The sign of an instanton by orientations of determinant lines.**  The instanton `c` has the
sign `σ` if and only if, for all small weights and then all large `T`, there are orientations `ν r`
of the determinant lines `det (ker D) ⊗ (det (coker D))^*` of the operators `D r` with the switch at
the parameter `r`, which depend continuously on `r`, such that the framing of `p` placed at the time
`-T` induces `ν 0`, and a complex framing of the complex linear operator, followed by the framing of
`q` placed at the time `T`, induces `σ` times `ν 1`. -/
theorem isInstantonSign_iff_exists_ray (σ : ℤˣ) :
    X.IsInstantonSign c p q σ ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ f : Border (FrameOneForm X.atlas) (FrameZeroForm X.atlas × FrameTwoForm X.atlas),
        f.IsComplexFraming (X.deformed p.connection q.connection c fun _ => 1)
          X.complexField.oneFormI X.complexField.valueI (X.variations c ε) (X.values c ε)
          (oneFormEvals X.atlas) ∧
        ∀ᶠ T in atTop,
          (X.placeEarly c T p.framing).IsFraming
            (X.deformed p.connection q.connection c (@switch _ _ _ left right T 0))
            (X.variations c ε) (X.values c ε) (oneFormEvals X.atlas) ∧
          (f.append (X.placeLate c T q.framing)).IsFraming
            (X.deformed p.connection q.connection c (@switch _ _ _ left right T 1))
            (X.variations c ε) (X.values c ε) (oneFormEvals X.atlas) ∧
          ∃ (U : Submodule ℝ (FrameOneForm X.atlas))
            (V : Submodule ℝ (FrameZeroForm X.atlas × FrameTwoForm X.atlas))
            (hD : ∀ r ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U =>
              X.deformed p.connection q.connection c (@switch _ _ _ left right T r) u)
            (ν : ∀ r (hr : r ∈ Icc (0 : ℝ) 1), Module.Ray ℝ (Line (hD r hr) V)),
            (U : Set (FrameOneForm X.atlas)) = X.variations c ε ∧
            (V : Set (FrameZeroForm X.atlas × FrameTwoForm X.atlas)) = X.values c ε ∧
            IsContinuousOrientation (oneFormEvals X.atlas) ν ∧
              IsInducedBy (X.placeEarly c T p.framing) (ν 0 (by simp)) ∧
              IsInducedBy (f.append (X.placeLate c T q.framing)) (σ • ν 1 (by simp)) :=
  eventually_congr (Eventually.of_forall fun _ => exists_congr fun _ => and_congr_right fun _ =>
    eventually_congr (Eventually.of_forall fun _ => transportSign_iff_exists_submodule σ))

end FarTopology.Excision.CobordismData
