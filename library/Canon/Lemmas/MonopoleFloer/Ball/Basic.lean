/-
Sections of the line bundle of a basepoint over a ball in the cylinder, and their pull-backs.
-/
import Canon.Lemmas.MonopoleFloer.Moduli.Cylinder
import Canon.Lemmas.MonopoleFloer.PathSections.Basic
import Canon.Lemmas.MonopoleFloer.Reducible.RadialEquation

/-!
# Sections over a ball in the cylinder

Let `X` be a ball around a point of the cylinder `ℝ × Y`, or any other manifold with a frame that
a map `j` to the cylinder takes to the fields `∂ / ∂ t` and `e k`.  A configuration on the cylinder
whose spinor does not vanish on `X` restricts to a point of the blow-up over `X`, where the spinor
has norm one.  In this way the sections of the line bundle of a basepoint over `X` are pulled back
to the trajectories, which are configurations on the cylinder in temporal gauge.

## Main definitions

* `MonopoleFloer.pathField he u q γ`: the configuration on the cylinder of a path on the blow-up.
* `MonopoleFloer.IsPiece e f j`: the manifold with the frame `f` is a piece of the cylinder.
* `MonopoleFloer.pathsOver j`: the paths that restrict to `X`.
* `MonopoleFloer.CylinderField.restrict f j P`: the restriction of a configuration.
* `MonopoleFloer.IsGenericOver he u q f j x s`: the section `s` over `X` has transverse pull-backs.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

section PathField

variable [MeasurableSpace Y] [BorelSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)

/-- The configuration in temporal gauge to which a path on the blow-up belongs.  For a path against
the gradient it solves the monopole equations, and the path consists of its restrictions to the
slices. -/
def pathField (γ : ℝ → BlownUp Y) : CylinderField Y where
  time := 0
  fields t := ((γ t).form, radialSolution (fun s => rate he u q (γ s)) t • (γ t).spinor)
  scale := (γ 0).radius

end PathField

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

variable (e) in
/-- The manifold `X` with the frame `f` is a *piece of the cylinder*: the map `j` takes the frame to
the fields `∂ / ∂ t` and `e k`. -/
structure IsPiece (f : Option (Fin 3) → (x : X) → TangentSpace I x) (j : X → ℝ × Y) : Prop where
  isLocalFrameOn : IsLocalFrameOn I E ∞ f univ
  contMDiff : ContMDiff I (𝓘(ℝ).prod (𝓡 3)) ∞ j
  mfderiv_apply (i : Option (Fin 3)) (x : X) : mfderiv I (𝓘(ℝ).prod (𝓡 3)) j x (f i x) =
    (i.elim (1, 0) fun k => (0, e k (j x).2) : TangentSpace (𝓘(ℝ).prod (𝓡 3)) (j x))

/-- The paths whose spinors do not vanish on the piece of the cylinder. -/
def pathsOver (j : X → ℝ × Y) : Set (ℝ → BlownUp Y) := {γ | ∃ x, (γ (j x).1).spinor (j x).2 ≠ 0}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
  [BorelSpace X]

/-- The norm over `X` of the spinor which spans the ray of a configuration on the cylinder. -/
def CylinderField.normOver (f : Option (Fin 3) → (x : X) → TangentSpace I x) (j : X → ℝ × Y)
    (P : CylinderField Y) : ℝ :=
  √(∫ x, ‖(P.fields (j x).1).2 (j x).2‖ ^ 2 ∂frameVolume f)

/-- The restriction to `X` of a configuration on the cylinder: the connection, the norm of the
spinor over `X`, and the spinor of norm one on its ray. -/
def CylinderField.restrict (f : Option (Fin 3) → (x : X) → TangentSpace I x) (j : X → ℝ × Y)
    (P : CylinderField Y) : (X → Option (Fin 3) → ℝ) ×' ℝ ×' (X → ℍ[ℝ]) :=
  ⟨fun x i => i.elim (P.time (j x).1 (j x).2) ((P.fields (j x).1).1 (j x).2),
    P.scale * P.normOver f j, fun x => (P.normOver f j)⁻¹ • (P.fields (j x).1).2 (j x).2⟩

/-- The section `s` over `X` of the line bundle of the basepoint `x` is *generic*: its pull-backs to
all moduli spaces `M(a, b)` of trajectories and to their reducible parts are transverse to zero. -/
def IsGenericOver [MeasurableSpace Y] [BorelSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y)
    (f : Option (Fin 3) → (x : X) → TangentSpace I x) (j : X → ℝ × Y) (x : X)
    (s : (X → Option (Fin 3) → ℝ) ×' ℝ ×' (X → ℍ[ℝ]) → ℂ) : Prop :=
  IsBasepointSection f (fun x => SeibergWitten.direction he u (j x).2) x s ∧
    ∀ (a b : CriticalClass he u q) (γ : ℝ → BlownUp Y), IsTrajectory he u q a b γ →
      IsTransverseFunction he u q (fun γ => s ((pathField he u q γ).restrict f j)) γ

end MonopoleFloer
