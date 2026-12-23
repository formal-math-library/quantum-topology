/-
Line fields in the normal plane bundle of a region of a shadow.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam
import Mathlib.Topology.VectorBundle.Basic

/-!
# Normal line fields

Let `f : C → X ⊆ W` be a region of a simple polyhedron in a 4-manifold, cut open.  A normal plane
bundle of `f` is a plane bundle `V` on the surface `C` with a map `Φ` of its total space to `W` that
embeds a neighbourhood of the zero section near every point, extends `f`, and leaves the plane of
the sheet in the local models.  A normal line field is a field `ℓ` of lines in the planes of `V`,
continuous outside finitely many interior points, whose rays run over the boundary into the other
two sheets of `X`, on the two sides of the sheet.  Its index at a singular point is half the number
of half turns that it makes round the point.

## Main definitions

* `Geometry.SimplicialComplex.IsNormalTubeAt`: the map of a normal plane bundle near a point.
* `Geometry.SimplicialComplex.IsPositiveFrame`: the orientation of the normal planes.
* `Geometry.SimplicialComplex.HasLineIndexAt`: the index of a line field at a point.
* `Geometry.SimplicialComplex.IsMobiusAlong`: circles over which a line field is a Möbius band.
* `Geometry.SimplicialComplex.IsNormalLineField`: line fields in a normal plane bundle.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set Topology Filter Bundle
open scoped Real

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {C : Set (Fin k → ℝ)}
  {V : C → Type v} [TopologicalSpace (TotalSpace ℂ V)] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)]

/-- Near the point `y` of the surface `C` the map `Φ` makes the plane bundle `V` a normal bundle of
the map `f` to `X ⊆ W`: a neighbourhood `U` of the zero of `V y` is embedded in `W`, and in a local
model `g` of `X` at `f y` the vectors of `U` other than zero go to points off the plane of the
sheet.  They go to points off `X`, except over the boundary `B`, where exactly the vectors of the
lines `ℓ` go into `X`, opposite ones to different sides of the sheet; at a point of `B` the model
has one of the other two sheets on each side. -/
def IsNormalTubeAt (W X : Set E) (B : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → E)
    (Φ : TotalSpace ℂ V → E) (ℓ : ∀ y, Submodule ℝ (V y)) (y : C) : Prop :=
  ∃ (g : (Fin 4 → ℝ) → E) (N : Set (Fin k → ℝ)) (U : Set (TotalSpace ℂ V)),
    IsAdaptedChart W X C f y g N ∧ (↑y ∈ B → IsTwoSided X g) ∧
      U ∈ 𝓝 (⟨y, 0⟩ : TotalSpace ℂ V) ∧ ContinuousOn Φ U ∧ InjOn Φ U ∧ MapsTo Φ U W ∧
        ∀ (z : C) (v : V z), (⟨z, v⟩ : TotalSpace ℂ V) ∈ U → v ≠ 0 →
          (∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q = Φ ⟨z, v⟩ → normalCoord q ≠ 0) ∧
            (Φ ⟨z, v⟩ ∈ X ↔ ↑z ∈ B ∧ v ∈ ℓ z) ∧
              (↑z ∈ B → v ∈ ℓ z → ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1,
                g p = Φ ⟨z, v⟩ → g q = Φ ⟨z, -v⟩ → p 2 * q 2 < 0)

/-- The coordinate `e` of the plane at `x` is positive for the orientation of the normal plane seen
in the chart `g`: short circles `s · exp (2 π i t)` wind once round the sheet. -/
def IsPositiveFrame (Φ : TotalSpace ℂ V → E) (g : (Fin 4 → ℝ) → E) (x : C) (e : ℂ → V x) : Prop :=
  ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ (a : ℝ → Fin 4 → ℝ) (θ : ℝ → ℝ), ContinuousOn θ (Icc 0 1) ∧
    θ 1 - θ 0 = 2 * π ∧ ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ Icc (-1) 1 ∧
      g (a t) = Φ ⟨x, e (s * Complex.exp ((2 * π * t : ℝ) * Complex.I))⟩ ∧
        normalCoord (a t) = (‖normalCoord (a t)‖ : ℝ) * Complex.exp ((θ t : ℝ) * Complex.I)

/-- The lines `ℓ` over the part `K` of the surface have no continuous section without zeros.  If
`K` is a circle, they form a Möbius band. -/
def IsMobiusAlong (ℓ : ∀ y, Submodule ℝ (V y)) (K : Set (Fin k → ℝ)) : Prop :=
  ¬∃ v : ∀ z, V z, ContinuousOn (fun z => (⟨z, v z⟩ : TotalSpace ℂ V)) (Subtype.val ⁻¹' K) ∧
    ∀ z : C, ↑z ∈ K → v z ≠ 0 ∧ v z ∈ ℓ z

variable [DecidableEq E]

/-- The line field `ℓ` has the index `c` at `x`: in a chart `g` of `W` that is positive for `ω`, in
which `Y` is the part of the surface over a disc about `x` without boundary and other singular
points, and for a trivialisation `e` of `V` over this disc that is positive at `x`, the line turns
by the angle `2 π c`, that is by `2 c` half turns, along every circle about `x`. -/
def HasLineIndexAt {W : SimplicialComplex ℝ E} (ω : W.Orientation 4) (X : Set E)
    (B : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → E) (Φ : TotalSpace ℂ V → E)
    (ℓ : ∀ y, Submodule ℝ (V y)) (S : Finset (Fin k → ℝ)) (x : C) (c : ℝ) : Prop :=
  ∃ (g : (Fin 4 → ℝ) → E) (N : Set (Fin k → ℝ)) (r : ℝ) (Y : ℂ → C)
    (e : Trivialization ℂ (π ℂ V)),
    IsAdaptedChart W.space X C f x g N ∧ ω.IsPositiveCube g ∧ r ∈ Ioc (0 : ℝ) 1 ∧
      (∀ y ∈ N, y ∉ B ∧ (y ∈ S → y = x)) ∧ e.IsLinear ℝ ∧
        ContinuousOn Y (Metric.closedBall 0 r) ∧
          (∀ q ∈ Metric.closedBall (0 : ℂ) r, ↑(Y q) ∈ N ∧ Y q ∈ e.baseSet ∧
            f (Y q) = g ![q.re, q.im, 0, 0]) ∧
            IsPositiveFrame Φ g x (e.symm x) ∧
              ∀ r' ∈ Ioc (0 : ℝ) r, ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧
                φ 1 - φ 0 = 2 * π * c ∧ ∀ t ∈ Icc (0 : ℝ) 1,
                  e.symm (Y (r' * Complex.exp ((2 * π * t : ℝ) * Complex.I)))
                    (Complex.exp ((φ t : ℝ) * Complex.I)) ∈
                      ℓ (Y (r' * Complex.exp ((2 * π * t : ℝ) * Complex.I)))

variable {W : SimplicialComplex ℝ E} {Cc : SimplicialComplex ℝ (Fin k → ℝ)}
  {V : Cc.space → Type v} [TopologicalSpace (TotalSpace ℂ V)] [∀ y, AddCommGroup (V y)]
  [∀ y, Module ℝ (V y)]

/-- **A line field in the normal plane bundle** of the map `f` of the cut-open surface to `X ⊆ W`,
with the singular points `S` and their indices `i`: lines `ℓ` in the planes of `V`, which `Φ` makes
a normal bundle of `f`, locally spanned by a continuous section away from `S`. -/
structure IsNormalLineField (ω : W.Orientation 4) (X : Set E) (f : (Fin k → ℝ) → E)
    (Φ : TotalSpace ℂ V → E) (ℓ : ∀ y, Submodule ℝ (V y)) (S : Finset (Fin k → ℝ))
    (i : (Fin k → ℝ) → ℝ) : Prop where
  map_zero : ∀ y, Φ ⟨y, 0⟩ = f y
  tube : ∀ y, IsNormalTubeAt W.space X (Cc.boundary 2).space f Φ ℓ y
  singular_interior : ↑S ⊆ Cc.space \ (Cc.boundary 2).space
  line : ∀ y : Cc.space, ↑y ∉ S → ∃ v : ∀ z, V z, ∃ U ∈ 𝓝 y,
    ContinuousOn (fun z => (⟨z, v z⟩ : TotalSpace ℂ V)) U ∧ ∀ z ∈ U, v z ≠ 0 ∧ ℓ z = ℝ ∙ v z
  index : ∀ y : Cc.space, ↑y ∈ S →
    HasLineIndexAt ω X (Cc.boundary 2).space f Φ ℓ S y (i y)

end Geometry.SimplicialComplex

end
