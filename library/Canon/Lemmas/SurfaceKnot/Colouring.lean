/-
Colourings of embedded surfaces in four-space by a quandle, and the state sum of a projection.
-/
import Canon.Lemmas.SurfaceKnot.Genericity
import Mathlib.Algebra.Quandle
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Sign.Defs
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Path

/-!
# Colourings of surfaces in four-space

A leg is a path that leaves the surface at its start, never meets it again and ends high above
it.  A colouring gives each homotopy class of legs an element of a quandle, in such a way that
going once round a meridian acts by the colour of the radius of the meridian.  These are the
homomorphisms from the fundamental quandle; no diagram enters.

The colour of a point is that of the leg that runs upwards and passes every sheet above on its
negative side.  This gives the weights of the triple points of a projection and the state sum.

## Main definitions

* `SurfaceKnot.IsLeg`, `SurfaceKnot.Leg`: legs.
* `SurfaceKnot.Family.Colouring`: colourings of a member of a family.
* `SurfaceKnot.Family.Colouring.colour`: the colour of a point of the surface.
* `SurfaceKnot.Family.stateSum`: the sum over colourings of the products of the weights at the
  triple points.
-/

noncomputable section

open Set Filter Topology unitInterval Quandles

namespace SurfaceKnot

/-- A path that starts on the set `S`, does not return to it, and ends above the height `R`. -/
def IsLeg (S : Set E4) (R : ℝ) (γ : C(I, E4)) : Prop :=
  γ 0 ∈ S ∧ R < lastCoord (γ 1) ∧ ∀ s, s ≠ 0 → γ s ∉ S

/-- The space of legs. -/
def Leg (S : Set E4) (R : ℝ) : Type := {γ : C(I, E4) // IsLeg S R γ}

instance (S : Set E4) (R : ℝ) : TopologicalSpace (Leg S R) :=
  inferInstanceAs (TopologicalSpace {γ : C(I, E4) // IsLeg S R γ})

/-- The circle round `c` through `c + ε • u` in the directions of `u` and `v`, as a loop. -/
def circleLoop (c u v : E4) (ε : ℝ) : Path (c + ε • u) (c + ε • u) where
  toFun s := c + ε • (Real.cos (2 * Real.pi * s) • u + Real.sin (2 * Real.pi * s) • v)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

namespace Family

variable (e : Family A)

/-- The second vector of the meridian plane spanned with `u` at a point: the orientations of the
surface and of the plane make up that of four-space. -/
def meridianPartner (t : ℝ) (a : M) (u : E4) : E4 :=
  cross₄ (A.tangent (e.toFun t) a 0) (A.tangent (e.toFun t) a 1) u

/-- The meridian round a point in the direction of `u`. -/
def meridian (t : ℝ) (a : M) (u : E4) (ε : ℝ) :
    Path (e.toFun t a + ε • u) (e.toFun t a + ε • u) :=
  circleLoop (e.toFun t a) u (e.meridianPartner t a u) ε

/-- A colouring of a member of a family by a quandle. -/
@[ext]
structure Colouring (t R : ℝ) (X : Type*) [Quandle X] where
  /-- The colour of a leg. -/
  toFun : Leg (e.surface t) R → X
  /-- Homotopic legs have one colour. -/
  joined : ∀ γ γ', Joined γ γ' → toFun γ = toFun γ'
  /-- A meridian acts by the colour of its radius. -/
  meridian_rule : ∀ a u, LinearIndependent ℝ
      ![A.tangent (e.toFun t) a 0, A.tangent (e.toFun t) a 1, u] →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ⦃p q : E4⦄ (α : Path p (e.toFun t a + ε • u))
      (β : Path (e.toFun t a + ε • u) q)
      (h₁ : IsLeg (e.surface t) R (α.trans β).toContinuousMap)
      (h₂ : IsLeg (e.surface t) R (α.trans ((e.meridian t a u ε).trans β)).toContinuousMap)
      (h₃ : IsLeg (e.surface t) R
        ((Path.segment (e.toFun t a) (e.toFun t a + ε • u)).trans β).toContinuousMap),
      toFun ⟨_, h₂⟩ = toFun ⟨_, h₃⟩ ◃ toFun ⟨_, h₁⟩

open Classical in
/-- The horizontal shift that moves the vertical over a point to the negative side of each sheet
above it, by `ε`, within the height `δ` of that sheet. -/
def detourShift (t : ℝ) (a : M) (δ ε h : ℝ) : E3 :=
  if hf : (e.above t a).Finite then
    ∑ d ∈ hf.toFinset, max 0 (1 - |h - e.level t d| / δ) • (-(ε • e.normal t d))
  else 0

theorem continuous_detourShift (t : ℝ) (a : M) (δ ε : ℝ) :
    Continuous (e.detourShift t a δ ε) := by
  unfold detourShift
  split_ifs with hf
  · exact continuous_finsetSum _ fun d _ => by fun_prop
  · exact continuous_const

/-- The height of the detour at a parameter: it runs from the point to `R + 1`. -/
def detourHeight (t : ℝ) (a : M) (R : ℝ) (s : I) : ℝ :=
  (1 - (s : ℝ)) * e.level t a + (s : ℝ) * (R + 1)

/-- The path that runs upwards from a point, detouring to the negative side of the sheets
above. -/
def detour (t : ℝ) (a : M) (R δ ε : ℝ) : C(I, E4) where
  toFun s := lift (e.shadow t a + e.detourShift t a δ ε (e.detourHeight t a R s))
    (e.detourHeight t a R s)
  continuous_toFun := by
    have hh : Continuous (e.detourHeight t a R) := by unfold detourHeight; fun_prop
    exact continuous_lift.comp
      ((continuous_const.add ((e.continuous_detourShift t a δ ε).comp hh)).prodMk hh)

namespace Colouring

variable {e} {t R : ℝ} {X : Type*} [Quandle X]

/-- The colour of a point is `x` if all small detours from it have this colour. -/
def HasColour (K : e.Colouring t R X) (a : M) (x : X) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∃ h : IsLeg (e.surface t) R (e.detour t a R δ ε), K.toFun ⟨_, h⟩ = x

/-- The colour of a point of the surface. -/
def colour [Nonempty X] (K : e.Colouring t R X) (a : M) : X := Classical.epsilon (K.HasColour a)

theorem HasColour.unique {K : e.Colouring t R X} {a : M} {x y : X} (hx : K.HasColour a x)
    (hy : K.HasColour a y) : x = y := by
  obtain ⟨δ, hδ⟩ := (hx.and hy).exists
  obtain ⟨ε, ⟨h, rfl⟩, ⟨h', rfl⟩⟩ := (hδ.1.and hδ.2).exists
  rfl

theorem colour_eq [Nonempty X] {K : e.Colouring t R X} {a : M} {x : X} (h : K.HasColour a x) :
    K.colour a = x :=
  (Classical.epsilon_spec ⟨x, h⟩).unique h

end Colouring

/-- The triple points of the projection at a time, their points ordered by height. -/
def triples (t : ℝ) : Set (Fin 3 → M) :=
  {p | e.IsMultiple t p ∧ e.level t (p 0) < e.level t (p 1) ∧ e.level t (p 1) < e.level t (p 2)}

/-- The sign of a triple point: that of the normals of the top, middle and bottom sheets. -/
def tripleSign (t : ℝ) (p : Fin 3 → M) : ℤ :=
  (SignType.sign (det₃ (e.normal t (p 2)) (e.normal t (p 1)) (e.normal t (p 0))) : ℤ)

variable {R : ℝ} {X : Type*} [Quandle X] [Nonempty X] {G : Type*} [CommGroup G]

/-- The weight of a triple point for a colouring: the cocycle on the colours of the bottom,
middle and top sheets, to the power of the sign. -/
def tripleWeight (θ : X → X → X → G) {t : ℝ} (K : e.Colouring t R X) (p : Fin 3 → M) : G :=
  θ (K.colour (p 0)) (K.colour (p 1)) (K.colour (p 2)) ^ e.tripleSign t p

/-- The sum over all colourings of the product of the weights of the triple points, in the group
ring. -/
def stateSum (θ : X → X → X → G) (t R : ℝ) : MonoidAlgebra ℤ G :=
  ∑ᶠ K : e.Colouring t R X,
    MonoidAlgebra.of ℤ G (∏ᶠ p ∈ e.triples t, e.tripleWeight θ K p)

end Family

end SurfaceKnot
