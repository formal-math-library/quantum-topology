/-
Shadows of framed links of a fibred three-manifold on the surface: diagrams, half twists, values.
-/
import Canon.Lemmas.Skein.Fibred.Basic
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.SurfaceDiagram.Bracket
import Canon.Diagram.Plane

/-!
# Shadow diagrams and half twists of bands over a surface

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface
(`Skein.Fibred.IsFibred`).  A family of bands of `M` whose cores have regular shadows on `F`
determines a link diagram on `F`: the shadows of the cores, with the pair of opposite corners
swept from the upper to the lower branch marked at each crossing.  The band itself turns about
its core with respect to the fibres; where its tangent plane contains the direction of the fibre
it is *vertical*, and a vertical point at which the twist function changes sign is a half twist
with a sign.  This file collects the definitions which express the class of a framed link
through the diagram of its cores and its half twists.

## Main definitions

* `Skein.Fibred.IsSmoothlyFibred`: a fibred map whose base charts are smooth charts of the
  surface.
* `Skein.Fibred.chartHeight`: the height of a point in a fibre chart.
* `Skein.Fibred.cornerSet`, `Skein.Fibred.IsShadowDiagram`: a pair of opposite corners at a
  crossing of two plane curves, and the link diagrams on `F` which are shadows of curves of `M`.
* `Skein.Fibred.twistDet`, `Skein.Fibred.twistLift`, `Skein.Fibred.twistSign`,
  `Skein.Fibred.IsVerticalAt`: the twist function of a band germ in a fibre chart, its vertical
  points and their signs.
* `Skein.Fibred.IsRegularGerm`, `Skein.Fibred.IsRegularGermOver`: band germs with regular
  shadows and simple vertical points, everywhere or over a subset of the surface.
* `Skein.Fibred.IsHalfTwistNumber`: the signed number of vertical points of a band germ.
* `Skein.Fibred.IsValue`: the class of a shadow diagram times the power of `-A³` given by the
  half twists.
* `Skein.Fibred.IsGermFamily`, `Skein.Fibred.SameFraming`, `Skein.Fibred.Reaches`: smooth
  families of band germs, band germs framing the same curves with the same tangent planes, and
  framed links joined to a band germ by a family.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The map `p : M → F` to the surface `F` is smoothly fibred: it is fibred, and the base chart
of every fibre chart is a system of smooth local coordinates of the surface. -/
def IsSmoothlyFibred (o : Manifold.Orientation I M) (p : M → F) : Prop :=
  IsFibred o p ∧ ∀ e ψ, IsFibreChart o p e ψ → IsSmoothChart (𝓡 2) e

/-- The height of a point of `M` in the fibre chart `ψ`: the third coordinate of its preimage. -/
def chartHeight (ψ : EuclideanSpace ℝ (Fin 3) → M) (x : M) : ℝ :=
  Function.invFun ψ x 2

/-- The pair of opposite corners at a crossing of two plane curves read in the chart `e` which is
swept counterclockwise from the first curve to the second: the points
`γ₁ (s₁ + a) + γ₂ (s₂ + b) - γ₁ s₁` with `|a|, |b| < η`, where `a` and `b` times the determinant
of the two velocities are both positive or both negative. -/
def cornerSet (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₁ s₂ η : ℝ) : Set F :=
  {q | q ∈ e.source ∧ ∃ a b : ℝ, |a| < η ∧ |b| < η ∧
    0 < a * (planeDet (deriv γ₁ s₁) (deriv γ₂ s₂) * b) ∧
    e q = γ₁ (s₁ + a) + γ₂ (s₂ + b) - γ₁ s₁}

/-- The link diagram `D` on `F` is a **shadow diagram** of the curves `c i` of `M`: its curves
are the shadows of the `c i`, and at every crossing the marked pair of opposite corners is the
pair swept counterclockwise from the upper branch to the lower branch, in any fibre chart (the
base chart gives the sense of rotation, the third coordinate the height); the pair is the germ
of the corner sets of all small sizes `η`. -/
def IsShadowDiagram (o : Manifold.Orientation I M) (p : M → F) {n : ℕ} (c : Fin n → ℝ → M)
    (D : SurfaceDiagram (∅ : Set F)) : Prop :=
  D.carrier = {y | ∃ i s, p (c i s) = y} ∧
  ∀ e ψ, IsFibreChart o p e ψ → ∀ i j s s', p (c i s) = p (c j s') → p (c i s) ∈ e.source →
    ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) → chartHeight ψ (c j s') < chartHeight ψ (c i s) →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioo 0 η₀,
      D.mark (p (c i s)) = ((fun q => q ∈ cornerSet e (fun t => e (p (c i t)))
        (fun t => e (p (c j t))) s s' η : F → Prop) : Filter.Germ (𝓝 (p (c i s))) Prop)

/-- The twist function of the band germ `g` along its `i`-th core, read in the base chart `e`:
the determinant of the horizontal parts of the velocity of the core and of the transverse
derivative of the band.  It vanishes where the band is vertical, that is where its tangent plane
contains the direction of the fibre. -/
def twistDet (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) {n : ℕ}
    (g : Fin n → ℝ × ℝ → M) (i : Fin n) (s : ℝ) : ℝ :=
  planeDet (deriv (fun s => e (p (g i (s, 0)))) s) (deriv (fun t => e (p (g i (s, t)))) 0)

/-- The vertical component of the transverse derivative of the band germ `g` at the parameter
`s` of its `i`-th core, modulo the velocity of the core, in the fibre chart `ψ` over `e`: where
the band is vertical, the transverse derivative is a multiple of the velocity of the core plus
this multiple of the unit vector of the fibre. -/
def twistLift (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) {n : ℕ} (g : Fin n → ℝ × ℝ → M) (i : Fin n) (s : ℝ) : ℝ :=
  deriv (fun t => chartHeight ψ (g i (s, t))) 0 -
    inner ℝ (deriv (fun t => e (p (g i (s, t)))) 0) (deriv (fun s => e (p (g i (s, 0)))) s) /
      inner ℝ (deriv (fun s => e (p (g i (s, 0)))) s) (deriv (fun s => e (p (g i (s, 0)))) s) *
      deriv (fun s => chartHeight ψ (g i (s, 0))) s

/-- The sign of a vertical point of a band germ, in a fibre chart: minus the sign of the vertical
component of the transverse derivative times the sign of the derivative of the twist function.
A right-handed and a left-handed half twist of a band have opposite signs. -/
def twistSign (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) {n : ℕ} (g : Fin n → ℝ × ℝ → M) (i : Fin n) (s : ℝ) : ℤ :=
  -(SignType.sign (twistLift p e ψ g i s) : ℤ) * (SignType.sign (deriv (twistDet p e g i) s) : ℤ)

/-- The band germ `g` is vertical at the parameter `s` of its `i`-th core. -/
def IsVerticalAt (o : Manifold.Orientation I M) (p : M → F) {n : ℕ} (g : Fin n → ℝ × ℝ → M)
    (i : Fin n) (s : ℝ) : Prop :=
  ∃ e ψ, IsFibreChart o p e ψ ∧ p (g i (s, 0)) ∈ e.source ∧ twistDet p e g i s = 0

/-- The band germ `g` is **regular**: it is a band germ, the shadows of its cores are regular,
and its vertical points are simple zeros of the twist function in every fibre chart. -/
def IsRegularGerm (o : Manifold.Orientation I M) (p : M → F) {n : ℕ}
    (g : Fin n → ℝ × ℝ → M) : Prop :=
  IsBandGerm I g ∧ IsRegularOver o p (fun i s => g i (s, 0)) Set.univ ∧
  ∀ e ψ, IsFibreChart o p e ψ → ∀ i s, p (g i (s, 0)) ∈ e.source → twistDet p e g i s = 0 →
    deriv (twistDet p e g i) s ≠ 0

/-- The band germ `g` is regular over the subset `W` of the surface: the shadows of its cores are
regular over `W`, and its vertical points over `W` are simple zeros of the twist function. -/
def IsRegularGermOver (o : Manifold.Orientation I M) (p : M → F) {n : ℕ}
    (g : Fin n → ℝ × ℝ → M) (W : Set F) : Prop :=
  IsRegularOver o p (fun i s => g i (s, 0)) W ∧
  ∀ e ψ, IsFibreChart o p e ψ → ∀ i s, p (g i (s, 0)) ∈ W → p (g i (s, 0)) ∈ e.source →
    twistDet p e g i s = 0 → deriv (twistDet p e g i) s ≠ 0

/-- The integer `h` is the **half-twist number** of the band germ `g`: the sum of the signs of
its vertical points, one for each vertical point with parameter in `[0, 1)`, the sign being
computed in any fibre chart. -/
def IsHalfTwistNumber (o : Manifold.Orientation I M) (p : M → F) {n : ℕ}
    (g : Fin n → ℝ × ℝ → M) (h : ℤ) : Prop :=
  ∃ (V : Finset (Fin n × ℝ)) (σ : Fin n × ℝ → ℤ),
    (∀ x, x ∈ V ↔ x.2 ∈ Set.Ico (0 : ℝ) 1 ∧ IsVerticalAt o p g x.1 x.2) ∧
    (∀ x ∈ V, ∀ e ψ, IsFibreChart o p e ψ → p (g x.1 (x.2, 0)) ∈ e.source →
      σ x = twistSign p e ψ g x.1 x.2) ∧
    h = ∑ x ∈ V, σ x

variable (R : Type*) [CommRing R] (A : Rˣ) (T : Set F → Prop)

/-- The element `x` of the diagram module is the **value** of the band germ `g`: the class of a
shadow diagram of its cores times `(-A³)` to the power half the half-twist number, rounded
down.  The half-twist number is the total over all components: the three links of a skein triple
have the same vertical points, but not the same components, and the rounding is harmless since
the parity of the total does not change along an isotopy. -/
def IsValue (o : Manifold.Orientation I M) (p : M → F) {n : ℕ} (g : Fin n → ℝ × ℝ → M)
    (x : LoopSkein T R A (∅ : Set F)) : Prop :=
  ∃ (D : SurfaceDiagram (∅ : Set F)) (h : ℤ), IsShadowDiagram o p (fun i s => g i (s, 0)) D ∧
    IsHalfTwistNumber o p g h ∧
    x = (((-(A ^ 3)) ^ (h / 2) : Rˣ) : R) • LoopSkein.mk T R A D

/-- The maps `G u`, `0 ≤ u ≤ 1`, form a smooth family of band germs. -/
def IsGermFamily (I : ModelWithCorners ℝ E H) {n : ℕ} (G : ℝ → Fin n → ℝ × ℝ → M) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 i q.2) ∧
  ∀ u ∈ Set.Icc (0 : ℝ) 1, IsBandGerm I (G u)

/-- The band germs `g` and `g'` are framings of the same unparametrised curves with the same
tangent planes: up to a bijection of the components and a change of the parameter of each core,
in either direction, they have the same cores and the same tangent planes along them. -/
def SameFraming (I : ModelWithCorners ℝ E H) {n n' : ℕ} (g : Fin n → ℝ × ℝ → M)
    (g' : Fin n' → ℝ × ℝ → M) : Prop :=
  ∃ (σ : Fin n ≃ Fin n') (ρ : Fin n → ℝ → ℝ), ∀ i, ContDiff ℝ ∞ (ρ i) ∧
    (∀ s, deriv (ρ i) s ≠ 0) ∧
    ((∀ s, ρ i (s + 1) = ρ i s + 1) ∨ ∀ s, ρ i (s + 1) = ρ i s - 1) ∧
    ∀ s, g' (σ i) (ρ i s, 0) = g i (s, 0) ∧
      LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g' (σ i)) (ρ i s, 0)).toLinearMap =
        LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0)).toLinearMap

/-- The framed link `L` **reaches** the band germ `g`: `L` is swept out by a family of bands
which is joined to `g` by a smooth family of band germs. -/
def Reaches (I : ModelWithCorners ℝ E H) {n : ℕ} (L : FramedLink I M)
    (g : Fin n → ℝ × ℝ → M) : Prop :=
  ∃ G : ℝ → Fin n → ℝ × ℝ → M, IsGermFamily I G ∧ IsBandFamily I (G 0) ∧
    (L : Set M) = bandSet (G 0) ∧ G 1 = g

end Skein.Fibred
