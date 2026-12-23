import Canon.Other.Proofs.Knot.Surface.Realisation
import Canon.Other.Proofs.Lemmas.Analysis.PartialDeriv

/-!
# Moving links over a surface

An interval bundle over a surface is read in positively oriented coordinates: over a small open
set of the surface a plane chart and a height with values in `(-1, 1)`, heights over two sets
differing only in sign. A moving link is a smooth family of embedded closed curves over interior
points of the surface. Its projection is in general position at a time when it is immersed with
transversal double points only, and it then draws a marked diagram; the three events through
which this fails are a cusp, a tangency and a triple point.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- The plane coordinates near `b` on a surface. -/
def surfaceCoord (I : ModelWithCorners ℝ E H) (L : E ≃L[ℝ] ℝ × ℝ) (b : F) (x : F) : ℝ × ℝ :=
  L (extChartAt I b x)

variable (I J) in
/-- Positively oriented coordinates of an oriented interval bundle `p : M → F`: over an open set
round each point of the surface the plane chart there and a height with values in `(-1, 1)`, any
two of these heights being equal or opposite at each common point. -/
structure FibreAtlas [IsManifold J 1 M] (hM : Module.finrank ℝ E' = 3)
    (o : ManifoldOrientation J M) (p : M → F) where
  /-- The identification of the model of the surface with the plane. -/
  model : E ≃L[ℝ] ℝ × ℝ
  /-- The open set round a point. -/
  base : F → Set F
  /-- The height over the open set round a point. -/
  height : F → M → ℝ
  /-- The point over a point of the open set at a given height. -/
  point : F → F → ℝ → M
  contMDiff_proj : ContMDiff J I ∞ p
  isOpen_base : ∀ b, IsOpen (base b)
  mem_base : ∀ b, b ∈ base b
  base_subset : ∀ b, base b ⊆ (extChartAt I b).source
  height_mem : ∀ b y, p y ∈ base b → height b y ∈ Ioo (-1 : ℝ) 1
  proj_point : ∀ b, ∀ x ∈ base b, ∀ h ∈ Ioo (-1 : ℝ) 1, p (point b x h) = x
  height_point : ∀ b, ∀ x ∈ base b, ∀ h ∈ Ioo (-1 : ℝ) 1, height b (point b x h) = h
  point_height : ∀ b y, p y ∈ base b → point b (p y) (height b y) = y
  contMDiffOn_height : ∀ b, ContMDiffOn J 𝓘(ℝ) ∞ (height b) (p ⁻¹' base b)
  contMDiffOn_point : ∀ b, ContMDiffOn (I.prod 𝓘(ℝ)) J ∞ (fun z : F × ℝ => point b z.1 z.2)
    (base b ×ˢ Ioo (-1 : ℝ) 1)
  height_compat : ∀ b b' y, p y ∈ base b → p y ∈ base b' →
    height b' y = height b y ∨ height b' y = -height b y
  /-- The plane coordinates followed by the height are positively oriented. -/
  positive : ∀ b y, p y ∈ base b → ∀ za zb zc : E', differential J I p y zc = 0 →
    (IsPositiveFrame (o.orient y) (fun k => ![za, zb, zc] (Fin.cast hM k)) ↔
      0 < Link.planeCross
          (differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I model b) (p y) (differential J I p y za))
          (differential I 𝓘(ℝ, ℝ × ℝ) (surfaceCoord I model b) (p y) (differential J I p y zb)) *
        differential J 𝓘(ℝ) (height b) y zc)

variable [IsManifold J 1 M] {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M}
  {p : M → F}

/-- A smooth family of links over interior points of the surface, for the times in `[0, 1]`. -/
structure SurfaceFamily (A : FibreAtlas I J hM o p) where
  /-- The number of components. -/
  numComponents : ℕ
  /-- Each component, as a function of time and parameter. -/
  curve : Fin numComponents → ℝ × ℝ → M
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (curve i)
  periodic : ∀ i τ t, curve i (τ, t + 1) = curve i (τ, t)
  isInteriorPoint : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i t, I.IsInteriorPoint (p (curve i (τ, t)))
  injective : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i j s t, curve i (τ, s) = curve j (τ, t) →
    i = j ∧ ∃ k : ℤ, t = s + k
  immersed : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i t, curveVelocity J (fun u => curve i (τ, u)) t ≠ 0

namespace SurfaceFamily

variable {A : FibreAtlas I J hM o p} (G : SurfaceFamily A)

/-- The projection of a component to the surface. -/
def shadow (i : Fin G.numComponents) (z : ℝ × ℝ) : F := p (G.curve i z)

/-- The plane coordinates near `b` of the projection. -/
def plane (b : F) (i : Fin G.numComponents) (z : ℝ × ℝ) : ℝ × ℝ :=
  surfaceCoord I A.model b (G.shadow i z)

/-- The height near `b` of a component. -/
def height (b : F) (i : Fin G.numComponents) (z : ℝ × ℝ) : ℝ := A.height b (G.curve i z)

/-- The velocity of the projection at a parameter. -/
def velocity (τ : ℝ) (a : Fin G.numComponents × ℝ) : E :=
  curveVelocity I (fun u => G.shadow a.1 (τ, u)) a.2

/-- Two distinct parameters lie over one point of the surface. -/
def IsMeeting (τ : ℝ) (a b : Fin G.numComponents × ℝ) : Prop :=
  G.shadow a.1 (τ, a.2) = G.shadow b.1 (τ, b.2) ∧ ¬SameParam a b

/-- No point of the surface lies under three parameters. -/
def HasNoTriple (τ : ℝ) : Prop :=
  ∀ a b c : Fin G.numComponents × ℝ, G.IsMeeting τ a b → G.IsMeeting τ a c → SameParam b c

/-- The projection is immersed and has transversal double points only. -/
structure IsGenericAt (τ : ℝ) : Prop where
  immersed : ∀ a, G.velocity τ a ≠ 0
  transverse : ∀ a b, G.IsMeeting τ a b → LinearIndependent ℝ ![G.velocity τ a, G.velocity τ b]
  noTriple : G.HasNoTriple τ

/-- In the coordinates at the point under the branch `a` the corner swept from the velocity of
`a` to that of `b` is a positive one exactly when `a` is the higher branch. -/
def IsMarkedAt (τ : ℝ) (a b : Fin G.numComponents × ℝ) : Prop :=
  G.IsMeeting τ a b ∧
    0 < Link.planeCross (partialParam (G.plane (G.shadow a.1 (τ, a.2)) a.1) (τ, a.2))
        (partialParam (G.plane (G.shadow a.1 (τ, a.2)) b.1) (τ, b.2)) *
      (G.height (G.shadow a.1 (τ, a.2)) a.1 (τ, a.2) -
        G.height (G.shadow a.1 (τ, a.2)) b.1 (τ, b.2))

/-- At time `τ₀` the only defect of the projection is a cusp at `x`, which unfolds with nonzero
speed. -/
structure IsCuspAt (τ₀ : ℝ) (x : Fin G.numComponents × ℝ) : Prop where
  eq_zero : G.velocity τ₀ x = 0
  sameParam : ∀ a, G.velocity τ₀ a = 0 → SameParam x a
  third_ne : Link.planeCross
    (partialParam (partialParam (G.plane (G.shadow x.1 (τ₀, x.2)) x.1)) (τ₀, x.2))
    (partialParam (partialParam (partialParam (G.plane (G.shadow x.1 (τ₀, x.2)) x.1)))
      (τ₀, x.2)) ≠ 0
  speed_ne : Link.planeCross
    (partialParam (partialParam (G.plane (G.shadow x.1 (τ₀, x.2)) x.1)) (τ₀, x.2))
    (partialTime (partialParam (G.plane (G.shadow x.1 (τ₀, x.2)) x.1)) (τ₀, x.2)) ≠ 0
  not_isMeeting : ∀ q, ¬G.IsMeeting τ₀ x q
  transverse : ∀ a b, G.IsMeeting τ₀ a b → LinearIndependent ℝ ![G.velocity τ₀ a, G.velocity τ₀ b]
  noTriple : G.HasNoTriple τ₀

/-- At time `τ₀` the only defect of the projection is a simple tangency of the branches at `a`
and `b`, which separate with nonzero speed. -/
structure IsTangencyAt (τ₀ : ℝ) (a b : Fin G.numComponents × ℝ) : Prop where
  immersed : ∀ c, G.velocity τ₀ c ≠ 0
  isMeeting : G.IsMeeting τ₀ a b
  dependent : ¬LinearIndependent ℝ ![G.velocity τ₀ a, G.velocity τ₀ b]
  sameParam : ∀ c d, G.IsMeeting τ₀ c d →
    ¬LinearIndependent ℝ ![G.velocity τ₀ c, G.velocity τ₀ d] →
      SameParam a c ∧ SameParam b d ∨ SameParam b c ∧ SameParam a d
  curvature_ne : ∀ k : ℝ,
    partialParam (G.plane (G.shadow a.1 (τ₀, a.2)) a.1) (τ₀, a.2) =
        k • partialParam (G.plane (G.shadow a.1 (τ₀, a.2)) b.1) (τ₀, b.2) →
      Link.planeCross (partialParam (G.plane (G.shadow a.1 (τ₀, a.2)) b.1) (τ₀, b.2))
        (partialParam (partialParam (G.plane (G.shadow a.1 (τ₀, a.2)) a.1)) (τ₀, a.2) -
          k ^ 2 • partialParam (partialParam (G.plane (G.shadow a.1 (τ₀, a.2)) b.1))
            (τ₀, b.2)) ≠ 0
  speed_ne : Link.planeCross (partialParam (G.plane (G.shadow a.1 (τ₀, a.2)) b.1) (τ₀, b.2))
    (partialTime (G.plane (G.shadow a.1 (τ₀, a.2)) a.1) (τ₀, a.2) -
      partialTime (G.plane (G.shadow a.1 (τ₀, a.2)) b.1) (τ₀, b.2)) ≠ 0
  noTriple : G.HasNoTriple τ₀

/-- At time `τ₀` the only defect of the projection is a point where three transversal branches
`a`, `b` and `c`, from top to bottom in the coordinates there, meet, and this point does not
persist to first order. -/
structure IsTripleAt (τ₀ : ℝ) (a b c : Fin G.numComponents × ℝ) : Prop where
  immersed : ∀ d, G.velocity τ₀ d ≠ 0
  transverse : ∀ d e, G.IsMeeting τ₀ d e → LinearIndependent ℝ ![G.velocity τ₀ d, G.velocity τ₀ e]
  isMeeting_top_middle : G.IsMeeting τ₀ a b
  isMeeting_top_bottom : G.IsMeeting τ₀ a c
  isMeeting_middle_bottom : G.IsMeeting τ₀ b c
  middle_lt_top : G.height (G.shadow a.1 (τ₀, a.2)) b.1 (τ₀, b.2) <
    G.height (G.shadow a.1 (τ₀, a.2)) a.1 (τ₀, a.2)
  bottom_lt_middle : G.height (G.shadow a.1 (τ₀, a.2)) c.1 (τ₀, c.2) <
    G.height (G.shadow a.1 (τ₀, a.2)) b.1 (τ₀, b.2)
  sameParam : ∀ d e f, G.IsMeeting τ₀ d e → G.IsMeeting τ₀ d f → ¬SameParam e f →
    SameParam a d ∨ SameParam b d ∨ SameParam c d
  sameParam_of_isMeeting : ∀ q, G.IsMeeting τ₀ a q → SameParam b q ∨ SameParam c q
  speed_ne : ¬∃ α β γ : ℝ,
    partialTime (G.plane (G.shadow a.1 (τ₀, a.2)) a.1) (τ₀, a.2) +
        α • partialParam (G.plane (G.shadow a.1 (τ₀, a.2)) a.1) (τ₀, a.2) =
      partialTime (G.plane (G.shadow a.1 (τ₀, a.2)) b.1) (τ₀, b.2) +
        β • partialParam (G.plane (G.shadow a.1 (τ₀, a.2)) b.1) (τ₀, b.2) ∧
    partialTime (G.plane (G.shadow a.1 (τ₀, a.2)) a.1) (τ₀, a.2) +
        α • partialParam (G.plane (G.shadow a.1 (τ₀, a.2)) a.1) (τ₀, a.2) =
      partialTime (G.plane (G.shadow a.1 (τ₀, a.2)) c.1) (τ₀, c.2) +
        γ • partialParam (G.plane (G.shadow a.1 (τ₀, a.2)) c.1) (τ₀, c.2)

/-- Every time is a time of general position or of one of the three events, the latter only
inside the time interval. -/
def IsInGeneralPosition : Prop :=
  ∀ τ ∈ Icc (0 : ℝ) 1, G.IsGenericAt τ ∨ τ ∈ Ioo (0 : ℝ) 1 ∧
    ((∃ x, G.IsCuspAt τ x) ∨ (∃ a b, G.IsTangencyAt τ a b) ∨ ∃ a b c, G.IsTripleAt τ a b c)

end SurfaceFamily

end Canon
