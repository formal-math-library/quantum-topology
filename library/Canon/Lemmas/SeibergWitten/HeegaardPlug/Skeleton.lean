/-
The lines of a three-manifold with a Heegaard diagram, before they fit an area form.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Basic

/-!
# The skeleton of a plug

A three-manifold with a Heegaard surface `S` has a function, the time, with one minimum, one maximum
and one saddle for each circle of the diagram. Its lines are those of a field without zeros away
from these points; each point of `S` lies on one line. Near a saddle the lines are hyperbolas.

For the plug of the diagram the lines have to be those of a closed two-form. Near a saddle the lines
are bent for this purpose: a point at the distance `r` from the axis and at the height `y` is on the
line `r y = const` of the field, and on the line `r ^ 2 y = const` of the two-form.

The three-sphere has such a function, too, without saddles. Its lines about two antipodal points of
the two-sphere are given by formulas.

## Main definitions

* `SeibergWitten.HeegaardPlug.LowerSide`: the lines below the surface.
* `SeibergWitten.HeegaardPlug.Skeleton`: the function and its lines.
* `SeibergWitten.HeegaardPlug.Band`: the bent lines below the surface and their one-form.
* `SeibergWitten.HeegaardPlug.sphereTime`, `boxPoint`, `tubePoint`: the three-sphere.
-/

open Complex Filter HeegaardFloer Manifold Metric Module Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The annulus in which the neighbourhoods of the circles are read. -/
def circleDomain : Set ℂ := {ζ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < 1 / 4}

/-- The cylinder in which the neighbourhoods of the saddles are read. -/
def saddleDomain : Set (ℂ × ℝ) := {q | ‖q.1‖ < 1 / 4 ∧ q.2 ^ 2 < 1 / 2}

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}

/-- The lines of a function `time` on a three-manifold below a surface `S`. They begin at one point,
those of the circles `a i` at saddles at the time one. The line of the point `(w, y)` near a saddle
meets the surface near the circle, at the angle of `w` and at the distance `‖w‖ * y`. -/
structure LowerSide (time : M → ℝ) (line : OpenPartialHomeomorph (S × ℝ) M)
    (a : Fin g → Circle → S) where
  /-- The part below the time one. -/
  cap : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M
  /-- Coordinates at the saddles. -/
  saddle : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M
  /-- Coordinates at the circles. -/
  annulus : Fin g → OpenPartialHomeomorph ℂ S
  isSmoothChart_cap : IsSmoothChart (𝓡 3) (𝓡 3) cap
  cap_source : cap.source = ball 0 √2
  cap_target : cap.target = {x | time x < 1}
  time_cap (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ cap.source) : time (cap x) = ‖x‖ ^ 2 - 1
  exists_ray (p : S) (hp : ∀ i, p ∉ range (a i)) : ∃ n : EuclideanSpace ℝ (Fin 3), ‖n‖ = 1 ∧
    ∀ t ∈ Ioo (-1 : ℝ) 1, line (p, t) = cap (√(t + 1) • n)
  isSmoothChart_saddle (i : Fin g) : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (saddle i)
  saddle_source (i : Fin g) : (saddle i).source = saddleDomain
  time_saddle (i : Fin g) (q : ℂ × ℝ) (hq : q ∈ saddleDomain) :
    time (saddle i q) = 1 + ‖q.1‖ ^ 2 - q.2 ^ 2
  isSmoothChart_annulus (i : Fin g) : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (annulus i)
  annulus_source (i : Fin g) : (annulus i).source = circleDomain
  image_annulus (i : Fin g) : annulus i '' sphere 0 1 = range (a i)
  det_annulus (i : Fin g) (ζ : ℂ) (hζ : ζ ∈ circleDomain) :
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (annulus i) ζ).det < 0
  disjoint_annulus : Pairwise fun i j => Disjoint (annulus i).target (annulus j).target
  saddle_eq (i : Fin g) (q : ℂ × ℝ) (hq : q ∈ saddleDomain) (h0 : q.1 ≠ 0) :
    saddle i q =
      line (annulus i (Real.exp (‖q.1‖ * q.2) • (q.1 / ‖q.1‖)), 1 + ‖q.1‖ ^ 2 - q.2 ^ 2)
  exists_saddle_eq (x : M) (hx : time x ∈ Ioo (1 / 2) 2) (hx' : x ∉ line.target) :
    ∃ i, ∃ y : ℝ, y ^ 2 < 1 / 2 ∧ saddle i (0, y) = x

/-- A positive frame of the surface and the direction of the lines are a positive frame. -/
def IsPositiveLine (o : Manifold.Orientation (𝓡 3) M) (line : OpenPartialHomeomorph (S × ℝ) M) :
    Prop :=
  ∀ q ∈ line.source, ∀ v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (line q)),
    (∀ k, v k = mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line q
      (![((1 : ℂ), (0 : ℝ)), (I, 0), (0, 1)] k)) →
    (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (line q)

/-- Reversal of the time. -/
def reverseTime : OpenPartialHomeomorph (S × ℝ) (S × ℝ) :=
  ((Homeomorph.refl S).prodCongr (Homeomorph.subLeft 3)).toOpenPartialHomeomorph

/-- A function on a three-manifold with its lines through the Heegaard surface `ι` of a diagram with
the lower circles `a` and the upper circles `b`. -/
structure Skeleton (o : Manifold.Orientation (𝓡 3) M) (ι : S → M) (a b : Fin g → Circle → S) where
  /-- The function. -/
  time : M → ℝ
  /-- The lines. -/
  line : OpenPartialHomeomorph (S × ℝ) M
  contMDiff_time : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ time
  isSmoothChart_line : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line
  line_source : line.source = pageDomain a b ∅ (-1) 4
  line_apply (p : S) : line (p, 3 / 2) = ι p
  time_line (q : S × ℝ) (hq : q ∈ line.source) : time (line q) = q.2
  isPositiveLine : IsPositiveLine o line
  /-- The part below. -/
  lower : LowerSide time line a
  /-- The part above, turned round. -/
  upper : LowerSide (fun x => 3 - time x) (reverseTime.trans line) b

/-- The lines below the surface after a change near the circles `a i`, in the open set `N`, such
that they are the lines of a one-form which is `μ` on the surface. -/
structure Band (o : Manifold.Orientation (𝓡 3) M) (time : M → ℝ)
    (line : OpenPartialHomeomorph (S × ℝ) M) (a : Fin g → Circle → S) (N D : Set S)
    (μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ) where
  /-- The change of the lines. -/
  bend : OpenPartialHomeomorph (S × ℝ) (S × ℝ)
  /-- The one-form. -/
  form : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ
  /-- Coordinates at the saddles. -/
  saddle : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M
  isSmoothChart_bend :
    IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) bend
  bend_source : bend.source = {q ∈ line.source | 1 / 2 < q.2}
  bend_target : bend.target = {q ∈ line.source | 1 / 2 < q.2}
  bend_snd (q : S × ℝ) (hq : q ∈ bend.source) : (bend q).2 = q.2
  bend_eq (q : S × ℝ) (hq : q ∈ bend.source) (h : q.1 ∉ N ∨ 5 / 4 ≤ q.2) : bend q = q
  bend_circle (i : Fin g) (q : S × ℝ) (hq : q ∈ bend.source) (hi : q.1 ∈ range (a i)) : bend q = q
  contDiff_form (x : M) (hx : time x ∈ Ioo (1 / 2) 2) :
    ContDiffWithinAt ℝ ∞ (formInChartB (𝓡 3) x form) (range (𝓡 3)) (extChartAt (𝓡 3) x x)
  form_line (q : S × ℝ) (hq : q ∈ bend.source) (h : q.1 ∉ N ∨ 11 / 8 ≤ q.2) :
    pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) line form q =
      pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) Prod.fst μ q
  extDeriv_line (q : S × ℝ) (hq : q ∈ bend.source) :
    pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (bend.trans line) (extDeriv (𝓡 3) form) q =
      pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) Prod.fst (extDeriv 𝓘(ℝ, ℂ) μ) q
  isSmoothChart_saddle (i : Fin g) : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (saddle i)
  saddle_source (i : Fin g) : 0 ∈ (saddle i).source
  time_saddle (i : Fin g) (q : ℂ × ℝ) (hq : q ∈ (saddle i).source) :
    time (saddle i q) = 1 + ‖q.1‖ ^ 2 - q.2 ^ 2
  form_saddle (i : Fin g) (q : ℂ × ℝ) (hq : q ∈ (saddle i).source) (v : ℂ × ℝ) :
    form (saddle i q) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (saddle i) q v) =
      -(q.2 * (conj q.1 * v.1).im)
  tendsto_saddle (i : Fin g) (p : S) :
    Tendsto (fun t => line (bend (p, t))) (𝓝[>] 1) (𝓝 (saddle i 0)) ↔ p ∈ range (a i)
  pos (x : M) (hx : time x ∈ Ioo (1 / 2) 2) (hl : ∀ i, x ≠ saddle i 0)
    (hD : ∀ q ∈ line.source, q.1 ∈ D → line q ≠ x)
    (v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (hv : (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    0 < ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time x (v k)) *
      extDeriv (𝓡 3) form x ![v (k + 1), v (k + 2)]

/-- The time of the three-sphere. -/
def sphereTime (x : EuclideanSpace ℝ (Fin 4)) : ℝ := 3 / 2 - 5 / 2 * x 0

/-- The lines of the three-sphere about that of a point. -/
def boxPoint (q : ℂ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let r := 2 / 5 * √((q.2 + 1) * (4 - q.2)) / (1 + ‖q.1‖ ^ 2)
  !₂[(3 - 2 * q.2) / 5, r * (2 * q.1.re), r * (2 * q.1.im), r * (1 - ‖q.1‖ ^ 2)]

/-- The lines of the three-sphere about that of the antipodal point. -/
def tubePoint (q : ℂ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let r := 2 / 5 * √((q.2 + 1) * (4 - q.2)) / (1 + ‖q.1‖ ^ 2)
  !₂[(3 - 2 * q.2) / 5, r * (2 * q.1.re), -(r * (2 * q.1.im)), r * (‖q.1‖ ^ 2 - 1)]

end SeibergWitten.HeegaardPlug
