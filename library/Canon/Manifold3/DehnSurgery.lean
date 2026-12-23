/-
Dehn surgery on a link in a 3-manifold, as a relation between topological spaces.
-/
import Canon.Manifold3.DehnFilling
import Canon.Knot.Tube

/-!
# Dehn surgery

Let `T : Knot.Tube L` be a tubular neighbourhood of a link `L` in a 3-manifold `M`. On the `i`-th
boundary torus of `T` there are the meridian `θ ↦ T i (0, e^{iθ})` and the parallel
`t ↦ T i (t, 1)` of the `i`-th component.

* `Manifold3.IsDehnSurgery T p q W`: the space `W` is obtained from `M` by removing the open
  tubular neighbourhood and gluing solid tori back, the `i`-th one so that its meridian is glued
  onto the curve that runs `p i` times along the meridian and `q i` times along the parallel.

For `p i = 0`, `q i = 1` this is the surgery on the link framed by the parallels of the tube.
-/

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) M n}

/-- The closed curve `e^{iθ} ↦ T i (q θ, e^{i p θ})` on the `i`-th boundary torus of a tube `T`:
it runs `p` times along the meridian and `q` times along the parallel of the `i`-th component.
The angle `θ` of a point of the circle is taken in `(-π, π]`; by the periodicity of the tube the
choice does not matter. -/
noncomputable def tubeCurve (T : Knot.Tube L) (i : Fin n) (p q : ℤ) (u : Circle) : M :=
  T i (q * Complex.arg (u : ℂ), ((u ^ p : Circle) : ℂ))

/-- `IsDehnSurgery T p q W` says that the space `W` is obtained from the 3-manifold `M` by Dehn
surgery on the link `L` with coefficients `p i / q i`, measured in the tubular neighbourhood `T`
of `L`: `W` is a Dehn filling (`IsDehnFilling`) of the exterior of `L`, along the boundary tori
of `T`, with the slopes given by the curves `e^{iθ} ↦ T i (q i θ, e^{i p i θ})`. So the meridian
of the `i`-th new solid torus is glued onto a curve of class `p i • μ + q i • λ`, where `μ` is the
meridian and `λ` is the parallel of the `i`-th component in the tube `T`.

The relation fails unless `p i` and `q i` are coprime, and unless the exterior of `L` is a
topological 3-manifold, which it is when `M` is Hausdorff and second countable. For such `M` the
coefficient `1/0` gives back `M`, and `0/1` is the surgery on the link framed by the parallels of
the tube.

See more: kegel-legendrian-knot-complement p.4 ; kegel-legendrian-knot-complement p.5
Convention: the coefficient `p/q` stands for `p` meridians plus `q` parallels of the given tube; it is the usual coefficient of a knot in the 3-sphere when the tube preserves orientation and its parallel is null-homologous in the knot complement; if `p i`, `q i` are not coprime, no space is a surgery. -/
def IsDehnSurgery (T : Knot.Tube L) (p q : Fin n → ℤ) (W : Type*) [TopologicalSpace W] : Prop :=
  ∃ c : Fin n → Circle → T.exterior,
    (∀ i u, (c i u : M) = tubeCurve T i (p i) (q i) u) ∧
      IsDehnFilling T.exterior (fun i => Subtype.val ⁻¹' T.boundaryTorus i) c W

/-- `IsDehnSurgeryVia T p q j g` says that the maps `j`, of the exterior of the link, and `g i`,
of solid tori `D² × S¹`, into the space `W` exhibit `W` as the result of the Dehn surgery on the
link with coefficients `p i / q i`, measured in the tube `T`: they are gluing maps
(`IsDehnFillingGluing`) for the filling of the exterior along the boundary tori of `T`, with the
slopes given by the curves `e^{iθ} ↦ T i (q i θ, e^{i p i θ})`. The image of `g i` is the `i`-th
new solid torus, and `g i (D² × {1})` is a meridian disc of it. -/
def IsDehnSurgeryVia (T : Knot.Tube L) (p q : Fin n → ℤ) {W : Type*} [TopologicalSpace W]
    (j : T.exterior → W) (g : Fin n → Metric.closedBall (0 : ℂ) 1 × Circle → W) : Prop :=
  ∃ c : Fin n → Circle → T.exterior,
    (∀ i u, (c i u : M) = tubeCurve T i (p i) (q i) u) ∧
      IsDehnFillingGluing j g (fun i => Subtype.val ⁻¹' T.boundaryTorus i) c

end Manifold3
