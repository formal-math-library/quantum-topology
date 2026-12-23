/-
Relative band germs over a surface: collared ends, shadows with arcs, values.
-/
import Canon.Lemmas.Skein.Fibred.ShadowOver
import Canon.Skein.Relative

/-!
# Relative band germs of a fibred three-manifold

Let `p : W → F` be a fibred map from an oriented three-manifold to a surface with boundary, with a
section `s`, as for an `I`-bundle and its zero section.  A relative framed link of `W` has bands
which are annuli and bands which are rectangles ending on framed points of the boundary.  This
file sets up what is needed to read such a link on the surface: the standard position of the
framed points and of the ends of the rectangles, systems of curves some of which are closed and
some of which are arcs, their regular shadows, shadow diagrams with arcs ending on the boundary
of `F`, half-twist numbers and values in the module of link diagrams of a marked surface.

A system of curves is a family `g x : ℝ × ℝ → W` of maps of the strip, `x : Fin N`, together with
a flag `per x` which says whether the curve `s ↦ g x (s, 0)` is closed, of period `1`, or an arc
with the parameters `0 ≤ s ≤ 1`.  The closed case of every notion is the notion of
`Skein.Fibred` with the same name without `On`.

## Main definitions

* `Skein.RelFibred.collarBand`, `Skein.RelFibred.IsStandardEnds`: the flat band in the section
  over a half-plane chart of the surface, and framed points which are the ends of such bands.
* `Skein.RelFibred.IsRelBandGerm`, `Skein.RelFibred.IsRelGermFamily`: closed band germs together
  with germs of rectangles which near their two ends are collar bands; smooth families of them.
* `Skein.RelFibred.relGerm`, `Skein.RelFibred.relPer`: the closed germs and the rectangles as one
  system of curves.
* `Skein.RelFibred.window`, `Skein.RelFibred.SameParam`: the parameters of a curve, and when two
  parameters name the same point.
* `Skein.RelFibred.IsRegularOverOn`, `Skein.RelFibred.IsRegularGermOn`,
  `Skein.RelFibred.IsShadowDiagramOn`, `Skein.RelFibred.IsHalfTwistNumberOn`,
  `Skein.RelFibred.IsValueOn`, `Skein.RelFibred.IsLocalFamilyOn`: regular shadows, shadow
  diagrams, half-twist numbers, values and families moving over a disc, for systems of closed
  curves and arcs.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ### Standard ends -/

/-- The point of the closed half-plane with the coordinates `(max x 0, y)`. -/
def halfPoint (x y : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[max x 0, y], by simp⟩

/-- The **collar band** of the section `s` over the half-plane chart `χ` of the surface: the
point of parameter `(σ, t)` is the point of the section over the point of the surface with the
coordinates `(σ, t)`.  For `σ = 0` it runs along the boundary of the surface, and the curves
`σ ↦ collarBand s χ (σ, t)` leave the boundary transversally. -/
def collarBand (s : F → W) (χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (q : ℝ × ℝ) : W :=
  s (χ.symm (halfPoint q.1 q.2))

/-- The framed points `ξ i` are in **standard position** with respect to the section `s` and the
half-plane charts `χ i` of the surface: the charts are smooth, their images contain the half
disc of radius `2`, their domains are pairwise disjoint, and the framed point `ξ i` is the edge
of the collar band of `χ i`, that is `ξ i t` lies in the section over the boundary point with
the coordinates `(0, t)`. -/
structure IsStandardEnds (s : F → W) {k : ℕ} (ξ : Fin k → ℝ → W)
    (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) : Prop where
  /-- The charts are smooth. -/
  isSmoothChart : ∀ i, IsSmoothChart (𝓡∂ 2) (χ i)
  /-- The images of the charts contain the half disc of radius `2`. -/
  ball_subset : ∀ i, {z : EuclideanHalfSpace 2 | ‖z.1‖ < 2} ⊆ (χ i).target
  /-- The domains of the charts are pairwise disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (χ i).source (χ j).source
  /-- The framed points are the edges of the collar bands. -/
  apply_eq : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t = collarBand s (χ i) (0, t)

/-- The rectangles `a j` are **collared** of size `δ` at the charts `χ i`: near its end `σ = 0`
each rectangle is a collar band run through against its direction, `a j (σ, t) = κ (σ, -t)`, and
near its end `σ = 1` it is a collar band, `a j (1 - σ, t) = κ' (σ, t)`, for `0 ≤ σ ≤ δ`. -/
def IsCollared (s : F → W) {k : ℕ} (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2))
    (δ : ℝ) {m : ℕ} (a : Fin m → ℝ × ℝ → W) : Prop :=
  0 < δ ∧ δ < 1 / 2 ∧ ∀ j, ∃ i i', ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1,
    a j (σ, t) = collarBand s (χ i) (σ, -t) ∧ a j (1 - σ, t) = collarBand s (χ i') (σ, t)

/-! ### Relative band germs -/

/-- The maps `b i` and `a j` form a **relative band germ** with collars of size `δ` at the charts
`χ i`: the `b i` are germs of bands along closed curves; each `a j` is smooth on the rectangle
`[0, 1] × [-1, 1]` with injective differential along its centre line `σ ↦ a j (σ, 0)`; the
centre lines are embedded arcs, pairwise disjoint and disjoint from the closed curves, with
interior points of `W` for `0 < σ < 1`; the rectangles are collared of size `δ`; and every chart
carries the end of a rectangle.  Away from the centre lines and the collars nothing is asked. -/
structure IsRelBandGerm (I : ModelWithCorners ℝ E H) (s : F → W) {k : ℕ}
    (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (δ : ℝ) {n m : ℕ}
    (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) : Prop where
  /-- The closed components are band germs. -/
  isBandGerm : IsBandGerm I b
  /-- The rectangles are smooth. -/
  contMDiffOn : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (Icc 0 1 ×ˢ Icc (-1) 1)
  /-- The rectangles are immersed along their centre lines. -/
  injective_mfderivWithin : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, Function.Injective
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) (Icc 0 1 ×ˢ Icc (-1) 1) (σ, 0))
  /-- The centre lines of the rectangles are embedded and pairwise disjoint. -/
  core_injective : ∀ j j', ∀ σ ∈ Icc (0 : ℝ) 1, ∀ σ' ∈ Icc (0 : ℝ) 1,
    a j (σ, 0) = a j' (σ', 0) → j = j' ∧ σ = σ'
  /-- The centre lines of the rectangles miss the closed curves. -/
  core_ne : ∀ i j t, ∀ σ ∈ Icc (0 : ℝ) 1, b i (t, 0) ≠ a j (σ, 0)
  /-- The centre lines of the rectangles lie in the interior, except for their ends. -/
  isInteriorPoint : ∀ j, ∀ σ ∈ Ioo (0 : ℝ) 1, I.IsInteriorPoint (a j (σ, 0))
  /-- The rectangles are collared. -/
  isCollared : IsCollared s χ δ a
  /-- Every chart carries the end of a rectangle. -/
  surjective : ∀ i, ∃ j, a j (0, 0) = collarBand s (χ i) (0, 0) ∨
    a j (1, 0) = collarBand s (χ i) (0, 0)

/-- The maps `B u`, `A u`, `0 ≤ u ≤ 1`, form a smooth **family of relative band germs** with
collars of size `δ`: they are jointly smooth in the time and the parameters and for every `u` in
`[0, 1]` they form a relative band germ.  The collars do not move. -/
def IsRelGermFamily (I : ModelWithCorners ℝ E H) (s : F → W) {k : ℕ}
    (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (δ : ℝ) {n m : ℕ}
    (B : ℝ → Fin n → ℝ × ℝ → W) (A : ℝ → Fin m → ℝ × ℝ → W) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => B q.1 i q.2) ∧
  (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => A q.1 j q.2)
    (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))) ∧
  ∀ u ∈ Icc (0 : ℝ) 1, IsRelBandGerm I s χ δ (B u) (A u)

/-! ### Systems of closed curves and arcs -/

/-- The closed germs `b` and the rectangles `a` as one system of maps of the strip, the closed
germs first. -/
def relGerm {n m : ℕ} (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) :
    Fin (n + m) → ℝ × ℝ → W :=
  Fin.addCases b a

/-- The flags of the system `relGerm b a`: the first `n` curves are closed, the others are
arcs. -/
def relPer (n m : ℕ) : Fin (n + m) → Bool :=
  Fin.addCases (fun _ : Fin n => true) (fun _ : Fin m => false)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}

/-- The parameters of a curve of a system: all real numbers for a closed curve, the interval
`[0, 1]` for an arc. -/
def window (per : Fin N → Bool) (x : Fin N) : Set ℝ :=
  if per x then univ else Icc 0 1

/-- The parameters of a curve of a system which are counted once: the interval `[0, 1)` for a
closed curve, the interval `[0, 1]` for an arc. -/
def countWindow (per : Fin N → Bool) (x : Fin N) : Set ℝ :=
  if per x then Ico 0 1 else Icc 0 1

/-- The parameters `s` of the curve `x` and `s'` of the curve `y` of a system name the same
point: the curves are the same and the parameters are equal or, on a closed curve, differ by an
integer. -/
def SameParam (per : Fin N → Bool) (x y : Fin N) (s s' : ℝ) : Prop :=
  x = y ∧ (s' = s ∨ (per x = true ∧ ∃ k : ℤ, s' = s + k))

/-- Over the subset `Q` of `F` the shadows of the curves `c x`, closed or arcs according to the
flags `per`, are **regular**: read in the base chart of any fibre chart, at the parameters whose
shadow lies in `Q` the shadow has nonzero velocity; where two different parameter points have
the same shadow the two velocities are linearly independent; and no three different parameter
points have the same shadow. -/
def IsRegularOverOn (o : Manifold.Orientation I M) (p : M → F) (c : Fin N → ℝ → M)
    (per : Fin N → Bool) (Q : Set F) : Prop :=
  (∀ e ψ, IsFibreChart o p e ψ → ∀ x, ∀ s ∈ window per x, p (c x s) ∈ Q → p (c x s) ∈ e.source →
    deriv (fun s => e (p (c x s))) s ≠ 0) ∧
  (∀ e ψ, IsFibreChart o p e ψ → ∀ x y, ∀ s ∈ window per x, ∀ s' ∈ window per y,
    p (c x s) ∈ Q → p (c x s) ∈ e.source → p (c x s) = p (c y s') → ¬ SameParam per x y s s' →
    LinearIndependent ℝ ![deriv (fun s => e (p (c x s))) s, deriv (fun s => e (p (c y s))) s']) ∧
  ∀ x y z, ∀ s ∈ window per x, ∀ s' ∈ window per y, ∀ s'' ∈ window per z, p (c x s) ∈ Q →
    p (c x s) = p (c y s') → p (c y s') = p (c z s'') →
    SameParam per x y s s' ∨ SameParam per y z s' s'' ∨ SameParam per x z s s''

/-- The system of germs `g`, closed or arcs according to the flags `per`, is **regular**: the
shadows of its centre lines are regular, and its vertical points are simple zeros of the twist
function in every fibre chart. -/
def IsRegularGermOn (o : Manifold.Orientation I M) (p : M → F) (g : Fin N → ℝ × ℝ → M)
    (per : Fin N → Bool) : Prop :=
  IsRegularOverOn o p (fun x s => g x (s, 0)) per univ ∧
  ∀ e ψ, IsFibreChart o p e ψ → ∀ x, ∀ s ∈ window per x, p (g x (s, 0)) ∈ e.source →
    twistDet p e g x s = 0 → deriv (twistDet p e g x) s ≠ 0

/-- The link diagram `D` on the marked surface `(F, B)` is a **shadow diagram** of the curves
`c x`, closed or arcs according to the flags `per`: its curves are the shadows of the `c x`, the
arcs ending where the shadows of the arcs end, and at every crossing the marked pair of opposite
corners is the pair swept counterclockwise from the upper branch to the lower branch, in any
fibre chart. -/
def IsShadowDiagramOn (o : Manifold.Orientation I M) (p : M → F) (c : Fin N → ℝ → M)
    (per : Fin N → Bool) {B : Set F} (D : SurfaceDiagram B) : Prop :=
  D.carrier = {y | ∃ x, ∃ s ∈ window per x, p (c x s) = y} ∧
  ∀ e ψ, IsFibreChart o p e ψ → ∀ x y, ∀ s ∈ window per x, ∀ s' ∈ window per y,
    p (c x s) = p (c y s') → p (c x s) ∈ e.source → ¬ SameParam per x y s s' →
    chartHeight ψ (c y s') < chartHeight ψ (c x s) →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
      D.mark (p (c x s)) = ((fun q => q ∈ cornerSet e (fun t => e (p (c x t)))
        (fun t => e (p (c y t))) s s' η : F → Prop) : Filter.Germ (𝓝 (p (c x s))) Prop)

/-- The integer `h` is the **half-twist number** of the system of germs `g`, closed or arcs
according to the flags `per`: the sum of the signs of its vertical points, each counted once. -/
def IsHalfTwistNumberOn (o : Manifold.Orientation I M) (p : M → F) (g : Fin N → ℝ × ℝ → M)
    (per : Fin N → Bool) (h : ℤ) : Prop :=
  ∃ (V : Finset (Fin N × ℝ)) (σ : Fin N × ℝ → ℤ),
    (∀ x, x ∈ V ↔ x.2 ∈ countWindow per x.1 ∧ IsVerticalAt o p g x.1 x.2) ∧
    (∀ x ∈ V, ∀ e ψ, IsFibreChart o p e ψ → p (g x.1 (x.2, 0)) ∈ e.source →
      σ x = twistSign p e ψ g x.1 x.2) ∧
    h = ∑ x ∈ V, σ x

/-- The element `x` of the module of link diagrams of the marked surface `(F, B)` is the
**value** of the system of germs `g`, closed or arcs according to the flags `per`: the class of
a shadow diagram of its centre lines times `-A³` to the power half the half-twist number,
rounded down. -/
def IsValueOn (R : Type*) [CommRing R] (A : Rˣ) (T : Set F → Prop)
    (o : Manifold.Orientation I M) (p : M → F) (g : Fin N → ℝ × ℝ → M) (per : Fin N → Bool)
    {B : Set F} (x : LoopSkein T R A B) : Prop :=
  ∃ (D : SurfaceDiagram B) (h : ℤ), IsShadowDiagramOn o p (fun x s => g x (s, 0)) per D ∧
    IsHalfTwistNumberOn o p g per h ∧
    x = (((-(A ^ 3)) ^ (h / 2) : Rˣ) : R) • LoopSkein.mk T R A D

/-- The family `G u`, `0 ≤ u ≤ 1`, of systems of germs, closed or arcs according to the flags
`per`, **moves only over the disc of radius `r`** of the chart `e` of the base: every parameter
of a centre line either is stationary, as a germ along the centre line, or has its point over
the closed disc of radius `r` about the origin of the chart at all times. -/
def IsLocalFamilyOn (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (r : ℝ)
    (G : ℝ → Fin N → ℝ × ℝ → M) (per : Fin N → Bool) : Prop :=
  ∀ x, ∀ s ∈ window per x,
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ t in 𝓝 (0 : ℝ), G u x (s, t) = G 0 x (s, t)) ∨
    ∀ u ∈ Icc (0 : ℝ) 1, p (G u x (s, 0)) ∈ e.symm '' Metric.closedBall 0 r

end Skein.RelFibred
