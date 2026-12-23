/-
Good parametrisations of relative framed links over a surface, and cores which are standard at
a crossing.
-/
import Canon.Lemmas.Skein.RelFibred.Collared
import Canon.Lemmas.Skein.Relative.Classes
import Canon.Lemmas.Skein.Relative.IsoNarrow

/-!
# Good parametrisations and the span of the links without crossings

Let `p : W → F` be a fibred map from an oriented three-manifold to a surface with boundary, with
a section `s`, and let the framed points `ξ` be in standard position at the charts `χ i`
(`Skein.RelFibred.IsStandardEnds`).  The spanning part of the basis theorem for the relative
skein module resolves the crossings of the shadows of the centre lines of a relative framed
link one at a time.  This file fixes the vocabulary of that induction.

## Main definitions

* `Skein.RelFibred.shadowCrossings p K`: the points of the surface under two points of `K`.
* `Skein.RelFibred.IsGenericParam o p s ξ χ δ b a`: the parametrisation `(b, a)` of a relative
  framed link is collared of size `δ`, clean over the zone of size `δ`, its centre lines have
  regular shadows, and these have finitely many crossings.
* `Skein.RelFibred.simpleSpan o p s ξ χ R A`: the span of the classes of the relative framed
  links with such a parametrisation whose shadows have no crossing.
* `Skein.RelFibred.IsStandardCoresOn`: a system of closed curves and arcs is standard at a
  crossing in a fibre chart; the form of `Skein.Fibred.IsStandardCores` for systems with arcs.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ### Crossings of shadows -/

/-- The crossings of the shadow of the subset `K` of `W`: the points of the surface which are
the shadow of two different points of `K`. -/
def shadowCrossings (p : W → F) (K : Set W) : Set F :=
  {y | ∃ x ∈ K, ∃ x' ∈ K, x ≠ x' ∧ p x = y ∧ p x' = y}

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [TopologicalSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The shadow of a set has no crossing exactly when the projection is injective on it. -/
theorem shadowCrossings_eq_empty_iff {p : W → F} {K : Set W} :
    shadowCrossings p K = ∅ ↔ InjOn p K := by
  constructor
  · intro h x hx x' hx' hxx
    by_contra hne
    have : p x ∈ shadowCrossings p K := ⟨x, hx, x', hx', hne, rfl, hxx.symm⟩
    rw [h] at this
    exact this
  · intro h
    ext y
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨x, hx, x', hx', hne, h1, h2⟩
    exact hne (h hx hx' (h1.trans h2.symm))

/-! ### Good parametrisations -/

/-- The maps `b i`, `a j` are a **good parametrisation** of size `δ` of a relative framed link
over the surface: they parametrise a relative framed link with the framed points `ξ`, the
rectangles are collared of size `δ` at the charts `χ i`, the centre lines are clean over the
zone of size `δ`, the shadows of the centre lines are regular, and they have finitely many
crossings. -/
structure IsGenericParam [T2Space W] (o : Manifold.Orientation I W) (p : W → F) (s : F → W)
    {k : ℕ} (ξ : Fin k → ℝ → W) (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2))
    (δ : ℝ) {n m : ℕ} (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) : Prop where
  /-- The maps parametrise a relative framed link. -/
  isRelLinkParam : IsRelLinkParam I univ ξ b a
  /-- The rectangles are collared. -/
  isCollared : IsCollared s χ δ a
  /-- Over the zone there are only the collars. -/
  isClean : IsClean p s χ δ b a
  /-- The shadows of the centre lines are regular. -/
  isRegularOverOn : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ
  /-- The shadows of the centre lines have finitely many crossings. -/
  finite : (shadowCrossings p (relCoreSet b a)).Finite

/-- The span, in the relative skein module, of the classes of the relative framed links with a
good parametrisation whose centre lines have shadows without crossings. -/
def simpleSpan [T2Space W] (o : Manifold.Orientation I W) (p : W → F) (s : F → W) {k : ℕ}
    (ξ : Fin k → ℝ → W) (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2))
    (R : Type*) [CommRing R] (A : Rˣ) : Submodule R (Directed.RelSkeinModule o univ ξ R A) :=
  Submodule.span R {x | ∃ (δ : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
    IsGenericParam o p s ξ χ δ b a ∧ shadowCrossings p (relCoreSet b a) = ∅ ∧
    x = Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a)}

/-! ### Cores which are standard at a crossing -/

/-- The system of curves `c`, closed or arcs according to the flags `per`, is **standard at a
crossing** in the fibre chart `φ` over the chart `e` of the base: the curve `c x₁`, run through
from the parameter `t₁` with speed `c₁`, is the upper strand `x ↦ φ (x, 0, hill x)` of the
standard crossing for `-4 ≤ x ≤ 4`; the curve `c x₂`, from `t₂` with speed `c₂`, is the lower
strand `y ↦ φ (0, y, -hill y)` for `-4 ≤ y ≤ 4`; and every point of the curves whose shadow
lies over the square `|x| ≤ 4`, `|y| ≤ 4` of the chart is a point of one of these two
strands. -/
structure IsStandardCoresOn (o : Manifold.Orientation I W) (p : W → F) {N : ℕ}
    (c : Fin N → ℝ → W) (per : Fin N → Bool)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 3) → W) (x₁ x₂ : Fin N) (t₁ c₁ t₂ c₂ : ℝ) : Prop where
  /-- The chart is a fibre chart. -/
  chart : IsFibreChart o p e φ
  /-- The speed on the upper strand is not zero. -/
  speed_over : c₁ ≠ 0
  /-- The speed on the lower strand is not zero. -/
  speed_under : c₂ ≠ 0
  /-- The upper strand of the crossing is a piece of the curve `c x₁`. -/
  strand_over : ∀ x ∈ Icc (-4 : ℝ) 4, t₁ + c₁ * x ∈ window per x₁ ∧
    c x₁ (t₁ + c₁ * x) = φ !₂[x, 0, hill x]
  /-- The lower strand of the crossing is a piece of the curve `c x₂`. -/
  strand_under : ∀ y ∈ Icc (-4 : ℝ) 4, t₂ + c₂ * y ∈ window per x₂ ∧
    c x₂ (t₂ + c₂ * y) = φ !₂[0, y, -hill y]
  /-- The points of the curves over the square are the points of the two strands. -/
  column : ∀ x, ∀ σ ∈ window per x, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 4 → |q 1| ≤ 4 →
    p (c x σ) = p (φ q) →
    (q 1 = 0 ∧ c x σ = φ !₂[q 0, 0, hill (q 0)]) ∨ (q 0 = 0 ∧ c x σ = φ !₂[0, q 1, -hill (q 1)])

end Skein.RelFibred
