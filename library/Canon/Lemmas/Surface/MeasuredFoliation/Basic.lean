/-
Measured foliations of a surface with marked points, by Borel measures on transverse arcs.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Measured foliations

A singular foliation of a surface has finitely many singular points, each with a number of prongs. A
transverse measure gives every arc transverse to the leaves a finite Borel measure without atoms,
positive on every part of the arc, and the total mass does not change when the arc moves through
transverse arcs whose ends stay on their leaves.

## Main definitions

* `Surface.SingularFoliation S`: foliations of `S` with finitely many singular points.
* `Surface.SingularFoliation.HasProngs`: the number of prongs at a singular point.
* `Surface.SingularFoliation.IsTransverseTo`: two foliations are transverse.
* `Surface.MeasuredFoliation P`: measured foliations of a surface with the marked points `P`.
* `Surface.MeasuredFoliation.IsCarriedTo`: a homeomorphism carries a measured foliation to another,
  with its measure multiplied by a number.
-/

open Set Filter MeasureTheory
open scoped Topology unitInterval

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S]

/-- Two functions have the same level sets near the point `x`. -/
def SameLevels (u v : S → ℝ) (x : S) : Prop :=
  ∀ᶠ p in 𝓝 x ×ˢ 𝓝 x, u p.1 = u p.2 ↔ v p.1 = v p.2

/-- A foliation of the surface `S` with finitely many singular points: charts of the rest of the
surface whose horizontal lines are the leaves. -/
structure SingularFoliation (S : Type*) [TopologicalSpace S] where
  /-- The singular points. -/
  singular : Set S
  /-- The charts. -/
  charts : Set (OpenPartialHomeomorph S ℂ)
  finite_singular : singular.Finite
  disjoint_singular : ∀ e ∈ charts, Disjoint e.source singular
  exists_chart : ∀ x ∉ singular, ∃ e ∈ charts, x ∈ e.source
  sameLevels : ∀ e ∈ charts, ∀ e' ∈ charts, ∀ x ∈ e.source ∩ e'.source,
    SameLevels (fun w => (e w).im) (fun w => (e' w).im) x

namespace SingularFoliation

/-- Near `x` the level sets of `Y` are the leaves. -/
def HasLevels (F : SingularFoliation S) (Y : S → ℝ) (x : S) : Prop :=
  x ∉ F.singular ∧ ∀ e ∈ F.charts, x ∈ e.source → SameLevels (fun w => (e w).im) Y x

/-- The foliation has `k` prongs at the point `q`: in some coordinate `h` centred at `q` the leaves
are the curves on which the imaginary part of a square root of `h ^ k` is constant. -/
def HasProngs (F : SingularFoliation S) (q : S) (k : ℕ) : Prop :=
  ∃ h : OpenPartialHomeomorph S ℂ, q ∈ h.source ∧ h q = 0 ∧ ∀ x ∈ h.source, x ≠ q →
    ∃ s : S → ℂ, (∀ᶠ w in 𝓝 x, ContinuousAt s w ∧ s w ^ 2 = h w ^ k) ∧
      F.HasLevels (fun w => (s w).im) x

/-- The two foliations are transverse: they have the same singular points, with the same numbers of
prongs, and near every other point some chart has horizontal lines as leaves of the one and vertical
lines as leaves of the other. -/
structure IsTransverseTo (F G : SingularFoliation S) : Prop where
  singular_eq : F.singular = G.singular
  exists_hasProngs : ∀ q ∈ F.singular, ∃ k, F.HasProngs q k ∧ G.HasProngs q k
  exists_chart : ∀ x ∉ F.singular, ∃ c : OpenPartialHomeomorph S ℂ, x ∈ c.source ∧
    F.HasLevels (fun w => (c w).im) x ∧ G.HasLevels (fun w => (c w).re) x

/-- An arc is transverse to the foliation if it has no double points, only its ends may be singular
points, and near every other parameter it meets each leaf of a chart at most once. -/
def IsTransverseArc (F : SingularFoliation S) (γ : C(I, S)) : Prop :=
  Function.Injective γ ∧ ∀ t, (γ t ∈ F.singular ∧ (t = 0 ∨ t = 1)) ∨
    ∃ e ∈ F.charts, γ t ∈ e.source ∧ ∃ U ∈ 𝓝 t, InjOn (fun s => (e (γ s)).im) U

/-- A path stays in one leaf or in one singular point. -/
def IsInLeaf (F : SingularFoliation S) (c : I → S) : Prop :=
  (∃ q ∈ F.singular, ∀ t, c t = q) ∨
    ∀ t, ∃ e ∈ F.charts, c t ∈ e.source ∧ ∀ᶠ s in 𝓝 t, (e (c s)).im = (e (c t)).im

end SingularFoliation

/-- A measured foliation of a surface with the set `P` of marked points. It is a singular foliation
whose singular points have three or more prongs, or one prong if they are in `P`, and a transverse
measure: a finite Borel measure without atoms on every transverse arc, positive on every arc, which
does not depend on the parameter of the arc and is restricted to the parts of the arc.
The total mass does not change when the arc moves through transverse arcs so that each of its ends
stays in one leaf or singular point. The measure of an arc `γ` is given on its parameters. -/
structure MeasuredFoliation (P : Set S) extends SingularFoliation S where
  prongs : ∀ q ∈ singular, ∃ k, (3 ≤ k ∨ k = 1 ∧ q ∈ P) ∧ toSingularFoliation.HasProngs q k
  /-- The measure on an arc. -/
  measure : C(I, S) → Measure I
  measure_lt_top : ∀ γ, toSingularFoliation.IsTransverseArc γ → measure γ univ < ⊤
  measure_singleton : ∀ γ, toSingularFoliation.IsTransverseArc γ → ∀ t, measure γ {t} = 0
  measure_pos : ∀ γ, toSingularFoliation.IsTransverseArc γ → 0 < measure γ univ
  measure_comp : ∀ γ, toSingularFoliation.IsTransverseArc γ → ∀ τ : C(I, I),
    Function.Injective τ → ∀ B, MeasurableSet B → measure (γ.comp τ) B = measure γ (τ '' B)
  measure_isotopy : ∀ H : C(I × I, S), (∀ s, toSingularFoliation.IsTransverseArc (H.curry s)) →
    toSingularFoliation.IsInLeaf (fun s => H (s, 0)) →
    toSingularFoliation.IsInLeaf (fun s => H (s, 1)) →
    measure (H.curry 0) univ = measure (H.curry 1) univ

/-- The homeomorphism `φ` carries the measured foliation `F` to `F'` with the transverse measure of
`F'` multiplied by `c`: it maps leaves to leaves, and the measure of an arc `γ` is `c` times that of
the image of `γ`. -/
structure MeasuredFoliation.IsCarriedTo {P : Set S} (F F' : MeasuredFoliation P) (φ : S ≃ₜ S)
    (c : ℝ) : Prop where
  image_singular : φ '' F.singular = F'.singular
  sameLevels : ∀ e ∈ F.charts, ∀ e' ∈ F'.charts, ∀ x ∈ e.source, φ x ∈ e'.source →
    SameLevels (fun w => (e w).im) (fun w => (e' (φ w)).im) x
  measure_eq : ∀ γ, F.IsTransverseArc γ →
    F.measure γ = ENNReal.ofReal c • F'.measure ((φ : C(S, S)).comp γ)

end Surface
