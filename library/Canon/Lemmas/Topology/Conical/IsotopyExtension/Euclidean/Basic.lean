/-
Euclidean factors of open parts of singular manifolds and short isotopies along them.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Solves

/-!
# Euclidean factors

A Euclidean factor on an open part of a singular manifold is a continuous coordinate with values
in a normed space, translations of that coordinate which are smooth in the coordinate, and a
height which they keep, proper over compact sets of coordinates.  A chart `ℝ^i × C(L)` gives one,
with the radius of the cone as height.

An isotopy is short along the factor when it moves the coordinate little and stands still above a
height.  Short extension along a factor asks for moves which extend short isotopies and are
short as well; the size allowed does not depend on the isotopy or its parameters.

## Main definitions

* `Topology.EuclideanFactor V Y`, with `over`, `overPair`.
* `Topology.EuclideanFactor.IsShortIsotopy`, `Topology.EuclideanFactor.ShortExtension`.
* `Topology.EuclideanFactor.AbsoluteExtension`: short extension over small balls, fixing nothing.
-/

open Set Filter

noncomputable section

namespace Topology

/-- A Euclidean coordinate with translations and a height on an open part of `Y`. -/
structure EuclideanFactor (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Y : ConicallySmoothStratifiedSpace) where
  /-- The open part. -/
  domain : Set Y.carrier
  /-- The coordinate. -/
  coord : Y.carrier → V
  /-- The translations. -/
  shift : V → Y.carrier → Y.carrier
  /-- The height. -/
  height : Y.carrier → ℝ
  /-- The part is open. -/
  isOpen_domain : IsOpen domain
  /-- The coordinate is continuous. -/
  continuousOn_coord : ContinuousOn coord domain
  /-- The height is continuous. -/
  continuousOn_height : ContinuousOn height domain
  /-- The translations keep the part. -/
  shift_mem : ∀ v {y}, y ∈ domain → shift v y ∈ domain
  /-- The translations translate the coordinate. -/
  coord_shift : ∀ v {y}, y ∈ domain → coord (shift v y) = coord y + v
  /-- The translations keep the height. -/
  height_shift : ∀ v {y}, y ∈ domain → height (shift v y) = height y
  /-- Translation by zero is the identity. -/
  shift_zero : ∀ {y}, y ∈ domain → shift 0 y = y
  /-- Translations add. -/
  shift_shift : ∀ v w {y}, y ∈ domain → shift v (shift w y) = shift (v + w) y
  /-- The translations are jointly continuous. -/
  continuousOn_shift : ContinuousOn (fun q : V × Y.carrier => shift q.1 q.2) (univ ×ˢ domain)
  /-- Translations by smooth functions of the parameters and the coordinate are smooth. -/
  smooth_shift : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set (E × V))
    (θ : E × V → V), IsOpen S → ContDiffOn ℝ (⊤ : ℕ∞) θ S →
      IsConicallySmoothFamilyOn E {z | z.2 ∈ domain ∧ (z.1, coord z.2) ∈ S}
        fun z => shift (θ (z.1, coord z.2)) z.2
  /-- The height is proper over compact sets of coordinates. -/
  isCompact_block : ∀ B : Set V, IsCompact B → ∀ h : ℝ,
    IsCompact {y | y ∈ domain ∧ coord y ∈ B ∧ height y ≤ h}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace}

namespace EuclideanFactor

variable (P : EuclideanFactor V Y)

/-- The part over a set of coordinates. -/
def over (B : Set V) : Set Y.carrier := P.domain ∩ P.coord ⁻¹' B

/-- The points over a set of pairs of a parameter and a coordinate. -/
def overPair (A₀ : Set (E × V)) : Set (E × Y.carrier) :=
  {z | z.2 ∈ P.domain ∧ (z.1, P.coord z.2) ∈ A₀}

variable {P}

theorem mem_over {B : Set V} {y : Y.carrier} :
    y ∈ P.over B ↔ y ∈ P.domain ∧ P.coord y ∈ B := Iff.rfl

theorem isOpen_over {B : Set V} (hB : IsOpen B) : IsOpen (P.over B) :=
  P.continuousOn_coord.isOpen_inter_preimage P.isOpen_domain hB

theorem over_mono {B B' : Set V} (h : B ⊆ B') : P.over B ⊆ P.over B' :=
  inter_subset_inter_right _ (preimage_mono h)

/-- The part over a set of coordinates below a height is open. -/
theorem isOpen_below {B : Set V} (hB : IsOpen B) (h : ℝ) :
    IsOpen (P.over B ∩ P.height ⁻¹' Iio h) :=
  (P.continuousOn_height.mono inter_subset_left).isOpen_inter_preimage (isOpen_over hB) isOpen_Iio

variable (P)

/-- For the parameters in `U` and the coordinates in `B` the isotopy is defined up to time one,
moves the coordinate by less than `δ`, and stands still from the height `h` on and near the
points within `ρ` of the coordinates paired with their parameter in `A₀`. -/
structure IsShortIsotopy (H : PartialFamily (ℝ × E) Y) (U : Set E) (B : Set V)
    (A₀ : Set (E × V)) (h ρ δ : ℝ) : Prop where
  /-- It starts at the identity. -/
  startsAtId : H.StartsAtId
  /-- It is defined. -/
  mem_source : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ e ∈ U, ∀ y ∈ P.over B, ((τ, e), y) ∈ H.source
  /-- It keeps the part. -/
  mem_domain : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ e ∈ U, ∀ y ∈ P.over B, H.fn ((τ, e), y) ∈ P.domain
  /-- It moves the coordinate little. -/
  dist_lt : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ e ∈ U, ∀ y ∈ P.over B,
    dist (P.coord (H.fn ((τ, e), y))) (P.coord y) < δ
  /-- It stands still from the height `h` on. -/
  eq_of_le_height : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ e ∈ U, ∀ y ∈ P.over B, h ≤ P.height y →
    H.fn ((τ, e), y) = y
  /-- It stands still near the points within `ρ` of `A₀`. -/
  eventually_eq : ∀ z ∈ A₀, z.1 ∈ U → ∀ y ∈ P.over B, dist (P.coord y) z.2 < ρ →
    ∀ᶠ w in 𝓝 (z.1, y), ∀ τ ∈ Icc (0 : ℝ) 1, H.fn ((τ, w.1), w.2) = w.2

theorem IsShortIsotopy.mono {H : PartialFamily (ℝ × E) Y} {U U' : Set E} {B B' : Set V}
    {A₀ A₀' : Set (E × V)}
    {h h' ρ ρ' δ δ' : ℝ} (hs : P.IsShortIsotopy H U B A₀ h ρ δ) (hU : U' ⊆ U) (hB : B' ⊆ B)
    (hA : A₀' ⊆ A₀) (hh : h ≤ h') (hρ : ρ' ≤ ρ) (hδ : δ ≤ δ') :
    P.IsShortIsotopy H U' B' A₀' h' ρ' δ' where
  startsAtId := hs.startsAtId
  mem_source τ hτ e he y hy := hs.mem_source τ hτ e (hU he) y (over_mono hB hy)
  mem_domain τ hτ e he y hy := hs.mem_domain τ hτ e (hU he) y (over_mono hB hy)
  dist_lt τ hτ e he y hy := (hs.dist_lt τ hτ e (hU he) y (over_mono hB hy)).trans_le hδ
  eq_of_le_height τ hτ e he y hy hy' :=
    hs.eq_of_le_height τ hτ e (hU he) y (over_mono hB hy) (hh.trans hy')
  eventually_eq z hz hzU y hy hzy :=
    hs.eventually_eq z (hA hz) (hU hzU) y (over_mono hB hy) (hzy.trans_le hρ)

/-- Short isotopies along the factor extend shortly: for a compact set `C₀` of coordinates inside
an open one, a margin, a size and two heights there is a size such that every isotopy short of
that size is solved over `C₀` by a move inside the open set below the greater height, which fixes
`A₀` and moves the coordinate by less than the size given. -/
def ShortExtension : Prop :=
  ∀ (C₀ B : Set V) (h h' ρ ε : ℝ), IsCompact C₀ → IsOpen B → C₀ ⊆ B → h < h' → 0 < ρ → 0 < ε →
    ∃ δ > 0, ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (H : PartialFamily (ℝ × E) Y) (U K : Set E) (A₀ : Set (E × V)),
      IsOpen U → IsCompact K → K ⊆ U → P.IsShortIsotopy H U B A₀ h ρ δ →
        ∃ Ψ, H.Solves Ψ (K ×ˢ P.over C₀) (univ ×ˢ (P.over B ∩ P.height ⁻¹' Iio h'))
            (P.overPair A₀) ∧
          ∀ e, ∀ y ∈ P.domain, dist (P.coord (Ψ.fn (e, y))) (P.coord y) < ε

/-- Short isotopies extend shortly from balls to balls smaller by a fixed factor, fixing nothing:
there is a factor `Λ` such that for every ball, size and pair of heights there is a size such that
every isotopy short of that size over the ball is solved over the `Λ` times smaller closed ball by
a move inside the ball below the greater height, short of the size given. -/
def AbsoluteExtension : Prop :=
  ∃ Λ > (1 : ℝ), ∀ (a : V) (r h h' ε : ℝ), 0 < r → h < h' → 0 < ε →
    ∃ δ > 0, ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (H : PartialFamily (ℝ × E) Y) (U K : Set E),
      IsOpen U → IsCompact K → K ⊆ U → P.IsShortIsotopy H U (Metric.ball a r) ∅ h 1 δ →
        ∃ Ψ, H.Solves Ψ (K ×ˢ P.over (Metric.closedBall a (r / Λ)))
            (univ ×ˢ (P.over (Metric.ball a r) ∩ P.height ⁻¹' Iio h')) ∅ ∧
          ∀ e, ∀ y ∈ P.domain, dist (P.coord (Ψ.fn (e, y))) (P.coord y) < ε

end EuclideanFactor

end Topology
