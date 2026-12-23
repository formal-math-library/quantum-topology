/-
Fibred solid tori in Seifert fibred spaces and sections outside them.
-/
import Canon.Manifold.Orientation
import Canon.Manifold3.SeifertFibred
import Canon.Topology.OrientationPreserving
import Mathlib.Topology.Homotopy.Basic

/-!
# Fibred solid tori

The data from which the Seifert invariants of a fibration of an oriented 3-manifold are read:
fibred solid tori around one regular fibre and the exceptional fibres, a section of the circle
bundle that remains, and on each torus the integer `β` for which the meridian is `α Q + β H`,
`Q` the curve cut out by the section and `H` a fibre, with `Q · H = 1` on the boundary of the tube.
These are the conventions of Orlik.

## Main definitions

* `Manifold3.SeifertFibration.FibredTube S`: a fibred solid torus in a Seifert fibred space.
* `Manifold3.SeifertFibration.FibredTube.IsPositive V o`: it respects the orientation `o`.
* `Manifold3.SeifertFibration.FibredTube.HasBoundaryPair V σ β`: the meridian is `α Q + β H`.
* `Manifold3.SeifertFibration.IsTubeSystem S V`: tubes around one regular fibre and around all
  the exceptional fibres.
* `Manifold3.SeifertFibration.IsSectionOff S V σ`: a section outside the open tubes.
-/

open scoped Manifold Topology
open Module

universe u

namespace Manifold3

namespace SeifertFibration

variable {M : Type u} [TopologicalSpace M]

/-- A **fibred solid torus neighbourhood** in a Seifert fibred space: a closed embedding of the
solid torus `D² × S¹` whose image is a union of fibres and a neighbourhood of the image of the
core, and which carries the fibres of the fibred solid torus of type `(p, α)`, with `p` and `α`
coprime and `α ≥ 1`, to the fibres.  The image of the core is then a fibre, of multiplicity `α`.

The notion is topological, like `SeifertFibration`: the solid torus is carried to the neighbourhood
by a homeomorphism, where the source asks for a diffeomorphism.  So the composite of a tube with
the homeomorphism `(z, w) ↦ (‖z‖ z, w)` of the solid torus is a tube too, which has the same image
but need not be smooth.

See more: purcell-hyperbolic-knot-theory p.167
Convention: topological category, as for `SeifertFibration`: a homeomorphism for the source's diffeomorphism, so a tube need not be smooth where M is; the neighbourhood is recorded with its parametrisation by D² × S¹ and the type (p, α); α is the multiplicity of the core fibre. -/
structure FibredTube (S : SeifertFibration M) where
  /-- The parametrisation by the solid torus. -/
  toFun : Metric.closedBall (0 : ℂ) 1 × Circle → M
  /-- The twist of the model. -/
  p : ℤ
  /-- The multiplicity of the core. -/
  α : ℕ
  isClosedEmbedding : Topology.IsClosedEmbedding toFun
  isCoprime : IsCoprime p (α : ℤ)
  α_pos : 0 < α
  comap_fibres : Setoid.comap toFun S.fibres = fibredSolidTorus p (α : ℤ)
  mem_range_of_rel : ∀ x y, S.fibres x y → x ∈ Set.range toFun → y ∈ Set.range toFun
  range_mem_nhdsSet : Set.range toFun ∈ 𝓝ˢ (toFun '' {x | (x.1 : ℂ) = 0})

namespace FibredTube

variable {S : SeifertFibration M} (V : S.FibredTube)

/-- The core fibre of a fibred solid torus. -/
def core : Set M := V.toFun '' {x | (x.1 : ℂ) = 0}

/-- The open fibred solid torus, the image of the open disc times the circle. -/
def openPart : Set M := V.toFun '' {x | ‖(x.1 : ℂ)‖ < 1}

/-- The boundary torus, parametrised by a direction `u` around the disc and `w` along the
circle. -/
def boundaryPoint (x : Circle × Circle) : M :=
  V.toFun (⟨(x.1 : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe x.1).le⟩, x.2)

/-- The point `(0, 1)` of the core. -/
noncomputable def centre : M :=
  V.toFun (⟨0, Metric.mem_closedBall_self zero_le_one⟩, 1)

/-- The tube is positive for the orientation `o` of the 3-manifold `M`, which may have boundary:
at the point `(0, 1)` of its core, an interior point of `M`, the parametrisation, read in the
coordinates `(Re z, Im z, t)`, `w = exp (i t)`, of the solid torus and in the chart of `M` with a
positive basis of the tangent space, has local degree one.  Every other point of the open solid
torus gives the same answer, and each tube is positive for exactly one of `o` and `-o`.

See more: standard textbooks
Convention: orientation of a parametrised solid torus is tested at one point of its core, by the local degree, against the product of the counterclockwise orientations of the disc and of the circle. -/
def IsPositive {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) : Prop :=
  ∃ (e : Basis (Fin 3) ℝ (TangentSpace I V.centre)) (G : (Fin 3 → ℝ) → Fin 3 → ℝ),
    (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun V.centre ∧
      (∀ y h, G y = e.equivFun (extChartAt I V.centre
        (V.toFun (⟨(y 0 : ℂ) + (y 1 : ℂ) * Complex.I, h⟩, Circle.exp (y 2))))) ∧
      IsOrientationPreservingAt G 0

/-- The meridian of the tube is `α Q + β H` relative to the section `σ`.  The curve `Q` in which
`σ` meets the boundary torus has the class `(a, d)` in the coordinates `(u, w)` and the fibre `H`
has the class `(p, α)`; they satisfy `Q · H = 1` on the torus oriented as the boundary of the tube,
which is its orientation as `(u, w)`; and the meridian `(1, 0)` is `α Q + β H`.  For a positive
tube `β` is the unnormalised invariant of Orlik: it depends on `σ`, and its class modulo `α`,
given by `β p ≡ 1 (mod α)`, on the tube alone.

See more: standard textbooks
Convention: Orlik's unnormalised pair, the integer β relative to a section, its class mod α being the fibre's invariant β p ≡ 1; Q·H = 1 on the torus as the tube's boundary, outward vector first, meridian αQ+βH; the parametrisation orients; classes on the torus are pairs of winding numbers of loops. -/
def HasBoundaryPair (σ : Set M) (β : ℤ) : Prop :=
  ∃ (c : C(Circle, Circle × Circle)) (a d : ℤ), Function.Injective c ∧
    Set.range (fun t => V.boundaryPoint (c t)) = σ ∩ Set.range V.boundaryPoint ∧
    c.Homotopic ⟨fun t => (t ^ a, t ^ d), by fun_prop⟩ ∧ a * V.α - d * V.p = 1 ∧
    V.α * a + β * V.p = 1 ∧ V.α * d + β * V.α = 0

end FibredTube

variable (S : SeifertFibration M)

/-- The tubes `V₀, …, V_r` serve to compute Seifert invariants: they are pairwise disjoint, the
core of `V₀` is regular, the cores of `V₁, …, V_r` are exceptional, of multiplicity at least 2,
and they are all the exceptional fibres: the core of any tube of multiplicity at least 2 is one of
them.  The 3-manifold may have boundary, and the fibres on its boundary are regular.

See more: standard textbooks
Convention: a system of choices from which invariants are computed, with index 0 for the regular fibre, as in Orlik's monograph. -/
def IsTubeSystem {r : ℕ} (V : Fin (r + 1) → S.FibredTube) : Prop :=
  Pairwise (fun i j => Disjoint (Set.range (V i).toFun) (Set.range (V j).toFun)) ∧
    (V 0).α = 1 ∧ (∀ i : Fin r, 2 ≤ (V i.succ).α) ∧
    ∀ W : S.FibredTube, 2 ≤ W.α → ∃ i : Fin r, W.core = (V i.succ).core

/-- The set `σ` is a section of the circle bundle that remains when the open tubes are removed:
a closed set outside them that meets each of the fibres there exactly once.

See more: standard textbooks
Convention: a section is recorded by its image; for a compact space a closed such set is the image of exactly one continuous section over the space of the remaining fibres. -/
def IsSectionOff {r : ℕ} (V : Fin (r + 1) → S.FibredTube) (σ : Set M) : Prop :=
  IsClosed σ ∧ σ ⊆ (⋃ i, (V i).openPart)ᶜ ∧
    ∀ x ∈ (⋃ i, (V i).openPart)ᶜ, ∃! y, y ∈ σ ∧ S.fibres x y

end SeifertFibration

end Manifold3
