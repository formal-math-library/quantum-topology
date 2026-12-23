import Canon.Topology.FibersOverCircle
import Canon.Surface.Basic

/-!
# Fibred classes of 3-manifolds

A class `φ ∈ H¹(N; ℤ) = Hom(π₁(N), ℤ)` of a 3-manifold `N` is fibred when it is induced by the
projection of a fibration of `N` over the circle.  The fibres of a fibration of a compact
3-manifold over the circle are compact surfaces, and the results on fibred classes use this: the
fibre is a surface dual to the class.  The notion of this file records the fibres as compact
orientable surfaces and asks nothing more of them; the notion `Topology.FibersOverCircle`, for
arbitrary spaces, does not restrict them.

## Main definition

* `Manifold3.FibersOverCircle φ`: the pair `(N, φ)` fibers over the circle, by a locally trivial
  fibre bundle whose fibres are compact orientable surfaces.
-/

open Bundle

namespace Manifold3

/-- The pair `(N, φ)` **fibers over the circle**, for a space `N` with base point `x₀`, in the
source a compact oriented 3-manifold, and a class `φ : π₁(N, x₀) → ℤ`: there is a continuous map
`f : N → S¹` which is a locally trivial fibre bundle with compact orientable surfaces as fibres
and which induces `φ` on fundamental groups, once `π₁(S¹, f x₀)` is identified with `ℤ` by the
winding number.  Local triviality is expressed with Mathlib's local trivialisations: every point
`b` of the circle lies in the base set `U` of a trivialisation of `f`, an open set over which `f`
looks like the projection `U × f⁻¹(b) → U`.  That the fibre `f⁻¹(b)` is a compact orientable
surface, possibly disconnected, is written out with `Surface.IsOfType`: it is covered by finitely
many pairwise disjoint open pieces, each a connected orientable surface of some genus `g` with
some number `n` of boundary circles and no punctures; neither `g` nor `n` nor the number of
pieces is restricted.  Bundles with other fibres are not counted: `Topology.FibersOverCircle` is the
notion without a condition on the fibres.  The group `Hom(π₁(N), ℤ)` is written
`FundamentalGroup N x₀ →* Multiplicative ℤ`.

See more: friedl-vidussi-twisted-alexander-fibered p.1
Convention: a fibration of a 3-manifold over the circle is a locally trivial fibre bundle of topological spaces whose fibres are compact orientable surfaces, with or without boundary, as the fibres of a fibration of a compact oriented 3-manifold are; smoothness is not asked. -/
def FibersOverCircle {N : Type*} [TopologicalSpace N] {x₀ : N}
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) : Prop :=
  ∃ f : C(N, Circle),
    (∀ b : Circle, ∃ e : Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet) ∧
      (∀ b : Circle, ∃ (k : ℕ) (C : Fin k → Set ↥(f ⁻¹' {b})),
        (∀ j, IsOpen (C j)) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧ ⋃ j, C j = Set.univ ∧
          ∀ j, ∃ g n : ℕ, Surface.IsOfType ↥(C j) g n 0) ∧
        ∀ γ : FundamentalGroup N x₀,
          Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ

end Manifold3
