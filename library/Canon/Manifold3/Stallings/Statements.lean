/-
Stallings' fibration theorem: statements.
-/
import Canon.Manifold3.Irreducible
import Canon.Manifold3.SmoothSurfaceBundle
import Canon.Topology.FibersOverCircle
import Canon.Topology.FiberBundle.Classical
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Finiteness

/-!
# Stallings' fibration theorem: statements

`M` is a compact connected smooth 3-manifold, possibly with boundary and possibly non-orientable,
modelled on the half-space, and `φ : π₁(M, x₀) → ℤ` is an epimorphism whose kernel is finitely
generated and not of order two.

* `Manifold3.exists_fiberBundle_inducing`: `φ` is induced by a bundle over the circle with compact
  surfaces as fibres.
* `Manifold3.exists_smoothSurfaceBundle_fiber_fundamentalGroup`: such a bundle may be smooth, with
  connected fibre whose fundamental group maps isomorphically onto the kernel of `φ`.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Stallings' fibration theorem.**  Let `M` be a compact, connected, irreducible smooth
3-manifold, possibly with boundary, and `φ : π₁(M, x₀) → ℤ` an epimorphism with finitely generated
kernel not isomorphic to `ℤ/2`.  Then there are a compact surface `F`, possibly with boundary, and
a locally trivial bundle `p : M → S¹` with fibre `F` that induces `φ`, the counterclockwise loop
of the circle having class `1`.

Catalogue: qt-thm-w-stallings-fibration-theorem-existence-of-a-fibra
Convention: irreducibility is asked of bicollared, that is locally flat, spheres, which in a smooth 3-manifold is equivalent to asking it of smooth ones; a compact surface is a compact Hausdorff space charted over the half-plane; π₁(S¹) is identified with ℤ by the winding number.
First proved or stated (we believe): Stallings (1962), On fibering certain 3-manifolds. -/
theorem exists_fiberBundle_inducing
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : IsIrreducible M) (x₀ : M) (φ : FundamentalGroup M x₀ →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (hfg : φ.ker.FG)
    (h2 : ¬ Nonempty (φ.ker ≃* Multiplicative (ZMod 2))) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : T2Space F) (_ : SecondCountableTopology F)
      (_ : CompactSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F) (p : C(M, Circle)),
      Bundle.IsFiberBundle F p ∧
      ∀ γ : FundamentalGroup M x₀,
        Circle.windingNumber (p x₀) (FundamentalGroup.map p x₀ γ) = φ γ := sorry

/-- **Stallings' fibration theorem, with the fibre group.**  Let `M` be a compact, connected,
irreducible smooth 3-manifold, possibly with boundary, and `φ : π₁(M, x₀) → ℤ` an epimorphism with
finitely generated kernel not isomorphic to `ℤ/2`.  Then there is a smooth bundle `p : M → S¹`
such that the fibre `F` through `x₀` is a compact connected surface, possibly with boundary, such
that for one of the two identifications of `π₁(S¹, p x₀)` with `ℤ` the map that `p` induces is
`φ`, and such that the inclusion of `F` maps `π₁(F, x₀)` injectively onto `ker φ`; in particular
these groups are isomorphic.

Catalogue: qt-thm-w-stallings-fibration-theorem-the-fibre-group-is-t
Convention: irreducibility is asked of bicollared, that is locally flat, spheres, which in a smooth 3-manifold is equivalent to asking it of smooth ones; a choice of generator of π₁(S¹) is an isomorphism of it with ℤ.
First proved or stated (we believe): Stallings (1962), On fibering certain 3-manifolds. -/
theorem exists_smoothSurfaceBundle_fiber_fundamentalGroup
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : IsIrreducible M) (x₀ : M) (φ : FundamentalGroup M x₀ →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (hfg : φ.ker.FG)
    (h2 : ¬ Nonempty (φ.ker ≃* Multiplicative (ZMod 2))) :
    ∃ p : C(M, Circle), IsSmoothSurfaceBundle p ∧
      (IsCompact (p ⁻¹' {p x₀}) ∧ IsConnected (p ⁻¹' {p x₀}) ∧
        Nonempty (ChartedSpace (EuclideanHalfSpace 2) ↥(p ⁻¹' {p x₀}))) ∧
      (∃ e : FundamentalGroup Circle (p x₀) ≃* Multiplicative ℤ,
        ∀ γ : FundamentalGroup M x₀, e (FundamentalGroup.map p x₀ γ) = φ γ) ∧
      Function.Injective
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' {p x₀}), M))
          ⟨x₀, rfl⟩) ∧
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p ⁻¹' {p x₀}), M))
          ⟨x₀, rfl⟩).range = φ.ker ∧
      Nonempty (FundamentalGroup ↥(p ⁻¹' {p x₀}) ⟨x₀, rfl⟩ ≃* φ.ker) := sorry

end Manifold3
