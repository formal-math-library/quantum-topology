/-
Fibred classes of a 3-manifold, for smooth bundles and for bundles with any fibre.
-/
import Canon.Bridge.Proofs.EquivariantSphere.IrreducibleCovering
import Canon.Lemmas.CircleFibration.PowerBundle
import Canon.Lemmas.CircleFibration.SmoothFibred
import Canon.Lemmas.TwistedAlexander.SurjectivePower
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothFibred
import Canon.Manifold3.VirtualFibringCriterion.Proofs.FibredClass
import Canon.FurtherNotions.ZeroSurgery.Proofs.BundleClass

/-!
# Fibred classes of a 3-manifold

A class in `H¹(N; ℤ)` is fibred if a locally trivial fibration of `N` over the circle induces it.
For a compact connected oriented 3-manifold it makes no difference whether the fibration is asked
to be smooth or only to have compact surfaces as fibres, and if the manifold is irreducible, the
fibre of a continuous fibration may be any space.

## Main results

* `Manifold3.isSmoothlyFibred_iff_fibersOverCircle`: smooth bundles and surface bundles.
* `Manifold3.isSmoothlyFibred_iff_of_isIrreducible`: smooth bundles and bundles with any fibre.
-/

open Bundle Topology
open scoped Manifold ContDiff

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}
  {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}

/-- A class of a compact connected oriented 3-manifold is induced by a smooth bundle over the
circle exactly when it is induced by a continuous bundle with compact surfaces as fibres. -/
theorem isSmoothlyFibred_iff_fibersOverCircle (o : Manifold.Orientation (𝓡∂ 3) N) :
    IsSmoothlyFibred φ ↔ FibersOverCircle φ :=
  ⟨fun ⟨f, hf, hφ⟩ => fibersOverCircle_of_smooth o f hf hφ, isSmoothlyFibred_of_fibersOverCircle⟩

/-- A class of a compact connected oriented irreducible 3-manifold is induced by a smooth bundle
over the circle exactly when it is induced by a continuous one, with any space as fibre. -/
theorem isSmoothlyFibred_iff_of_isIrreducible (o : Manifold.Orientation (𝓡∂ 3) N)
    (hN : IsIrreducible N) : IsSmoothlyFibred φ ↔ Topology.FibersOverCircle φ := by
  constructor
  · rintro ⟨f, hf, hφ⟩
    exact ⟨f, CircleBundle.exists_trivialization_of_smooth f hf, hφ⟩
  rintro ⟨f, hf, hφ⟩
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have hfib : IsFiberBundle (f ⁻¹' {f x₀}) f := fun b => by
    obtain ⟨t, ht⟩ := hf b
    obtain ⟨θ⟩ := Trivialization.nonempty_homeomorph_fiber hf b (f x₀)
    exact ⟨t.transFiberHomeomorph θ, ht⟩
  obtain ⟨h1, hfg⟩ := ComparisonTheorems.ZeroSurgery.fg_ker_of_isFiberBundle (𝓡∂ 3) hfib x₀
  rw [show (Circle.windingNumber (f x₀)).comp (FundamentalGroup.map f x₀) = φ from
    MonoidHom.ext hφ] at h1 hfg
  obtain ⟨d, ψ, hd, hψ, rfl⟩ := TwistedAlexanderB.exists_surjective_pow_eq h1
  have hker : (ψ ^ d).ker = ψ.ker := by
    ext γ
    simp [MonoidHom.mem_ker, hd]
  have hinf : Infinite (FundamentalGroup N x₀) := Infinite.of_surjective ψ hψ
  have h := (isSmoothlyFibred_and_isFibredOverCircle_of_fg_ker hN hψ (hker ▸ hfg)
    (eq_one_of_mul_self_of_infinite ⟨o⟩ hN hinf x₀)).1
  exact isSmoothlyFibred_of_fibersOverCircle
    (((isSmoothlyFibred_iff_fibersOverCircle o).1 h).pow (Nat.pos_of_ne_zero hd))

end Manifold3
