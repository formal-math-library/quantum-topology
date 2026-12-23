/-
The virtual fibring criterion from vanishing of first cohomology in covers.
-/
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.GroupTheory.BiOrder.CosetIndependent
import Canon.Lemmas.GroupTheory.RFRS.RightAngledArtin
import Canon.Lemmas.GroupTheory.VirtualFibring.GroupLevel
import Canon.Lemmas.GroupTheory.VirtualFibring.Transport
import Canon.Lemmas.Manifold3.VirtualFibring.Cover
import Canon.Manifold3.VirtualFibringCriterion.Proofs.Assembly

/-!
# The virtual fibring criterion from vanishing of first cohomology in covers

Let the fundamental group of a compact oriented 3-manifold be infinite and have a subgroup of
finite index inside a right-angled Artin group.  The normal core of that subgroup has a rational
chain and lies in a division ring with independent cosets.  If finite covers are irreducible and
the cover of the normal core has vanishing first cohomology with coefficients in modules over the
division ring, the conclusions of the criterion follow.

* `Manifold3.exists_finite_covering_fibred_of_vanishing`
-/

open MonoidAlgebra Topology VirtualFibring
open scoped Manifold ContDiff

namespace Manifold3

/-- The conclusions of the virtual fibring criterion, from irreducibility of finite covers and
vanishing of first cohomology over division rings with independent cosets. -/
theorem exists_finite_covering_fibred_of_vanishing
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hbd : HasToroidalBoundary M) (x₀ : M)
    (hinf : Infinite (FundamentalGroup M x₀))
    (hraag : ∃ H : Subgroup (FundamentalGroup M x₀), H.FiniteIndex ∧
      ∃ (n : ℕ) (Γ : SimpleGraph (Fin n)) (f : H →* Γ.RightAngledArtinGroup),
        Function.Injective f)
    (hcover : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
      [IsManifold (𝓡∂ 3) ∞ N] (p : C(N, M)), IsCoveringMap p → Function.Surjective p →
        (∀ x, (p ⁻¹' {x}).Finite) → IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p → IsIrreducible N)
    (hvan : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
      [IsManifold (𝓡∂ 3) ∞ N], Manifold.Orientation (𝓡∂ 3) N → IsIrreducible N →
      HasToroidalBoundary N → ∀ y : N, Infinite (FundamentalGroup N y) →
      Group.HasRationalChain (FundamentalGroup N y) →
      ∀ (D : Type) [DivisionRing D] (ι : FundamentalGroup N y →* D)
        (J : MonoidAlgebra ℚ (FundamentalGroup N y) →+* D), CosetIndependent ι →
        (∀ g, J (of ℚ _ g) = ι g) →
        ∀ (V : Type) [AddCommGroup V] [Module D V] (d : FundamentalGroup N y → V),
          (∀ g h, d (g * h) = d g + ι g • d h) → ∃ v : V, ∀ g, d g = ι g • v - v) :
    (∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
      (_ : IsManifold (𝓡∂ 3) ∞ M') (p : C(M', M)),
      ConnectedSpace M' ∧ IsCoveringMap p ∧ Function.Surjective p ∧
        (∀ x, (p ⁻¹' {x}).Finite) ∧ IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧
        IsFibredOverCircle M') ∧
    ∀ v : RealFirstCohomology M x₀, v ≠ 0 →
      ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanHalfSpace 3) M')
        (_ : IsManifold (𝓡∂ 3) ∞ M') (p : C(M', M)) (y : M') (hy : p y = x₀),
        ConnectedSpace M' ∧ IsCoveringMap p ∧ Function.Surjective p ∧
          (∀ x, (p ⁻¹' {x}).Finite) ∧ IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧
          IsQuasiFibred (v.comp (MonoidHom.toAdditive (FundamentalGroup.mapOfEq p hy))) := by
  obtain ⟨H, hH, n, Γ, f, hf⟩ := hraag
  -- the cover of the normal core
  obtain ⟨N, _, _, _, p, y, hy, _, _, _, _, hp, hps, hpf, hpd, hrange, hinj⟩ :=
    exists_finite_cover_of_normal x₀ H.normalCore
  obtain ⟨oN⟩ := Manifold.nonempty_orientation_of_isLocalDiffeomorph hpd o
  let φ := FundamentalGroup.mapOfEq p hy
  have hle : φ.range ≤ H := hrange.trans_le H.normalCore_le
  have hfin : φ.range.FiniteIndex := hrange ▸ inferInstanceAs H.normalCore.FiniteIndex
  let g : FundamentalGroup N y →* Γ.RightAngledArtinGroup :=
    f.comp ((Subgroup.inclusion hle).comp φ.rangeRestrict)
  have hg : Function.Injective g := hf.comp ((Subgroup.inclusion_injective hle).comp
    (MonoidHom.rangeRestrict_injective_iff.2 hinj))
  have hinfN : Infinite (FundamentalGroup N y) := not_finite_iff_infinite.1 fun hN => by
    have : Finite φ.range := Finite.of_surjective _ φ.rangeRestrict_surjective
    exact not_finite_iff_infinite.2 hinf
      ((Subgroup.finite_iff_finite_and_finiteIndex φ.range).2 ⟨this, hfin⟩)
  have : Group.FG (FundamentalGroup N y) := by
    have : LocallyPathConnectedSpace N :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) N
    have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 ‹_›
    exact (ChartedSpace.semilocallySimplyConnected_halfSpace 3 N).fundamentalGroup_fg y
  have hchain : Group.HasRationalChain (FundamentalGroup N y) :=
    (SimpleGraph.RightAngledArtinGroup.hasRationalChain Γ).of_injective hg
  obtain ⟨D₀, _, _, ι₀, -, hι₀⟩ := exists_cosetIndependent_of_injective g hg
  obtain ⟨D, _, ι, J, hι, hJ, hgen⟩ := exists_cosetIndependent_generated ι₀ hι₀
  obtain ⟨K, -, hK, hfib, hlim⟩ := exists_normal_fg_ker hchain hι J hJ hgen
    (hvan N oN (hcover N p hp hps hpf hpd) (hasToroidalBoundary_of_isCoveringMap hp hpf hbd) y hinfN
      hchain D ι J hι hJ)
  obtain ⟨K', _, _, hK'le, hfib', hlim'⟩ :=
    exists_normal_fg_ker_of_injective φ hinj hfin K hfib hlim
  refine exists_finite_covering_fibred_of_characters x₀ K' (fun a ha h2 => ?_) hfib'
    (fun v _ => hlim' v) ?_
  · have h3 := SimpleGraph.RightAngledArtinGroup.eq_one_of_mul_self
      (g := f ⟨a, hle (hK'le ha)⟩) (by
        rw [← map_mul, ← map_one f]
        exact congrArg f (Subtype.ext h2))
    rw [← map_one f] at h3
    exact congrArg Subtype.val (hf h3)
  · obtain ⟨M', _, _, _, p', y', hy', hc, hk, ht, hs, hp', hps', hpf', hpd', hrange', hinj'⟩ :=
      exists_finite_cover_of_normal x₀ K'
    exact ⟨M', inferInstance, inferInstance, inferInstance, p', y', hy', ht, hs, hk, hc, hp', hps',
      hpf', hpd', hcover M' p' hp' hps' hpf' hpd', hinj', hrange'⟩

end Manifold3
