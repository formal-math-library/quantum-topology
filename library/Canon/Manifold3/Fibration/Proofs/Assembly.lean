/-
From a bundle with surface fibres to the conclusions of Stallings' theorem.
-/
import Canon.Lemmas.CircleFibration.FundamentalGroup
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Manifold3.Fibration.Proofs.SmoothBundle
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothFibration
import Canon.Topology.FiberBundle.Classical

/-!
# The conclusions of Stallings' theorem from a bundle with surface fibres

A locally trivial map to the circle, homotopic to one inducing a class and with every fibre
homeomorphic to a connected smooth two-sided surface, is a fibre bundle inducing the class; it is
homotopic to a smooth surface bundle, and the fibre of that bundle through the base point carries
the kernel of the class.

## Main results

* `Manifold3.exists_isFiberBundle_of_homotopic`
* `Manifold3.exists_smoothSurfaceBundle_of_homotopic`
-/

noncomputable section

open Set Function Bundle Topology
open scoped Manifold ContDiff

namespace Manifold3

open Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M}
  {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} {f F : C(M, Circle)} {S : Set M}

/-- A bundle with fibre a smooth two-sided surface that is homotopic to a map inducing a class is
a bundle with compact surface fibre inducing the class. -/
theorem exists_isFiberBundle_of_homotopic
    (hf : ∀ z, ∃ e : Trivialization (f ⁻¹' {z}) f, z ∈ e.baseSet) (hfF : f.Homotopic F)
    (hF : ∀ γ, Circle.windingNumber (F x₀) (FundamentalGroup.map F x₀ γ) = φ γ)
    (hS : IsSmoothTwoSidedSurface S) (hSf : ∀ z, Nonempty (↥S ≃ₜ ↥(f ⁻¹' {z}))) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : T2Space P) (_ : SecondCountableTopology P)
      (_ : CompactSpace P) (_ : ChartedSpace (EuclideanHalfSpace 2) P) (p : C(M, Circle)),
      Bundle.IsFiberBundle P p ∧
      ∀ γ, Circle.windingNumber (p x₀) (FundamentalGroup.map p x₀ γ) = φ γ := by
  obtain ⟨cs, -⟩ := hS.exists_smoothAtlas
  refine ⟨S, inferInstance, inferInstance, inferInstance,
    isCompact_iff_compactSpace.1 hS.1.isCompact, cs, f, fun z => ?_, fun γ => ?_⟩
  · obtain ⟨e, he⟩ := hf z
    obtain ⟨θ⟩ := hSf z
    exact ⟨e.transFiberHomeomorph θ.symm, he⟩
  · rw [Circle.windingNumber_eq_of_homotopic_maps hfF, hF]

omit [SecondCountableTopology M] in
/-- A bundle with fibre a connected smooth two-sided surface that is homotopic to a map inducing
a class is homotopic to a smooth surface bundle that induces the class and whose fibre through
the base point is a compact connected surface carrying the kernel. -/
theorem exists_smoothSurfaceBundle_of_homotopic [ConnectedSpace M]
    (hf : ∀ z, ∃ e : Trivialization (f ⁻¹' {z}) f, z ∈ e.baseSet) (hfF : f.Homotopic F)
    (hF : ∀ γ, Circle.windingNumber (F x₀) (FundamentalGroup.map F x₀ γ) = φ γ)
    (hS : IsSmoothTwoSidedSurface S) (hSc : IsConnected S)
    (hSf : ∀ z, Nonempty (↥S ≃ₜ ↥(f ⁻¹' {z}))) :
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
      Nonempty (FundamentalGroup ↥(p ⁻¹' {p x₀}) ⟨x₀, rfl⟩ ≃* φ.ker) := by
  obtain ⟨cs, hcs, -⟩ := hS.exists_smoothAtlas
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.1.isCompact
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hSc
  obtain ⟨p, hp, hpf, hpc⟩ := exists_isSmoothSurfaceBundle_isConnected_fiber f hf hSf
  have hwind : ∀ γ, Circle.windingNumber (p x₀) (FundamentalGroup.map p x₀ γ) = φ γ := fun γ => by
    rw [Circle.windingNumber_eq_of_homotopic_maps (hpf.trans hfF), hF]
  have htriv : ∀ z, ∃ e : Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet := fun z => by
    obtain ⟨P, _, _, _, e, he, -, -⟩ := hp z
    exact ⟨e.transFiberHomeomorph (e.preimageSingletonHomeomorph he).symm, he⟩
  obtain ⟨Φ, h, hΦ⟩ := Topology.CircleBundle.exists_isUnwrapping p htriv x₀
  have hker : ∀ (A : Set M) (hA : x₀ ∈ A), A = connectedComponentIn (p ⁻¹' {p x₀}) x₀ →
      Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M))
          ⟨x₀, hA⟩) ∧
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M))
          ⟨x₀, hA⟩).range = φ.ker := by
    rintro A hA rfl
    exact Topology.CircleBundle.injective_map_component_and_range_eq_ker p hΦ hwind
  obtain ⟨hinj, hrange⟩ :=
    hker (p ⁻¹' {p x₀}) rfl ((hpc _).isPreconnected.connectedComponentIn rfl).symm
  obtain ⟨P, _, _, _, e, he, -, -⟩ := hp (p x₀)
  refine ⟨p, hp, ⟨(isClosed_singleton.preimage p.continuous).isCompact, hpc _,
    ⟨(e.preimageSingletonHomeomorph he).chartedSpacePullback⟩⟩, ?_, hinj, hrange, ?_⟩
  · exact ⟨Circle.fundamentalGroupEquiv (p x₀), fun γ =>
      (Circle.ofAdd_round_monodromy_exp (p x₀) _).symm.trans (hwind γ)⟩
  · exact ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)⟩

end Manifold3
