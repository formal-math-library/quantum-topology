/-
The boundary groups of a hyperbolic piece are the cusp groups of its lattice.
-/
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.Hyperbolic
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Bridge.CuspSubgroups
import Canon.Lemmas.Manifold3.AtoroidalPeripheral
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.HyperbolicPiece
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Boundary tori and cusps of hyperbolic pieces

Let a piece have interior of finite volume and let a faithful representation map its group onto a
torsion-free lattice with translations at the cusps.  Each boundary group is then the group of a
cusp, and two of them meet trivially or are equal.

## Main results

* `LowDimensionalTopology.exists_cusp_of_peripheral`: boundary groups are cusp groups.
* `LowDimensionalTopology.peripheral_eq_of_mem_inter`: two boundary groups meet trivially or are equal.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel NormalSurfaces.TorusUniqueness
open FundamentalGroup (peripheralSubgroupB)

noncomputable section

namespace LowDimensionalTopology

variable {X : Type} [TopologicalSpace X]

/-- A boundary group of a piece is commutative, not cyclic and, off the exceptional case, maximal
commutative. -/
theorem peripheral_commutative_maximal (hX : IsToralPiece X) (hnv : ¬ IsVirtuallyBoundary X)
    {A : Set X} (hA : A = Canon.manifoldBoundary 3 X) {x : X} (a : A) (γ : Path (a : X) x) :
    (∀ g ∈ peripheralSubgroupB A a γ, ∀ h ∈ peripheralSubgroupB A a γ, Commute g h) ∧
      ¬ IsCyclic (peripheralSubgroupB A a γ) ∧
      ∀ h, (∀ y ∈ peripheralSubgroupB A a γ, Commute h y) → h ∈ peripheralSubgroupB A a γ := by
  obtain ⟨e⟩ := hX.nonempty_mulEquiv_peripheralSubgroupB hA a γ
  refine ⟨fun g hg h hh => ?_, fun hc => ?_, fun h hh => ?_⟩
  · exact congrArg Subtype.val (e.injective
      (a₁ := (⟨g, hg⟩ : peripheralSubgroupB A a γ) * ⟨h, hh⟩)
      (a₂ := (⟨h, hh⟩ : peripheralSubgroupB A a γ) * ⟨g, hg⟩)
      (by rw [map_mul, map_mul, mul_comm]))
  · exact not_isCyclic_prod_of_infinite_nontrivial (Multiplicative ℤ) (Multiplicative ℤ)
      ((e.trans (MulEquiv.prodMultiplicative ℤ ℤ)).isCyclic.1 hc)
  · refine mem_peripheralSubgroupB_of_map_conj_eq hX hnv hA γ
      (Subgroup.ext fun y => ⟨?_, fun hy => ⟨y, hy, ?_⟩⟩)
    · rintro ⟨z, hz, rfl⟩
      show h * z * h⁻¹ ∈ _
      rwa [(hh z hz).eq, mul_inv_cancel_right]
    · show h * y * h⁻¹ = y
      rw [(hh y hy).eq, mul_inv_cancel_right]

variable {x : X} {ρ : FundamentalGroup X x →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}

/-- **Boundary groups are cusp groups.** -/
theorem exists_cusp_of_peripheral (hX : IsToralPiece X) (hnv : ¬ IsVirtuallyBoundary X)
    (hρ : Function.Injective ρ) (hΓ : IsTorsionFreeLattice ρ.range)
    (htrans : ∀ a, ∀ g ∈ cuspStab ρ.range a, (∀ p, (a (g p)).height = (a p).height) →
      ∃ v, ∀ p, a (g p) = HalfSpaceModel.similarity 1 one_pos (.refl ℝ _) v (a p))
    {A : Set X} (hA : A = Canon.manifoldBoundary 3 X) (a : A) (γ : Path (a : X) x) :
    ∃ b, (cuspStab ρ.range b).comap ρ = peripheralSubgroupB A a γ ∧
      ∀ g ∈ peripheralSubgroupB A a γ, g ≠ 1 → fixedBoundary (ρ g) = {cuspPoint b} := by
  obtain ⟨hc, hn, hm⟩ := peripheral_commutative_maximal hX hnv hA a γ
  exact exists_eq_comap_cuspStab htrans hρ hΓ _ hc hn hm

/-- **Two boundary groups meet trivially or are equal**, and then they come from one component
of the boundary. -/
theorem peripheral_eq_of_mem_inter (hX : IsToralPiece X) (hnv : ¬ IsVirtuallyBoundary X)
    (hρ : Function.Injective ρ) (hΓ : IsTorsionFreeLattice ρ.range)
    (htrans : ∀ a, ∀ g ∈ cuspStab ρ.range a, (∀ p, (a (g p)).height = (a p).height) →
      ∃ v, ∀ p, a (g p) = HalfSpaceModel.similarity 1 one_pos (.refl ℝ _) v (a p))
    {A : Set X} (hA : A = Canon.manifoldBoundary 3 X) {a c : A} (γ : Path (a : X) x)
    (γ' : Path (c : X) x) {g : FundamentalGroup X x} (hg : g ∈ peripheralSubgroupB A a γ)
    (hg' : g ∈ peripheralSubgroupB A c γ') (hg1 : g ≠ 1) :
    Joined a c ∧ peripheralSubgroupB A a γ = peripheralSubgroupB A c γ' := by
  obtain ⟨b, hb, hbfix⟩ := exists_cusp_of_peripheral hX hnv hρ hΓ htrans hA a γ
  obtain ⟨d, hd, hdfix⟩ := exists_cusp_of_peripheral hX hnv hρ hΓ htrans hA c γ'
  exact joined_and_eq_of_peripheralSubgroupB_le hX hnv hA γ γ'
    (eq_of_mem_inter hb hd hbfix hdfix hg hg' hg1).le

end LowDimensionalTopology
