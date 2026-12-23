/-
Manifolds with a finitely generated kernel from manifolds with three boundary tori.
-/
import Canon.Lemmas.Covering.FibreIndex
import Canon.Manifold3.Hyperbolisation.Proofs.FibredKernel
import Canon.Manifold3.Hyperbolisation.Proofs.CoverDescent
import Canon.Manifold3.Hyperbolisation.Proofs.FromRepresentation

/-!
# Descent from covers with three boundary tori

A manifold as in the hyperbolisation theorem with a class whose kernel is finitely generated is a
bundle over the circle and has a finite regular cover with at least three boundary tori.  If the
group of every manifold with three boundary tori has a discrete faithful representation, that
cover is hyperbolic and so, by rigidity, the group of the manifold has such a representation.

## Main results

* `Manifold3.not_isVirtuallyBoundary_of_isCoveringMap`: finite covers of non-exceptional
  manifolds are not exceptional.
* `Manifold3.exists_representation_of_fg_ker`: the descent.
-/

open Set Function TopManifold
open scoped Manifold ContDiff

open NormalSurfaces.TorusUniqueness (IsVirtuallyBoundary)

noncomputable section

namespace Manifold3

/-- A finite cover of a manifold with no boundary group of finite index has none either. -/
theorem not_isVirtuallyBoundary_of_isCoveringMap {M M' : Type} [TopologicalSpace M]
    [TopologicalSpace M'] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hM' : TopManifold.IsTopologicalManifold 3 M') (p : C(M', M)) (hp : IsCoveringMap p)
    (hfin : ∀ y : M', (FundamentalGroup.map p y).range.FiniteIndex)
    (hnv : ¬ IsVirtuallyBoundary M) : ¬ IsVirtuallyBoundary M' := by
  rintro ⟨⟨y, hy⟩, hfy⟩
  have hpy : p y ∈ Canon.manifoldBoundary 3 M := by
    rw [← hM.boundary_eq_other]
    rw [← hM'.boundary_eq_other] at hy
    exact (TopManifold.mem_boundary_iff_of_isLocalHomeomorph hp.isLocalHomeomorph y).2 hy
  refine hnv ⟨⟨p y, hpy⟩, ⟨fun h0 => ?_⟩⟩
  set R' := (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
    C(Canon.manifoldBoundary 3 M', M')) ⟨y, hy⟩).range
  set R := (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
    C(Canon.manifoldBoundary 3 M, M)) ⟨p y, hpy⟩).range
  have hmem : ∀ z : Canon.manifoldBoundary 3 M', p z.1 ∈ Canon.manifoldBoundary 3 M := fun z => by
    rw [← hM.boundary_eq_other]
    refine (TopManifold.mem_boundary_iff_of_isLocalHomeomorph hp.isLocalHomeomorph z.1).2 ?_
    rw [hM'.boundary_eq_other]
    exact z.2
  let q : C(Canon.manifoldBoundary 3 M', Canon.manifoldBoundary 3 M) :=
    ⟨fun z => ⟨p z.1, hmem z⟩, (p.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hle : R'.map (FundamentalGroup.map p y) ≤ R := by
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    refine ⟨FundamentalGroup.map q ⟨y, hy⟩ l, ?_⟩
    induction l using Quotient.inductionOn with
    | _ l => rfl
  have h1 : (R'.map (FundamentalGroup.map p y)).index ≠ 0 := by
    rw [Subgroup.index_map]
    refine mul_ne_zero (fun h => hfy.index_ne_zero ?_) (hfin y).index_ne_zero
    exact Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_dvd_of_le le_sup_left)
  exact h1 (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_dvd_of_le hle))

/-- **Descent.**  If the group of every manifold as in the hyperbolisation theorem with at least
three boundary tori has a discrete faithful representation, so has the group of one with a
surjective class whose kernel is finitely generated. -/
theorem exists_representation_of_fg_ker
    (h3 : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [CompactSpace N]
      [ConnectedSpace N], Manifold.IsOrientableB (𝓡∂ 3) N → IsIrreducible N →
      HasToroidalBoundary N → (TopManifold.boundary 3 N).Nonempty →
      IsPi1Injective (TopManifold.boundary 3 N) → ∀ x : N,
      (∀ H : Subgroup (FundamentalGroup N x), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 N x, ∃ K ∈ C, H ≤ K) →
      ¬ IsVirtuallyBoundary N → (∃ (k : ℕ) (_ : BoundaryTori N k), 3 ≤ k) →
      ∃ ρ : FundamentalGroup N x →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace), Injective ρ ∧
        ρ.range ≤ Hyperbolic.orientationPreserving ∧
        ∀ (p : Hyperbolic.UpperHalfSpace) (r : ℝ), {z | dist (ρ z p) p ≤ r}.Finite)
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    (htori : HasToroidalBoundary M) (hne : (TopManifold.boundary 3 M).Nonempty)
    (hinj : IsPi1Injective (TopManifold.boundary 3 M)) (x : M)
    (hperiph : ∀ H : Subgroup (FundamentalGroup M x),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M x, ∃ K ∈ C, H ≤ K)
    (hnv : ¬ IsVirtuallyBoundary M) {φ : FundamentalGroup M x →* Multiplicative ℤ}
    (hφ : Surjective φ) (hfg : φ.ker.FG) :
    ∃ ρ : FundamentalGroup M x →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace), Injective ρ ∧
      ρ.range ≤ Hyperbolic.orientationPreserving ∧
      ∀ (p : Hyperbolic.UpperHalfSpace) (r : ℝ), {z | dist (ρ z p) p ≤ r}.Finite := by
  obtain ⟨N, hNn, hNf, hN⟩ := exists_normal_finiteIndex_of_fg_ker hor hirr htori hne hinj hnv hφ hfg
  obtain ⟨M', _, _, _, _, _, _, _, p, x', rfl, hp, -, hrange, -, hor', hirr', htori', hne', hinj',
    hk, hperiph'⟩ := exists_hyperbolisation_cover hor hirr htori hne hinj x hperiph N hN
  have hmap : FundamentalGroup.mapOfEq p rfl = FundamentalGroup.map p x' :=
    MonoidHom.ext fun g => by simp [FundamentalGroup.mapOfEq]
  rw [hmap] at hrange
  have hM : TopManifold.IsTopologicalManifold 3 M := .of_chartedSpace
  have hM' : TopManifold.IsTopologicalManifold 3 M' := .of_chartedSpace
  have hnv' : ¬ IsVirtuallyBoundary M' :=
    not_isVirtuallyBoundary_of_isCoveringMap hM hM' p hp (fun y => ⟨by
      have := hM'.pathConnectedSpace
      have hcard : (FundamentalGroup.map p y).range.index = Nat.card (p ⁻¹' {p y}) :=
        (hp.natCard_fiber_eq_index_range_map y).symm
      rw [hcard]
      have : Finite (p ⁻¹' {p y}) :=
        ((isClosed_singleton.preimage p.continuous).isCompact.finite
          ⟨(hp _).1⟩).to_subtype
      have : Nonempty (p ⁻¹' {p y}) := ⟨⟨y, rfl⟩⟩
      exact Nat.card_pos.ne'⟩) hnv
  obtain ⟨ρ', h₁, h₂, h₃⟩ := h3 M' hor' hirr' htori' hne' hinj' x' hperiph' hnv' hk
  have hS := carriesFiniteVolumeStructure_of_discreteFaithful hor' hirr' htori' hne' hinj' x'
    hperiph' hnv' ρ' h₁ h₂ h₃
  obtain ⟨ρ, hρ, hρo, hpd, -⟩ := exists_representation_of_finite_cover hor p hp
    (by
      have := hM.pathConnectedSpace
      have := hM'.pathConnectedSpace
      exact hp.surjective_of_pathConnectedSpace) x' N hrange (fun g k hk h =>
      eq_one_of_pow_eq_one_of_hasToroidalBoundary hor hirr htori hne hinj g k hk h) hS
  refine ⟨ρ, hρ, hρo, fun c r => ?_⟩
  refine ((hpd c r).preimage hρ.injOn).subset fun g hg => ⟨⟨g, rfl⟩, ρ g c, ⟨c, ?_, rfl⟩, ?_⟩
  · exact Metric.mem_closedBall_self (le_trans dist_nonneg hg)
  · exact Metric.mem_closedBall.2 hg

end Manifold3

end
