/-
The single vertex of a closed hyperbolic double.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.Cocompact
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.ClosedCentraliser
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.PieceLattice
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.VertexMarks
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeStandard

/-!
# Closed hyperbolic doubles

When the double of a manifold along its boundary is closed and hyperbolic, the whole group of the
mirrored space is a group of isometries, its even part a cocompact lattice.  So the group is a
lattice vertex without ends.

## Main results

* `LowDimensionalTopology.Doubling.exists_latticeRep_flipGroup`: the group of the mirrored space.
* `LowDimensionalTopology.Doubling.exists_standard_closedVertex`: it is a standard vertex without ends.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel Set NormalSurfaces.Conjugacy
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Refuter

noncomputable section

namespace LowDimensionalTopology.Doubling

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {D : Doubling X M} {a₀ : D.seam}
  {C : Canon.TwoSidedCut M}

/-- **The group of a mirrored space with closed hyperbolic double is a group of isometries.** -/
theorem exists_latticeRep_flipGroup [T2Space M] [CompactSpace M] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] [CompactSpace X] [PathConnectedSpace X]
    (hC : D.IsFlipCut a₀ C) (hX : Canon.IsTopologicalManifoldWithBoundary 3 X)
    (hseam : D.seam = Canon.manifoldBoundary 3 X)
    (hns : PathConnectedSpace D.seam →
      IsEmpty (D.seam ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hinj : ∀ a : D.seam, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(D.seam, X)) a))
    (S : CompleteStructure M) (hS : S.volume < ⊤) (hor : S.Γ ≤ orientationPreserving)
    {P : Subgroup (D.FlipGroup a₀)}
    (hP : P = (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range) :
    P.FiniteIndex ∧ ∃ ρ : D.FlipGroup a₀ →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2),
        Function.Injective ρ ∧
      IsTorsionFreeLattice (P.map ρ) ∧
      (∀ a, ∀ g ∈ cuspStab (P.map ρ) a, (∀ x, (a (g x)).height = (a x).height) →
        ∃ u, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) u (a x)) ∧
      ∀ H ≤ P, IsEmpty (H ≃* Multiplicative (ℤ × ℤ)) := by
  subst hP
  refine ⟨by rw [SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance, ?_⟩
  have : (SemidirectProduct.inl :
      FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range.Normal := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  obtain ⟨-, r, hr, hrange, hΓ, htrans⟩ :=
    exists_latticeRep_fundamentalGroup S hS hor (D.base a₀)
  obtain ⟨o, R, hR⟩ := exists_dist_orbit_le S
  let i := MonoidHom.ofInjective
    (SemidirectProduct.inl_injective (φ := D.flipAction a₀) (N := FundamentalGroup M (D.base a₀)))
  have hr' : (r.comp i.symm.toMonoidHom).range = r.range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 i.symm.surjective, ← MonoidHom.range_eq_map]
  obtain ⟨ρ, hρ, hρk, hmap⟩ := exists_faithful_extension_of_lattice _ le_rfl
    (r.comp i.symm.toMonoidHom) (hr.comp i.symm.injective) (hr' ▸ hΓ) fun g hg =>
      eq_one_of_commute_doubleLattice hC hX hseam hns hinj r hr hΓ fun k => hg _ ⟨k, rfl⟩
  refine ⟨ρ, hρ, hmap ▸ hr' ▸ hΓ, hmap ▸ hr' ▸ htrans, fun H hH => ⟨fun e => ?_⟩⟩
  let ψ : H →* FundamentalGroup M (D.base a₀) :=
    i.symm.toMonoidHom.comp (Subgroup.inclusion hH)
  have hψ : Function.Injective ψ := i.symm.injective.comp (Subgroup.inclusion_injective hH)
  exact (isEmpty_mulEquiv_of_cobounded hr hΓ htrans o R (fun x => hrange ▸ hR x) ψ.range).false
    ((MonoidHom.ofInjective hψ).symm.trans e)

/-- **The group of a mirrored space with closed hyperbolic double is a standard vertex without
ends.** -/
theorem exists_standard_closedVertex {G : Type} [Group G] {P : Subgroup G} [P.Normal]
    [P.FiniteIndex] (htf : ∀ g ∈ P, IsOfFinOrder g → g = 1)
    {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    (hρ : Function.Injective ρ) (hΓ : IsTorsionFreeLattice (P.map ρ))
    (htrans : ∀ a, ∀ g ∈ cuspStab (P.map ρ) a, (∀ x, (a (g x)).height = (a x).height) →
      ∃ u, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) u (a x))
    (hZ : ∀ H ≤ P, IsEmpty (H ≃* Multiplicative (ℤ × ℤ))) {Q : Presentation}
    (φ : listedGroup Q ≃* G) {Y : MarkedVertex (listedGroup Q)} {sm : Prop} (hsm : ¬sm)
    (hpar : ∀ g, Y.parity g = 1 ↔ φ g ∈ P) (hfib : Y.fibre = 1) (hends : Y.ends = []) :
    ∃ (k : ℕ) (E : LatticeData (listedGroup Q) (Fin k)),
      E.IsCertificate (ρ.comp φ.toMonoidHom) Y.parity.ker ∧ E.Marks Y.ends Y.mark ∧
        IsStandardVertex Y sm := by
  have hker : P.comap φ.toMonoidHom = Y.parity.ker := Subgroup.ext fun g => (hpar g).symm
  obtain ⟨k, E, hE⟩ := exists_certificate_of_listed hρ hΓ htrans φ
  rw [hker] at hE
  have : Y.parity.ker.FiniteIndex := ⟨by
    rw [← hker, Subgroup.index_comap_of_surjective _ φ.surjective]
    exact Subgroup.FiniteIndex.index_ne_zero⟩
  have hempty : IsEmpty (Fin k) := ⟨fun j => by
    obtain ⟨w, hw, -⟩ := hE.exists_fixed_edge (V := listedGroup Q) (N := ∅) (by simp) (by simp)
      (by simp) (fun L hL he => by
        obtain ⟨e⟩ := he
        refine ((hZ (L.map φ.toMonoidHom) ?_).false
          ((L.equivMapOfInjective φ.toMonoidHom φ.injective).symm.trans e)).elim
        rintro _ ⟨g, hg, rfl⟩
        exact (hpar g).1 (hL hg)) j
    exact hw⟩
  have hm : E.Marks Y.ends Y.mark := by
    refine ⟨?_, ?_, ?_, fun j => isEmptyElim j⟩ <;> simp [hends]
  exact ⟨k, E, hE, hm, isStandardVertex_lattice hsm hE hm (fun e he => he) hfib
    (by simp [hends]) fun a ha hfin => φ.injective
      ((htf _ ((hpar a).1 ha) (φ.toMonoidHom.isOfFinOrder hfin)).trans (map_one φ).symm)⟩

end LowDimensionalTopology.Doubling
