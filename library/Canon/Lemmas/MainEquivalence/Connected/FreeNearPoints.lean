import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Projective modules near two points

A finite projective module over a domain is free near any two rational points.

## Main results

* `Module.free_of_finite_maximalSpectrum`: projective modules over semilocal domains.
* `Module.exists_free_localization_pair`: projective modules near two points.
-/

open TensorProduct

/-- Over a domain with finitely many maximal ideals finite projective modules are free. -/
theorem Module.free_of_finite_maximalSpectrum {R : Type*} [CommRing R] [IsDomain R]
    [Finite (MaximalSpectrum R)] (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] : Module.Free R M :=
  Module.free_of_flat_of_finrank_eq _ _ (Module.finrank R M) fun P => by
    let := Ideal.Quotient.field P.asIdeal
    have h := congrFun (Module.rankAtStalk_eq_finrank_of_free (R := R ⧸ P.asIdeal)
      (M := (R ⧸ P.asIdeal) ⊗[R] M)) ⊥
    rw [Module.rankAtStalk_baseChange, ← Ideal.finrank_fiber_eq_rankAtStalk,
      Ideal.finrank_fiber_eq_finrank] at h
    exact h.symm

/-- A finite projective module over a domain is free near two rational points. -/
theorem Module.exists_free_localization_pair {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] (z₀ z₁ : R →ₐ[k] k) :
    ∃ r : R, z₀ r ≠ 0 ∧ z₁ r ≠ 0 ∧
      Module.Free (Localization.Away r) (LocalizedModule (.powers r) M) := by
  let S : Submonoid R := (nonZeroDivisors k).comap z₀ ⊓ (nonZeroDivisors k).comap z₁
  have hS : ∀ r, r ∈ S ↔ z₀ r ≠ 0 ∧ z₁ r ≠ 0 := fun r => by simp [S]
  have hS0 : S ≤ nonZeroDivisors R := fun r hr =>
    mem_nonZeroDivisors_of_ne_zero fun h => ((hS r).1 hr).1 (by rw [h, map_zero])
  have : IsDomain (Localization S) := IsLocalization.isDomain_localization hS0
  have hz : ∀ z : R →ₐ[k] k, (∀ r ∈ S, z r ≠ 0) → ∀ P : Ideal (Localization S), P.IsMaximal →
      P.under R ≤ RingHom.ker z → P = (RingHom.ker z).map (algebraMap R _) := fun z hz P hP h => by
    refine hP.eq_of_le ((IsLocalization.map_algebraMap_ne_top_iff_disjoint S _ _).2 ?_)
      ((IsLocalization.map_under S (Localization S) P).symm.le.trans (Ideal.map_mono h))
    exact Set.disjoint_left.2 hz
  have : Finite (MaximalSpectrum (Localization S)) := by
    refine ((MaximalSpectrum.equivSubtype _).finite_iff).2 (Set.Finite.to_subtype
      ((Set.toFinite {(RingHom.ker z₀).map (algebraMap R (Localization S)),
        (RingHom.ker z₁).map (algebraMap R (Localization S))}).subset fun P hP => ?_))
    have h : (P.under R : Set R) ⊆ RingHom.ker z₀ ∪ RingHom.ker z₁ := fun r hr => by
      by_contra h
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hr (IsLocalization.map_units (Localization S)
        ⟨r, (hS r).2 ⟨fun h2 => h (.inl h2), fun h2 => h (.inr h2)⟩⟩))
    exact (Ideal.subset_union.1 h).imp (hz z₀ (fun r hr => ((hS r).1 hr).1) _ hP)
      (hz z₁ (fun r hr => ((hS r).1 hr).2) _ hP)
  have := Module.free_of_finite_maximalSpectrum (R := Localization S) (LocalizedModule S M)
  have := Module.finitePresentation_of_projective R M
  obtain ⟨r, hr, h, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers S
    (LocalizedModule.mkLinearMap S M) (Localization S)
  exact ⟨r, ((hS r).1 hr).1, ((hS r).1 hr).2, h⟩
