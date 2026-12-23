import Mathlib.RingTheory.RingHom.LocallyStandardSmooth

/-!
# The rank of differentials

The differentials of an algebra that is locally standard smooth have its relative dimension as
rank.  The rank does not rise in unramified algebras.

## Main results

* `Module.rankAtStalk_le_add_of_exact`: the rank is subadditive along right exact sequences.
* `Algebra.rankAtStalk_kaehlerDifferential`: the rank is the relative dimension.
* `Algebra.rankAtStalk_kaehlerDifferential_le_add`: unramified algebras over smooth ones.
-/

universe u

open TensorProduct

/-- The rank is subadditive along right exact sequences. -/
theorem Module.rankAtStalk_le_add_of_exact {R M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup M₁]
    [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    [Module.Finite R M₁] [Module.Finite R M₂] [Module.Finite R M₃] [Flat R M₁] [Flat R M₂]
    [Flat R M₃] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (h : Function.Exact f g)
    (hg : Function.Surjective g) (p : PrimeSpectrum R) :
    rankAtStalk M₂ p ≤ rankAtStalk M₁ p + rankAtStalk M₃ p := by
  rw [rankAtStalk_eq, rankAtStalk_eq, rankAtStalk_eq]
  let K := p.asIdeal.ResidueField
  change finrank K (K ⊗[R] M₂) ≤ finrank K (K ⊗[R] M₁) + finrank K (K ⊗[R] M₃)
  have h' : Function.Exact (f.baseChange K) (g.baseChange K) := lTensor_exact K h hg
  rw [← (g.baseChange K).finrank_range_add_finrank_ker, add_comm, LinearMap.exact_iff.1 h']
  exact add_le_add (f.baseChange K).finrank_range_le (Submodule.finrank_le _)

namespace Algebra

section Relative

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
  (h : (algebraMap R S).Locally (RingHom.IsStandardSmoothOfRelativeDimension n))

include h

/-- An algebra that is locally standard smooth of some relative dimension is smooth. -/
theorem Smooth.of_locally : Smooth R S :=
  RingHom.smooth_algebraMap.1 (RingHom.smooth_iff_locally_isStandardSmooth.2
    (RingHom.locally_of_locally (fun h ↦ h.isStandardSmooth) h))

/-- **The rank of the differentials** of a smooth algebra is its relative dimension. -/
theorem rankAtStalk_kaehlerDifferential (p : PrimeSpectrum S) :
    Module.rankAtStalk Ω[S⁄R] p = n := by
  have := Smooth.of_locally h
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨g, hg, hgp⟩ : ∃ g ∈ s, g ∉ p.asIdeal := by
    by_contra! hle
    exact p.isPrime.ne_top (top_unique (hs ▸ Ideal.span_le.2 hle))
  let T := Localization.Away g
  obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap S T)) := by
    rw [PrimeSpectrum.localization_away_comap_range T g]
    exact hgp
  have : IsStandardSmoothOfRelativeDimension n R T := by
    have := hs' g hg
    rwa [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
      at this
  have := q.nontrivial
  have := Etale.of_isLocalizationAway (A := T) g
  have := IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := R) (S := T) n
  rw [← Module.rankAtStalk_isBaseChange (KaehlerDifferential.isBaseChange_of_formallyEtale R S T),
    Module.rankAtStalk_eq_finrank_of_free]
  exact Module.finrank_eq_of_rank_eq
    (IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n)

end Relative

/-- The rank of the differentials of an algebra is at most the sum of the ranks for the base and for
the algebra over it. -/
theorem rankAtStalk_kaehlerDifferential_le (k : Type u) {R S : Type u} [CommRing k] [CommRing R]
    [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Smooth k R]
    [Smooth k S] [Module.Finite S Ω[S⁄R]] [Module.Flat S Ω[S⁄R]] (p : PrimeSpectrum S) :
    Module.rankAtStalk Ω[S⁄k] p ≤ Module.rankAtStalk Ω[R⁄k] (p.comap (algebraMap R S)) +
      Module.rankAtStalk Ω[S⁄R] p := by
  rw [← Module.rankAtStalk_baseChange]
  exact Module.rankAtStalk_le_add_of_exact (KaehlerDifferential.exact_mapBaseChange_map k R S)
    (KaehlerDifferential.map_surjective k R S) p

/-- **The rank of the differentials of an unramified algebra** over a smooth one of relative
dimension `n` is at most `n` larger than that of the base. -/
theorem rankAtStalk_kaehlerDifferential_le_add {k R S T : Type u} [CommRing k] [CommRing R]
    [CommRing S] [CommRing T] [Algebra k R] [Algebra k S] [Algebra k T] [Smooth k R] [Smooth k T]
    {n : ℕ} {f : R →ₐ[k] S}
    (hf : f.toRingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)) {g : S →ₐ[k] T}
    (hg : g.toRingHom.FormallyUnramified) (p : PrimeSpectrum T) :
    Module.rankAtStalk Ω[T⁄k] p ≤
      Module.rankAtStalk Ω[R⁄k] (p.comap (g.comp f).toRingHom) + n := by
  let := f.toRingHom.toAlgebra
  let := g.toRingHom.toAlgebra
  have : IsScalarTower k R S := .of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have : IsScalarTower k S T := .of_algebraMap_eq fun r ↦ (g.commutes r).symm
  have : FormallyUnramified S T := hg
  have : Smooth R S := .of_locally hf
  have : Smooth k S := .comp k R S
  have h₁ := rankAtStalk_kaehlerDifferential_le k (R := S) p
  have h₂ := rankAtStalk_kaehlerDifferential_le k (R := R) (p.comap (algebraMap S T))
  rw [Module.rankAtStalk_eq_zero_of_subsingleton (M := Ω[T⁄S])] at h₁
  rw [rankAtStalk_kaehlerDifferential hf] at h₂
  exact h₁.trans h₂

end Algebra
