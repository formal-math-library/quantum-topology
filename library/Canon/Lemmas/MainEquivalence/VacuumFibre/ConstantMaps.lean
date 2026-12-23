import Canon.Lemmas.ClassicalLanglands.LocalFrame.LocallyDomain
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.OpenLocus
import Canon.Lemmas.SatakeCategory.StableSubmodule

/-!
# Maps of varieties with derivative zero

A map from a smooth variety over an algebraically closed field of characteristic zero whose
derivative is zero has finitely many values.

## Main results

* `MainEquivalence.finite_range_comp`: the values of a map with derivative zero.
-/

noncomputable section

universe u

open DerivedGeometry SatakeTheory.CoarseFunctor.Presentation

namespace MainEquivalence

section

variable {k T : Type*} [CommRing k] [CommRing T] [Algebra k T] [Algebra.Smooth k T]

/-- A function on a smooth variety that all derivations kill has differential zero. -/
theorem kaehlerDifferential_eq_zero {f : T} (hf : ∀ D : Derivation k T T, D f = 0) :
    KaehlerDifferential.D k T f = 0 := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective T Ω[T⁄k])
  have h : s (KaehlerDifferential.D k T f) = 0 :=
    Finsupp.ext fun y ↦ hf (((Finsupp.lapply y).comp s).compDer (KaehlerDifferential.D k T))
  rw [← LinearMap.id_apply (R := T) (KaehlerDifferential.D k T f), ← hs, LinearMap.comp_apply, h,
    map_zero]

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {T : Type u} [CommRing T]
  [Algebra k T] [Algebra.Smooth k T] {R : Type*} [CommRing R] [Algebra k R] {φ : R →ₐ[k] T}

omit [IsAlgClosed k] in
/-- A map with derivative zero is constant near each point. -/
theorem exists_forall_comp_eq (hφ : ∀ (D : Derivation k T T) r, D (φ r) = 0) (q : T →ₐ[k] k) :
    ∃ g : T, q g ≠ 0 ∧ ∀ q' : T →ₐ[k] k, q' g ≠ 0 → q'.comp φ = q.comp φ := by
  have : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  have : IsRegularRing T := (Algebra.smooth_iff_isRegularRing k _).1 inferInstance
  have : IsDomain (Localization.AtPrime (RingHom.ker q)) := IsRegularLocalRing.isDomain _
  obtain ⟨g, hg, hdom⟩ := exists_away_isDomain (RingHom.ker q)
  refine ⟨g, hg, fun q' hq' ↦ AlgHom.ext fun r ↦ ?_⟩
  let B := Localization.Away g
  have : IsDomain B := hdom B
  have : Algebra.Smooth k B := .comp k T B
  have hlift {y : T →ₐ[k] k} (hy : y g ≠ 0) : ∃ y' : B →ₐ[k] k, ∀ a, y' (algebraMap T B a) = y a :=
    ⟨IsLocalization.Away.liftAlgHom g (isUnit_iff_ne_zero.2 hy),
      IsLocalization.Away.lift_eq g (isUnit_iff_ne_zero.2 hy)⟩
  obtain ⟨y, hy⟩ := hlift hg
  obtain ⟨y', hy'⟩ := hlift hq'
  obtain ⟨c, hc⟩ := SatakeCategory.exists_algebraMap_eq_of_derivation_eq_zero y
    (f := algebraMap T B (φ r)) fun D ↦ by
      rw [← D.liftKaehlerDifferential_comp_D, ← KaehlerDifferential.map_D k k T B,
        kaehlerDifferential_eq_zero fun D ↦ hφ D r, map_zero, map_zero]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ← hy, ← hy', ← hc, y.commutes, y'.commutes]

/-- **A map with derivative zero has finitely many values.** -/
theorem finite_range_comp (hφ : ∀ (D : Derivation k T T) r, D (φ r) = 0) :
    (Set.range fun q : T →ₐ[k] k ↦ q.comp φ).Finite := by
  choose g hg h using exists_forall_comp_eq hφ
  have htop : Ideal.span (Set.range g) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨x, -⟩ := exists_algHom_ne_zero (k := k) (not_isNilpotent_one (R := T ⧸ m))
    refine hg (x.comp (Ideal.Quotient.mkₐ k m)) ?_
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨_, rfl⟩)), map_zero]
  obtain ⟨t, ht, ht'⟩ := (Ideal.span_eq_top_iff_finite _).1 htop
  choose p hp using fun a : t ↦ ht a.2
  refine (Set.finite_range fun a : t ↦ (p a).comp φ).subset ?_
  rintro _ ⟨q, rfl⟩
  obtain ⟨a, ha, hqa⟩ : ∃ a ∈ t, q a ≠ 0 := by
    by_contra! hne
    have h1 : Ideal.span (t : Set T) ≤ RingHom.ker q := Ideal.span_le.2 hne
    exact one_ne_zero ((map_one q).symm.trans (h1 (ht' ▸ trivial : (1 : T) ∈ _)))
  exact ⟨⟨a, ha⟩, (h _ q (by rwa [hp ⟨a, ha⟩])).symm⟩

end MainEquivalence
