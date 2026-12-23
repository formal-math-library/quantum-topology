import Canon.Lemmas.OblomkovRozansky.HyperQuasiIso

/-!
# Quasi-isomorphisms on the stable locus and on the charts

A map of periodic complexes induces isomorphisms of the homology localised at the stable triples
exactly when it does over every intersection of charts.

## Main results

* `OblomkovRozansky.bijective_endomorphismHomologyMap_iff`: bijectivity on the homology of an
  endomorphism, in terms of cycles and boundaries.
* `OblomkovRozansky.PeriodicComplex.stableQuasiIsos_iff_localHom`: the comparison.
-/

noncomputable section

open MatrixFactorization CategoryTheory

namespace OblomkovRozansky

section EndomorphismHomology

variable {A : Type} [CommRing A] {M M' : Type} [AddCommGroup M] [Module A M] [AddCommGroup M']
  [Module A M'] {d : M →ₗ[A] M} {d' : M' →ₗ[A] M'}

/-- A map is bijective on homology when cycles that become boundaries are boundaries, and every
cycle is homologous to the image of one. -/
theorem bijective_endomorphismHomologyMap_iff (f : M →ₗ[A] M') (hf : ∀ m, f (d m) = d' (f m)) :
    Function.Bijective (endomorphismHomologyMap f hf) ↔
      (∀ x z, d x = 0 → f x = d' z → ∃ w, d w = x) ∧
        ∀ y, d' y = 0 → ∃ x z, d x = 0 ∧ y = f x + d' z := by
  refine and_congr ((injective_iff_map_eq_zero _).trans ⟨fun h x z hx hz => ?_, fun h c hc => ?_⟩)
    ⟨fun h y hy => ?_, fun h c => ?_⟩
  · obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1
      (h (Submodule.Quotient.mk ⟨x, hx⟩) ((Submodule.Quotient.mk_eq_zero _).2 ⟨z, hz.symm⟩))
    exact ⟨w, hw⟩
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
    obtain ⟨w, hw⟩ := h x z hx hz.symm
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨w, hw⟩
  · obtain ⟨c, hc⟩ := h (Submodule.Quotient.mk ⟨y, hy⟩)
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).1 hc.symm
    exact ⟨x, z, hx, (sub_eq_iff_eq_add'.1 (show d' z = y - f x from hz).symm)⟩
  · obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨x, z, hx, hxz⟩ := h y hy
    refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, Eq.symm ((Submodule.Quotient.eq _).2 ⟨z, ?_⟩)⟩
    show d' z = y - f x
    rw [hxz, add_sub_cancel_left]

/-- If a map is a quasi-isomorphism where an element `c` is invertible, then so it is after every
localisation in which `c` is invertible. -/
theorem bijective_map_endomorphismHomologyMap {N N' : Type} [AddCommGroup N] [Module A N]
    [AddCommGroup N'] [Module A N'] {c : A} (L : M →ₗ[A] N) (L' : M' →ₗ[A] N')
    [IsLocalizedModule (Submonoid.powers c) L] [IsLocalizedModule (Submonoid.powers c) L']
    {e : N →ₗ[A] N} {e' : N' →ₗ[A] N'} {f : M →ₗ[A] M'} {g : N →ₗ[A] N'}
    (he : ∀ m, e (L m) = L (d m)) (he' : ∀ m, e' (L' m) = L' (d' m)) (hfg : ∀ m, g (L m) = L' (f m))
    (hf : ∀ m, f (d m) = d' (f m)) (hg : ∀ m, g (e m) = e' (g m))
    (h : Function.Bijective (endomorphismHomologyMap g hg)) {S : Submonoid A} (hS : c ∈ S) :
    Function.Bijective (LocalizedModule.map S (endomorphismHomologyMap f hf)) := by
  obtain ⟨hinj, hsurj⟩ := (bijective_endomorphismHomologyMap_iff _ _).1 h
  have hpow : Submonoid.powers c ≤ S := Submonoid.powers_le.2 hS
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_⟩
  · induction y using LocalizedModule.induction_on with
    | h a s =>
      obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk s, LocalizedModule.mk_eq] at hy
      obtain ⟨u, hu⟩ := hy
      rw [smul_zero, smul_zero] at hu
      obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).1 hu
      have hv' : d' v = (u : A) • (s : A) • f m := hv
      obtain ⟨w, hw⟩ := hinj (L ((u : A) • (s : A) • m)) (L' v)
        (by simp only [he, map_smul, LinearMap.mem_ker.1 hm, map_zero, smul_zero])
        (by rw [hfg, he', hv', ← map_smul, ← map_smul])
      obtain ⟨⟨m', t⟩, ht⟩ := IsLocalizedModule.surj (Submonoid.powers c) L w
      have h1 : L (d m') = L ((t : A) • (u : A) • (s : A) • m) := by
        rw [← he, ← ht, Submonoid.smul_def, map_smul, hw, ← map_smul]
      obtain ⟨t', ht'⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers c) L).1 h1
      rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
      refine ⟨⟨t', hpow t'.2⟩ * ⟨t, hpow t.2⟩ * u, ?_⟩
      rw [smul_zero, smul_zero]
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨(t' : A) • m', ?_⟩
      show d ((t' : A) • m') = ((t' : A) * t * u) • (s : A) • m
      rw [map_smul, mul_smul, mul_smul]
      exact ht'
  · induction y using LocalizedModule.induction_on with
    | h b s =>
      obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      obtain ⟨x, z, hx, hxz⟩ := hsurj (L' m) (by rw [he', LinearMap.mem_ker.1 hm, map_zero])
      obtain ⟨⟨p, t⟩, ht⟩ := IsLocalizedModule.surj (Submonoid.powers c) L x
      obtain ⟨⟨v, r⟩, hr⟩ := IsLocalizedModule.surj (Submonoid.powers c) L' z
      have h1 : L (d p) = L 0 := by
        rw [← he, ← ht, Submonoid.smul_def, map_smul, hx, smul_zero, map_zero]
      obtain ⟨t', ht'⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers c) L).1 h1
      have h2 : L' ((t' * t * r : A) • m) = L' (f ((r * t' : A) • p) + d' ((t' * t : A) • v)) := by
        have hx' : (t : A) • x = L p := ht
        have hr' : (r : A) • z = L' v := hr
        rw [map_smul, hxz, smul_add, map_add, ← hfg, ← he', map_smul L, map_smul L', ← hx', ← hr']
        simp only [map_smul, smul_smul]
        congr 2
        ring
      obtain ⟨q, hq⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers c) L').1 h2
      have hp : (t' : A) • p ∈ LinearMap.ker d := by
        rw [LinearMap.mem_ker, map_smul]
        exact ht'.trans (smul_zero _)
      refine ⟨LocalizedModule.mk ((q * r : A) • Submodule.Quotient.mk ⟨(t' : A) • p, hp⟩)
        (⟨q * (t' * t * r), hpow (q * (t' * t * r)).2⟩ * s), ?_⟩
      rw [LocalizedModule.map_mk, LocalizedModule.mk_eq]
      refine ⟨1, (Submodule.Quotient.eq _).2 ⟨-((s * q * (t' * t) : A) • v), ?_⟩⟩
      show d' (-((s * q * (t' * t) : A) • v)) = (1 : A) • (s : A) • f ((q * r : A) • (t' : A) • p) -
        (1 : A) • (q * (t' * t * r) * s : A) • m
      have hq' : (q : A) • (t' * t * r : A) • m =
        (q : A) • (f ((r * t' : A) • p) + d' ((t' * t : A) • v)) := hq
      rw [one_smul, one_smul, mul_comm _ (s : A), mul_smul (s : A) (_ * _),
        mul_smul (q : A) (_ * _ * _), hq']
      simp only [map_neg, map_smul, smul_add, smul_smul]
      module

end EndomorphismHomology

open FreeTriple

namespace PeriodicComplex

variable {n : ℕ} {P Q : PeriodicComplex n}

/-- **Stable quasi-isomorphisms are the quasi-isomorphisms on the charts**: a map of periodic
complexes induces isomorphisms of the homology localised at every stable triple if and only if it
does so over every intersection of charts. -/
theorem stableQuasiIsos_iff_localHom (f : P ⟶ Q) : stableQuasiIsos n f ↔
    ∀ J : Finset (ChartIndex n), J.Nonempty → Function.Bijective (endomorphismHomologyMap
      (localHom J f.linear) (localHom_linear_differential f J)) := by
  refine ⟨fun hf J hJ => (bijective_endomorphismHomologyMap_iff _ _).2
    ⟨fun x z hx hz => exists_eq_localMap hf hJ hx hz, fun y hy => exists_localHom_add hf hJ hy⟩,
    fun H p hp => ?_⟩
  obtain ⟨w, hw⟩ := (mem_stableLocus_iff_exists_chart p).1 hp
  refine bijective_map_endomorphismHomologyMap (c := coverFunction {w}) (P.toLocal {w})
    (Q.toLocal {w})
    (LocalizedCech.localEnd_apply _ P.toLocal {w} P.differential)
    (LocalizedCech.localEnd_apply _ Q.toLocal {w} Q.differential)
    (IsLocalizedModule.map_apply (Submonoid.powers (coverFunction {w})) (P.toLocal {w})
      (Q.toLocal {w}) f.linear) _ _ (H {w} ⟨w, Finset.mem_singleton_self w⟩) ?_
  rw [coverFunction, Finset.prod_singleton]
  exact isUnit_iff_ne_zero.2 hw

end PeriodicComplex

end OblomkovRozansky
