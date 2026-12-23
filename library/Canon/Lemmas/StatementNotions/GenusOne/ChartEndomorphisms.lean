/-
The complex of the endomorphisms of a vector bundle on the charts of a projective scheme.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Bundles
import Canon.Lemmas.StatementNotions.GenusOne.ChartHoms
import Canon.Lemmas.StatementNotions.GenusOne.ChartRegular
import Canon.Lemmas.StatementNotions.GenusOne.ChartsExact
import Canon.Lemmas.StatementNotions.GenusOne.LocalSequences
import Canon.Lemmas.StatementNotions.GenusOne.SmallFibres

/-!
# Endomorphisms of a vector bundle on the charts

Lemmas only: on a projective scheme with small fibres over a regular domain, the complex of the
endomorphisms of a vector bundle on the charts is exact, if the global endomorphisms are a
projective module.

## Main result

* `StatementNotions.GenusOne.IsBundle.isExact_sections_homLattice`
-/

universe u

open RingTheory.Sequence

namespace StatementNotions.GenusOne

variable {R K : Type u} [CommRing R] [IsDomain R] [IsRegularRing R] [Field K] [Algebra R K]
  [FaithfulSMul R K] [Algebra.IsAlgebraic R K] {ι : Type} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {x : ι → K} {V W : Type u} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]
  {C : ∀ i, Submodule (chartRing R x i) V} {C' : ∀ i, Submodule (chartRing R x i) W}

/-- **The complex of the homomorphisms between two bundles on the charts is exact**, if the global
homomorphisms are a projective module. -/
theorem IsBundle.isExact_sections_homLattice (hC : IsBundle x C) (hC' : IsBundle x C')
    (hsmall : HasSmallFibres R x) (hO : ∀ i, IsRegularRing (chartRing R x i))
    (hO' : ∀ i, IsIntegrallyClosedIn (chartRing R x i) K)
    [Module.Finite R (⨅ i, homLattice K ((C i).restrictScalars R) ((C' i).restrictScalars R) :
      Submodule R (V →ₗ[K] W))]
    [Module.Projective R (⨅ i, homLattice K ((C i).restrictScalars R) ((C' i).restrictScalars R) :
      Submodule R (V →ₗ[K] W))] :
    IsExact (sections x
      (fun i => homLattice K ((C i).restrictScalars R) ((C' i).restrictScalars R)) x) := by
  refine (hC.isChartFamily.homLattice hC.fg hC'.isChartFamily).isExact_sections fun ξ _ => ?_
  have hx := hC.isChartFamily.ne_zero
  obtain ⟨e, z, he, hz, ⟨a, ha, m, hm⟩, h⟩ := hsmall.exists_height_le hx ξ
  refine ⟨e, z, hz, ⟨m, fun w hw => ⟨a, ha, hm w hw⟩⟩, ?_⟩
  rcases Nat.eq_zero_or_pos e with h0 | h0
  · exact .inl h0
  have he := he.resolve_left h0.ne'
  refine .inr ⟨?_, ?_⟩
  · obtain ⟨rs, hrs, hlen, hw⟩ := exists_forall_isWeaklyRegular_localized (ξ := ξ) (n := e + 1)
      (O := fun i => chartRing R x i) fun i P hP hPξ => by
        refine (ENat.add_le_add_iff_right (ENat.natCast_ne_top e)).1 (le_trans ?_ (h i P hP hPξ))
        refine le_trans (le_of_eq ?_) he
        push_cast
        ring
    refine ⟨rs, hrs, hlen.ge, fun i => ?_⟩
    have := hC.projective i
    have := hC'.projective i
    exact isWeaklyRegular_atPrime_hom (O := chartRing R x i) (C := C i) (C' := C' i)
      (integralClosure_le_of_isIntegrallyClosedIn (hO' i)) (hC.fg i) (hC.span_eq_top i) (hC'.fg i)
      (hC'.span_eq_top i) (hw i) one_ne_zero fun φ => by simp [homLattice]
  · obtain ⟨rs, hrs, hlen, hw⟩ := IsRegularLocalRing.exists_isWeaklyRegular_of_le_height
      (R := R) (fun _ _ => inferInstance) (J := ξ) (n := e + 2) fun q _ hq => by
        refine le_trans ?_ (he.trans (Ideal.height_mono hq))
        exact_mod_cast (by omega : e + 2 ≤ 2 * e + 1)
    refine ⟨rs, hrs, hlen.ge, ?_⟩
    generalize (⨅ i, homLattice K ((C i).restrictScalars R) ((C' i).restrictScalars R) :
      Submodule R (V →ₗ[K] W)) = D at *
    obtain ⟨n, p, q, -, -, hpq⟩ := Module.Finite.exists_comp_eq_id_of_projective R D
    have h1 : IsWeaklyRegular D rs := isWeaklyRegular_of_sum_eq (fun j => LinearMap.proj j ∘ₗ q)
      (fun j => p ∘ₗ LinearMap.single R (fun _ => R) j) (fun v => by
        refine Eq.trans ?_ (LinearMap.congr_fun hpq v)
        simp only [LinearMap.comp_apply, LinearMap.proj_apply]
        rw [← map_sum]
        exact congrArg p (Finset.univ_sum_single (q v))) hw
    have h2 : IsWeaklyRegular (LocalizedModule ξ.primeCompl D) rs :=
      (isWeaklyRegular_map_algebraMap_iff (Localization ξ.primeCompl) _ rs).1
        (h1.of_isLocalizedModule _ ξ.primeCompl (LocalizedModule.mkLinearMap ξ.primeCompl D))
    have := isLocalizedModule_atPrime (K := K) ξ D
    exact ((IsLocalizedModule.iso ξ.primeCompl
      (Submodule.inclusion (le_atPrime ξ D))).isWeaklyRegular_congr rs).1 h2

end StatementNotions.GenusOne
