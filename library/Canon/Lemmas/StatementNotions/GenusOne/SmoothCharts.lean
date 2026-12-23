/-
Common parts of smooth charts, and the sections of a vector bundle on them.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Bundles
import Canon.Lemmas.StatementNotions.GenusOne.ChartCentraliser
import Canon.Lemmas.StatementNotions.GenusOne.CommonCharts
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Smooth.Basic

/-!
# Bundles over smooth charts

Lemmas only: if the charts of a projective scheme are formally smooth over a ring, so are their
common parts, and the sections of a vector bundle there are a finite projective module.

## Main result

* `StatementNotions.GenusOne.IsBundle.exists_subalgebra`
-/

universe u

namespace StatementNotions.GenusOne

/-- A localisation of a smooth subalgebra is smooth. -/
theorem exists_algebra_of_isLocalization {R A K : Type*} [CommRing R] [CommRing A] [CommRing K]
    [Algebra R K] [Algebra A K] {S₀ S : Subalgebra R K} (h : S₀ ≤ S)
    (hloc : letI := (Subalgebra.inclusion h).toAlgebra; ∃ y : S₀, IsLocalization.Away y S)
    [Algebra A S₀] [IsScalarTower A S₀ K] [Algebra.FormallySmooth A S₀] [Module.Flat A S₀] :
    ∃ (_ : Algebra A S) (_ : IsScalarTower A S K),
      Algebra.FormallySmooth A S ∧ Module.Flat A S := by
  let : Algebra S₀ S := (Subalgebra.inclusion h).toAlgebra
  obtain ⟨y, hy⟩ := hloc
  let : Algebra A S := ((algebraMap S₀ S).comp (algebraMap A S₀)).toAlgebra
  have : IsScalarTower A S₀ S := .of_algebraMap_eq' rfl
  have := Algebra.FormallySmooth.of_isLocalization (Rₘ := S) (Submonoid.powers y)
  have := IsLocalization.flat S (Submonoid.powers y)
  exact ⟨inferInstance, .of_algebraMap_eq fun a => IsScalarTower.algebraMap_apply A S₀ K a,
    .comp A S₀ S, .trans A S₀ S⟩

/-- The common part of some charts is smooth over a base over which the charts are smooth, and the
sections of a bundle there are a finite projective module. -/
theorem IsBundle.exists_subalgebra {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [FaithfulSMul R K] [Algebra.IsAlgebraic R K] {ι : Type} [Finite ι] {x : ι → K} {V : Type u}
    [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    {C : ∀ i, Submodule (chartRing R x i) V} (hC : IsBundle x C)
    (hO : ∀ i, IsIntegrallyClosedIn (chartRing R x i) K) (A : Type*) [CommRing A] [Algebra A K]
    [∀ i, Algebra A (chartRing R x i)] [∀ i, IsScalarTower A (chartRing R x i) K]
    [∀ i, Algebra.FormallySmooth A (chartRing R x i)] [∀ i, Module.Flat A (chartRing R x i)]
    {t : Finset ι} (ht : t.Nonempty) :
    ∃ (O : Subalgebra R K) (P : Submodule O V) (_ : Algebra A O) (_ : IsScalarTower A O K),
      Algebra.FormallySmooth A O ∧ Module.Flat A O ∧ (∀ u : K, ∃ a ∈ O, a ≠ 0 ∧ a * u ∈ O) ∧
      P.FG ∧ Module.Projective O P ∧ Submodule.span K (P : Set V) = ⊤ ∧
      ∀ v, v ∈ P ↔ v ∈ sections x (fun i => (C i).restrictScalars R) x t := by
  obtain ⟨i, hi⟩ := ht
  have hx := hC.isChartFamily.ne_zero
  obtain ⟨y, -, hy⟩ := isLocalization_commonRing (R := R) hx hi
  obtain ⟨_, _, h1, h2⟩ := exists_algebra_of_isLocalization (A := A)
    (chartRing_le_commonRing x hi) ⟨y, hy⟩
  have := hC.projective i
  refine ⟨commonRing R x t, Submodule.span _ (C i : Set V), inferInstance, inferInstance, h1, h2,
    fun u => ?_, ?_, projective_span_commonRing hx hi, ?_, fun v => ?_⟩
  · obtain ⟨r, hr, h⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) u).exists_integral_multiple
    refine ⟨algebraMap R K r, Subalgebra.algebraMap_mem _ r,
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R K)).2 hr, ?_⟩
    rw [← Algebra.smul_def]
    exact chartRing_le_commonRing x hi (integralClosure_le_of_isIntegrallyClosedIn (hO i) h)
  · obtain ⟨T, hT⟩ := hC.fg i
    refine ⟨T, le_antisymm (Submodule.span_mono (hT ▸ Submodule.subset_span))
      (Submodule.span_le.2 fun v hv => ?_)⟩
    rw [← hT] at hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact Submodule.subset_span hv
    | zero => exact zero_mem _
    | add v w _ _ hv hw => exact add_mem hv hw
    | smul a v _ hv =>
      exact Submodule.smul_mem _ (⟨a, chartRing_le_commonRing x hi a.2⟩ : commonRing R x t) hv
  · rw [← top_le_iff, ← hC.span_eq_top i, Submodule.span_le]
    exact fun v hv => Submodule.subset_span (Submodule.subset_span hv)
  · rw [← SetLike.mem_coe, hC.isChartFamily.coe_span_eq_sections hi, SetLike.mem_coe]

end StatementNotions.GenusOne
