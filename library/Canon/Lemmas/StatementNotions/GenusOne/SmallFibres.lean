/-
Projective schemes with small fibres.
-/
import Canon.Lemmas.RingTheory.RegularLocal.DimensionFormula
import Canon.Lemmas.StatementNotions.GenusOne.ChartResidue

/-!
# Projective schemes with small fibres

## Main definition

* `StatementNotions.GenusOne.HasSmallFibres`: over a prime of height `c` the fibre has a dimension `e`
  with `e = 0` or `2 e + 1 ≤ c`.

## Main results

* `StatementNotions.GenusOne.HasSmallFibres.of_flat`: flat base change.
* `StatementNotions.GenusOne.HasSmallFibres.exists_height_le`,
  `StatementNotions.GenusOne.HasSmallFibres.height_comap_le_one`: heights of the points of the charts.
-/

universe u

open scoped Pointwise

namespace StatementNotions.GenusOne

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K] {ι : Type} {x : ι → K}

variable (R) in
/-- The projective scheme with the homogeneous coordinates `x` has small fibres: over a prime of
height `c` some `e + 1` linear forms have no common zero, and `e = 0` or `2 e + 1 ≤ c`. -/
def HasSmallFibres (x : ι → K) : Prop :=
  ∀ (ξ : Ideal R) [ξ.IsPrime], ∃ (e : ℕ) (z : Fin (e + 1) → K),
    (e = 0 ∨ 2 * e + 1 ≤ ξ.height) ∧ (∀ j, z j ∈ Submodule.span R (Set.range x)) ∧
    ∃ a ∉ ξ, ∃ m : ℕ, ∀ w ∈ Submodule.span R (Set.range x) ^ (m + 1),
      a • w ∈ Submodule.span R (Set.range z) * Submodule.span R (Set.range x) ^ m

/-- Small fibres remain small after a flat base change. -/
theorem HasSmallFibres.of_flat {H : Type u} [CommRing H] [Algebra H R] [Algebra H K]
    [IsScalarTower H R K] [Module.Flat H R] [IsNoetherianRing H] [IsNoetherianRing R]
    (h : HasSmallFibres H x) : HasSmallFibres R x := by
  intro ξ _
  obtain ⟨e, z, he, hz, a, ha, m, h⟩ := h (ξ.comap (algebraMap H R))
  refine ⟨e, z, he.imp_right fun he => he.trans ?_,
    fun j => Submodule.span_le_restrictScalars H R _ (hz j), algebraMap H R a, ha, m,
    fun w hw => ?_⟩
  · have : ξ.LiesOver (ξ.comap (algebraMap H R)) := ⟨rfl⟩
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (ξ.comap (algebraMap H R)) ξ]
    exact le_self_add
  · rw [Submodule.span_pow] at hw ⊢
    rw [Submodule.span_mul_span]
    refine (Submodule.span_le (p := (Submodule.span R (Set.range z * Set.range x ^ m)).comap
      (LinearMap.lsmul R K (algebraMap H R a)))).2 (fun w hw => ?_) hw
    have h1 := h w (by rw [Submodule.span_pow]; exact Submodule.subset_span hw)
    rw [Submodule.span_pow, Submodule.span_mul_span] at h1
    refine Submodule.mem_comap.2 ?_
    rw [LinearMap.lsmul_apply, algebraMap_smul]
    exact Submodule.span_le_restrictScalars H R _ h1

/-- **Over a regular ring, the points of the charts have a large height.** -/
theorem HasSmallFibres.exists_height_le [IsRegularRing R] [FaithfulSMul R K] [Finite ι]
    (h : HasSmallFibres R x) (hx : ∀ i, x i ≠ 0) (ξ : Ideal R) [ξ.IsPrime] :
    ∃ (e : ℕ) (z : Fin (e + 1) → K), (e = 0 ∨ 2 * e + 1 ≤ ξ.height) ∧
      (∀ j, z j ∈ Submodule.span R (Set.range x)) ∧
      (∃ a ∉ ξ, ∃ m : ℕ, ∀ w ∈ Submodule.span R (Set.range x) ^ (m + 1),
        a • w ∈ Submodule.span R (Set.range z) * Submodule.span R (Set.range x) ^ m) ∧
      ∀ i (P : Ideal (chartRing R x i)), P.IsPrime →
        P.comap (algebraMap R (chartRing R x i)) = ξ → ξ.height ≤ P.height + e := by
  obtain ⟨e, z, he, hz, a, ha, m, h⟩ := h ξ
  refine ⟨e, z, he, hz, ⟨a, ha, m, h⟩, fun i P _ hP => ?_⟩
  have : P.LiesOver ξ := ⟨hP.symm⟩
  have : FaithfulSMul R (chartRing R x i) := (faithfulSMul_iff_algebraMap_injective R _).2
    fun a b h => FaithfulSMul.algebraMap_injective R K (congrArg Subtype.val h)
  have : Algebra.FiniteType R (chartRing R x i) :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  exact Ideal.height_le_height_add_of_trdeg_le P (trdeg_le_of_linear_forms (hx i) hz ha h P)

/-- **Points of codimension one** on the charts lie over points of codimension at most one of each
integral extension of the base over which the charts are defined. -/
theorem HasSmallFibres.height_comap_le_one [IsRegularRing R] [FaithfulSMul R K] [Finite ι]
    (h : HasSmallFibres R x) (hx : ∀ i, x i ≠ 0) {H : Type*} [CommRing H] [Algebra R H]
    [Algebra.IsIntegral R H] {i : ι} (f : H →ₐ[R] chartRing R x i) (P : Ideal (chartRing R x i))
    [P.IsPrime] (hP : P.height ≤ 1) : (P.comap f).height ≤ 1 := by
  have hf : (P.comap f).comap (algebraMap R H) = P.comap (algebraMap R (chartRing R x i)) :=
    Ideal.ext fun r => by simp only [Ideal.mem_comap, AlgHom.commutes]
  obtain ⟨e, -, he, -, -, h1⟩ := h.exists_height_le hx (P.comap (algebraMap R (chartRing R x i)))
  have h2 := (h1 i P inferInstance rfl).trans (add_le_add_left hP _)
  have h3 : (P.comap f).height ≤ (P.comap (algebraMap R (chartRing R x i))).height := by
    have h3 := Order.height_le_height_apply_of_strictMono (PrimeSpectrum.comap (algebraMap R H))
      (fun _ _ h => Ideal.IsIntegral.comap_lt_comap h) ⟨P.comap f, inferInstance⟩
    rwa [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight,
      PrimeSpectrum.comap_asIdeal, hf] at h3
  rcases he with rfl | he
  · exact h3.trans (by simpa using h2)
  · have h4 := he.trans h2
    norm_cast at h4
    obtain rfl : e = 0 := by omega
    exact h3.trans (by simpa using h2)

end StatementNotions.GenusOne
