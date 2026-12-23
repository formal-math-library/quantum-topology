/-
The singular cohomology of compact neighbourhood retracts is of finite type.
-/
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularHomology.ConvexUnionFinite
import Canon.Lemmas.SingularHomology.RationalRank
import Mathlib.RingTheory.Localization.Finiteness

/-!
# Compact neighbourhood retracts have cohomology of finite type

A compact subset of a real normed space which is a retract of a neighbourhood is a retract of a
finite union of open balls, so its homology is finitely generated and vanishes in high degrees.
Over the rationals the cohomology of such a space is finite dimensional, vanishes in high degrees
and computes the Euler characteristic.

## Main results

* `AlgebraicTopology.IsHomologyFinite.of_retract`: finite type passes to retracts.
* `AlgebraicTopology.exists_isHomologyFinite_of_retraction`: compact neighbourhood retracts have
  homology of finite type.
* `AlgebraicTopology.IsHomologyFinite.finite_singularCohomologyB_rat`,
  `AlgebraicTopology.IsHomologyFinite.subsingleton_singularCohomologyB_rat`,
  `AlgebraicTopology.IsHomologyFinite.eulerCharacteristic_eq_sum_finrank_rat`: the rational
  cohomology of a space of finite type.
-/

universe u

open CategoryTheory Module Set

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homology of finite type passes to retracts. -/
theorem IsHomologyFinite.of_retract {N : ℕ} (h : IsHomologyFinite Y N) (i : C(X, Y))
    (r : C(Y, X)) (hr : r.comp i = ContinuousMap.id X) : IsHomologyFinite X N := by
  have key : ∀ (n : ℕ) (x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)),
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom r)).hom
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom i)).hom x) = x := by
    intro n x
    have hc : TopCat.ofHom i ≫ TopCat.ofHom r = 𝟙 (TopCat.of X) := by
      rw [← TopCat.ofHom_comp, hr]; rfl
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp, hc,
      CategoryTheory.Functor.map_id]
    rfl
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · have := h.1 n
    exact Module.Finite.of_surjective _ fun x => ⟨_, key n x⟩
  · have := h.2 n hn
    exact (Function.LeftInverse.injective (key n)).subsingleton

/-- A compact subset of a real normed space which is a retract of an open set containing it has
homology of finite type. -/
theorem exists_isHomologyFinite_of_retraction {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (r : C(U, K)) (hr : ∀ x : K, r ⟨x, hKU x.2⟩ = x) : ∃ N, IsHomologyFinite K N := by
  choose! ε hε hball using fun x (hx : x ∈ K) => Metric.isOpen_iff.1 hU x (hKU hx)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball (x : E) (ε x))
    (fun _ => Metric.isOpen_ball) fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hε x hx)⟩
  set V : Set E := ⋃ x ∈ t, Metric.ball (x : E) (ε x) ∩ univ with hV
  have hKV : K ⊆ V := fun x hx => by simpa [hV] using ht hx
  have hVU : V ⊆ U := iUnion₂_subset fun x _ => inter_subset_left.trans (hball x x.2)
  refine ⟨t.card + 1, (isHomologyFinite_biUnion_convex_inter convex_univ t
    (fun _ _ => Metric.isOpen_ball) fun x _ => convex_ball (x : E) (ε x)).of_retract
    ⟨fun x => ⟨x, hKV x.2⟩, by fun_prop⟩
    (r.comp ⟨fun x => ⟨x, hVU x.2⟩, by fun_prop⟩) ?_⟩
  exact ContinuousMap.ext hr

/-- The rational homology of a space of finite type is finite dimensional. -/
theorem IsHomologyFinite.finite_homology_rat {N : ℕ} (h : IsHomologyFinite X N) (n : ℕ) :
    Module.Finite ℚ ((singularChainComplexB ℚ X).homology n) := by
  have := isLocalizedModule_homologyIntToRat X n
  have : Module.Finite ℤ ((singularChainComplexB ℤ X).homology n) := h.1 n
  exact Module.Finite.of_isLocalizedModule (nonZeroDivisors ℤ) (homologyIntToRat X n)

/-- Over `ℚ` cohomology is the dual of homology. -/
theorem nonempty_singularCohomologyB_rat_equiv_dual (X : Type) [TopologicalSpace X] (n : ℕ) :
    Nonempty (singularCohomologyB ℚ X ℚ n ≃ₗ[ℚ]
      Dual ℚ ((singularChainComplexB ℚ X).homology n)) :=
  ⟨LinearEquiv.ofBijective (singularCohomologyB.kronecker ℚ X ℚ n)
    (singularCohomologyB.kronecker_bijective_of_field ℚ X ℚ n)⟩

variable {Z : Type} [TopologicalSpace Z] {N : ℕ}

/-- The rational cohomology of a space of finite type is finite dimensional. -/
theorem IsHomologyFinite.finite_singularCohomologyB_rat (h : IsHomologyFinite Z N) (n : ℕ) :
    Module.Finite ℚ (singularCohomologyB ℚ Z ℚ n) := by
  have := h.finite_homology_rat n
  obtain ⟨e⟩ := nonempty_singularCohomologyB_rat_equiv_dual Z n
  exact Module.Finite.equiv e.symm

/-- The dimension of a rational cohomology group of a space of finite type is a Betti number. -/
theorem IsHomologyFinite.finrank_singularCohomologyB_rat (h : IsHomologyFinite Z N) (n : ℕ) :
    finrank ℚ (singularCohomologyB ℚ Z ℚ n) = (bettiNumber n Z).toNat := by
  have := h.finite_homology_rat n
  obtain ⟨e⟩ := nonempty_singularCohomologyB_rat_equiv_dual Z n
  rw [e.finrank_eq, Subspace.dual_finrank_eq, finrank_homology_rat_eq_bettiNumber]

/-- The rational cohomology of a space of finite type vanishes in high degrees. -/
theorem IsHomologyFinite.subsingleton_singularCohomologyB_rat (h : IsHomologyFinite Z N)
    {n : ℕ} (hn : N ≤ n) : Subsingleton (singularCohomologyB ℚ Z ℚ n) := by
  have := h.finite_singularCohomologyB_rat n
  have := h.2 n hn
  rw [← finrank_zero_iff (R := ℚ), h.finrank_singularCohomologyB_rat, toNat_bettiNumber,
    finrank_zero_of_subsingleton]

/-- The Euler characteristic of a space of finite type is the alternating sum of the dimensions
of its rational cohomology groups. -/
theorem IsHomologyFinite.eulerCharacteristic_eq_sum_finrank_rat (h : IsHomologyFinite Z N) :
    eulerCharacteristic Z = ∑ n ∈ Finset.range N,
      (-1) ^ n * (finrank ℚ (singularCohomologyB ℚ Z ℚ n) : ℤ) := by
  simp only [h.finrank_singularCohomologyB_rat]
  refine eulerCharacteristic_eq_sum_range N fun n hn => ?_
  have := h.2 n hn
  rw [bettiNumber_eq_rank, rank_subsingleton']

end AlgebraicTopology
