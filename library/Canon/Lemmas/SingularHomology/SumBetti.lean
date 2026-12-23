/-
The first Betti number of a disjoint union.
-/
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.SumChain
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# The Betti numbers of a disjoint union

In positive degrees the homology of a disjoint union of two spaces is the product of the two
homology groups, so the Betti numbers add.

## Main results

* `AlgebraicTopology.bettiNumber_sum`: `b_{n+1}(X ⊕ Y) = b_{n+1}(X) + b_{n+1}(Y)`.
* `AlgebraicTopology.bettiNumber_lt_aleph0_of_compactSpace`: the Betti numbers of a compact
  manifold are finite.
-/

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicTopology

/-- Over a domain the rank of a module which is the sum of two modules is the sum of their
ranks, whether or not the modules are free. -/
theorem rank_eq_add_of_bijective_coprod {R : Type*} [CommRing R] [IsDomain R] {M N P : Type u}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] P) (g : N →ₗ[R] P) (h : Function.Bijective (f.coprod g)) :
    Module.rank R P = Module.rank R M + Module.rank R N := by
  rw [← (LinearEquiv.ofBijective _ h).rank_eq,
    ← LinearMap.rank_range_add_rank_ker (LinearMap.fst R M N),
    LinearMap.range_eq_top_of_surjective _ LinearMap.fst_surjective, rank_top, LinearMap.ker_fst]
  congr 1
  exact (LinearEquiv.ofInjective (LinearMap.inr R M N) LinearMap.inr_injective).rank_eq.symm

variable (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]

/-- In positive degrees the Betti numbers of a disjoint union are the sums of those of the two
spaces. -/
theorem bettiNumber_sum (n : ℕ) :
    bettiNumber (n + 1) (X ⊕ Y) = bettiNumber (n + 1) X + bettiNumber (n + 1) Y := by
  let S := (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))
  let f₁ := S.map (TopCat.ofHom (⟨Sum.inl, continuous_inl⟩ : C(X, X ⊕ Y)))
  let f₂ := S.map (TopCat.ofHom (⟨Sum.inr, continuous_inr⟩ : C(Y, X ⊕ Y)))
  let Φ := (HomologicalComplex.homologyMap f₁ (n + 1)).hom.coprod
    (HomologicalComplex.homologyMap f₂ (n + 1)).hom
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := eq_zero_of_homologyMap_inl_add_homologyMap_inr_eq_zero
      (n := n + 1) (h := a) (h' := b) h
    exact Prod.ext ha hb
  have hsurj : Function.Surjective Φ := by
    intro c
    obtain ⟨z, rfl⟩ := Torsion.homologyπ_surjective _ (n + 1) c
    obtain ⟨a, b, hab⟩ :=
      exists_eq_map_inl_add_map_inr (((S.obj (TopCat.of (X ⊕ Y))).iCycles (n + 1)).hom z)
    have h0 := Torsion.d_iCycles_apply (S.obj (TopCat.of (X ⊕ Y))) (n + 1) n z
    erw [hab, map_add, Torsion.d_f_apply f₁, Torsion.d_f_apply f₂] at h0
    obtain ⟨ha, hb⟩ := eq_zero_of_map_inl_add_map_inr_eq_zero h0
    obtain ⟨za, hza⟩ := Torsion.exists_cycle_of_d_eq_zero _ n a ha
    obtain ⟨zb, hzb⟩ := Torsion.exists_cycle_of_d_eq_zero _ n b hb
    have hz : z = (HomologicalComplex.cyclesMap f₁ (n + 1)).hom za +
        (HomologicalComplex.cyclesMap f₂ (n + 1)).hom zb := by
      apply Torsion.iCycles_injective (S.obj (TopCat.of (X ⊕ Y))) (n + 1)
      rw [map_add, Torsion.iCycles_cyclesMap_apply, Torsion.iCycles_cyclesMap_apply, hza, hzb]
      exact hab
    refine ⟨(((S.obj (TopCat.of X)).homologyπ (n + 1)).hom za,
      ((S.obj (TopCat.of Y)).homologyπ (n + 1)).hom zb), ?_⟩
    show (HomologicalComplex.homologyMap f₁ (n + 1)).hom
        (((S.obj (TopCat.of X)).homologyπ (n + 1)).hom za) +
      (HomologicalComplex.homologyMap f₂ (n + 1)).hom
        (((S.obj (TopCat.of Y)).homologyπ (n + 1)).hom zb) = _
    rw [← Torsion.homologyπ_cyclesMap_apply, ← Torsion.homologyπ_cyclesMap_apply, hz, map_add]
  rw [bettiNumber_eq_rank, bettiNumber_eq_rank, bettiNumber_eq_rank]
  exact rank_eq_add_of_bijective_coprod _ _ ⟨hinj, hsurj⟩

/-- The Betti numbers of a compact manifold are finite. -/
theorem bettiNumber_lt_aleph0_of_compactSpace {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (n : ℕ)
    (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] :
    bettiNumber n M < Cardinal.aleph0 := by
  obtain ⟨N, hfin, -⟩ := exists_isHomologyFinite_of_compactSpace I M
  have := hfin n
  rw [bettiNumber_eq_rank]
  exact Module.rank_lt_aleph0 ℤ _

end AlgebraicTopology
