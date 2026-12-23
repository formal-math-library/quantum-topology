/-
The “to” homology of a torsion class is graded and has nothing in low degrees.
-/
import Canon.Lemmas.HeegaardFloer.HomogeneousClasses
import Canon.Lemmas.MonopoleFloer.Unique

/-!
# The grading of the “to” homology

The monopole Floer groups of torsion classes are completed in the direction of decreasing degree.
The “to” homology has nothing in low degrees, so the completion has no effect on it.

## Main results

* `MonopoleFloer.IsGradedComplex.exists_isInternal`: the homology of a graded complex.
* `MonopoleFloer.IsCheckHomology.exists_isInternal`: **the “to” homology**.
-/

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology Manifold Set
open FloerAnalysis.PolynomialHomology
open FurtherProofs.MonopoleKnot (SliceDatum)
open scoped ContDiff DirectSum Manifold Polynomial

namespace MonopoleFloer

/-- A grading of a group gives one of each isomorphic group. -/
private theorem isInternal_map {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {A : ℤ → AddSubgroup M} (h : DirectSum.IsInternal A) (f : M ≃+ N) :
    DirectSum.IsInternal fun j => (A j).map f.toAddMonoidHom := by
  let B (j : ℤ) := (A j).map f.toAddMonoidHom
  let e (j : ℤ) : A j ≃+ B j := f.addSubgroupMap (A j)
  have h1 : f.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom A) =
      (DirectSum.coeAddMonoidHom B).comp (DFinsupp.mapRange.addEquiv e).toAddMonoidHom :=
    DirectSum.addHom_ext fun j x => (congrArg f (DirectSum.coeAddMonoidHom_of A j x)).trans <|
      (DirectSum.coeAddMonoidHom_of B j (e j x)).symm.trans (congrArg (DirectSum.coeAddMonoidHom B)
        (DFinsupp.mapRange_single (hf := fun j => map_zero (e j))).symm)
  exact (Function.Bijective.of_comp_iff _ (DFinsupp.mapRange.addEquiv e).bijective).1
    ((congrArg (Function.Bijective ∘ DFunLike.coe) h1).mp (f.bijective.comp h))

/-- **The homology of a graded complex** is graded.  The action lowers the degree by two, and there
is nothing in low degrees. -/
theorem IsGradedComplex.exists_isInternal {R G V : Type*} [CommRing R] {deg : G → ℤ}
    {δ U : Module.End R (G →₀ R)} (h : IsGradedComplex deg δ U) [AddCommGroup V] [Module R[X] V]
    (f : polynomialHomology U δ ≃ₗ[R[X]] V) :
    ∃ 𝒱 : ℤ → AddSubgroup V, DirectSum.IsInternal 𝒱 ∧
      (∀ j, ∀ v ∈ 𝒱 j, (Polynomial.X : R[X]) • v ∈ 𝒱 (j - 2)) ∧ ∃ m, ∀ j < m, 𝒱 j = ⊥ := by
  have hδ : LowersByOne δ deg := fun b b' h0 =>
    (mem_supported R _).1 (h.hasDegree_differential b) (mem_support_iff.2 h0)
  refine ⟨_, isInternal_map (isInternal_homologyPiece h.commute hδ) f.toAddEquiv, ?_, ?_⟩
  · rintro j _ ⟨c, hc, rfl⟩
    obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece h.commute hc
    refine ⟨Polynomial.X • cycleClass h.commute v hv, ?_, f.map_smul _ _⟩
    rw [← pow_one Polynomial.X, pow_smul_cycleClass]
    exact cycleClass_mem_piece h.commute (h.hasDegree_action.apply_mem (fun a (ha : deg a = j) b
      hb => show deg b = j - 2 by rw [hb, ha, sub_eq_add_neg]) hs)
  · obtain ⟨m, hm⟩ := ((h.finite 0).image deg).bddBelow
    refine ⟨min m 0, fun j hj => (AddSubgroup.map_eq_bot_iff_of_injective _
      f.toAddEquiv.injective).2 ((AddSubgroup.eq_bot_iff_forall _).2 fun c hc =>
        eq_zero_of_mem_piece h.commute (fun b hb => ?_) hc)⟩
    have h1 := hm ⟨b, show deg b ≤ 0 by omega, hb⟩
    omega

/-- **The “to” homology needs no completion.**  If the first Chern class of the spin-c structure is
torsion, the “to” homology is graded by the integers.  The action lowers the degree by two, and
there is nothing in low degrees. -/
theorem IsCheckHomology.exists_isInternal {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    (hs : ∀ (θ : Y → ℂ) k, HasChernValue o s θ k → k = 0) {R : Type*} [CommRing R]
    {V : ModuleCat R[X]} (hV : IsCheckHomology o s V) :
    ∃ 𝒱 : ℤ → AddSubgroup V, DirectSum.IsInternal 𝒱 ∧
      (∀ j, ∀ v ∈ 𝒱 j, (Polynomial.X : R[X]) • v ∈ 𝒱 (j - 2)) ∧ ∃ m, ∀ j < m, 𝒱 j = ⊥ := by
  borelize Y
  obtain ⟨_, e, he, u, q, ⟨ho, ⟨hu, hus⟩, hu', hq, ha⟩, d, p, σ, ⟨f⟩⟩ := hV
  let D : SliceDatum := ⟨Y, e, he, u, hu', hu.2.1, q, hq, univ, fun _ _ _ _ => trivial⟩
  have hf := (hasFlatConnection_or_exists_hasChernValue he ho hu hus hu').resolve_right
    fun ⟨θ, k, hk, h⟩ => hk (hs θ k h)
  obtain ⟨deg, hdeg, -⟩ := SliceDatum.exists_isDegree_lifts (D := D) hf ha
  have h := (SliceDatum.isGradedComplex_of_hasFlatConnection (D := D) hf ha d σ hdeg).map
    (Int.castRingHom R)
  rw [SliceDatum.mapEntries_checkAction hdeg, SliceDatum.mapEntries_checkDifferential hdeg d σ] at h
  exact h.exists_isInternal f

end MonopoleFloer
