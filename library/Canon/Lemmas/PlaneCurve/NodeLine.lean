/-
The projective line of tangent lines in the nested Hilbert scheme of a singular germ.
-/
import Canon.Lemmas.Grassmannian.ProjectiveLine
import Canon.Lemmas.PlaneCurve.LowColength
import Canon.Lemmas.PlaneCurve.TangentDirections
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The nested scheme `C^{[1 ≤ 2]}` of a singular germ

For a germ in `(x, y)^2` the pairs `(𝔪, J)` with `J` of colength two are given by the tangent
directions, so `C^{[1 ≤ 2]}` is a two-sphere and has rational cohomology in degree two.

## Main results

* `PlaneCurve.exists_surjective_nestedHilbertImage_one_one`.
* `PlaneCurve.nonempty_homeomorph_nestedHilbertSpace_one_one`.
* `PlaneCurve.nontrivial_singularCohomology_nestedHilbertSpace_one_one`.
-/

open Module AlgebraicTopology

namespace PlaneCurve

attribute [local instance] Grassmannian.classicalTopology

/-- The ring structure of the local ring of a germ, named for a shorter instance search. -/
noncomputable local instance localRingCommRingNodeLine (f : convergentSeries) :
    CommRing (LocalRing f) :=
  Ideal.Quotient.commRing _

variable {f : convergentSeries}

/-- For a germ in `(x, y)^2` the points of `C^{[1 ≤ 2]}` are the pairs of the maximal ideal and the
ideal of a direction. -/
theorem exists_surjective_nestedHilbertImage_one_one (hf : f ∈ origin ^ 2)
    (hL : ∀ d, Ideal.span {f} ⊔ origin ^ (1 + 1) ≤ directionIdeal d) :
    ∃ (M : Grassmannian ℂ (Truncation f (1 + 1)) 1)
      (P : Direction → nestedHilbertImage f 1 1 (1 + 1)),
      (∀ d, (P d).1 = (M, directionPoint hL d)) ∧ Function.Surjective P := by
  have hsup : Ideal.span {f} ⊔ origin ^ (1 + 1) ≤ origin :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_le_self two_ne_zero hf))
      (Ideal.pow_le_self two_ne_zero)
  have hc : MvPowerSeries.constantCoeff f.1 = 0 :=
    constantCoeff_eq_zero_of_mem_origin (Ideal.pow_le_self two_ne_zero hf)
  obtain ⟨M, hM⟩ := Grassmannian.exists_toSubmodule_eq _
    ((rank_quotient_map_of_le hsup).trans (rank_quotient_origin.trans Nat.cast_one.symm))
  have htr : ∀ K : Ideal convergentSeries, Ideal.span {f} ≤ K →
      truncate f (1 + 1) (K.map (Ideal.Quotient.mk (Ideal.span {f}))) =
        (K.map (Ideal.Quotient.mk (Ideal.span {f} ⊔ origin ^ (1 + 1)))).restrictScalars ℂ := by
    intro K hK
    rw [truncate, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 hK]
  have hmem : ∀ d : Direction, (M, directionPoint hL d) ∈ nestedHilbertImage f 1 1 (1 + 1) :=
    fun d => by
    refine ⟨(maximalIdeal f, (directionIdeal d.1).map (Ideal.Quotient.mk (Ideal.span {f}))),
      ⟨Ideal.map_mono (directionIdeal_le_maximal d.1), ?_, ?_, ?_⟩, ?_, ?_⟩
    · dsimp only
      rw [maximalIdeal, ← Ideal.map_mul]
      exact Ideal.map_mono (sq_le_directionIdeal d.1)
    · exact rank_quotient_maximalIdeal_eq_one hc
    · exact (rank_quotient_map_eq (le_sup_left.trans (hL d.1))).trans
        ((rank_quotient_directionIdeal d.2).trans (by norm_num))
    · exact (htr _ (le_sup_left.trans hsup)).trans hM.symm
    · exact (htr _ (le_sup_left.trans (hL d.1))).trans (directionPoint_toSubmodule hL d).symm
  refine ⟨M, fun d => ⟨_, hmem d⟩, fun _ => rfl, ?_⟩
  rintro ⟨W, ⟨I, J⟩, ⟨hle, hmJ, hI, hJ⟩, hW₁, hW₂⟩
  obtain rfl : I = maximalIdeal f := eq_maximalIdeal_of_rank_quotient hc hI
  set K := J.comap (Ideal.Quotient.mk (Ideal.span {f}))
  have hfK : Ideal.span {f} ≤ K := (Ideal.mk_ker).ge.trans (Ideal.ker_le_comap _)
  have hKJ : K.map (Ideal.Quotient.mk (Ideal.span {f})) = J :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J
  have hKm : K ≤ origin := by
    refine (Ideal.comap_mono hle).trans ?_
    rw [maximalIdeal, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact sup_le le_rfl (le_sup_left.trans hsup)
  have hsq : origin * origin ≤ K := by
    refine le_trans ?_ (Ideal.comap_mono hmJ)
    rw [maximalIdeal, ← Ideal.map_mul]
    exact Ideal.le_comap_map
  have hK : Module.rank ℂ (convergentSeries ⧸ K) = (2 : ℕ) := by
    rw [← rank_quotient_map_eq hfK, hKJ]
    exact hJ
  obtain ⟨d, hd, hKd⟩ := exists_eq_directionIdeal hKm hsq hK
  refine ⟨⟨d, hd⟩, Subtype.ext (Prod.ext (Grassmannian.ext ?_) (Grassmannian.ext ?_))⟩
  · exact hM.trans ((htr _ (le_sup_left.trans hsup)).symm.trans hW₁)
  · refine (directionPoint_toSubmodule hL ⟨d, hd⟩).trans ((htr _ ?_).symm.trans ?_)
    · exact le_sup_left.trans (hL d)
    · rw [← hKd, hKJ]
      exact hW₂

/-- For a germ in `(x, y)^2` the scheme `C^{[1 ≤ 2]}` is a two-sphere. -/
theorem nonempty_homeomorph_nestedHilbertSpace_one_one (hf : f ∈ origin ^ 2) :
    Nonempty (nestedHilbertSpace f 1 1 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := finite_truncation f (1 + 1)
  have hL := truncationKernel_le_directionIdeal hf
  obtain ⟨M, P, hP₀, hs⟩ := exists_surjective_nestedHilbertImage_one_one hf hL
  have hP : Continuous P := continuous_induced_rng.2
    ((continuous_const.prodMk (continuous_directionPoint hL)).congr fun d => (hP₀ d).symm)
  have heq : ∀ d e, P d = P e ↔ d.1.1 * e.1.2 = d.1.2 * e.1.1 := fun d e => by
    rw [← directionPoint_eq_iff hL, Subtype.ext_iff, hP₀, hP₀, Prod.mk_right_inj]
  have : T2Space (nestedHilbertImage f 1 1 (1 + 1)) := by
    obtain ⟨n, _, -, ⟨e⟩⟩ := (isZariskiClosedPair_nestedHilbertImage (f := f)
      (le_refl (1 + 1))).exists_homeomorph_zeroSet (Module.finBasis ℂ _)
    exact e.isEmbedding.t2Space
  obtain ⟨ψ, hψ, hbij⟩ := exists_bijective_of_directions hP hs heq
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hbij) hψ).symm.trans
    (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp [Complex.finrank_real_complex]))⟩

/-- For a germ in `(x, y)^2` the scheme `C^{[1 ≤ 2]}` has a class of degree two. -/
theorem nontrivial_singularCohomology_nestedHilbertSpace_one_one (hf : f ∈ origin ^ 2) :
    Nontrivial (singularCohomologyB ℚ (nestedHilbertSpace f 1 1) ℚ 2) := by
  obtain ⟨h⟩ := nonempty_homeomorph_nestedHilbertSpace_one_one hf
  have := Grassmannian.nontrivial_singularCohomology_two_sphere
  exact (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 2
    h.toHomotopyEquiv).injective.nontrivial

end PlaneCurve
