/-
Normal coordinates of a bifold chart after a permutation of the axes.
-/
import Canon.Lemmas.WebFoams.Atlas.Chart

/-!
# Normal coordinates and permutations of the axes

A map that squares the distance across some axes does so across any other axes of the same number
after a permutation of the coordinates.  So a chart is in normal coordinates with one choice of axes
if it is so with another one.

## Main results

* `WebFoams.isSquareAcross_reindex`: squares across permuted axes.
* `WebFoams.IsNormalAt.of_card_eq`: normal coordinates depend on the number of axes only.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open InstantonWeb

noncomputable section

namespace WebFoams

variable {n : ℕ} {J J' : Finset (Fin n)}

/-- The permutation `σ` of the coordinates. -/
abbrev reindex (σ : Equiv.Perm (Fin n)) : Coord n ≃ₗᵢ[ℝ] Coord n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

theorem stretch_map_perm (σ : Equiv.Perm (Fin n)) (r : ℝ) (v : Coord n) :
    stretch (J.map σ.toEmbedding) r v = reindex σ (stretch J r ((reindex σ).symm v)) := by
  ext k
  simp [stretch, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- A square across some axes is one across other axes in permuted coordinates. -/
theorem isSquareAcross_reindex {q : Coord n → Coord n} (h : IsSquareAcross J q)
    (σ : Equiv.Perm (Fin n)) :
    IsSquareAcross (J.map σ.toEmbedding) (reindex σ ∘ q ∘ (reindex σ).symm) := by
  set R := reindex σ with hR
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have hs (r : ℝ) (v : Coord n) : stretch (J.map σ.toEmbedding) r v = R (stretch J r (R.symm v)) :=
    stretch_map_perm σ r v
  refine ⟨fun v => ?_, fun r hr v => ?_, fun v => ?_, fun hJ => ?_, fun hJ v hv => ?_⟩
  · simp [hs, h0]
  · simp [hs, h1 r hr]
  · simp only [hs, Function.comp_apply]
    rw [← map_sub, R.norm_map, h2, ← R.symm.norm_map (v - _), map_sub, R.symm_apply_apply]
  · exact R.contDiff.comp ((h3 (by simpa using hJ)).comp R.symm.contDiff)
  · obtain ⟨hd, c, hc⟩ := h4 (by simpa using hJ) (R.symm v) fun e => hv (by
      rw [hs, e, R.apply_symm_apply])
    have hd' : HasFDerivAt (R ∘ q ∘ R.symm) ((R : Coord n →L[ℝ] Coord n).comp
        ((fderiv ℝ q (R.symm v)).comp (R.symm : Coord n →L[ℝ] Coord n))) v :=
      (R : Coord n →L[ℝ] Coord n).hasFDerivAt.comp v
        (hd.hasFDerivAt.comp v (R.symm : Coord n →L[ℝ] Coord n).hasFDerivAt)
    refine ⟨hd'.differentiableAt, c, fun w hw hvw => ?_⟩
    rw [hd'.fderiv]
    have h5 := hc (R.symm w) (by
      rw [hs] at hw
      simpa using hw) (by rwa [R.symm.inner_map_map])
    simpa using h5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Normal coordinates depend on the number of axes only.** -/
theorem IsNormalAt.of_card_eq {f : Coord n → M} {x : Coord n} (h : IsNormalAt I J f x)
    (hJ : J.card = J'.card) : IsNormalAt I J' f x := by
  obtain ⟨φ, ψ, q, hφ, h0, hψ, hq, he⟩ := h
  let σ : Equiv.Perm (Fin n) := (Finset.equivOfCardEq hJ).extendSubtype
  have hσ : J.map σ.toEmbedding = J' := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) (by simp [hJ])
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hk
    exact (Finset.equivOfCardEq hJ).extendSubtype_mem l hl
  have hR : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (reindex σ).symm 0 :=
    (reindex σ).symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0
  have h1 : (reindex σ).symm 0 = 0 := map_zero _
  refine ⟨φ ∘ (reindex σ).symm, ψ ∘ (reindex σ).symm, _, hR.comp _ _ (by rwa [h1]), ?_,
    hR.comp _ _ (by rwa [h1]), hσ ▸ isSquareAcross_reindex hq σ, ?_⟩
  · rw [Function.comp_apply, h1, h0]
  · filter_upwards [(h1 ▸ (reindex σ).symm.continuous.tendsto 0).eventually he] with v hv
    rw [Function.comp_apply, hv, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      LinearIsometryEquiv.symm_apply_apply]

end WebFoams
