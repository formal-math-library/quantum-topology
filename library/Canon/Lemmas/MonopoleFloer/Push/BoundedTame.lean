/-
Smooth maps of monopole fields with bounded derivatives extend to the Sobolev completions.
-/
import Canon.Lemmas.Analysis.EllipticFredholm.DenseEstimate
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Norms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.OfficialNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Slicewise

/-!
# Continuity of derivatives through bounds

A smooth map of monopole fields has continuous derivatives in Sobolev norms as soon as the
derivatives are bounded on bounded sets of paths, by the mean value inequality.

## Main results

* `MonopoleFloer.pathNormNat_onPaths_sub_le`: the mean value inequality.
* `MonopoleFloer.extendsContinuously_of_bounded`: bounded derivatives are continuous.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open MeasureTheory Set Manifold Filter FurtherProofs.MonopoleKnot
open EllipticFredholm (toCompletion norm_toCompletion)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {q : Field Y → Field Y}
  (hq : IsSmoothMap q) {j k m : ℕ}
include he

/-- **The mean value inequality** for the derivatives of a smooth map. -/
theorem pathNormNat_onPaths_sub_le (h : Fin m → smoothPaths Y) (z w : smoothPaths Y) {B : ℝ}
    (hB : ∀ s ∈ Ico (0 : ℝ) 1, pathNormNat e j
      (hq.onPaths (Fin.cons w h : Fin (m + 1) → smoothPaths Y) (z + s • w)).1 ≤ B) :
    pathNormNat e j ((hq.onPaths h (z + w)).1 - (hq.onPaths h z).1) ≤ B := by
  set ι := toCompletion (pathSeminorm he j)
  have hn (z) : ‖ι z‖ = pathNormNat e j z.1 := norm_toCompletion (pathSeminorm he j) z
  have hι : IsContinuousOnFamilies ι := isContinuousOnFamilies_of_pathNormNat_le he (C := 1)
    fun z => (hn z).trans_le (one_mul _).ge
  have h1 (a : smoothPaths Y) : HasDerivAt (fun s : ℝ => ι (hq.onPaths h (a + s • w)))
      (ι (hq.onPaths (Fin.cons w h : Fin (m + 1) → smoothPaths Y) a)) 0 := by
    refine hasDerivAt_apply_family hι ?_ fun t => ?_
    · exact isSmoothFamily_fieldDerivative hq (P := ℝ × ℝ)
        (fun i => isSmoothFamily_comp (h i).2 contDiff_snd)
        (isSmoothFamily_add (isSmoothFamily_comp a.2 contDiff_snd)
          (isSmoothFamily_smul (isSmoothFamily_comp w.2 contDiff_snd) contDiff_fst))
    · rfl
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ => ι (hq.onPaths h (z + s • w))) (C := B)
    (fun s _ => (hasDerivAt_add_smul (φ := fun a => ι (hq.onPaths h a)) h1 s).hasDerivWithinAt)
    fun s hs => (hn _).trans_le (hB s hs)
  simp only [one_smul, zero_smul, add_zero] at h2
  rwa [← map_sub, hn] at h2

/-- **Bounded derivatives are continuous** in Sobolev norms: if the derivatives of the orders `m`
and `m + 1` are bounded on bounded sets of paths, those of order `m` extend to the completion. -/
theorem extendsContinuously_of_bounded (σ : Fin m → ℕ)
    (h0 : ∀ B : ℝ, ∃ C : ℝ, ∀ (z : smoothPaths Y) (h : Fin m → smoothPaths Y),
      pathNormNat e k z.1 ≤ B →
        pathNormNat e j (hq.onPaths h z).1 ≤ C * ∏ i, pathNormNat e (σ i) (h i).1)
    (h1 : ∀ B : ℝ, ∃ C : ℝ, ∀ (z w : smoothPaths Y) (h : Fin m → smoothPaths Y),
      pathNormNat e k z.1 ≤ B →
        pathNormNat e j (hq.onPaths (Fin.cons w h : Fin (m + 1) → smoothPaths Y) z).1 ≤
          C * (pathNormNat e k w.1 * ∏ i, pathNormNat e (σ i) (h i).1)) :
    ExtendsContinuously e q k (fun i => pathNormNat e (σ i)) (pathNormNat e j) := by
  refine ⟨fun z hz => ?_, fun z hz hc ε hε => ?_⟩
  · obtain ⟨C, hC⟩ := h0 (pathNormNat e k z)
    exact ⟨C, fun h hh => hC ⟨z, hz⟩ (fun i => ⟨h i, hh i⟩) le_rfl⟩
  -- the sequence is bounded
  let v (i : ℕ) : smoothPaths Y := ⟨z i, hz i⟩
  obtain ⟨⟨a, b⟩, hab⟩ := eventually_atTop.1 (hc.eventually_lt_const one_pos)
  set M := max a b
  have h2 (i : ℕ) (hi : M ≤ i) : pathNormNat e k (z i) ≤ pathNormNat e k (z M) + 1 := by
    have h3 := pathNormNat_add_le he k (hz M) (v i - v M).2
    have h4 := hab (i, M) ⟨(le_max_left a b).trans hi, le_max_right a b⟩
    have h5 : z M + (v i - v M).1 = z i := add_sub_cancel (z M) (z i)
    rw [h5] at h3
    exact h3.trans (add_le_add le_rfl h4.le)
  obtain ⟨C, hC⟩ := h1 (pathNormNat e k (z M) + 2)
  have hC0 : 0 < |C| + 1 := by positivity
  filter_upwards [hc.eventually_lt_const (div_pos hε hC0), hc.eventually_lt_const one_pos,
    eventually_ge_atTop (M, M)] with p hp hp1 hpM h hh
  set P := ∏ i, pathNormNat e (σ i) (h i)
  have hP : 0 ≤ P := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
  have h3 := pathNormNat_onPaths_sub_le he hq (j := j) (fun i => ⟨h i, hh i⟩) (v p.2)
    (v p.1 - v p.2) (B := C * (pathNormNat e k (z p.1 - z p.2) * P)) fun s hs => by
      refine hC _ _ _ ((pathNormNat_add_le he k (v p.2).2 (s • (v p.1 - v p.2)).2).trans ?_)
      have h4 := pathNormNat_smul he k (v p.1 - v p.2).2 s
      have h5 : |s| * pathNormNat e k (v p.1 - v p.2).1 ≤ 1 := by
        rw [abs_of_nonneg hs.1]
        exact mul_le_one₀ hs.2.le (Real.sqrt_nonneg _) hp1.le
      exact (add_le_add (h2 p.2 hpM.2) (h4.trans_le h5)).trans_eq (by ring)
  rw [add_sub_cancel] at h3
  refine h3.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hP
  rw [lt_div_iff₀' hC0] at hp
  exact (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    (Real.sqrt_nonneg _)).trans hp.le

/-- Bounds for sizes give bounds for norms. -/
theorem exists_pathNormNat_le_of_pathSize_le (σ : Fin m → ℕ)
    (h : ∀ B : ℝ≥0, ∃ C : ℝ≥0, ∀ (z : smoothPaths Y) (h : Fin m → smoothPaths Y),
      pathSize e (cylinderMeasure e) Finset.univ k (fun t => fieldFunction (z.1 t)) ≤ B →
      pathSize e (cylinderMeasure e) Finset.univ j
        (fun t => fieldFunction (slicewiseDerivative q (fun i => (h i).1) z.1 t)) ≤
        C * ∏ i, pathSize e (cylinderMeasure e) Finset.univ (σ i)
          fun t => fieldFunction ((h i).1 t)) (B : ℝ) :
    ∃ C : ℝ, ∀ (z : smoothPaths Y) (h : Fin m → smoothPaths Y), pathNormNat e k z.1 ≤ B →
      pathNormNat e j (hq.onPaths h z).1 ≤ C * ∏ i, pathNormNat e (σ i) (h i).1 := by
  choose A hA using isSobolevNorm_cylinder he
  obtain ⟨C, hC⟩ := h (A k * (B ^ 2).toNNReal)
  have hN (k : ℕ) (z : ℝ → Field Y) : 0 ≤ pathNormNat e k z := Real.sqrt_nonneg _
  set D : ℝ≥0 := A j * (C * ∏ i, A (σ i)) with hD
  refine ⟨√D, fun z h hz => ?_⟩
  have h1 : ENNReal.ofReal (pathNormNat e j (hq.onPaths h z).1 ^ 2) ≤
      ENNReal.ofReal (D * (∏ i, pathNormNat e (σ i) (h i).1) ^ 2) := by
    refine (hA j _ (hq.onPaths h z).2).2.2.trans ((mul_le_mul' le_rfl ((hC z h ?_).trans
      (mul_le_mul' le_rfl (Finset.prod_le_prod' fun i _ =>
        (hA (σ i) _ (h i).2).2.1)))).trans_eq ?_)
    · refine (hA k _ z.2).2.1.trans ?_
      push_cast
      gcongr
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hN k _) hz 2)
    · rw [Finset.prod_mul_distrib, ← Finset.prod_pow, ENNReal.ofReal_mul D.coe_nonneg,
        ENNReal.ofReal_prod_of_nonneg fun i _ => sq_nonneg _, ENNReal.ofReal_coe_nnreal, hD]
      push_cast
      ring
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  refine (Real.le_sqrt_of_sq_le h1).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Finset.prod_nonneg fun i _ => hN _ _)]

end MonopoleFloer
