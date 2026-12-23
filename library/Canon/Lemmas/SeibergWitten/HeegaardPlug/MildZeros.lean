/-
Flat zeros of exact fields are mild.
-/
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.FrameVolumeParametrisation
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Energy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Growing

/-!
# Flat zeros are mild

At a flat zero the length of an exact field grows like the distance, so the field is small on a
small set only.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsFlatZero.form_eq_zero`: the one-form vanishes there.
* `SeibergWitten.HeegaardPlug.ExactField.exists_volume_le`: the volume of this set.
* `SeibergWitten.HeegaardPlug.ExactField.hasMildZeros_of_isFlatZero`: flat zeros cost no energy.
-/

open Filter Manifold MeasureTheory Metric Module Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {F : ExactField o}

/-- The chart at a flat zero is star-shaped. -/
theorem IsFlatZero.smul_mem {σ ρ : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : F.IsFlatZero σ ρ f) {p : ℂ × ℝ} (hp : p ∈ f.source) {s : ℝ} (hs : |s| ≤ 1) :
    s • p ∈ f.source := by
  rw [hf.source_eq, mem_ofPred_eq] at hp ⊢
  have h1 : s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one s).2 hs
  rw [Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, smul_eq_mul, mul_pow, Real.norm_eq_abs,
    sq_abs, ← mul_add]
  exact (mul_le_of_le_one_left (by positivity) h1).trans_lt hp

/-- At a flat zero the field is linear. -/
theorem IsFlatZero.field_smul {σ ρ : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : F.IsFlatZero σ ρ f) {p : ℂ × ℝ} (hp : p ∈ f.source) {s : ℝ} (hs : |s| ≤ 1) :
    F.field (f (s • p)) = s • F.field (f p) := by
  rw [hf.field_apply _ (hf.smul_mem hp hs), hf.field_apply p hp, smul_comm s]
  refine congrArg _ (funext fun k => ?_)
  fin_cases k <;> simp [mul_left_comm]

/-- The one-form vanishes at a flat zero, if it is nowhere negative on the field. -/
theorem IsFlatZero.form_eq_zero {σ ρ : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : F.IsFlatZero σ ρ f) (hσ : |σ| = 1) (hd : ∀ x, 0 ≤ F.density x) : F.form (f 0) = 0 := by
  have h0 : (0 : ℂ × ℝ) ∈ f.source := by simp [hf.source_eq]
  have h1 {q : ℂ × ℝ} (hq : q ∈ f.source) :
      0 ≤ ∑ k, F.field (f q) k * F.form (f 0) ![F.frame k (f 0)] := by
    have h2 : Tendsto (fun s : ℝ => f (s • q)) (𝓝[>] 0) (𝓝 (f 0)) := by
      have h3 : ContinuousAt (fun s : ℝ => f (s • q)) 0 :=
        ContinuousAt.comp (g := f) (by rw [zero_smul]; exact f.continuousAt h0) (by fun_prop)
      have h4 := h3.tendsto
      rw [zero_smul] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto (tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul
      ((F.continuous_form_frame k).continuousAt.tendsto.comp h2)) ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
    have h5 : F.density (f (s • q)) =
        s * ∑ k, F.field (f q) k * F.form (f (s • q)) ![F.frame k (f (s • q))] := by
      rw [density, F.form_vector, hf.field_smul hq (by rw [abs_of_pos hs.1]; exact hs.2),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    exact nonneg_of_mul_nonneg_right (h5 ▸ hd _) hs.1
  have h2 (k : Fin 3) : F.form (f 0) ![F.frame k (f 0)] = 0 := by
    set q : ℂ × ℝ := ![(1 / 2, 0), (Complex.I / 2, 0), (0, 1 / 2)] k with hq
    have hqf : q ∈ f.source := hf.closedBall_subset (mem_closedBall_zero_iff.2 (by
      fin_cases k <;> simp [hq, Prod.norm_def]))
    have h3 := h1 (hf.smul_mem hqf (s := -1) (by simp))
    rw [hf.field_smul hqf (by simp), neg_one_smul] at h3
    have h4 := h1 hqf
    simp only [hf.field_apply q hqf, Fin.sum_univ_three] at h3 h4
    have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
    refine (mul_eq_zero.1 (le_antisymm ?_ ?_ :
      σ * F.form (f 0) ![F.frame k (f 0)] = 0)).resolve_left hσ0
    all_goals fin_cases k <;> simp [hq] at h3 h4 ⊢ <;> linarith
  ext v
  have h3 : v = fun _ => F.vector (F.coord (f 0) (v 0)) (f 0) :=
    funext fun i => by rw [Subsingleton.elim i 0, F.vector_coord]
  rw [h3, F.form_vector]
  exact Finset.sum_eq_zero fun k _ => by rw [h2, mul_zero]

/-- At a flat zero the field grows like the distance. -/
theorem IsFlatZero.norm_le {σ ρ : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : F.IsFlatZero σ ρ f) (hσ : |σ| = 1) {p : ℂ × ℝ} (hp : p ∈ f.source) :
    ‖p‖ ≤ 2 * √(F.field (f p) ⬝ᵥ F.field (f p)) := by
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have h1 : ‖p.1‖ ^ 2 = p.1.re * p.1.re + p.1.im * p.1.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have h2 : F.field (f p) ⬝ᵥ F.field (f p) = (‖p.1‖ ^ 2 + 4 * p.2 ^ 2) / 4 := by
    rw [hf.field_apply p hp, smul_dotProduct, dotProduct_smul, Matrix.vec3_dotProduct', h1]
    simp only [smul_eq_mul]
    linear_combination (p.1.re * p.1.re + p.1.im * p.1.im + 4 * p.2 ^ 2) / 4 * hσ2
  rw [h2, ← div_le_iff₀' two_pos]
  refine Real.le_sqrt_of_sq_le ?_
  rw [Prod.norm_def, div_pow]
  rcases max_choice ‖p.1‖ ‖p.2‖ with h | h <;> rw [h]
  · nlinarith [sq_nonneg p.2]
  · rw [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ‖p.1‖, sq_nonneg p.2]

/-- The field has no other zero in the chart at a flat zero. -/
theorem IsFlatZero.field_ne_zero {σ ρ : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    (hf : F.IsFlatZero σ ρ f) (hσ : |σ| = 1) {p : ℂ × ℝ} (hp : p ∈ f.source) (hp0 : p ≠ 0) :
    F.field (f p) ≠ 0 := fun h => hp0 (by
  have h1 := hf.norm_le hσ hp
  rw [h, zero_dotProduct, Real.sqrt_zero, mul_zero] at h1
  exact norm_le_zero_iff.1 h1)

/-- Near a flat zero the length of the field is at most `ε` on a set with a volume of order `ε³`. -/
theorem IsFlatZero.exists_volume_le [T2Space M] [MeasurableSpace M] [BorelSpace M] {σ ρ : ℝ}
    {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : F.IsFlatZero σ ρ f) (hσ : |σ| = 1) (hρ : 0 < ρ) :
    ∃ C, 0 ≤ C ∧ ∃ U ∈ 𝓝 (f 0), ∀ ε > 0, (frameVolume F.frame).real
      ({x | √(F.field x ⬝ᵥ F.field x) ≤ ε} ∩ U) ≤ C * ε ^ 3 := by
  have h0 : (0 : ℂ × ℝ) ∈ f.source := by simp [hf.source_eq]
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let g : EuclideanSpace ℝ (Fin 3) → M := fun t => f (L t)
  let v (k : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
    L.symm (ρ⁻¹ • (![(1, 0), (Complex.I, 0), (0, 1)] : Fin 3 → ℂ × ℝ) k)
  let S : Set (ℂ × ℝ) := f.source ∩ f ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 3)) (f 0)).source
  have hS : S ∈ 𝓝 0 := (f.isOpen_inter_preimage (chartAt _ (f 0)).open_source).mem_nhds
    ⟨h0, mem_chart_source _ _⟩
  have hLS : L ⁻¹' S ∈ 𝓝 0 := L.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨R, hR, hRS⟩ := nhds_basis_closedBall.mem_iff.1 hLS
  have hvol {r : ℝ} (hrR : r ≤ R) : frameVolume F.frame (g '' closedBall 0 r) =
      frameVolume (I := 𝓡 3) (fun i _ => v i : Fin 3 → (x : EuclideanSpace ℝ (Fin 3)) →
        TangentSpace (𝓡 3) x) (closedBall 0 r) := by
    have hrS := (closedBall_subset_closedBall hrR).trans hRS
    have hd {t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ closedBall 0 r) :=
      hf.isSmoothChart.mdifferentiable.mdifferentiableAt (hrS ht).1
    have hg {t : EuclideanSpace ℝ (Fin 3)} (ht : t ∈ closedBall 0 r) : mfderiv (𝓡 3) (𝓡 3) g t =
        (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f (L t)).comp (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ) :=
      (mfderiv_comp t (hd ht) L.differentiableAt.mdifferentiableAt).trans
        (congrArg _ (mfderiv_eq_fderiv.trans L.fderiv))
    refine frameVolume_image_of_mfderiv F.frame v (f 0) measurableSet_closedBall
      ((isCompact_closedBall 0 r).image_of_continuousOn (f.continuousOn.comp
        L.continuous.continuousOn fun t ht => (hrS ht).1)).measurableSet
      (fun t ht t' ht' h => L.injective (f.injOn (hrS ht).1 (hrS ht').1 h))
      (image_subset_iff.2 fun t ht => (hrS ht).2)
      (fun t ht => (hd ht).comp t L.differentiableAt.mdifferentiableAt) (fun t ht => ?_)
      fun t ht i => ?_
    · rw [hg ht]
      exact (hf.isSmoothChart.mdifferentiable.mfderiv_injective (hrS ht).1).comp L.injective
    · rw [hg ht]
      refine Eq.trans ?_ (hf.mfderiv_apply (L t) (hrS ht).1 (L (v i))).symm
      have h1 : ![ρ * (L (v i)).1.re, ρ * (L (v i)).1.im, ρ * (L (v i)).2] = Pi.single i 1 := by
        simp only [v, L.apply_symm_apply]
        ext k
        fin_cases i <;> fin_cases k <;> simp [hρ.ne']
      have h2 : F.vector (Pi.single i 1) (f (L t)) = F.frame i (f (L t)) := by
        refine (Fintype.sum_eq_single i fun k hk => ?_).trans ?_
        · rw [Pi.single_eq_of_ne hk]
          exact zero_smul ℝ (F.frame k (f (L t)))
        · rw [Pi.single_eq_same]
          exact one_smul ℝ (F.frame i (f (L t)))
      exact (h1 ▸ h2).symm
  have hA : frameVolume F.frame (g '' closedBall 0 R) < ⊤ := by
    have := isLocallyFiniteMeasure_frameVolume F.isFrame
    exact ((isCompact_closedBall 0 R).image_of_continuousOn (f.continuousOn.comp
      L.continuous.continuousOn fun t ht => (hRS ht).1)).measure_lt_top
  set A := frameVolume F.frame (g '' closedBall 0 R)
  let N := ‖(L.symm : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))‖
  refine ⟨(2 * N / R) ^ 3 * A.toReal, by positivity, g '' closedBall 0 R, ?_, fun ε hε =>
    ENNReal.toReal_le_of_le_ofReal (by positivity) ?_⟩
  · have h1 : g '' closedBall 0 R = f '' (L '' closedBall 0 R) := image_comp f L _
    rw [h1]
    exact f.image_mem_nhds h0 (map_zero L ▸
      L.toHomeomorph.isOpenMap.image_mem_nhds (closedBall_mem_nhds 0 hR))
  · have h1 : {x | √(F.field x ⬝ᵥ F.field x) ≤ ε} ∩ g '' closedBall 0 R ⊆
        g '' closedBall 0 (min R (N * (2 * ε))) := by
      rintro _ ⟨hx, t, ht, rfl⟩
      refine ⟨t, mem_closedBall_zero_iff.2 (le_min (mem_closedBall_zero_iff.1 ht) ?_), rfl⟩
      have h2 := (L.symm : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).le_opNorm (L t)
      rw [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left ((hf.norm_le hσ (hRS ht).1).trans
        (mul_le_mul_of_nonneg_left hx two_pos.le)) (norm_nonneg _))
    refine (measure_mono h1).trans ?_
    have hr : 0 ≤ min R (N * (2 * ε)) := le_min hR.le (by positivity)
    have hball {r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) : frameVolume F.frame (g '' closedBall 0 r) =
        ENNReal.ofReal ((r / R) ^ 3) * A := by
      have h2 {r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) : frameVolume F.frame (g '' closedBall 0 r) =
          ENNReal.ofReal (r ^ 3) * ((volume (parallelepiped v))⁻¹ *
            volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
        rw [hvol hrR, frameVolume_vectorSpace_const volume v, Measure.smul_apply, smul_eq_mul,
          Measure.addHaar_closedBall _ _ hr, finrank_euclideanSpace_fin, mul_left_comm]
      rw [show A = _ from h2 hR.le le_rfl, h2 hr hrR, ← mul_assoc (ENNReal.ofReal ((r / R) ^ 3)),
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow, div_mul_cancel₀ r hR.ne']
    have h2 : (min R (N * (2 * ε)) / R) ^ 3 ≤ (2 * N / R) ^ 3 * ε ^ 3 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right ((min_le_right _ _).trans_eq (by ring)) hR.le
    rw [hball hr (min_le_left _ _), mul_right_comm, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hA.ne]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h2) A

variable [CompactSpace M] [T2Space M] {J : Type*} [Finite J] {σ : J → ℝ} {ρ : ℝ}
  {f : J → OpenPartialHomeomorph (ℂ × ℝ) M}

/-- If the zeros are flat, the length of the field is at most `ε` on a set with a volume of order
`ε³`. -/
theorem exists_volume_le [MeasurableSpace M] [BorelSpace M]
    (hf : ∀ j, F.IsFlatZero (σ j) ρ (f j)) (hσ : ∀ j, |σ j| = 1) (hρ : 0 < ρ)
    (hz : ∀ x, F.field x = 0 → ∃ j, x = f j 0) : ∃ C, ∀ ε > 0,
      (frameVolume F.frame).real {x | √(F.field x ⬝ᵥ F.field x) ≤ ε} ≤ C * ε ^ 3 := by
  cases nonempty_fintype J
  have := isLocallyFiniteMeasure_frameVolume F.isFrame
  choose C hC0 U hU hC using fun j => (hf j).exists_volume_le (hσ j) hρ
  -- off the neighbourhoods of the zeros the field has a positive length
  have hc : Continuous fun x => √(F.field x ⬝ᵥ F.field x) :=
    (F.contMDiff.continuous.dotProduct F.contMDiff.continuous).sqrt
  obtain ⟨c, hc0, hcU⟩ := (isOpen_iUnion fun j => isOpen_interior
    (s := U j)).isClosed_compl.isCompact.exists_forall_le' hc.continuousOn (a := 0) fun x hx =>
      Real.sqrt_pos.2 ((Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne' fun h => by
        obtain ⟨j, rfl⟩ := hz x (dotProduct_self_eq_zero.1 h)
        exact hx (mem_iUnion.2 ⟨j, mem_interior_iff_mem_nhds.2 (hU j)⟩))
  set μ := frameVolume F.frame
  refine ⟨∑ j, C j + μ.real univ / c ^ 3, fun ε hε => ?_⟩
  have h0 : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => hC0 j
  rw [add_mul]
  by_cases h : c ≤ ε
  · refine (measureReal_mono (subset_univ _)).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0.le h 3) measureReal_nonneg
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [Finset.sum_mul]
    refine (measureReal_mono (fun x hx => ?_)).trans ((measureReal_iUnion_fintype_le
      fun j => {x | √(F.field x ⬝ᵥ F.field x) ≤ ε} ∩ U j).trans
        (Finset.sum_le_sum fun j _ => hC j ε hε))
    by_contra hxU
    refine h ((hcU x fun hx' => hxU ?_).trans hx)
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
    exact mem_iUnion.2 ⟨j, hx, interior_subset hj⟩

/-- **Flat zeros** cost no energy. -/
theorem hasMildZeros_of_isFlatZero (hf : ∀ j, F.IsFlatZero (σ j) ρ (f j)) (hσ : ∀ j, |σ j| = 1)
    (hρ : 0 < ρ) (hz : ∀ x, F.field x = 0 → ∃ j, x = f j 0)
    (hd : ∀ x, (∀ j, x ≠ f j 0) → 0 < F.density x) : F.HasMildZeros where
  density_pos x hx := hd x fun j hj => hx (hj ▸ (hf j).field_zero)
  form_eq_zero x hx := by
    obtain ⟨j, rfl⟩ := hz x hx
    refine (hf j).form_eq_zero (hσ j) fun x => ?_
    by_cases h : F.field x = 0
    · rw [density, F.form_vector, h]
      simp
    · exact (hd x fun j hj => h (hj ▸ (hf j).field_zero)).le
  exists_volume_le := by
    let : MeasurableSpace M := borel M
    have : BorelSpace M := ⟨rfl⟩
    obtain ⟨C, hC⟩ := exists_volume_le hf hσ hρ hz
    exact ⟨C, 3, by norm_num, fun ε hε => by simpa using hC ε hε⟩
  exists_energy := by
    obtain ⟨K, k, hk, h⟩ := exists_energy hf hσ hρ hd
    refine ⟨K, k, hk, fun ε hε => ?_⟩
    obtain ⟨φ, hφ, -, h1⟩ := h ε hε
    exact ⟨φ, hφ, fun x v hv => ⟨(h1 x v hv).1, (h1 x v hv).2⟩⟩

end SeibergWitten.HeegaardPlug.ExactField
