/-
Straight simplices of hyperbolic 3-space have volume at most `v₃`.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Hyperbolic.IdealTetrahedron
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.Lemmas.Hyperbolic.TetrahedronVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.SignedVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.GramBound

/-!
# The maximal volume of a straight simplex

Every straight simplex lies in an ideal one, whose signed volume is the Bloch–Wigner function of
the cross ratio of its vertices.  Off the real line this is, up to sign, the sum of the
Lobachevsky functions of three positive angles of sum `π`, so it is at most `v₃` in absolute
value.

## Main results

* `Manifold3.GromovThurston.abs_blochWigner_le_v3`: the Bloch–Wigner function is bounded by `v₃`.
* `Manifold3.GromovThurston.abs_straightVolume_le_v3`: the bound for straight simplices.
* `Manifold3.GromovThurston.volume_hull_le_v3`: the bound for their closed hulls.
-/

noncomputable section

open MeasureTheory Matrix Set
open scoped Real ComplexConjugate

namespace Manifold3.GromovThurston

open Canon.UpperHalfSpace3 Canon.IdealTetrahedron

/-- The two definitions of the Lobachevsky function agree. -/
theorem lobachevsky_eq (θ : ℝ) : Canon.lobachevsky θ = Hyperbolic.lobachevsky θ :=
  rfl

/-- The constant `v₃` is `3 Λ(π/3)`. -/
theorem v3_eq : Hyperbolic.v3 = 3 * Hyperbolic.lobachevsky (π / 3) := by
  rw [Hyperbolic.v3, show Hyperbolic.UpperHalfSpace.hyperbolicVolume
    Hyperbolic.v3.regularIdealTetrahedron = ENNReal.ofReal (3 * Hyperbolic.lobachevsky (π / 3))
      from Hyperbolic.TetrahedronAux.volume_tetrahedron, ENNReal.toReal_ofReal]
  have h := Hyperbolic.lobachevsky_add_le (x := π / 3) (y := π / 3) (by positivity) (by positivity)
    (by linarith [Real.pi_pos])
  rw [show π / 3 + π / 3 = -(π / 3) + π by ring, Hyperbolic.lobachevsky_add_pi,
    Hyperbolic.lobachevsky_neg] at h
  linarith

/-- In the upper half-plane the Bloch–Wigner function lies between `0` and `v₃`. -/
theorem blochWigner_mem_Icc {z : ℂ} (hz : 0 < z.im) :
    Canon.blochWigner z ∈ Icc 0 Hyperbolic.v3 := by
  rw [blochWigner_eq_sum_lobachevsky hz, lobachevsky_eq, lobachevsky_eq, lobachevsky_eq, v3_eq]
  obtain ⟨hA, hB, hC, -, hsum⟩ := arg_triangle hz
  refine ⟨?_, Hyperbolic.lobachevsky_add_add_le hA hB hC hsum⟩
  have h := Hyperbolic.lobachevsky_add_le hA.le hB.le (by linarith)
  rw [show z.arg + (1 / (1 - z)).arg = -(1 - 1 / z).arg + π by linarith,
    Hyperbolic.lobachevsky_add_pi, Hyperbolic.lobachevsky_neg] at h
  linarith

/-- **The Bloch–Wigner function is at most `v₃`** in absolute value. -/
theorem abs_blochWigner_le_v3 (z : ℂ) : |Canon.blochWigner z| ≤ Hyperbolic.v3 := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · obtain ⟨h0, h1⟩ := blochWigner_mem_Icc (z := conj z) (by simpa using h)
    rw [blochWigner_conj] at h0 h1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [blochWigner_eq_zero h, abs_zero]
    obtain ⟨h0, h1⟩ := blochWigner_mem_Icc (z := Complex.I) (by simp)
    exact h0.trans h1
  · obtain ⟨h0, h1⟩ := blochWigner_mem_Icc h
    exact abs_le.2 ⟨by linarith, h1⟩

/-- A form on the boundary of the cone is a positive multiple of the null form of a vector. -/
theorem exists_eq_smul_idealForm {x : Fin 4 → ℝ} (hx : IsConeForm x) (h : formInner x x = 0) :
    ∃ (c : ℝ) (v : Fin 2 → ℂ), 0 < c ∧ x = c • idealForm v := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  simp only [formTrace, LinearMap.add_apply, LinearMap.proj_apply] at h3
  simp only [formInner] at h
  rcases h1.eq_or_lt with h1 | h1
  · rw [← h1, mul_zero] at h2
    refine ⟨x 0, ![1, 0], by linarith, ?_⟩
    funext k
    fin_cases k <;> simp [idealForm_apply] <;> nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  · refine ⟨(x 1)⁻¹, ![⟨x 2, x 3⟩, x 1], inv_pos.2 h1, ?_⟩
    funext k
    fin_cases k <;> simp [idealForm_apply, Complex.normSq_apply] <;> field_simp; linarith

/-- An ideal straight simplex has volume at most `v₃`. -/
theorem abs_straightVolume_le_v3_of_null {u : Fin 4 → Fin 4 → ℝ} (hu : ∀ k, IsConeForm (u k))
    (hnull : ∀ k, formInner (u k) (u k) = 0) : |straightVolume u| ≤ Hyperbolic.v3 := by
  choose c v hc huv using fun k => exists_eq_smul_idealForm (hu k) (hnull k)
  rw [funext huv, straightVolume_smul (w := fun k => idealForm (v k)) hc,
    ← idealVolume_eq_straightVolume, Canon.idealVolume]
  exact abs_blochWigner_le_v3 _

/-- The absolute signed volume of a straight simplex is twice the Euclidean volume of its cone
below the hyperboloid. -/
theorem abs_straightVolume_eq {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ k, IsConeForm (w k))
    (hdet : (Matrix.of w).det ≠ 0) :
    |straightVolume w| = 2 * (volume (posCone w ∩ belowShell)).toReal := by
  rw [straightVolume_eq_det_mul hw, volume_posCone_inter_belowShell hw hdet, abs_mul, abs_mul,
    abs_two, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), mul_assoc,
    show |gramVolume (formGram w)| = (volume (gramBody (formGram w))).toReal from
      abs_of_nonneg measureReal_nonneg]

/-- **Straight simplices have volume at most `v₃`**, with vertices in hyperbolic space or at
infinity, in any position. -/
theorem abs_straightVolume_le_v3 {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ k, IsConeForm (w k)) :
    |straightVolume w| ≤ Hyperbolic.v3 := by
  by_cases hdet : (Matrix.of w).det = 0
  · rw [straightVolume_eq_det_mul hw, hdet]
    simpa using (abs_nonneg _).trans (abs_blochWigner_le_v3 0)
  obtain ⟨u, hu, hnull, hudet, hsub⟩ := exists_null_posCone_subset hw hdet
  refine le_trans ?_ (abs_straightVolume_le_v3_of_null hu hnull)
  obtain ⟨S, -, hfin⟩ := exists_volume_posCone_le_of_null
  rw [abs_straightVolume_eq hw hdet, abs_straightVolume_eq hu hudet]
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ?_ ?_) two_pos.le
  · exact ((hfin u hu hnull hudet).trans_lt ENNReal.ofReal_lt_top).ne
  · exact measure_mono (inter_subset_inter_left belowShell hsub)

/-- The set that a straight simplex counts has volume at most `v₃`. -/
theorem measure_coneSign_le_v3 {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ k, IsConeForm (w k)) :
    hyperbolicMeasure {p | Canon.coneSign w (lorentzPoint p) ≠ 0} ≤
      ENNReal.ofReal Hyperbolic.v3 := by
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_coneSign_ne_zero hw)
    ((abs_nonneg _).trans (abs_blochWigner_le_v3 0))).2 (le_trans ?_ (abs_straightVolume_le_v3 hw))
  by_cases hdet : (Matrix.of w).det = 0
  · simp [Canon.coneSign_eq_zero_of_det_eq_zero hdet]
  set S := {p | Canon.coneSign w (lorentzPoint p) ≠ 0}
  have hm : MeasurableSet S := by
    have h := ((measurable_coneSign w) (measurableSet_singleton (0 : ℝ))).compl
    convert h using 1
    ext p
    simp [S]
  have e : (fun p => (Canon.coneSign w (lorentzPoint p) : ℝ)) =
      S.indicator fun _ => ((SignType.sign (Matrix.of w).det : ℤ) : ℝ) := by
    funext p
    obtain ⟨c, hc⟩ := Canon.exists_coords hdet (lorentzPoint p)
    by_cases h : p ∈ S
    · rw [indicator_of_mem h]
      have h' : Canon.coneSign w (lorentzPoint p) ≠ 0 := h
      rw [← hc, Canon.coneSign_sum hdet] at h' ⊢
      exact congrArg _ (if_pos (ite_ne_right_iff.1 h').1)
    · rw [indicator_of_notMem h]
      simpa [S] using h
  rw [straightVolume, e, integral_indicator_const _ hm, smul_eq_mul, abs_mul, ← measureReal_def,
    abs_of_nonneg (measureReal_nonneg (μ := hyperbolicMeasure) (s := S))]
  rcases lt_or_gt_of_ne hdet with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

/-- The points whose forms are combinations of four forms with non-negative weights are those that
count, up to a null set. -/
theorem measure_hull_le {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ k, IsConeForm (w k)) :
    hyperbolicMeasure {p | ∃ t : Fin 4 → ℝ, (∀ k, 0 ≤ t k) ∧ lorentzPoint p = ∑ k, t k • w k} ≤
      ENNReal.ofReal Hyperbolic.v3 := by
  by_cases hdet : (Matrix.of w).det = 0
  · obtain ⟨a, ha, ha'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    refine (measure_mono_null ?_ (measure_linear_eq_zero ha)).trans_le bot_le
    rintro p ⟨t, -, hp⟩
    show a ⬝ᵥ lorentzPoint p = 0
    rw [hp, dotProduct_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [dotProduct_smul, dotProduct_comm, show w k ⬝ᵥ a = 0 from congrFun ha' k, smul_zero]
  have hU : IsUnit (Matrix.of w).det := Ne.isUnit hdet
  set N := ⋃ k : Fin 4, {p | (fun i => (Matrix.of w)⁻¹ i k) ⬝ᵥ lorentzPoint p = 0}
  have hN : hyperbolicMeasure N = 0 := measure_iUnion_null fun k => measure_linear_eq_zero fun h =>
    one_ne_zero (α := ℝ) <| by
      rw [← Matrix.one_apply_eq (α := ℝ) k, ← Matrix.mul_nonsing_inv _ hU, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [congrFun h i, Pi.zero_apply, mul_zero]
  refine le_trans (measure_mono (t := {p | Canon.coneSign w (lorentzPoint p) ≠ 0} ∪ N) ?_) ?_
  · rintro p ⟨t, ht, hp⟩
    by_cases hpos : ∀ k, 0 < t k
    · refine Or.inl ?_
      show Canon.coneSign w (lorentzPoint p) ≠ 0
      rw [hp, Canon.coneSign_sum hdet, if_pos hpos]
      rcases lt_or_gt_of_ne hdet with h | h
      · simp [sign_neg h]
      · simp [sign_pos h]
    push Not at hpos
    obtain ⟨k, hk⟩ := hpos
    refine Or.inr (mem_iUnion.2 ⟨k, ?_⟩)
    show (fun i => (Matrix.of w)⁻¹ i k) ⬝ᵥ lorentzPoint p = 0
    rw [dotProduct_comm, show lorentzPoint p = t ᵥ* Matrix.of w by
      rw [hp]; funext j; simp [Matrix.vecMul, dotProduct]]
    show ((t ᵥ* Matrix.of w) ᵥ* (Matrix.of w)⁻¹) k = 0
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hU, Matrix.vecMul_one]
    exact le_antisymm hk (ht k)
  · exact (measure_union_le _ _).trans (by rw [hN, add_zero]; exact measure_coneSign_le_v3 hw)

/-- **The closed hull of four forms of the cone has volume at most `v₃`** in the upper half-space
of the library. -/
theorem volume_hull_le_v3 {w : Fin 4 → Fin 4 → ℝ} (hw : ∀ k, IsConeForm (w k))
    {B : Set Hyperbolic.UpperHalfSpace} (hB : MeasurableSet B)
    (hsub : ∀ p ∈ B, ∃ t : Fin 4 → ℝ, (∀ k, 0 ≤ t k) ∧
      lorentzPoint (Hyperbolic.UpperHalfSpace.toOther p) = ∑ k, t k • w k) :
    volume B ≤ ENNReal.ofReal Hyperbolic.v3 := by
  rw [← Hyperbolic.UpperHalfSpace.hyperbolicMeasure_image_toOther hB]
  refine (measure_mono ?_).trans (measure_hull_le hw)
  rintro _ ⟨p, hp, rfl⟩
  exact hsub p hp

end Manifold3.GromovThurston

end
