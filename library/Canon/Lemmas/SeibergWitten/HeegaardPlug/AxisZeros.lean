/-
The section of a handle vanishes on the axis of the handle only.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AxisSpinor
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineScale
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SolvableLines
import Canon.Lemmas.SeibergWitten.VortexEnd.ContinuedSection
import Canon.Lemmas.SeibergWitten.VortexSurface.LineSection

/-!
# The zeros of the section of a handle

The spinor over the axis of a handle gives a section of the spinor line bundle of an aligned field.
In the flat coordinates near the first part of the axis, this section vanishes on the axis only.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.eq_zero_of_axisSection`: the zeros.
-/

open Manifold SeibergWitten.LargeField Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Along a ray with a small slope the field changes slowly. -/
private theorem IsRayChart.abs_deriv_length_le {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {F : M → Fin 3 → ℝ} {Z : VortexEnd.FlatChart he u F}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {k : ℝ → ℝ} {σ μ l δ : ℝ} (h : IsRayChart Z φ k σ μ l δ)
    (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ) {t : ℝ} (hk : |deriv k (σ * t / μ)| ≤ 1 / 2) :
    |deriv Z.length t| ≤ ‖Z.rate‖ := by
  have h1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have h2 : Z.length = fun t => k (σ / μ * t) := funext fun t => by
    rw [h.length_eq, mul_div_right_comm]
  rw [h2, deriv_comp_mul_left, h.rate_eq, ← mul_div_right_comm, smul_eq_mul, abs_mul, abs_div, h1,
    abs_of_pos hμ, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_neg, norm_div,
    Real.norm_eq_abs, h1, norm_mul, Real.norm_of_nonneg hμ.le, Real.norm_ofNat]
  calc 1 / μ * |deriv k (σ * t / μ)| ≤ 1 / μ * (1 / 2) := by gcongr
    _ = 1 / (2 * μ) := by field_simp

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}

/-- **The section of a handle is zero on the axis only**, before the barrier. -/
theorem AlignedField.SolvableSurface.eq_zero_of_axisSection
    (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁) {s : FineScale w d}
    (hs : s.handle.IsRaised H s.left s.right) (hμ : 0 < μ) {j : Fin g ⊕ Fin g}
    (hR : IsRayChart (R.still.chart j) (N.handle j) H.speed (zeroSign j) μ
      (s.start + s.room + 3 / 2) (1 / 8))
    (hj : (R.still.chart j).spinor = N.axisSpinor (direction he u) j)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p 0 ∈ Icc (-1 / 4) (s.start + s.room + 3 / 2))
    (hp' : p 1 ^ 2 + p 2 ^ 2 ≤ 1 / 64)
    (h : N.axisSection (direction he u) j (N.handle j p) = 0) : p 1 = 0 ∧ p 2 = 0 ∧ 0 < p 0 := by
  have hσ : (zeroSign j : ℝ) = 1 ∨ (zeroSign j : ℝ) = -1 := by
    cases j <;> simp [zeroSign]
  have hσ1 : (zeroSign j : ℝ) * zeroSign j = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hs0 := s.hasLongRay
  -- the coordinates of the point
  obtain ⟨q, hq⟩ : ∃ q : ℝ × ℂ, q = (zeroSign j * (μ * p 0), ⟨μ * p 1, zeroSign j * (μ * p 2)⟩) :=
    ⟨_, rfl⟩
  have hq0 : zeroSign j * q.1 = μ * p 0 := by rw [hq, ← mul_assoc, hσ1, one_mul]
  have hqp : (R.still.chart j).toFun q = N.handle j p := by
    rw [hR.toFun_eq]
    refine congrArg _ ?_
    have h1 : ((zeroSign j : ℝ) * q.1 + q.2.re * Complex.I : ℂ) / μ = ⟨p 0, p 1⟩ := by
      rw [← Complex.ofReal_mul, hq0, hq, div_eq_iff (by exact_mod_cast hμ.ne')]
      apply Complex.ext <;> simp [mul_comm]
    have h2 : (zeroSign j : ℝ) * q.2.im / μ = p 2 := by
      rw [hq, ← mul_assoc, hσ1, one_mul, mul_div_cancel_left₀ _ hμ.ne']
    rw [h1, h2]
    ext i
    fin_cases i <;> rfl
  have hqc : q ∈ closure (R.still.chart j).region := by
    rw [hR.region_eq, closure_rayBox hσ hμ (by linarith [hs0.one_le, hs0.nine_le]) (by norm_num)]
    constructor
    · rw [hq0]
      exact ⟨mul_le_mul_of_nonneg_left hp.1 hμ.le, mul_le_mul_of_nonneg_left hp.2 hμ.le⟩
    · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply, hq]
      have h1 : zeroSign j * (μ * p 2) * (zeroSign j * (μ * p 2)) = μ ^ 2 * p 2 ^ 2 := by
        linear_combination (μ * p 2) ^ 2 * hσ1
      simp only [h1]
      nlinarith [sq_nonneg μ]
  have hqs := (R.still.chart j).closure_subset hqc
  -- the direction of the field is that of the axis
  have h1 : R.still.field ((R.still.chart j).toFun q) = N.field (N.handle j p) := by
    rw [← hqp]
    exact (R.eq_of_mem_chart j _ ⟨q, hqc, rfl⟩).2.1
  obtain ⟨V, hV⟩ : ∃ V, V = N.field (N.handle j p) := ⟨_, rfl⟩
  rw [← hV] at h1
  rw [AlignedField.axisSection, ← hj, ← hV, ← hqp, (R.still.chart j).isFlatLine.direction_eq q hqs]
    at h
  have h2 : 0 < V ⬝ᵥ V := by
    refine Matrix.dotProduct_self_star_pos_iff.2 fun h2 => ?_
    rw [h2, smul_zero, alphaPart] at h
    have h3 : (R.still.chart j).spinor = 0 := by
      simpa [show imQ (0 : Fin 3 → ℝ) = 0 from map_zero imQCLM] using h
    simpa [h3] using (R.still.chart j).norm_spinor
  -- the field changes slowly there
  have h3 : |deriv H.speed (zeroSign j * q.1 / μ)| ≤ 1 / 2 := by
    rw [hq0, mul_div_cancel_left₀ _ hμ.ne']
    have h3 := H.isRayProfile.deriv_mem_Icc (p 0)
    rw [hs.rate_eq _ fun h4 => by linarith [hp.2, h4.1, hs0.add_le, hs0.nine_le],
      hs0.rate_eq_of_le _ (by linarith [hp.2, hs0.add_le, hs0.lt, hs0.nine_le])] at h3
    rw [abs_of_nonneg h3.1]
    linarith [h3.2]
  have h4 : √(V ⬝ᵥ V) ≠ 0 := (Real.sqrt_pos.2 h2).ne'
  obtain ⟨h5, h6⟩ := (R.still.chart j).eq_zero_of_alphaPart_eq_zero hqs
    (hR.abs_deriv_length_le hσ hμ h3) (h1.trans (smul_inv_smul₀ h4 V).symm) h
  have h7 := (R.still.chart j).dotProduct_line hqs
  rw [h1, ← smul_inv_smul₀ h4 V, h5, smul_dotProduct,
    (R.still.chart j).isFlatLine.isFlatRegion.dotProduct_line, smul_eq_mul, mul_one, hR.length_eq,
    hq0, mul_div_cancel_left₀ _ hμ.ne'] at h7
  have h8 : 0 < H.speed (p 0) := h7 ▸ Real.sqrt_pos.2 h2
  rw [hq] at h6
  refine ⟨by simpa [hμ.ne'] using congrArg Complex.re h6, ?_, ?_⟩
  · have h9 := congrArg Complex.im h6
    rcases hσ with h10 | h10 <;> simpa [hμ.ne', h10] using h9
  · by_contra! h9
    have h10 := H.isRayProfile.odd (p 0)
    obtain h11 | h11 := h9.eq_or_lt
    · rw [h11, neg_zero] at h10
      rw [h11] at h8
      linarith
    · linarith [H.isRayProfile.pos (-p 0) (by linarith)]

end SeibergWitten.HeegaardPlug
