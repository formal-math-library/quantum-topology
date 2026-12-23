/-
Transverse zeros of sections of the spinor line bundle.
-/
import Canon.Lemmas.SeibergWitten.LargeField.Holomorphic
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDeriv
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.SheetSection

/-!
# Transverse zeros

At a zero of a section of the line bundle `v σ = σ n` the derivative is onto if it is complex linear
and not zero, or if this is so on the disc across a closed orbit.

## Main definition

* `SeibergWitten.VortexSurface.IsTransverseAt`

## Main results

* `SeibergWitten.VortexSurface.IsMovingSectionAt.isTransverseAt`: zeros on a holomorphic curve.
* `SeibergWitten.VortexSurface.norm_mul_norm_le_norm_normalVector`: sections on a disc.
* `SeibergWitten.VortexSurface.exists_le_norm_normalVector`: transversality is uniform on compact
  sets.
-/

open Complex Filter Manifold Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

open LargeField VortexEnd VortexLine

/-- The spinors `v w = w n` are a complex line. -/
private theorem eq_zero_of_inner_eq_zero {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {a w : ℍ[ℝ]}
    (ha : a ≠ 0) (hav : imQ v * a = a * imQ n) (hwv : imQ v * w = w * imQ n) (h : ⟪a, w⟫ = 0)
    (h' : ⟪imQ v * a, w⟫ = 0) : w = 0 := by
  have h1 : star a * imQ v = imQ n * star a := by
    have h2 := congrArg star hav
    rwa [star_mul, star_mul, star_imQ, star_imQ, mul_neg, neg_mul, neg_inj] at h2
  set b : ℍ[ℝ] := w * star a with hb
  have h2 : b * imQ v = imQ v * b := by
    rw [hb, mul_assoc, h1, ← mul_assoc, ← hwv, mul_assoc]
  have h3 : star b = a * star w := by rw [hb, star_mul, star_star]
  rw [Quaternion.inner_def, ← h3, Quaternion.re_star] at h
  rw [Quaternion.inner_def, mul_assoc, ← h3] at h'
  have h4 : b = 0 := by
    have h5 := congrArg QuaternionAlgebra.imI h2
    have h6 := congrArg QuaternionAlgebra.imJ h2
    have h7 := congrArg QuaternionAlgebra.imK h2
    have h8 : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hv
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h5 h6 h7 h'
    refine QuaternionAlgebra.ext h ?_ ?_ ?_ <;> simp only [Quaternion.imI_zero,
      Quaternion.imJ_zero, Quaternion.imK_zero]
    · linear_combination -b.imI * h8 + v 0 * h' + v 1 / 2 * h7 - v 2 / 2 * h6
    · linear_combination -b.imJ * h8 + v 1 * h' + v 2 / 2 * h5 - v 0 / 2 * h7
    · linear_combination -b.imK * h8 + v 2 * h' + v 0 / 2 * h6 - v 1 / 2 * h5
  exact (mul_eq_zero.1 (hb.symm.trans h4)).resolve_right (star_ne_zero.2 ha)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}

variable (he u v σ p) in
/-- The derivative of `σ` at `p` is onto the line `v w = w n`. -/
def IsTransverseAt : Prop := ∀ w : ℍ[ℝ], imQ (v p.2) * w = w * imQ (direction he u p.2) →
  normalVector e σ p.1 p.2 w = 0 → w = 0

/-- Transversality is a local condition. -/
theorem IsTransverseAt.congr {τ : ℝ → Y → ℍ[ℝ]} (h : IsTransverseAt he u v σ p)
    (h' : ∀ᶠ q in 𝓝 p, τ q.1 q.2 = σ q.1 q.2) : IsTransverseAt he u v τ p := fun w hw hw0 => by
  refine h w hw (.trans ?_ hw0)
  rw [normalVector, normalVector, pathDeriv_congr h']

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivatives are orthogonal to a spinor if its normal vector vanishes. -/
theorem inner_pathDeriv_eq_zero {t : ℝ} {y : Y} {w : ℍ[ℝ]} (hw : normalVector e σ t y w = 0)
    (h : ℍ[ℝ]) : ⟪pathDeriv e σ t y h, w⟫ = 0 := by
  have h1 := inner_normalVector (e := e) (σ := σ) (t, y) w h
  dsimp only at h1
  rw [hw, inner_zero_left, derivMap_apply] at h1
  rw [real_inner_comm, ← h1]

/-- **Zeros on a holomorphic curve** are transverse. -/
theorem IsMovingSectionAt.isTransverseAt {v : ℝ → Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
    {k : ι → ℕ} {C : Set (ℝ × Y)} (hσ : IsMovingSectionAt he u T k C v σ p)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hp : p ∈ C) : IsTransverseAt he u (v p.1) σ p :=
  fun w hw hw0 => by
  obtain ⟨h, h0⟩ := hσ.exists_ne_zero hp
  have h1 := hσ.eventually_defect.self_of_nhds hp h
  have h2 := imQ_mul_pathDeriv hn hv
    (hσ.eventually_contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)) hσ.eventually_imQ_mul
    (hσ.eventually_eq_zero_iff.self_of_nhds.2 (.inl hp)) h
  refine eq_zero_of_inner_eq_zero (hv1 p.1 p.2) h0 h2 hw (inner_pathDeriv_eq_zero hw0 h) ?_
  rw [defect] at h1
  rw [eq_neg_of_add_eq_zero_right h1, inner_neg_left, inner_pathDeriv_eq_zero hw0, neg_zero]

/-- The derivative on a disc. -/
theorem hasDerivAt_disc_iff {g : ℝ × ℝ × ℂ → ℂ} {q : ℝ × ℝ × ℂ} (hg : DifferentiableAt ℝ g q)
    {b : ℂ} : HasDerivAt (fun z => g (q.1, q.2.1, z)) b q.2.2 ↔
      ∀ w, fderiv ℝ g q (0, 0, w) = b * w := by
  have h := HasFDerivAt.comp (g := g) (f := fun z : ℂ => (q.1, q.2.1, z)) q.2.2 hg.hasFDerivAt
    ((hasFDerivAt_const q.1 _).prodMk ((hasFDerivAt_const q.2.1 _).prodMk (hasFDerivAt_id _)))
  refine ⟨fun h' w => ?_, fun h' => ?_⟩
  · refine (congrArg (fun L : ℂ →L[ℝ] ℂ => L w)
      (h.unique (h'.hasFDerivAt.restrictScalars ℝ))).trans ?_
    simp [mul_comm]
  · refine hasFDerivAt_of_restrictScalars ℝ h (ContinuousLinearMap.ext fun w => ?_)
    refine .trans ?_ (h' w).symm
    simp [mul_comm]

/-- The derivative of a product at a zero of the second factor. -/
theorem fderiv_mul_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ}
    {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h : g x = 0) (w : E) :
    fderiv ℝ (fun y => f y * g y) x w = f x * fderiv ℝ g x w := by
  rw [fderiv_fun_mul hf hg, h]
  simp

/-- The derivative of a product on a disc at a zero of the second factor. -/
theorem hasDerivAt_disc_mul {f g : ℝ × ℝ × ℂ → ℂ} {q : ℝ × ℝ × ℂ} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (h : g q = 0) {b : ℂ}
    (hb : HasDerivAt (fun z => g (q.1, q.2.1, z)) b q.2.2) :
    HasDerivAt (fun z => f (q.1, q.2.1, z) * g (q.1, q.2.1, z)) (f q * b) q.2.2 :=
  (hasDerivAt_disc_iff (hf.fun_mul hg)).2 fun w => by
    rw [fderiv_mul_of_eq_zero hf hg h, (hasDerivAt_disc_iff hg).1 hb, mul_assoc]

private theorem inner_orbitSpinor (z w : ℂ) : ⟪orbitSpinor z, orbitSpinor w⟫ = (z * conj w).re := by
  rw [Quaternion.inner_def]
  simp [orbitSpinor_components]

include he in
/-- **Sections on a disc** across a closed orbit whose derivative is complex linear. -/
theorem norm_mul_norm_le_norm_normalVector {T : LinearTube e} {q : ℝ × ℝ × ℂ}
    (hq : ‖q.2.2‖ < T.radius) {g : ℝ × ℝ × ℂ → ℂ} (hg : DifferentiableAt ℝ g q)
    (hσ : ∀ᶠ x in 𝓝 q, σ x.1 (T x.2) = orbitSpinor (g x)) {b : ℂ}
    (hb : HasDerivAt (fun z => g (q.1, q.2.1, z)) b q.2.2) (ζ : ℂ) :
    ‖b‖ * ‖ζ‖ ≤ ‖normalVector e σ q.1 (T q.2) (orbitSpinor ζ)‖ := by
  have h1 := fderiv_orbitSpinor hg
  have h2 : DifferentiableAt ℝ (fun x : ℝ × ℝ × ℂ => σ x.1 (T x.2)) q :=
    h1.1.congr_of_eventuallyEq hσ
  have h3 := pathDeriv_tube (he := he) T hq h2 (orbitSpinor (b * conj ζ))
  rw [Filter.EventuallyEq.fderiv_eq hσ] at h3
  have h4 := inner_normalVector (e := e) (σ := σ) (q.1, T q.2) (orbitSpinor ζ)
    (orbitSpinor (b * conj ζ))
  have h5 : pathDeriv e σ q.1 (T q.2) (orbitSpinor (b * conj ζ)) =
      orbitSpinor (b * (conj b * ζ)) := by
    refine h3.trans ((h1.2 _).trans (congrArg orbitSpinor (.trans ?_
      ((hasDerivAt_disc_iff hg).1 hb (conj b * ζ)))))
    refine congrArg _ (Prod.ext rfl (Prod.ext (by simp [orbitSpinor_components]) ?_))
    apply Complex.ext <;> simp [orbitSpinor_components]
    ring
  have h6 : ⟪normalVector e σ q.1 (T q.2) (orbitSpinor ζ), orbitSpinor (b * conj ζ)⟫ =
      (ζ * conj (b * (conj b * ζ))).re := by
    rw [← inner_orbitSpinor, ← h5, ← derivMap_apply _ (q.1, T q.2)]
    exact h4
  have h7 : (ζ * conj (b * (conj b * ζ))).re = (‖b‖ * ‖ζ‖) ^ 2 := by
    rw [show ζ * conj (b * (conj b * ζ)) = (b * conj b) * (ζ * conj ζ) by simp; ring, mul_conj,
      mul_conj, ← ofReal_mul, ofReal_re, normSq_eq_norm_sq, normSq_eq_norm_sq, mul_pow]
  have h8 := real_inner_le_norm (normalVector e σ q.1 (T q.2) (orbitSpinor ζ))
    (orbitSpinor (b * conj ζ))
  rw [h6, h7, norm_orbitSpinor, norm_mul, RCLike.norm_conj, sq] at h8
  rcases (mul_nonneg (norm_nonneg b) (norm_nonneg ζ)).eq_or_lt with h9 | h9
  · rw [← h9]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right h8 h9

/-- Sections on a disc with a complex linear derivative that is not zero are transverse. -/
theorem isTransverseAt_of_tube {T : LinearTube e} {q : ℝ × ℝ × ℂ} (hq : ‖q.2.2‖ < T.radius)
    (hT : v (T q.2) = ![1, 0, 0] ∧ direction he u (T q.2) = ![-1, 0, 0]) {g : ℝ × ℝ × ℂ → ℂ}
    (hg : DifferentiableAt ℝ g q) (hσ : ∀ᶠ x in 𝓝 q, σ x.1 (T x.2) = orbitSpinor (g x)) {b : ℂ}
    (hb0 : b ≠ 0) (hb : HasDerivAt (fun z => g (q.1, q.2.1, z)) b q.2.2) :
    IsTransverseAt he u v σ (q.1, T q.2) := fun w hw hw0 => by
  rw [hT.1, hT.2] at hw
  have h := norm_mul_norm_le_norm_normalVector (he := he) hq hg hσ hb (firstValue w)
  rw [orbitSpinor_firstValue hw, hw0, norm_zero] at h
  have h1 : firstValue w = 0 := norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h
    (norm_pos_iff.2 hb0)) (norm_nonneg _))
  rw [← orbitSpinor_firstValue hw, h1]
  exact norm_eq_zero.1 ((norm_orbitSpinor _).trans norm_zero)

/-- **Transversality is uniform** on compact sets, also for a field that moves. -/
theorem exists_le_norm_normalVector {v : ℝ → Y → Fin 3 → ℝ} (hn : Continuous (direction he u))
    (hv : Continuous fun p : ℝ × Y => v p.1 p.2)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) {K : Set (ℝ × Y)}
    (hK : IsCompact K) (h : ∀ p ∈ K, σ p.1 p.2 = 0 → IsTransverseAt he u (v p.1) σ p) :
    ∃ c > 0, ∀ p ∈ K, ‖σ p.1 p.2‖ < c → ∀ w : ℍ[ℝ],
      imQ (v p.1 p.2) * w = w * imQ (direction he u p.2) →
        c * ‖w‖ ≤ ‖normalVector e σ p.1 p.2 w‖ := by
  set L : Set ((ℝ × Y) × ℍ[ℝ]) := K ×ˢ Metric.sphere 0 1 ∩
    {q | imQ (v q.1.1 q.1.2) * q.2 = q.2 * imQ (direction he u q.1.2)}
  have hL : IsCompact L := by
    refine (hK.prod (isCompact_sphere 0 1)).inter_right (isClosed_eq ?_ ?_)
    · exact (imQCLM.continuous.comp (hv.comp continuous_fst)).mul
        continuous_snd
    · exact continuous_snd.mul
        (imQCLM.continuous.comp (hn.comp (continuous_snd.comp continuous_fst)))
  have h1 : Continuous fun q : (ℝ × Y) × ℍ[ℝ] => normalVector e σ q.1.1 q.1.2 q.2 :=
    continuous_finsetSum _ fun k _ => (((contMDiff_pathDeriv he hσ (unit k)).continuous.comp
      continuous_fst).inner continuous_snd).fun_smul continuous_const
  obtain ⟨c, hc, h2⟩ := hL.exists_forall_le' (a := 0)
    ((hσ.continuous.comp continuous_fst).norm.add h1.norm).continuousOn fun q hq => by
      have hq1 : ‖q.2‖ = 1 := by simpa using hq.1.2
      by_cases h2 : σ q.1.1 q.1.2 = 0
      · refine lt_of_lt_of_le (norm_pos_iff.2 fun h3 => ?_) (le_add_of_nonneg_left (norm_nonneg _))
        rw [h q.1 hq.1.1 h2 q.2 hq.2 h3, norm_zero] at hq1
        exact zero_ne_one hq1
      · exact lt_of_lt_of_le (norm_pos_iff.2 h2) (le_add_of_nonneg_right (norm_nonneg _))
  refine ⟨c / 2, half_pos hc, fun p hp hp' w hw => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have h3 : normalVector e σ p.1 p.2 (‖w‖⁻¹ • w) = ‖w‖⁻¹ • normalVector e σ p.1 p.2 w := by
    simp [normalVector, real_inner_smul_right, Finset.smul_sum, smul_smul]
  have h4 : c ≤ ‖σ p.1 p.2‖ + ‖normalVector e σ p.1 p.2 (‖w‖⁻¹ • w)‖ :=
    h2 (p, ‖w‖⁻¹ • w) ⟨⟨hp, by simp [norm_smul, hw0]⟩, by simp [hw]⟩
  rw [h3, norm_smul, norm_inv, norm_norm] at h4
  have h5 : c / 2 ≤ ‖w‖⁻¹ * ‖normalVector e σ p.1 p.2 w‖ := by linarith
  rwa [← div_eq_inv_mul, le_div_iff₀ (norm_pos_iff.2 hw0)] at h5

end SeibergWitten.VortexSurface
