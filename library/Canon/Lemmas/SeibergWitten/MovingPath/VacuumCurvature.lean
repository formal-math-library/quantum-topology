/-
The curvature of the line bundle of the vacuum.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SpinorSeries
import Canon.Lemmas.SeibergWitten.MovingPath.DerivSize

/-!
# The curvature of the line bundle of the vacuum

Let `v` be a moving field of unit vectors on a three-manifold `Y`. The spinors `α` with `v α = α n`
form a complex line bundle with a connection over `ℝ × Y`. Its curvature is half that of the
spinors, up to a term that is bounded by the first derivatives of `v`.

## Main definition

* `SeibergWitten.MovingPath.frameForm he m Φ`: a one-form in coordinates, by its coefficients along
  the frame.

## Main results

* `SeibergWitten.MovingPath.exists_norm_mul_boxCovariant_sub_le`: the derivative of a unit section
  in the direction across the line bundle.
* `SeibergWitten.MovingPath.exists_abs_connectionCurvature_sub_le`: the curvature.
-/

open EmbeddedContact Filter Manifold FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

section Algebra

variable {v n : Fin 3 → ℝ} {q b c : ℍ[ℝ]}

/-- For vectors orthogonal to a unit vector `q` of a complex line only their parts across the line
matter. -/
theorem abs_inner_mul_imQ_le (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) (hq1 : ‖q‖ = 1)
    (hq : imQ v * q = q * imQ n) (hb : ⟪q, b⟫ = 0) (hc : ⟪q, c⟫ = 0) :
    4 * |⟪b * imQ n, c⟫| ≤ ‖imQ v * b - b * imQ n‖ * ‖imQ v * c - c * imQ n‖ := by
  have hv2 (a : ℍ[ℝ]) : imQ v * (imQ v * a) = -a := by
    rw [← mul_assoc, imQ_mul_self_of_dotProduct_self hv, neg_one_mul]
  have hn2 (a : ℍ[ℝ]) : a * imQ n * imQ n = -a := by
    rw [mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one]
  have h1 : imQ v * (b * imQ n + imQ v * b) = (b * imQ n + imQ v * b) * imQ n := by
    rw [mul_add, add_mul, hv2, hn2, mul_assoc, add_comm]
  have h2 : ⟪(b * imQ n + imQ v * b) * imQ n, q⟫ = 0 := by
    rw [add_mul, hn2, inner_add_left, inner_neg_left, inner_mul_imQ n (imQ v * b), ← hq,
      inner_imQ_mul, hv2, inner_neg_right, real_inner_comm, hb]
    simp
  have h3 : ⟪b * imQ n, c⟫ + ⟪imQ v * b, c⟫ = 0 := by
    rw [← inner_add_left, eq_inner_smul_sub hn hq1 hq h1, h2, zero_smul, sub_zero,
      real_inner_smul_left, hc, mul_zero]
  have h4 : ⟪(imQ v * b - b * imQ n) * imQ n, imQ v * c - c * imQ n⟫ = 4 * ⟪b * imQ n, c⟫ := by
    have h5 := inner_imQ_mul v (b * imQ n) (imQ v * c)
    have h6 := inner_imQ_mul v b c
    have h7 := inner_mul_imQ n b c
    rw [hv2, inner_neg_right, neg_neg, ← mul_assoc] at h5
    rw [sub_mul, hn2, sub_neg_eq_add, inner_add_left, inner_sub_right, inner_sub_right, h5,
      inner_mul_imQ_mul_imQ hn]
    linarith
  rw [← Nat.abs_ofNat, ← abs_mul, ← h4]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [norm_mul _ (imQ n), norm_imQ hn, mul_one]

end Algebra

section Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {q N M : E → ℍ[ℝ]}
  {l r : E → E →L[ℝ] ℍ[ℝ]} {A : E → E →L[ℝ] ℝ}

/-- The connection `∇ = d + l + r` acts on quaternions, `l` from the left and `r` from the right,
and `N` is parallel. The exterior derivative of the form `-⟪q N, ∇ q⟫` in terms of the curvature. -/
theorem fderiv_sub_fderiv_eq (hq : ContDiffAt ℝ 2 q p) (hN : DifferentiableAt ℝ N p)
    (hl : DifferentiableAt ℝ l p) (hr : DifferentiableAt ℝ r p) (hA : DifferentiableAt ℝ A p)
    (hAq : ∀ᶠ p in 𝓝 p, ∀ x, A p x =
      -⟪q p * N p, fderiv ℝ q p x + (l p x * q p + q p * r p x)⟫)
    (hNr : ∀ x, fderiv ℝ N p x = r p x * N p - N p * r p x) (hN0 : (N p).re = 0)
    (hl0 : ∀ x, (l p x).re = 0) (hr0 : ∀ x, (r p x).re = 0) (x y : E) :
    fderiv ℝ A p x y - fderiv ℝ A p y x =
      -2 * ⟪(fderiv ℝ q p x + (l p x * q p + q p * r p x)) * N p,
        fderiv ℝ q p y + (l p y * q p + q p * r p y)⟫ -
      ⟪q p * N p,
        (fderiv ℝ l p x y - fderiv ℝ l p y x + (l p x * l p y - l p y * l p x)) * q p +
        q p * (fderiv ℝ r p x y - fderiv ℝ r p y x + (r p y * r p x - r p x * r p y))⟫ := by
  have h1 (x y : E) : fderiv ℝ A p x y =
      -⟪q p * fderiv ℝ N p x + fderiv ℝ q p x * N p,
          fderiv ℝ q p y + (l p y * q p + q p * r p y)⟫ +
        -⟪q p * N p, fderiv ℝ (fderiv ℝ q) p x y + (l p y * fderiv ℝ q p x +
          fderiv ℝ l p x y * q p + (q p * fderiv ℝ r p x y + fderiv ℝ q p x * r p y))⟫ := by
    have hc := hasFDerivAt_const (𝕜 := ℝ) y p
    have h2 := ((hq.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    have h3 := (hq.differentiableAt two_ne_zero).hasFDerivAt
    have h4 := ((h3.mul' hN.hasFDerivAt).inner ℝ ((h2.clm_apply hc).add
      (((hl.hasFDerivAt.clm_apply hc).mul' h3).add (h3.mul' (hr.hasFDerivAt.clm_apply hc))))).neg
    simpa using DFunLike.congr_fun ((hA.hasFDerivAt.clm_apply hc).unique
      (h4.congr_of_eventuallyEq (hAq.mono fun p hp => hp y))) x
  have h2 (x : E) (b : ℍ[ℝ]) : ⟪q p * fderiv ℝ N p x + fderiv ℝ q p x * N p, b⟫ =
      ⟪(fderiv ℝ q p x + (l p x * q p + q p * r p x)) * N p, b⟫ +
        ⟪q p * N p, l p x * b + b * r p x⟫ := by
    have h3 := inner_mul_add_mul (hl0 x) (hr0 x) (q p * N p) b
    rw [← neg_eq_iff_eq_neg.2 h3, ← sub_eq_add_neg, ← inner_sub_left, hNr]
    congr 1
    noncomm_ring
  have h3 (a b : ℍ[ℝ]) : ⟪a * N p, b⟫ = -⟪b * N p, a⟫ := by
    have h4 := inner_mul_add_mul (Quaternion.re_zero (R := ℝ)) hN0 a b
    rw [zero_mul, zero_add, zero_mul, zero_add] at h4
    rw [h4, real_inner_comm]
  rw [h1, h1, h2, h2, h3 (fderiv ℝ q p y + _), hq.isSymmSndFDerivAt (by simp) x y]
  generalize ⟪(fderiv ℝ q p x + (l p x * q p + q p * r p x)) * N p,
    fderiv ℝ q p y + (l p y * q p + q p * r p y)⟫ = s
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, inner_add_right, inner_sub_right]
  ring

/-- The derivative of a section `q` of the line bundle `M q = q N` across the bundle. -/
theorem mul_sub_mul_eq (hq : DifferentiableAt ℝ q p) (hM : DifferentiableAt ℝ M p)
    (hN : DifferentiableAt ℝ N p) (hMq : ∀ᶠ p in 𝓝 p, M p * q p = q p * N p)
    (hNr : ∀ x, fderiv ℝ N p x = r p x * N p - N p * r p x) (x : E) :
    M p * (fderiv ℝ q p x + (l p x * q p + q p * r p x)) -
        (fderiv ℝ q p x + (l p x * q p + q p * r p x)) * N p =
      -((fderiv ℝ M p x + (l p x * M p - M p * l p x)) * q p) := by
  have h1 := DFunLike.congr_fun ((hM.hasFDerivAt.mul' hq.hasFDerivAt).unique
    ((hq.hasFDerivAt.mul' hN.hasFDerivAt).congr_of_eventuallyEq hMq)) x
  have h2 := hMq.self_of_nhds
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, hNr] at h1
  linear_combination (norm := noncomm_ring) h1 + h2 * r p x + l p x * h2

end Form

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The one-form with the coefficients `m` along the frame, in the coordinates `Φ`. -/
def frameForm (m : Fin 3 → Y → ℍ[ℝ]) (Φ : ℂ × ℂ → ℝ × Y) (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℍ[ℝ] :=
  ∑ k, (boxComponent he Φ p (some k)).smulRight (m k (Φ p).2)

variable {he} {u : (y : Y) → TangentSpace (𝓡 3) y} {Φ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ}

private theorem abs_boxComponent_le (i : Option (Fin 3)) (x : ℂ × ℂ) :
    |boxComponent he Φ p i x| ≤ ‖boxQuaternion he Φ p x‖ := by
  rw [← inner_boxQuaternion]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_pathUnit, mul_one])

theorem frameForm_apply (m : Fin 3 → Y → ℍ[ℝ]) (x : ℂ × ℂ) :
    frameForm he m Φ p x = ∑ k, boxComponent he Φ p (some k) x • m k (Φ p).2 := by
  simp [frameForm]

theorem frameForm_re {m : Fin 3 → Y → ℍ[ℝ]} (hm : ∀ k y, (m k y).re = 0) (x : ℂ × ℂ) :
    (frameForm he m Φ p x).re = 0 := by
  simp [frameForm_apply, Fin.sum_univ_three, hm]

theorem differentiableAt_frameForm {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V) (hp : p ∈ V)
    {m : Fin 3 → Y → ℍ[ℝ]} (hm : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (m k)) :
    DifferentiableAt ℝ (frameForm he m Φ) p := by
  have h : ContDiffOn ℝ ∞ (frameForm he m Φ) V := by
    refine contDiffOn_clm_apply.2 fun x => ?_
    simp only [frameForm_apply]
    exact ContDiffOn.sum fun k _ => ((contDiffOn_boxComponent he hV hΦ (some k)).clm_apply
      contDiffOn_const).smul
        (contDiffOn_comp_box (LargeField.isSmoothFunctionFamily_const (hm k)) hΦ)
  exact (h.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)

/-- The form and its exterior derivative are bounded, uniformly over all coordinates. -/
theorem exists_norm_frameForm_le [CompactSpace Y] [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {m : Fin 3 → Y → ℍ[ℝ]}
    (hm : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (m k)) :
    ∃ C, 0 ≤ C ∧ ∀ (V : Set (ℂ × ℂ)) (Φ : ℂ × ℂ → ℝ × Y), IsOpen V →
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V → ∀ p ∈ V, ∀ x y : ℂ × ℂ,
        ‖frameForm he m Φ p x‖ ≤ C * ‖boxQuaternion he Φ p x‖ ∧
        ‖fderiv ℝ (frameForm he m Φ) p x y - fderiv ℝ (frameForm he m Φ) p y x‖ ≤
          C * (‖boxQuaternion he Φ p x‖ * ‖boxQuaternion he Φ p y‖) := by
  obtain ⟨K, hK, h⟩ := exists_norm_le_of_continuous fun k => (hm k).continuous
  obtain ⟨L, hL, h'⟩ := exists_norm_le_of_continuous (f := fun i : Fin 3 × Fin 3 =>
    frameDeriv e i.1 (m i.2)) fun i => (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i.1) (hm i.2)).continuous
  obtain ⟨M, hM, h''⟩ := exists_norm_le_of_continuous (f := fun i : Fin 3 × Fin 3 × Fin 3 =>
    structureFunction he i.1 i.2.1 i.2.2) fun i =>
      (contMDiff_structureFunction he i.1 i.2.1 i.2.2).continuous
  refine ⟨3 * K + 27 * (M * K) + 18 * L, by positivity, fun V Φ hV hΦ p hp x y => ?_⟩
  have hΦ' : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p :=
    (hΦ.contMDiffAt (hV.mem_nhds hp)).mdifferentiableAt (by simp)
  have hX (k : Fin 3) : DifferentiableAt ℝ (fun q => boxComponent he Φ q (some k)) p :=
    ((contDiffOn_boxComponent he hV hΦ (some k)).contDiffAt (hV.mem_nhds hp)).differentiableAt
      (by simp)
  have hξ (k : Fin 3) := abs_boxComponent_le (he := he) (Φ := Φ) (p := p) (some k) x
  have hη (k : Fin 3) := abs_boxComponent_le (he := he) (Φ := Φ) (p := p) (some k) y
  have h1 (x y : ℂ × ℂ) : fderiv ℝ (frameForm he m Φ) p x y =
      ∑ k, (boxComponent he Φ p (some k) y • ∑ i, boxComponent he Φ p (some i) x •
        frameDeriv e i (m k) (Φ p).2 +
          fderiv ℝ (fun q => boxComponent he Φ q (some k)) p x y • m k (Φ p).2) := by
    have hc := hasFDerivAt_const (𝕜 := ℝ) y p
    have h2 := (differentiableAt_frameForm (he := he) hV hΦ hp hm).hasFDerivAt.clm_apply hc
    have h3 := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
      ((hX k).hasFDerivAt.clm_apply hc).smul
        (hasFDerivAt_comp_box he (LargeField.isSmoothFunctionFamily_const (hm k)) hΦ')
    simp only [frameForm_apply] at h2
    simpa [Fintype.sum_option, pathDeriv] using DFunLike.congr_fun (h2.unique h3) x
  set ξ := ‖boxQuaternion he Φ p x‖
  set η := ‖boxQuaternion he Φ p y‖
  have hξ0 : 0 ≤ ξ := norm_nonneg _
  have hη0 : 0 ≤ η := norm_nonneg _
  have hs {α β s : ℝ} {z : ℍ[ℝ]} (h : |s| ≤ α) (h' : ‖z‖ ≤ β) : ‖s • z‖ ≤ α * β :=
    (norm_smul_le _ _).trans (mul_le_mul h h' (norm_nonneg _) ((abs_nonneg _).trans h))
  constructor
  · rw [frameForm_apply]
    refine (norm_sum_le_of_le _ fun k _ => hs (hξ k) (h k (Φ p).2)).trans ?_
    simp
    nlinarith [mul_nonneg (mul_nonneg hM hK) hξ0, mul_nonneg hL hξ0]
  · have h2 (k : Fin 3) : |fderiv ℝ (fun q => boxComponent he Φ q (some k)) p x y -
        fderiv ℝ (fun q => boxComponent he Φ q (some k)) p y x| ≤ 9 * (M * (ξ * η)) := by
      rw [fderiv_boxComponent_sub he hV hΦ hp, abs_neg]
      refine (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => norm_mul_le_of_le
        (h'' (i, j, k) (Φ p).2) (norm_mul_le_of_le (hξ i) (hη j))).trans_eq ?_
      simp
      ring
    have h3 (k : Fin 3) := hs (hη k) (norm_sum_le_of_le Finset.univ fun i _ =>
      hs (hξ i) (h' (i, k) (Φ p).2))
    have h4 (k : Fin 3) := hs (hξ k) (norm_sum_le_of_le Finset.univ fun i _ =>
      hs (hη i) (h' (i, k) (Φ p).2))
    rw [h1, h1, ← Finset.sum_sub_distrib]
    simp only [add_sub_add_comm, ← sub_smul]
    refine (norm_sum_le_of_le _ fun k _ => (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (h3 k) (h4 k))) (hs (h2 k) (h k (Φ p).2)))).trans ?_
    simp
    nlinarith [mul_nonneg hK (mul_nonneg hξ0 hη0)]

/-- The covariant derivative in terms of one-forms. -/
theorem boxCovariant_apply (a : ℝ → Y → Fin 3 → ℝ) (q : ℂ × ℂ → ℍ[ℝ]) (x : ℂ × ℂ) :
    boxCovariant he u a Φ q p x = fderiv ℝ q p x +
      (frameForm he (fun k => leftForm he (some k)) Φ p x * q p +
        q p * frameForm he (fun k => rightForm he u (a (Φ p).1) (some k)) Φ p x) := by
  simp [boxCovariant, frameForm_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- The direction is parallel. -/
theorem fderiv_imQ_direction (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p)
    (a : Y → Fin 3 → ℝ) (x : ℂ × ℂ) : fderiv ℝ (fun p => imQ (direction he u (Φ p).2)) p x =
      frameForm he (fun k => rightForm he u a (some k)) Φ p x * imQ (direction he u (Φ p).2) -
        imQ (direction he u (Φ p).2) * frameForm he (fun k => rightForm he u a (some k)) Φ p x := by
  have h1 := hasFDerivAt_comp_box (f := fun _ y => imQ (direction he u y)) he
    (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir)) hΦ
  have h2 (k : Fin 3) := frameDeriv_imQ_direction hdir hn a k (Φ p).2
  rw [h1.fderiv, frameForm_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp [Fintype.sum_option, pathDeriv, h2, ← smul_sub]

variable [CompactSpace Y] [T2Space Y]

include hdir hn in
/-- **The derivative of a unit section** in the direction across the line bundle. -/
theorem exists_norm_mul_boxCovariant_sub_le : ∃ C, 0 ≤ C ∧ ∀ (a : ℝ → Y → Fin 3 → ℝ)
    (v : ℝ → Y → Fin 3 → ℝ) (V : Set (ℂ × ℂ)) (Φ : ℂ × ℂ → ℝ × Y) (q : ℂ × ℂ → ℍ[ℝ]),
    IsSmoothFunctionFamily v → IsOpen V →
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ v (Φ p).1 (Φ p).2 ⬝ᵥ v (Φ p).1 (Φ p).2 = 1 ∧
      imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) → ∀ p ∈ V, ∀ x : ℂ × ℂ,
      ‖imQ (v (Φ p).1 (Φ p).2) * boxCovariant he u a Φ q p x -
        boxCovariant he u a Φ q p x * imQ (direction he u (Φ p).2)‖ ≤
          C * (1 + derivSize e 1 v (Φ p).1 (Φ p).2) * ‖boxQuaternion he Φ p x‖ := by
  obtain ⟨K, hK, h⟩ := exists_norm_frameForm_le he fun k => contMDiff_leftForm (he := he) (some k)
  refine ⟨‖imQCLM‖ + 2 * K, by positivity, fun a v V Φ q hv hV hΦ hq hqv p hp x => ?_⟩
  have hVp := hV.mem_nhds hp
  have hΦ' : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p :=
    (hΦ.contMDiffAt hVp).mdifferentiableAt (by simp)
  have h1 := hasFDerivAt_comp_box (f := fun t y => imQ (v t y)) he (hv.clm_comp imQCLM) hΦ'
  have h2 := mul_sub_mul_eq (l := frameForm he (fun k => leftForm he (some k)) Φ)
    (r := frameForm he (fun k => rightForm he u (a (Φ p).1) (some k)) Φ)
    ((hq.contDiffAt hVp).differentiableAt (by simp)) h1.differentiableAt
    (((contDiffOn_imQ_direction hdir hΦ).contDiffAt hVp).differentiableAt (by simp))
    (by filter_upwards [hVp] with p hp using (hqv p hp).2.2)
    (fderiv_imQ_direction hdir hn hΦ' (a (Φ p).1)) x
  have h3 : ‖fderiv ℝ (fun p => imQ (v (Φ p).1 (Φ p).2)) p x‖ ≤
      ‖imQCLM‖ * derivSize e 1 v (Φ p).1 (Φ p).2 * ‖boxQuaternion he Φ p x‖ := by
    rw [h1.fderiv]
    simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply]
    refine (norm_sum_le_of_le _ fun i _ => (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_right (abs_boxComponent_le i x) (norm_nonneg _))).trans ?_
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right ((sum_derivSize_pathDeriv_le 0 _ _ _).trans
      (derivSize_clm_le he imQCLM 1 hv _ _)) (norm_nonneg _)
  have h4 := (h V Φ hV hΦ p hp x x).1
  have h5 := derivSize_nonneg (e := e) 1 v (Φ p).1 (Φ p).2
  rw [boxCovariant_apply, h2, norm_neg, norm_mul, (hqv p hp).1, mul_one]
  refine (norm_add_le _ _).trans ((add_le_add h3 (norm_sub_le _ _)).trans ?_)
  rw [norm_mul, norm_mul, norm_imQ (hqv p hp).2.1]
  nlinarith [mul_nonneg (norm_nonneg imQCLM) (norm_nonneg (boxQuaternion he Φ p x)),
    mul_nonneg hK (mul_nonneg h5 (norm_nonneg (boxQuaternion he Φ p x)))]

include hdir hn in
/-- The curvature for the fixed connection. -/
theorem exists_abs_connectionCurvature_zero_le : ∃ C, 0 ≤ C ∧
    ∀ (v : ℝ → Y → Fin 3 → ℝ) (V : Set (ℂ × ℂ)) (Φ : ℂ × ℂ → ℝ × Y) (q : ℂ × ℂ → ℍ[ℝ]),
    IsSmoothFunctionFamily v → IsOpen V →
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ v (Φ p).1 (Φ p).2 ⬝ᵥ v (Φ p).1 (Φ p).2 = 1 ∧
      imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) → ∀ p ∈ V, ∀ x y : ℂ × ℂ,
      |connectionCurvature (lineConnection he u 0 Φ q) p x y| ≤
        C * (1 + derivSize e 1 v (Φ p).1 (Φ p).2 ^ 2) *
          (‖boxQuaternion he Φ p x‖ * ‖boxQuaternion he Φ p y‖) := by
  have hr (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (rightForm he u 0 (some k)) :=
    (isSmoothFunctionFamily_rightForm hdir (a := 0) contMDiff_const (some k)).contMDiff 0
  obtain ⟨K, hK, hl'⟩ := exists_norm_frameForm_le he fun k => contMDiff_leftForm (he := he) (some k)
  obtain ⟨L, hL, hr'⟩ := exists_norm_frameForm_le he hr
  obtain ⟨M, hM, h⟩ := exists_norm_mul_boxCovariant_sub_le hdir hn
  refine ⟨M ^ 2 + (K + 2 * K ^ 2) + (L + 2 * L ^ 2), by positivity,
    fun v V Φ q hv hV hΦ hq hqv p hp x y => ?_⟩
  have hVp := hV.mem_nhds hp
  have hqd := (hq.contDiffAt hVp).differentiableAt (by simp)
  obtain ⟨hq1, hv1, hvq⟩ := hqv p hp
  have h1 := fderiv_sub_fderiv_eq (N := fun p => imQ (direction he u (Φ p).2))
    (l := frameForm he (fun k => leftForm he (some k)) Φ)
    (r := frameForm he (fun k => rightForm he u 0 (some k)) Φ) (A := lineConnection he u 0 Φ q)
    ((hq.contDiffAt hVp).of_le (WithTop.coe_le_coe.2 le_top))
    (((contDiffOn_imQ_direction hdir hΦ).contDiffAt hVp).differentiableAt (by simp))
    (differentiableAt_frameForm hV hΦ hp fun k => contMDiff_leftForm (some k))
    (differentiableAt_frameForm hV hΦ hp hr)
    (((contDiffOn_lineConnection (a := 0) hdir hV hΦ hq contMDiff_const).contDiffAt
      hVp).differentiableAt (by simp))
    (.of_forall fun p x => (lineConnection_eq_inner he u 0 Φ q p x).trans (by
      rw [boxCovariant_apply]; rfl))
    (fderiv_imQ_direction hdir hn ((hΦ.contMDiffAt hVp).mdifferentiableAt (by simp)) 0) (imQ_re _)
    (frameForm_re fun k => leftForm_re (some k)) (frameForm_re fun k => rightForm_re hdir hn 0 _)
    x y
  have h2 := inner_boxCovariant_self (a := 0) (Φ := Φ) hdir hn hqd
    (by filter_upwards [hVp] with p hp using (hqv p hp).1)
  have h3 := h 0 v V Φ q hv hV hΦ hq hqv p hp
  have h4 := (abs_inner_mul_imQ_le hv1 (hn (Φ p).2) hq1 hvq (h2 x) (h2 y)).trans
    (mul_le_mul (h3 x) (h3 y) (norm_nonneg _) ((norm_nonneg _).trans (h3 x)))
  obtain ⟨hlx, hlxy⟩ := hl' V Φ hV hΦ p hp x y
  obtain ⟨hrx, hrxy⟩ := hr' V Φ hV hΦ p hp x y
  have hly := (hl' V Φ hV hΦ p hp y y).1
  have hry := (hr' V Φ hV hΦ p hp y y).1
  set D := derivSize e 1 v (Φ p).1 (Φ p).2
  set ξ := ‖boxQuaternion he Φ p x‖
  set η := ‖boxQuaternion he Φ p y‖
  have h5 {K ξ η : ℝ} {a b d : ℍ[ℝ]} (ha : ‖a‖ ≤ K * ξ) (hb : ‖b‖ ≤ K * η)
      (hd : ‖d‖ ≤ K * (ξ * η)) : ‖d + (a * b - b * a)‖ ≤ (K + 2 * K ^ 2) * (ξ * η) := by
    refine (norm_add_le _ _).trans ((add_le_add hd ((norm_sub_le _ _).trans (add_le_add
      (norm_mul_le_of_le ha hb) (norm_mul_le_of_le hb ha)))).trans_eq ?_)
    ring
  have h6 {a b : ℍ[ℝ]} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
      |⟪q p * imQ (direction he u (Φ p).2), a * q p + q p * b⟫| ≤ A + B := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul, hq1, norm_imQ (hn _), mul_one, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hq1, mul_one, one_mul]
    exact add_le_add ha hb
  have h7 := h6 (h5 hlx hly hlxy) (h5 hry hrx (hrxy.trans_eq (by rw [mul_comm ξ])))
  have h8 : |connectionCurvature (lineConnection he u 0 Φ q) p x y| ≤
      2 * |⟪boxCovariant he u 0 Φ q p x * imQ (direction he u (Φ p).2),
        boxCovariant he u 0 Φ q p y⟫| +
          ((K + 2 * K ^ 2) * (ξ * η) + (L + 2 * L ^ 2) * (η * ξ)) := by
    rw [connectionCurvature, h1, boxCovariant_apply, boxCovariant_apply]
    refine (abs_sub _ _).trans (add_le_add ?_ h7)
    rw [abs_mul, abs_neg, Nat.abs_ofNat]
    rfl
  have h9 : 0 ≤ ξ * η := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h10 : 0 ≤ (M * (1 - D)) ^ 2 * (ξ * η) := mul_nonneg (sq_nonneg _) h9
  have h11 : 0 ≤ ((K + 2 * K ^ 2) + (L + 2 * L ^ 2)) * D ^ 2 * (ξ * η) := by positivity
  linarith

include hdir hn in
/-- **The curvature of the line bundle of the vacuum**, for all unit sections and all fields. -/
theorem exists_abs_connectionCurvature_sub_le : ∃ C, 0 ≤ C ∧ ∀ (a : ℝ → Y → Fin 3 → ℝ)
    (v : ℝ → Y → Fin 3 → ℝ) (V : Set (ℂ × ℂ)) (Φ : ℂ × ℂ → ℝ × Y) (q : ℂ × ℂ → ℍ[ℝ]),
    IsSmoothFunctionFamily a → IsSmoothFunctionFamily v → IsOpen V →
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ v (Φ p).1 (Φ p).2 ⬝ᵥ v (Φ p).1 (Φ p).2 = 1 ∧
      imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) → ∀ p ∈ V, ∀ x y : ℂ × ℂ,
      |connectionCurvature (lineConnection he u a Φ q) p x y -
        (⟪imQ fun k => deriv (fun s => a s (Φ p).2 k) (Φ p).1 +
              MonopoleFloer.starCurvature he u (a (Φ p).1) (Φ p).2 k,
            boxQuaternion he Φ p y * star (boxQuaternion he Φ p x)⟫ +
          ⟪imQ (antiSelfDual he u a (Φ p).1 (Φ p).2),
            star (boxQuaternion he Φ p x) * boxQuaternion he Φ p y⟫) / 4| ≤
        C * (1 + derivSize e 1 v (Φ p).1 (Φ p).2 ^ 2) *
          ‖boxQuaternion he Φ p x‖ * ‖boxQuaternion he Φ p y‖ := by
  obtain ⟨K, hK, h⟩ := exists_abs_connectionCurvature_zero_le hdir hn
  obtain ⟨B, hB, h'⟩ := exists_norm_le_of_continuous
    (f := fun i : Option (Fin 3) × Option (Fin 3) => pathCurvature he u 0 i.1 i.2 0) fun i =>
      ((isSmoothFunctionFamily_pathCurvature hdir (a := 0) contMDiff_const i.1 i.2).contMDiff
        0).continuous
  refine ⟨K + 8 * B, by positivity, fun a v V Φ q ha hv hV hΦ hq hqv p hp x y => ?_⟩
  have h1 := connectionCurvature_lineConnection hdir hn ha hV hΦ hq (fun p hp => (hqv p hp).1) hp
    x y
  have h2 := sum_mul_pathCurvature (he := he) (u := u) (a := a) (Φ p).1 (Φ p).2
    (boxQuaternion he Φ p x) (boxQuaternion he Φ p y)
  simp only [inner_boxQuaternion] at h2
  simp only [mul_sub, Finset.sum_sub_distrib, h2] at h1
  have h3 (i j : Option (Fin 3)) : ‖pathCurvature he u 0 i j (Φ p).1 (Φ p).2‖ ≤ B := by
    have h4 : pathCurvature he u 0 i j (Φ p).1 = pathCurvature he u 0 i j 0 := by
      rcases i with _ | i <;> rcases j with _ | j <;> simp [pathCurvature]
    rw [h4]
    exact h' (i, j) (Φ p).2
  have h4 : |∑ i, ∑ j, boxComponent he Φ p i x * boxComponent he Φ p j y *
      pathCurvature he u 0 i j (Φ p).1 (Φ p).2| ≤
        16 * (B * (‖boxQuaternion he Φ p x‖ * ‖boxQuaternion he Φ p y‖)) := by
    refine (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => norm_mul_le_of_le
      (norm_mul_le_of_le (abs_boxComponent_le i x) (abs_boxComponent_le j y)) (h3 i j)).trans_eq ?_
    simp
    ring
  have h5 := abs_le.1 (h v V Φ q hv hV hΦ hq hqv p hp x y)
  have h6 := abs_le.1 h4
  have h7 : 0 ≤ B * derivSize e 1 v (Φ p).1 (Φ p).2 ^ 2 *
      (‖boxQuaternion he Φ p x‖ * ‖boxQuaternion he Φ p y‖) := by positivity
  rw [h1, abs_le]
  constructor <;> linarith

end SeibergWitten.MovingPath
