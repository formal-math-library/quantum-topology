/-
The size of the derivatives of solutions on flat space for a large field that varies.
-/
import Canon.Lemmas.SeibergWitten.MovingField.CurvatureBounds
import Canon.Lemmas.SeibergWitten.MovingField.GradientDensity

/-!
# The size of the derivatives for a large field that varies

Consider a solution with bounded mass for a large field `κ (c, w)`. The derivatives of its spinor
are at most of the size `√κ`, and small where its length is near that of the vacuum. The derivatives
of the part across the vacuum are bounded. Only the size of the curvature is used.

## Main results

* `SeibergWitten.MovingField.exists_isBoundedAt`: the expected size of a solution.
* `SeibergWitten.MovingField.exists_isBoundedAt_of_isSizedSolution`: the same for a solution whose
  curvature has the expected size.
-/

open EmbeddedContact Metric SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

variable {D κ : ℝ} {U V : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}

theorem IsVacuumOn.subset (h : IsVacuumOn D U s t) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsVacuumOn D V s t where
  isOpen := hV
  contDiffOn_fst := h.contDiffOn_fst.mono hVU
  contDiffOn_snd := h.contDiffOn_snd.mono hVU
  one_le p hp := h.one_le p (hVU hp)
  norm_iteratedFDeriv_le p hp := h.norm_iteratedFDeriv_le p (hVU hp)

theorem _root_.SeibergWitten.ZeroLine.IsSolutionOn.subset {c : ℂ × ℂ → ℝ} {w : ℂ × ℂ → ℂ}
    (h : IsSolutionOn κ c w U A α β) (hVU : V ⊆ U) : IsSolutionOn κ c w V A α β where
  contDiffOn_form := h.contDiffOn_form.mono hVU
  contDiffOn_first := h.contDiffOn_first.mono hVU
  contDiffOn_second := h.contDiffOn_second.mono hVU
  dbarAlong_fst p hp := h.dbarAlong_fst p (hVU hp)
  dbarAlong_snd p hp := h.dbarAlong_snd p (hVU hp)
  curvature_eq p hp := h.curvature_eq p (hVU hp)
  trace_eq p hp := h.trace_eq p (hVU hp)

/-- A solution on `U` for the field given by a vacuum, whose curvature is at most a multiple of `κ`
and exceeds its expected value by at most a multiple of `√κ`. -/
structure IsSizedSolution (s t α β : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (D κ : ℝ)
    (U : Set (ℂ × ℂ)) : Prop where
  isVacuumOn : IsVacuumOn D U s t
  isSolutionOn : IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2) (fun p => conj (s p) * t p) U A α β
  excess_le (p : ℂ × ℂ) (hp : p ∈ U) : excess s t α β A κ p ≤ D * √κ
  abs_curvature_le (p : ℂ × ℂ) (hp : p ∈ U) (i j : Fin 4) : |curvature A i j p| ≤ D * κ

/-- The size of a solution and its curvature. -/
theorem exists_isSizedAt (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 1 ≤ K ∧ D ≤ K ∧ ∀ κ, K ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      IsSizedSolution s t α β A D κ U → closedBall p r ⊆ U →
      IsSizedAt K κ A α β p ∧ 0 ≤ defect s t α β p + K / κ ∧
        κ * ‖secondPart s t α β p‖ ^ 2 ≤ K * (defect s t α β p + K / κ) ∧
          excess s t α β A κ p ≤ K * √κ := by
  obtain ⟨K, hK, h1⟩ := exists_secondPart_le D hr
  have hD := abs_nonneg D
  refine ⟨1 + |D| + 2 * D ^ 2 + K, by linarith [sq_nonneg D],
    by linarith [sq_nonneg D, le_abs_self D], fun κ hκ {U s t α β A p} hx hp => ?_⟩
  set M := 1 + |D| + 2 * D ^ 2 + K
  have hKM : K ≤ M := by linarith [sq_nonneg D]
  have hDM : D ≤ M := by linarith [sq_nonneg D, le_abs_self D]
  have hκ0 : 0 < κ := hK.trans_le (hKM.trans hκ)
  have hpU : p ∈ U := hp (mem_closedBall_self hr.le)
  obtain ⟨h3, h4⟩ := h1 κ (hKM.trans hκ) hx.isVacuumOn hx.isSolutionOn hp
  have h7 : defect s t α β p + K / κ ≤ defect s t α β p + M / κ := by gcongr
  have h9 : ‖α p‖ ^ 2 + ‖β p‖ ^ 2 ≤ M := by
    have h10 : K / κ ≤ 1 := (div_le_one hκ0).2 (hKM.trans hκ)
    rw [defect] at h3
    linarith [hx.isVacuumOn.norm_sq_le hpU]
  have hM : 1 ≤ M := by linarith [sq_nonneg D]
  have h10 {x : ℝ} (hx : x ^ 2 ≤ M) : x ≤ M :=
    abs_le_of_sq_le_sq' (hx.trans (le_self_pow₀ hM two_ne_zero)) (by linarith) |>.2
  refine ⟨⟨h10 (by linarith [sq_nonneg ‖β p‖]), h10 (by linarith [sq_nonneg ‖α p‖]), fun i j =>
    (hx.abs_curvature_le p hpU i j).trans (by gcongr)⟩, h3.trans h7, h4.trans (by gcongr),
      (hx.excess_le p hpU).trans (by gcongr)⟩

/-- **The size of the derivatives** of a solution. -/
theorem exists_gradientSq_le (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ ∀ κ, K ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      IsSizedSolution s t α β A D κ U → closedBall p r ⊆ U →
        gradientSq A α p + gradientSq A β p ≤ K * κ * (defect s t α β p + K / κ) := by
  obtain ⟨B, hB, hDB, h1⟩ := exists_isSizedAt D (half_pos hr)
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨C, hC, h2⟩ := exists_le_flatLaplacian_density hB0
  obtain ⟨L, hL, hm⟩ := exists_abs_flatLaplacian_le B
  set N := C + 144 / (r / 2) ^ 2 + 4 * B ^ 2 + 1
  have hN : 0 ≤ N := by positivity
  set X := C + N * L
  have hX : 0 ≤ X := by positivity
  refine ⟨B + X + N + 1, by positivity, fun κ hκ {U s t α β A p} hx hp => ?_⟩
  have hκ0 : 1 ≤ κ := by linarith
  have hball {q : ℂ × ℂ} (hq : q ∈ closedBall p (r / 2)) : closedBall q (r / 2) ⊆ U :=
    (closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hq])).trans hp
  have h3 {q : ℂ × ℂ} (hq : q ∈ closedBall p (r / 2)) := h1 κ (by linarith) hx (hball hq)
  have hq0 {q : ℂ × ℂ} (hq : q ∈ closedBall p (r / 2)) : q ∈ U :=
    hball hq (mem_closedBall_self (by positivity))
  have hs := hx.isVacuumOn.mono hDB
  have hA {q : ℂ × ℂ} (hq : q ∈ U) :=
    hx.isSolutionOn.contDiffOn_form.contDiffAt (hs.isOpen.mem_nhds hq)
  have hα {q : ℂ × ℂ} (hq : q ∈ U) :=
    hx.isSolutionOn.contDiffOn_first.contDiffAt (hs.isOpen.mem_nhds hq)
  have hβ {q : ℂ × ℂ} (hq : q ∈ U) :=
    hx.isSolutionOn.contDiffOn_second.contDiffAt (hs.isOpen.mem_nhds hq)
  have hdef {q : ℂ × ℂ} (hq : q ∈ U) : ContDiffAt ℝ 2 (defect s t α β) q :=
    ((hs.contDiffOn_defect hx.isSolutionOn).contDiffAt (hs.isOpen.mem_nhds hq)).of_le
      (by norm_cast)
  have hG0 (q : ℂ × ℂ) : 0 ≤ gradientSq A α q + gradientSq A β q :=
    add_nonneg (gradientSq_nonneg α) (gradientSq_nonneg β)
  have key := add_le_of_density (p := p) (f := fun q => -(N * κ) * defect s t α β q + -(N * B))
    (u := fun q => gradientSq A α q + gradientSq A β q)
    (H := fun q => ∑ j, gradientSq A (fun q => covariantDeriv A α q (axis j)) q +
      ∑ j, gradientSq A (fun q => covariantDeriv A β q (axis j)) q) (a := C * κ) (b := C * κ)
    (c := N * L * κ) (k := 4 * B ^ 2 * κ) (l := κ) hs.isOpen
    (fun q hq => (((contDiffAt_gradientSq (hA hq) (hα hq)).add (contDiffAt_gradientSq
      (hA hq) (hβ hq))).of_le (by norm_cast)).contDiffWithinAt)
    (fun q hq => ((contDiffAt_const.mul (hdef hq)).add contDiffAt_const).contDiffWithinAt)
    (half_pos hr) (fun q hq => hq0 hq) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
  have hH (q : ℂ × ℂ) : 0 ≤ ∑ j, gradientSq A (fun q => covariantDeriv A α q (axis j)) q +
      ∑ j, gradientSq A (fun q => covariantDeriv A β q (axis j)) q :=
    add_nonneg (Finset.sum_nonneg fun j _ => gradientSq_nonneg _)
      (Finset.sum_nonneg fun j _ => gradientSq_nonneg _)
  have h4 : ∀ q ∈ closedBall p (r / 2), 0 ≤ κ * defect s t α β q + B := fun q hq => by
    have := mul_nonneg (zero_le_one.trans hκ0) (h3 hq).2.1
    rwa [mul_add, mul_div_cancel₀ _ (by linarith : κ ≠ 0)] at this
  have h5 := key (fun q hq => ⟨hG0 q, hH q, by linarith [mul_nonneg hN (h4 q hq)]⟩)
    (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
  · have h6 : (C * κ + N * L * κ) / κ = X := by
      rw [← add_mul, mul_div_cancel_right₀ _ (by linarith : κ ≠ 0)]
    have h7 := h4 p (mem_closedBall_self (by positivity))
    have h8 : (B + X + N + 1) * κ * (defect s t α β p + (B + X + N + 1) / κ) =
        (B + X + N + 1) * (κ * defect s t α β p + B) + (B + X + N + 1) * (X + N + 1) := by
      have : κ ≠ 0 := by linarith
      field_simp
      ring
    have h9 : N * (κ * defect s t α β p + B) ≤ (B + X + N + 1) * (κ * defect s t α β p + B) :=
      mul_le_mul_of_nonneg_right (by linarith) h7
    have h10 : X + N + 1 ≤ (B + X + N + 1) * (X + N + 1) :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    rw [h6] at h5
    rw [h8]
    linarith
  · refine (sum_fderiv_density_sq_le (hA (hq0 hq)) (hα (hq0 hq)) (hβ (hq0 hq))).trans ?_
    linarith [mul_nonneg (hG0 q) (hH q)]
  · linarith [h2 (by linarith) hs hx.isSolutionOn (hq0 hq) (h3 hq).1]
  · have h6 := hm hs q (hq0 hq)
    have h7 := (h3 hq).1
    have h8 : ‖α q‖ ^ 2 + ‖β q‖ ^ 2 ≤ 2 * B ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) h7.norm_fst_le 2,
        pow_le_pow_left₀ (norm_nonneg _) h7.norm_snd_le 2]
    have h9 := hG0 q
    rw [flatLaplacian_add (contDiffAt_const.mul (hdef (hq0 hq))) contDiffAt_const,
      flatLaplacian_const_mul (hdef (hq0 hq)), flatLaplacian_const,
      flatLaplacian_defect hs hx.isSolutionOn (hq0 hq)]
    have h10 := h4 q hq
    set h := defect s t α β q
    set G := gradientSq A α q + gradientSq A β q
    set Q := ‖α q‖ ^ 2 + ‖β q‖ ^ 2
    have hQ : 0 ≤ Q := by positivity
    have hκ1 : 0 ≤ κ := by linarith
    have h11 : 2 * κ * N * (κ * h + B) * Q ≤ 2 * κ * N * (κ * h + B) * (2 * B ^ 2) := by gcongr
    have h12 : N * κ * flatLaplacian (fun q => ‖s q‖ ^ 2 + ‖t q‖ ^ 2) q ≤
        N * κ * L := by
      gcongr
      exact (abs_le.1 h6).2
    have h13 : C * κ + 144 / (r / 2) ^ 2 + 4 * B ^ 2 * κ + κ ≤ 2 * (N * κ) := by
      have h14 : 144 / (r / 2) ^ 2 ≤ 144 / (r / 2) ^ 2 * κ :=
        le_mul_of_one_le_right (by positivity) hκ0
      have h15 : N * κ = C * κ + 144 / (r / 2) ^ 2 * κ + 4 * B ^ 2 * κ + κ := by ring
      have h16 : 0 ≤ N * κ := by positivity
      linarith
    have h14 := mul_le_mul_of_nonneg_right h13 h9
    have h15 : 0 ≤ N * κ * (4 * κ * ‖secondPart s t α β q‖ ^ 2) := by positivity
    have h16 : 0 ≤ 2 * κ * N * B * Q := by positivity
    linarith

/-- The bounds of a solution with the first bound of its derivatives. -/
theorem exists_bounds (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ B : ℝ, 1 ≤ B ∧ D ≤ B ∧ ∀ κ, B ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      IsSizedSolution s t α β A D κ U → closedBall p r ⊆ U →
      IsSizedAt B κ A α β p ∧ κ * ‖secondPart s t α β p‖ ^ 2 ≤ B ∧
        gradientSq A α p + gradientSq A β p ≤ B * κ := by
  obtain ⟨B, hB, hDB, h1⟩ := exists_isSizedAt D hr
  obtain ⟨K, hK, h2⟩ := exists_gradientSq_le D hr
  have hB0 : 0 ≤ B := by linarith
  set X := B * (2 * B ^ 2 + 1) + K * (2 * B ^ 2 + 1)
  have hX1 : B * (2 * B ^ 2 + 1) ≤ X := le_add_of_nonneg_right (by positivity)
  have hX2 : K * (2 * B ^ 2 + 1) ≤ X := le_add_of_nonneg_left (by positivity)
  have hX : 0 ≤ X := by positivity
  refine ⟨B + X + K, by linarith, by linarith, fun κ hκ {U s t α β A p} hx hp => ?_⟩
  have hκ0 : 0 < κ := by linarith
  obtain ⟨h3, h4, h5, -⟩ := h1 κ (by linarith) hx hp
  have h6 := h2 κ (by linarith) hx hp
  have h7 : defect s t α β p ≤ 2 * B ^ 2 := by
    rw [defect]
    linarith [(hx.isVacuumOn.mono hDB).norm_sq_le (hp (mem_closedBall_self hr.le)),
      sq_nonneg ‖α p‖, sq_nonneg ‖β p‖]
  have h8 : B / κ ≤ 1 := (div_le_one hκ0).2 (by linarith)
  have h9 : K / κ ≤ 1 := (div_le_one hκ0).2 (by linarith)
  refine ⟨⟨h3.norm_fst_le.trans (by linarith), h3.norm_snd_le.trans (by linarith), fun i j =>
    (h3.abs_curvature_le i j).trans (mul_le_mul_of_nonneg_right (by linarith) hκ0.le)⟩, ?_, ?_⟩
  · refine h5.trans ((mul_le_mul_of_nonneg_left (add_le_add h7 h8) hB0).trans ?_)
    linarith
  · refine h6.trans ((mul_le_mul_of_nonneg_left (add_le_add h7 h9) (by positivity)).trans ?_)
    have := mul_le_mul_of_nonneg_right hX2 hκ0.le
    have : 0 ≤ (B + K) * κ := by positivity
    linarith

/-- **The derivatives of the second part** are bounded. -/
theorem exists_gradientSq_secondPart_le (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ ∀ κ, K ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      IsSizedSolution s t α β A D κ U → closedBall p r ⊆ U →
        gradientSq A (secondPart s t α β) p ≤ K := by
  obtain ⟨B, hB, hDB, h1⟩ := exists_bounds D (half_pos hr)
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨C₁, hC₁, h2⟩ := exists_le_flatLaplacian_density hB0
  obtain ⟨C₂, hC₂, h3⟩ := exists_le_flatLaplacian_gradientSq_secondPart hB
  obtain ⟨C₃, hC₃, h4⟩ := exists_le_flatLaplacian_norm_secondPart_sq hB
  set N := C₂ + 144 / (r / 2) ^ 2 + 1
  have hN : 0 ≤ N := by positivity
  refine ⟨B + C₁ + C₂ + C₁ * B + 2 * N * B + N * C₃, by positivity,
    fun κ hκ {U s t α β A p} hx hp => ?_⟩
  have hκ1 : 1 ≤ κ := by linarith [show 0 ≤ C₁ + C₂ + C₁ * B + 2 * N * B + N * C₃ by positivity]
  have hκB : B ≤ κ := by linarith [show 0 ≤ C₁ + C₂ + C₁ * B + 2 * N * B + N * C₃ by positivity]
  have hκ0 : 0 < κ := by linarith
  have hball {q : ℂ × ℂ} (hq : q ∈ closedBall p (r / 2)) : closedBall q (r / 2) ⊆ U :=
    (closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hq])).trans hp
  have h5 {q : ℂ × ℂ} (hq : q ∈ closedBall p (r / 2)) := h1 κ hκB hx (hball hq)
  have hq0 {q : ℂ × ℂ} (hq : q ∈ closedBall p (r / 2)) : q ∈ U :=
    hball hq (mem_closedBall_self (by positivity))
  have hs := hx.isVacuumOn.mono hDB
  have hA {q : ℂ × ℂ} (hq : q ∈ U) := hx.isSolutionOn.contDiffOn_form.contDiffAt
    (hs.isOpen.mem_nhds hq)
  have hα {q : ℂ × ℂ} (hq : q ∈ U) := hx.isSolutionOn.contDiffOn_first.contDiffAt
    (hs.isOpen.mem_nhds hq)
  have hβ {q : ℂ × ℂ} (hq : q ∈ U) := hx.isSolutionOn.contDiffOn_second.contDiffAt
    (hs.isOpen.mem_nhds hq)
  have hv {q : ℂ × ℂ} (hq : q ∈ U) :=
    (hs.contDiffOn_secondPart hx.isSolutionOn).contDiffAt (hs.isOpen.mem_nhds hq)
  have hG {q : ℂ × ℂ} (hq : q ∈ U) : ContDiffAt ℝ ∞
      (fun q => gradientSq A α q + gradientSq A β q) q :=
    (contDiffAt_gradientSq (hA hq) (hα hq)).add (contDiffAt_gradientSq (hA hq) (hβ hq))
  have hg {q : ℂ × ℂ} (hq : q ∈ U) := contDiffAt_gradientSq (hA hq) (hv hq)
  have hH (η : ℂ × ℂ → ℂ) (q : ℂ × ℂ) :
      0 ≤ ∑ j, gradientSq A (fun q => covariantDeriv A η q (axis j)) q :=
    Finset.sum_nonneg fun j _ => gradientSq_nonneg _
  have hG0 (q : ℂ × ℂ) : 0 ≤ gradientSq A α q + gradientSq A β q :=
    add_nonneg (gradientSq_nonneg α) (gradientSq_nonneg β)
  have key := add_le_of_density (p := p)
    (f := fun q => N * κ * ‖secondPart s t α β q‖ ^ 2 + -(N * B))
    (u := fun q => gradientSq A (secondPart s t α β) q +
      κ⁻¹ * (gradientSq A α q + gradientSq A β q))
    (H := fun q => ∑ j, gradientSq A (fun q => covariantDeriv A (secondPart s t α β) q (axis j)) q +
      κ⁻¹ * (∑ j, gradientSq A (fun q => covariantDeriv A α q (axis j)) q +
        ∑ j, gradientSq A (fun q => covariantDeriv A β q (axis j)) q) / 2) (a := C₂ * κ)
    (b := C₂ * κ + C₁ * B * κ + C₁) (c := N * B * κ + N * C₃ * κ) (k := 0) (l := κ) hs.isOpen
    (fun q hq => (((hg hq).add (contDiffAt_const.mul (hG hq))).of_le
      (by norm_cast)).contDiffWithinAt)
    (fun q hq => (((contDiffAt_const.mul ((hv hq).norm_sq ℝ)).add contDiffAt_const).of_le
      (by norm_cast)).contDiffWithinAt) (half_pos hr) (fun q hq => hq0 hq) (by positivity)
      (by positivity) (by positivity) le_rfl (by positivity)
  have h6 := key (fun q hq => ⟨add_nonneg (gradientSq_nonneg _) (mul_nonneg (by positivity)
    (hG0 q)), add_nonneg (hH _ _) (div_nonneg (mul_nonneg (by positivity) (add_nonneg (hH _ _)
      (hH _ _))) zero_le_two), ?_⟩) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
  · have h7 : (C₂ * κ + C₁ * B * κ + C₁ + (N * B * κ + N * C₃ * κ)) / κ =
        C₂ + C₁ * B + N * B + N * C₃ + C₁ / κ := by
      field_simp
      ring
    have h8 : C₁ / κ ≤ C₁ := div_le_self hC₁ hκ1
    have h9 : 0 ≤ κ⁻¹ * (gradientSq A α p + gradientSq A β p) :=
      mul_nonneg (by positivity) (hG0 p)
    have h10 : 0 ≤ N * κ * ‖secondPart s t α β p‖ ^ 2 := by positivity
    rw [h7] at h6
    linarith
  · have := mul_le_mul_of_nonneg_left (h5 hq).2.1 hN
    linarith
  · have hq' := hq0 hq
    have h7 := sum_fderiv_density_sq_le (hA hq') (hα hq') (hβ hq')
    have h8 : ∑ i, (κ⁻¹ * fderiv ℝ (fun q => gradientSq A α q + gradientSq A β q) q (axis i)) ^ 2 ≤
        4 * (κ⁻¹ * (gradientSq A α q + gradientSq A β q)) *
          (κ⁻¹ * (∑ j, gradientSq A (fun q => covariantDeriv A α q (axis j)) q +
            ∑ j, gradientSq A (fun q => covariantDeriv A β q (axis j)) q)) := by
      simp only [mul_pow, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq (by ring)
    have h9 := sum_add_sq_le (gradientSq_nonneg _) (hH _ _) (mul_nonneg (by positivity) (hG0 q))
      (mul_nonneg (by positivity) (add_nonneg (hH _ _) (hH _ _)))
      (sum_fderiv_gradientSq_sq_le (hA hq') (hv hq')) h8
    rw [fderiv_fun_add ((hg hq').differentiableAt (by simp))
      (((hG hq').differentiableAt (by simp)).const_mul _),
      fderiv_const_mul ((hG hq').differentiableAt (by simp))]
    refine h9.trans ?_
    have h10 := mul_nonneg (add_nonneg (gradientSq_nonneg (A := A) (p := q) (secondPart s t α β))
      (mul_nonneg (by positivity : 0 ≤ κ⁻¹) (hG0 q))) (hH (secondPart s t α β) q)
    linarith
  · have hq' := hq0 hq
    obtain ⟨h7, h8, h9⟩ := h5 hq
    have h10 := h3 hκ1 hs hx.isSolutionOn hq' h7 h8 h9
    have h11 := mul_le_mul_of_nonneg_left (h2 hκ0 hs hx.isSolutionOn hq' h7)
      (by positivity : 0 ≤ κ⁻¹)
    rw [flatLaplacian_add ((hg hq').of_le (by norm_cast))
      ((contDiffAt_const.mul (hG hq')).of_le (by norm_cast)),
      flatLaplacian_const_mul ((hG hq').of_le (by norm_cast))]
    set G := gradientSq A α q + gradientSq A β q
    set H := ∑ j, gradientSq A (fun q => covariantDeriv A α q (axis j)) q +
      ∑ j, gradientSq A (fun q => covariantDeriv A β q (axis j)) q
    have h12 : κ⁻¹ * (2 * H - C₁ * κ * (G + 1)) = 2 * (H / κ) - C₁ * (G + 1) := by
      field_simp
    have h13 : C₂ * κ * (gradientSq A (secondPart s t α β) q + κ⁻¹ * G) =
        C₂ * κ * gradientSq A (secondPart s t α β) q + C₂ * G := by
      field_simp
    have h14 : κ⁻¹ * H / 2 = H / κ / 2 := by ring
    have h15 : 0 ≤ C₂ * G := mul_nonneg hC₂ (hG0 q)
    have h16 := mul_le_mul_of_nonneg_left h9 hC₁
    rw [h12] at h11
    rw [h13, h14]
    linarith
  · have hq' := hq0 hq
    obtain ⟨h7, h8, h9⟩ := h5 hq
    have h10 := h4 hκ1 hs hx.isSolutionOn hq' h7 h8 h9
    rw [flatLaplacian_add ((contDiffAt_const.mul ((hv hq').norm_sq ℝ)).of_le (by norm_cast))
      contDiffAt_const, flatLaplacian_const,
      flatLaplacian_const_mul (((hv hq').norm_sq ℝ).of_le (by norm_cast))]
    set G := gradientSq A α q + gradientSq A β q
    set g := gradientSq A (secondPart s t α β) q
    have h11 : C₂ * κ + 144 / (r / 2) ^ 2 + 0 + κ ≤ N * κ := by
      have h12 : 144 / (r / 2) ^ 2 ≤ 144 / (r / 2) ^ 2 * κ :=
        le_mul_of_one_le_right (by positivity) hκ1
      linarith
    have h12 := mul_le_mul_of_nonneg_right h11 (add_nonneg (gradientSq_nonneg _)
      (mul_nonneg (by positivity) (hG0 q)) : 0 ≤ g + κ⁻¹ * G)
    have h13 : N * κ * (g + κ⁻¹ * G) = N * κ * g + N * G := by field_simp
    have h14 := mul_le_mul_of_nonneg_left h9 hN
    have h15 := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ N * κ)
    have h16 : 0 ≤ N * κ * g := mul_nonneg (by positivity) (gradientSq_nonneg _)
    rw [h13] at h12
    linarith

/-- **A solution has the expected size** inside, if its curvature has. -/
theorem exists_isBoundedAt_of_isSizedSolution (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧
    D ≤ K ∧ ∀ κ, K ≤ κ → ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
      {p : ℂ × ℂ}, IsSizedSolution s t α β A D κ U → closedBall p r ⊆ U →
        IsBoundedAt s t α β A K κ p := by
  obtain ⟨K, hK, hDK, h1⟩ := exists_isSizedAt D hr
  obtain ⟨L, hL, h2⟩ := exists_gradientSq_le D hr
  obtain ⟨M, hM, h3⟩ := exists_gradientSq_secondPart_le D hr
  refine ⟨K + L + M, by linarith, by linarith, fun κ hκ {U s t α β A p} hx hp => ?_⟩
  have hκ0 : 0 < κ := by linarith
  obtain ⟨-, h4, h5, h6⟩ := h1 κ (by linarith) hx hp
  have h7 := h2 κ (by linarith) hx hp
  have h8 : defect s t α β p + K / κ ≤ defect s t α β p + (K + L + M) / κ := by
    gcongr
    linarith
  have h9 : defect s t α β p + L / κ ≤ defect s t α β p + (K + L + M) / κ := by
    gcongr
    linarith
  refine ⟨h4.trans h8, ?_, ?_, (h3 κ (by linarith) hx hp).trans (by linarith), h6.trans ?_⟩
  · exact (h5.trans (mul_le_mul_of_nonneg_left h8 (by linarith))).trans
      (mul_le_mul_of_nonneg_right (by linarith) (h4.trans h8))
  · exact (h7.trans (mul_le_mul_of_nonneg_left h9 (by positivity))).trans
      (mul_le_mul_of_nonneg_right (by gcongr; linarith) (h4.trans h8))
  · gcongr
    linarith

/-- **A solution has the expected size** inside. -/
theorem exists_isBoundedAt (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ ∀ κ, K ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ},
      IsThickSolution s t α β A D κ U → closedBall p r ⊆ U → IsBoundedAt s t α β A K κ p := by
  obtain ⟨K, hK, h1⟩ := exists_excess_le D (half_pos hr)
  obtain ⟨L, hL, hKL, h2⟩ :=
    exists_isBoundedAt_of_isSizedSolution (max D K) (half_pos (half_pos hr))
  refine ⟨L, hL, fun κ hκ {U s t α β A p} hx hp => h2 κ hκ (U := ball p (r / 2)) ?_
    (closedBall_subset_ball (half_lt_self (half_pos hr)))⟩
  have hκK : K ≤ κ := (le_max_right D K).trans (hKL.trans hκ)
  have hκ0 : 0 < κ := hK.trans_le hκK
  have h3 {q : ℂ × ℂ} (hq : q ∈ ball p (r / 2)) : closedBall q (r / 2) ⊆ U :=
    (closedBall_subset_closedBall' (by linarith [mem_ball.1 hq])).trans hp
  have h4 : ball p (r / 2) ⊆ U := fun q hq => h3 hq (mem_closedBall_self (half_pos hr).le)
  refine ⟨(hx.isVacuumOn.mono (le_max_left D K)).subset isOpen_ball h4, hx.isSolutionOn.subset h4,
    fun q hq => (h1 κ hκK hx (h3 hq)).1.trans ?_,
    fun q hq i j => ((h1 κ hκK hx (h3 hq)).2 i j).trans ?_⟩
  all_goals gcongr; exact le_max_right D K

end SeibergWitten.MovingField
