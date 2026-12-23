/-
The index form of a minimal geodesic and bounds for the integral of the Ricci curvature.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.Coordinate.CurvatureSquare
import Canon.Lemmas.Riemannian.Geodesic.Transport
import Canon.Lemmas.Riemannian.ThreeDim.Curvature

/-!
# The index form of a minimal geodesic

* `Riemannian.IsMetricOn.exists_orthonormal_basis`, `Riemannian.IsMetricOn.sum_sq_apply_eq`,
  `Riemannian.IsMetricOn.sum_ginv_mul_eq_trace`: orthonormal bases at a point.
* `Riemannian.IsTransport.sum_index`: the index form summed over a transported frame.
* `Riemannian.integral_ricciAlong_weighted_le`: along a minimal geodesic of length `L ≥ 2r`
  the integral of `φ² Ric(γ', γ')`, `φ` the trapezoid of height one with ramps of length `r`,
  is at most `2 (n - 1) / r`.
* `Riemannian.integral_ricciAlong_le`: hence `∫ Ric(γ', γ') ≤ 2 (n - 1) (2/3 K r + 1/r)` when
  `Ric ≤ (n - 1) K` within `r` of both ends.
* `Riemannian.sq_length_le_of_le_ricciAlong`: a minimal geodesic along which `Ric ≥ (n - 1) k`
  has `k L² ≤ 12`.
-/

open Bundle Set Filter MeasureTheory Module
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space vec ginv)

variable {n : ℕ}

section Frame

variable {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- A metric has an orthonormal basis at each point of its domain. -/
theorem IsMetricOn.exists_orthonormal_basis (h : IsMetricOn g U) (hy : y ∈ U) :
    ∃ b : Basis (Fin n) ℝ (Space n), ∀ i j, g y (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨b, hb⟩ := h.exists_orthogonal_basis y
  have hpos : ∀ i, 0 < √(g y (b i) (b i)) := fun i =>
    Real.sqrt_pos.2 (h.pos y hy _ (b.ne_zero i))
  refine ⟨b.unitsSMul fun i => Units.mk0 (√(g y (b i) (b i)))⁻¹ (inv_ne_zero (hpos i).ne'),
    fun i j => ?_⟩
  simp only [Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, map_smul, smul_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (h.pos y hy _ (b.ne_zero i)).le,
      inv_mul_cancel₀ (h.pos y hy _ (b.ne_zero i)).ne']
  · simp [hij, hb i j hij]

variable {w : Fin n → Space n}

/-- An orthonormal family of full size represents every vector by its inner products. -/
theorem IsMetricOn.sum_apply_smul_eq (h : IsMetricOn g U) (hy : y ∈ U)
    (hw : ∀ i j, g y (w i) (w j) = if i = j then 1 else 0) (v : Space n) :
    ∑ i, g y v (w i) • w i = v := by
  have hli : LinearIndependent ℝ w := by
    refine Fintype.linearIndependent_iff.2 fun u hu j => ?_
    simpa [map_sum, hw] using congrArg (fun z => g y z (w j)) hu
  set W := Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge with hW
  refine sub_eq_zero.1 (by_contra fun hne => ?_)
  set z := (∑ i, g y v (w i) • w i) - v with hz
  have h0 : ∀ j, g y z (w j) = 0 := fun j => by simp [hz, map_sum, hw]
  have h1 : g y z z = 0 := by
    conv_lhs => arg 2; rw [← W.sum_repr z]
    simp [hW, map_sum, h0]
  exact (h.pos y hy z hne).ne' h1

/-- The squared length is the sum of the squared inner products with an orthonormal family. -/
theorem IsMetricOn.sum_sq_apply_eq (h : IsMetricOn g U) (hy : y ∈ U)
    (hw : ∀ i j, g y (w i) (w j) = if i = j then 1 else 0) (v : Space n) :
    ∑ i, g y v (w i) ^ 2 = g y v v := by
  have := congrArg (g y v) (h.sum_apply_smul_eq hy hw v)
  simpa [map_sum, sq] using this

/-- The contraction with the inverse metric is the trace in an orthonormal family. -/
theorem IsMetricOn.sum_ginv_mul_eq_trace (h : IsMetricOn g U) (hy : y ∈ U)
    (hw : ∀ i j, g y (w i) (w j) = if i = j then 1 else 0)
    (B : Space n →L[ℝ] Space n →L[ℝ] ℝ) :
    ∑ i, ∑ j, ginv g i j y * B (vec i) (vec j) = ∑ a, B (w a) (w a) := by
  have he : ∀ i j, B (vec i) (vec j) =
      ∑ a, ∑ b, (g y (w a) (vec i) * g y (w b) (vec j)) * B (w a) (w b) := fun i j => by
    conv_lhs => rw [← h.sum_apply_smul_eq hy hw (vec i), ← h.sum_apply_smul_eq hy hw (vec j)]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
      h.symm y (vec _)]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hab : ∀ a b, ∑ i, ∑ j, ginv g i j y * (g y (w a) (vec i) * g y (w b) (vec j)) =
      if a = b then 1 else 0 := fun a b => by
    rw [← Coord.apply_eq_sum_ginv h hy, hw]
  calc ∑ i, ∑ j, ginv g i j y * B (vec i) (vec j)
      = ∑ i, ∑ j, ∑ a, ∑ b,
          ginv g i j y * (g y (w a) (vec i) * g y (w b) (vec j)) * B (w a) (w b) := by
        simp only [he, Finset.mul_sum, mul_assoc]
    _ = ∑ a, ∑ b,
          (∑ i, ∑ j, ginv g i j y * (g y (w a) (vec i) * g y (w b) (vec j))) * B (w a) (w b) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm_cycle]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm_cycle
    _ = _ := by simp [hab]

end Frame

/-- The variation by the zero vector does not move the point. -/
theorem variationPoint_zero (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n) :
    variationPoint g y 0 = y := by
  simp [variationPoint, ← christoffelCLM_apply]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {γ : ℝ → M} {a b : ℝ} {e e' : OpenPartialHomeomorph M (Space n)} {Q Q' : Space n →L[ℝ] Space n}
  {K : ℝ → Space n →L[ℝ] Space n →L[ℝ] ℝ}

/-- **The index form summed over a frame.** -/
theorem IsTransport.sum_index (h : IsTransport g γ e e' Q Q' K a b) (hab : a ≤ b)
    (he : e ∈ atlas (Space n) M) (hea : γ a ∈ e.source)
    (hunit : chartMetric g.inner e (e (γ a)) (deriv (e ∘ γ) a) (deriv (e ∘ γ) a) = 1)
    (B : Basis (Fin n) ℝ (Space n))
    (hB : ∀ i j, chartMetric g.inner e (e (γ a)) (Q (B i)) (Q (B j)) = if i = j then 1 else 0)
    (α β : ℝ) :
    (∑ i, ((b - a) * β ^ 2 * (chartMetric g.inner e (e (γ a)) (Q (B i)) (Q (B i)) -
        chartMetric g.inner e (e (γ a)) (Q (B i)) (deriv (e ∘ γ) a) ^ 2) +
      ∫ s in a..b, (α + β * s) ^ 2 * K s (B i) (B i))) =
      (b - a) * β ^ 2 * (n - 1) - ∫ s in a..b, (α + β * s) ^ 2 * ricciAlong g γ s := by
  have hG := isMetricOn_chartMetric g he
  have hy := e.map_source hea
  have h1 : ∑ i, chartMetric g.inner e (e (γ a)) (Q (B i)) (deriv (e ∘ γ) a) ^ 2 = 1 := by
    simp only [hG.symm _ (Q (B _))]
    exact (hG.sum_sq_apply_eq hy hB _).trans hunit
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, h1,
    ← intervalIntegral.integral_finsetSum fun i _ =>
      intervalIntegrable_mul_apply h.intervalIntegrable (by fun_prop) (B i) (B i)]
  have h2 : (∫ s in a..b, ∑ i, (α + β * s) ^ 2 * K s (B i) (B i)) =
      -∫ s in a..b, (α + β * s) ^ 2 * ricciAlong g γ s := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hab] at hs
    simp only [← Finset.mul_sum, h.trace_eq B hB s hs, mul_neg]
  rw [h2, sub_eq_add_neg (a := (b - a) * β ^ 2 * (n - 1))]
  simp [hB]

variable {L r : ℝ}

/-- **The index form of a minimal geodesic is nonnegative on the trapezoid**: summed over a
parallel frame this bounds the weighted integral of the Ricci curvature. -/
theorem integral_ricciAlong_weighted_le (hr : 0 < r) (hrL : 2 * r ≤ L)
    (hγ : ∀ s ∈ Icc 0 L, IsUnitGeodesicAt g γ s)
    (hmin : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) (γ 0) (γ L) = ENNReal.ofReal L) :
    (∫ s in (0)..r, (s / r) ^ 2 * ricciAlong g γ s) + (∫ s in r..(L - r), ricciAlong g γ s) +
      (∫ s in (L - r)..L, ((L - s) / r) ^ 2 * ricciAlong g γ s) ≤ 2 * (n - 1) / r := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have hL : 0 < L := by linarith
  set e₀ := chartAt (Space n) (γ 0)
  set e₁ := chartAt (Space n) (γ r)
  set e₂ := chartAt (Space n) (γ (L - r))
  set e₃ := chartAt (Space n) (γ L)
  have hI : ∀ s t, 0 ≤ s → t ≤ L → ∀ u ∈ Icc s t, IsUnitGeodesicAt g γ u := fun s t hs ht u hu =>
    hγ u ⟨hs.trans hu.1, hu.2.trans ht⟩
  obtain ⟨Q₁, K₁, h₁⟩ := exists_isTransport hr.le (hI 0 r le_rfl (by linarith))
    (chart_mem_atlas (Space n) (γ 0)) (mem_chart_source (Space n) (γ 0))
    (chart_mem_atlas (Space n) (γ r)) (mem_chart_source (Space n) (γ r))
    (ContinuousLinearMap.id ℝ (Space n))
  obtain ⟨Q₂, K₂, h₂⟩ := exists_isTransport (show r ≤ L - r by linarith)
    (hI r (L - r) hr.le (by linarith))
    (chart_mem_atlas (Space n) (γ r)) (mem_chart_source (Space n) (γ r))
    (chart_mem_atlas (Space n) (γ (L - r))) (mem_chart_source (Space n) (γ (L - r))) Q₁
  obtain ⟨Q₃, K₃, h₃⟩ := exists_isTransport (show L - r ≤ L by linarith)
    (hI (L - r) L (by linarith) le_rfl)
    (chart_mem_atlas (Space n) (γ (L - r))) (mem_chart_source (Space n) (γ (L - r)))
    (chart_mem_atlas (Space n) (γ L)) (mem_chart_source (Space n) (γ L)) Q₂
  have hy₀ := e₀.map_source (mem_chart_source (Space n) (γ 0))
  obtain ⟨B, hB⟩ := (isMetricOn_chartMetric g
    (chart_mem_atlas (Space n) (γ 0))).exists_orthonormal_basis hy₀
  set G₀ := chartMetric g.inner e₀ (e₀ (γ 0)) with hG₀
  set T₀ := deriv (e₀ ∘ γ) 0 with hT₀
  -- the index of each vector of the frame
  set I : Space n → ℝ := fun x =>
    ((r - 0) * r⁻¹ ^ 2 * (G₀ x x - G₀ x T₀ ^ 2) + ∫ s in (0)..r, (0 + r⁻¹ * s) ^ 2 * K₁ s x x) +
    ((L - r - r) * (0 : ℝ) ^ 2 * (G₀ x x - G₀ x T₀ ^ 2) +
      ∫ s in r..(L - r), (1 + 0 * s) ^ 2 * K₂ s x x) +
    ((L - (L - r)) * (-r⁻¹) ^ 2 * (G₀ x x - G₀ x T₀ ^ 2) +
      ∫ s in (L - r)..L, (L / r + -r⁻¹ * s) ^ 2 * K₃ s x x) with hIdef
  have hI0 : ∀ v : Space n, 0 ≤ I v := by
    intro v
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set η := ε / (6 * (‖v‖ ^ 2 + 1)) with hη
    have hη0 : 0 < η := by positivity
    have hlin : Tendsto (fun h : ℝ => h • v) (𝓝[≠] 0) (𝓝 0) :=
      ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) (0 : Space n) (by simp)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨h, ⟨⟨ht₁, hl₁⟩, ⟨ht₂, hl₂⟩, ⟨ht₃, hl₃⟩⟩, hh0⟩ :=
      ((hlin.eventually ((h₁.edist_le 0 r⁻¹ η hη0).and ((h₂.edist_le 1 0 η hη0).and
        (h₃.edist_le (L / r) (-r⁻¹) η hη0)))).and self_mem_nhdsWithin).exists
    simp only [h₂.apply_eq, h₂.apply_deriv, h₁.apply_eq, h₁.apply_deriv,
      ContinuousLinearMap.id_apply] at hl₁ hl₂ hl₃
    have e1 : (0 : ℝ) + r⁻¹ * r = 1 := by rw [zero_add, inv_mul_cancel₀ hr.ne']
    have e2 : L / r + -r⁻¹ * (L - r) = 1 := by field_simp; ring
    have e3 : L / r + -r⁻¹ * L = 0 := by field_simp; ring
    simp only [e1, e2, e3, mul_zero, zero_mul, add_zero, zero_smul, variationPoint_zero,
      OpenPartialHomeomorph.left_inv _ (mem_chart_source (Space n) (γ 0)),
      OpenPartialHomeomorph.left_inv _ (mem_chart_source (Space n) (γ L))]
      at ht₁ hl₁ ht₂ hl₂ ht₃ hl₃
    set p := e₁.symm (variationPoint (chartMetric g.inner e₁) (e₁ (γ r)) ((1 : ℝ) • Q₁ (h • v)))
    set q := e₂.symm
      (variationPoint (chartMetric g.inner e₂) (e₂ (γ (L - r))) ((1 : ℝ) • Q₂ (h • v)))
    have htri : L ≤ (Manifold.riemannianEDist (𝓡 n) (γ 0) p).toReal +
        ((Manifold.riemannianEDist (𝓡 n) p q).toReal +
          (Manifold.riemannianEDist (𝓡 n) q (γ L)).toReal) := by
      have h4 := (Manifold.riemannianEDist_triangle (I := 𝓡 n) (x := γ 0) (y := p) (z := γ L)).trans
        (add_le_add le_rfl (Manifold.riemannianEDist_triangle (I := 𝓡 n) (y := q)))
      rw [hmin] at h4
      have h5 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ht₁, ENNReal.add_ne_top.2 ⟨ht₂, ht₃⟩⟩)
        h4
      rwa [ENNReal.toReal_ofReal hL.le, ENNReal.toReal_add ht₁ (ENNReal.add_ne_top.2 ⟨ht₂, ht₃⟩),
        ENNReal.toReal_add ht₂ ht₃] at h5
    have hK : ∀ (K : ℝ → Space n →L[ℝ] Space n →L[ℝ] ℝ) (φ : ℝ → ℝ) (a b : ℝ),
        (∫ s in a..b, φ s * K s (h • v) (h • v)) = h ^ 2 * ∫ s in a..b, φ s * K s v v :=
      fun K φ a b => by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        ext s
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
    have hscale : I (h • v) = h ^ 2 * I v := by
      simp only [hIdef]
      rw [hK K₁ (fun s => (0 + r⁻¹ * s) ^ 2), hK K₂ (fun s => (1 + 0 * s) ^ 2),
        hK K₃ (fun s => (L / r + -r⁻¹ * s) ^ 2)]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    have hsum : L ≤ L + I (h • v) / 2 + 3 * (η * ‖h • v‖ ^ 2) := by
      refine (htri.trans (add_le_add hl₁ (add_le_add hl₂ hl₃))).trans_eq ?_
      simp only [hIdef, hG₀, hT₀, e₀]
      ring_nf
    rw [hscale, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hsum
    have hh2 : 0 < h ^ 2 := by
      have : h ≠ 0 := hh0
      positivity
    have hnn : 6 * η * ‖v‖ ^ 2 ≤ ε := by
      rw [hη, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖v‖]
    generalize I v = J at hsum ⊢
    have := (mul_nonneg_iff_of_pos_left hh2).1
      (show 0 ≤ h ^ 2 * (J / 2 + 3 * η * ‖v‖ ^ 2) by linarith)
    linarith
  have hB₁ : ∀ i j, chartMetric g.inner e₁ (e₁ (γ r)) (Q₁ (B i)) (Q₁ (B j)) =
      if i = j then 1 else 0 := fun i j => by rw [h₁.apply_eq]; exact hB i j
  have hB₂ : ∀ i j, chartMetric g.inner e₂ (e₂ (γ (L - r))) (Q₂ (B i)) (Q₂ (B j)) =
      if i = j then 1 else 0 := fun i j => by rw [h₂.apply_eq]; exact hB₁ i j
  have hu : ∀ s ∈ Icc 0 L, ∀ f ∈ atlas (Space n) M, γ s ∈ f.source →
      chartMetric g.inner f (f (γ s)) (deriv (f ∘ γ) s) (deriv (f ∘ γ) s) = 1 :=
    fun s hs => (hγ s hs).2
  have s₁ := h₁.sum_index hr.le (chart_mem_atlas _ _) (mem_chart_source _ _)
    (hu 0 ⟨le_rfl, hL.le⟩ _ (chart_mem_atlas _ _) (mem_chart_source _ _)) B hB 0 r⁻¹
  have s₂ := h₂.sum_index (by linarith) (chart_mem_atlas _ _) (mem_chart_source _ _)
    (hu r ⟨hr.le, by linarith⟩ _ (chart_mem_atlas _ _) (mem_chart_source _ _)) B hB₁ 1 0
  have s₃ := h₃.sum_index (by linarith) (chart_mem_atlas _ _) (mem_chart_source _ _)
    (hu (L - r) ⟨by linarith, by linarith⟩ _ (chart_mem_atlas _ _) (mem_chart_source _ _)) B hB₂
    (L / r) (-r⁻¹)
  simp only [h₂.apply_eq, h₂.apply_deriv, h₁.apply_eq, h₁.apply_deriv,
    ContinuousLinearMap.id_apply] at s₁ s₂ s₃
  have hnn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hI0 (B i)
  simp only [hIdef, hG₀, hT₀, e₀, Finset.sum_add_distrib] at hnn
  rw [Finset.sum_add_distrib] at s₁ s₂ s₃
  have c₁ : (∫ s in (0)..r, (0 + r⁻¹ * s) ^ 2 * ricciAlong g γ s) =
      ∫ s in (0)..r, (s / r) ^ 2 * ricciAlong g γ s := by
    congr 1
    ext s
    ring
  have c₂ : (∫ s in r..(L - r), (1 + 0 * s) ^ 2 * ricciAlong g γ s) =
      ∫ s in r..(L - r), ricciAlong g γ s := by
    congr 1
    ext s
    ring
  have c₃ : (∫ s in (L - r)..L, (L / r + -r⁻¹ * s) ^ 2 * ricciAlong g γ s) =
      ∫ s in (L - r)..L, ((L - s) / r) ^ 2 * ricciAlong g γ s := by
    congr 1
    ext s
    ring
  rw [c₁] at s₁
  rw [c₂] at s₂
  rw [c₃] at s₃
  have e4 : (r - 0) * r⁻¹ ^ 2 * ((n : ℝ) - 1) + (L - (L - r)) * (-r⁻¹) ^ 2 * ((n : ℝ) - 1) =
      2 * (n - 1) / r := by
    field_simp
    ring
  rw [s₁, s₂, s₃] at hnn
  linarith

/-- The integral of the Ricci curvature along a minimal geodesic with one sided bound near both
ends: **Perelman's lemma 8.3(b)**. -/
theorem integral_ricciAlong_le {C : ℝ} (hr : 0 < r) (hrL : 2 * r ≤ L)
    (hγ : ∀ s ∈ Icc 0 L, IsUnitGeodesicAt g γ s)
    (hmin : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) (γ 0) (γ L) = ENNReal.ofReal L)
    (hC : ∀ s ∈ Icc 0 L, s ≤ r ∨ L - r ≤ s → ricciAlong g γ s ≤ (n - 1) * C) :
    (∫ s in (0)..L, ricciAlong g γ s) ≤ 2 * (n - 1) * (2 / 3 * C * r + r⁻¹) := by
  have hw := integral_ricciAlong_weighted_le hr hrL hγ hmin
  have hc := continuousOn_ricciAlong fun s hs => (hγ s hs).1
  have hint : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → ∀ φ : ℝ → ℝ, Continuous φ →
      IntervalIntegrable (fun u => φ u * ricciAlong g γ u) volume s t := fun s t hs hst ht φ hφ =>
    (hφ.continuousOn.mul (hc.mono (Icc_subset_Icc hs ht))).intervalIntegrable_of_Icc hst
  have hone : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L →
      IntervalIntegrable (ricciAlong g γ) volume s t := fun s t hs hst ht =>
    (hc.mono (Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc hst
  have i₁ := hone 0 r le_rfl hr.le (by linarith)
  have i₂ := hone r (L - r) hr.le (by linarith) (by linarith)
  have i₃ := hone (L - r) L (by linarith) (by linarith) le_rfl
  set c := ((n : ℝ) - 1) * C
  have hq : (∫ u in (0)..r, c * (1 - (u / r) ^ 2)) = c * (2 / 3 * r) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [div_pow, intervalIntegral.integral_div, integral_pow,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  have key : ∀ p q, 0 ≤ p → p ≤ q → q ≤ L → ∀ φ : ℝ → ℝ, Continuous φ →
      (∀ u ∈ Icc p q, |φ u| ≤ 1) → (∀ u ∈ Icc p q, ricciAlong g γ u ≤ c) →
      (∫ u in p..q, ricciAlong g γ u) ≤
        (∫ u in p..q, φ u ^ 2 * ricciAlong g γ u) + ∫ u in p..q, c * (1 - φ u ^ 2) := by
    intro p q hp hpq hq φ hφ hφ1 hle
    have j₁ := hint p q hp hpq hq (fun u => φ u ^ 2) (by fun_prop)
    have j₂ : IntervalIntegrable (fun u => c * (1 - φ u ^ 2)) volume p q :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← intervalIntegral.integral_add j₁ j₂]
    refine intervalIntegral.integral_mono_on hpq (hone p q hp hpq hq) (j₁.add j₂) fun u hu => ?_
    have h2 : φ u ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hφ1 u hu)
    nlinarith [hle u hu]
  have b₁ := key 0 r le_rfl hr.le (by linarith) (fun u => u / r) (by fun_prop)
    (fun u hu => by
      rw [abs_of_nonneg (div_nonneg hu.1 hr.le)]
      exact (div_le_one hr).2 hu.2)
    fun u hu => hC u ⟨hu.1, hu.2.trans (by linarith)⟩ (Or.inl hu.2)
  have b₃ := key (L - r) L (by linarith) (by linarith) le_rfl (fun u => (L - u) / r) (by fun_prop)
    (fun u hu => by
      rw [abs_of_nonneg (div_nonneg (by linarith [hu.2]) hr.le)]
      exact (div_le_one hr).2 (by linarith [hu.1]))
    fun u hu => hC u ⟨by linarith [hu.1], hu.2⟩ (Or.inr hu.1)
  simp only [hq] at b₁
  rw [intervalIntegral.integral_comp_sub_left (fun u => c * (1 - (u / r) ^ 2)) L, sub_self,
    sub_sub_cancel, hq] at b₃
  rw [← intervalIntegral.integral_add_adjacent_intervals (i₁.trans i₂) i₃,
    ← intervalIntegral.integral_add_adjacent_intervals i₁ i₂]
  have e : 2 * ((n : ℝ) - 1) * (2 / 3 * C * r + r⁻¹) =
      2 * (n - 1) / r + (c * (2 / 3 * r) + c * (2 / 3 * r)) := by
    simp only [c]
    field_simp
    ring
  linarith

/-- The integral of the Ricci curvature along a minimal geodesic of any length. -/
theorem integral_ricciAlong_le_of_nonneg {C : ℝ} (hn : 1 ≤ n) (hr : 0 < r) (hL : 0 < L)
    (hC0 : 0 ≤ C) (hγ : ∀ s ∈ Icc 0 L, IsUnitGeodesicAt g γ s)
    (hmin : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) (γ 0) (γ L) = ENNReal.ofReal L)
    (hC : ∀ s ∈ Icc 0 L, s ≤ r ∨ L - r ≤ s → ricciAlong g γ s ≤ (n - 1) * C) :
    (∫ s in (0)..L, ricciAlong g γ s) ≤ 2 * (n - 1) * (C * r + r⁻¹) := by
  have hn1 : (0 : ℝ) ≤ n - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  rcases le_total (2 * r) L with h | h
  · refine (integral_ricciAlong_le hr h hγ hmin hC).trans ?_
    gcongr
    nlinarith
  · refine (intervalIntegral.integral_mono_on hL.le
      ((continuousOn_ricciAlong fun s hs => (hγ s hs).1).intervalIntegrable_of_Icc hL.le)
      intervalIntegrable_const fun s hs => hC s hs ?_).trans ?_
    · rcases le_total s r with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by linarith)
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg hn1 hC0),
        mul_nonneg hn1 (inv_nonneg.2 hr.le)]

/-- **A Myers-type bound**: along a minimal geodesic of length `L` the Ricci curvature cannot be
at least `(n - 1) k` throughout unless `k L² ≤ 12`. -/
theorem sq_length_le_of_le_ricciAlong {k : ℝ} (hn : 2 ≤ n) (hL : 0 < L)
    (hγ : ∀ s ∈ Icc 0 L, IsUnitGeodesicAt g γ s)
    (hmin : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) (γ 0) (γ L) = ENNReal.ofReal L)
    (hk : ∀ s ∈ Icc 0 L, (n - 1) * k ≤ ricciAlong g γ s) : k * L ^ 2 ≤ 12 := by
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hw := integral_ricciAlong_weighted_le (half_pos hL) (le_of_eq (by ring)) hγ hmin
  rw [show L - L / 2 = L / 2 by ring, intervalIntegral.integral_same, add_zero] at hw
  have hc := continuousOn_ricciAlong fun s hs => (hγ s hs).1
  have b₁ := intervalIntegral.integral_mono_on (μ := volume) (show 0 ≤ L / 2 by linarith)
    (f := fun s => (s / (L / 2)) ^ 2 * ((n - 1) * k))
    (g := fun s => (s / (L / 2)) ^ 2 * ricciAlong g γ s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((((continuous_id.div_const _).pow 2).continuousOn.mul
      (hc.mono (Icc_subset_Icc le_rfl (by linarith)))).intervalIntegrable_of_Icc (by linarith))
    fun s hs => mul_le_mul_of_nonneg_left (hk s ⟨hs.1, by linarith [hs.2]⟩) (sq_nonneg _)
  have b₂ := intervalIntegral.integral_mono_on (μ := volume) (show L / 2 ≤ L by linarith)
    (f := fun s => ((L - s) / (L / 2)) ^ 2 * ((n - 1) * k))
    (g := fun s => ((L - s) / (L / 2)) ^ 2 * ricciAlong g γ s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (((((continuous_const.sub continuous_id).div_const _).pow 2).continuousOn.mul
      (hc.mono (Icc_subset_Icc (by linarith) le_rfl))).intervalIntegrable_of_Icc (by linarith))
    fun s hs => mul_le_mul_of_nonneg_left (hk s ⟨by linarith [hs.1], hs.2⟩) (sq_nonneg _)
  have e₁ : (∫ s in (0)..(L / 2), (s / (L / 2)) ^ 2 * ((n - 1) * k)) = L / 6 * ((n - 1) * k) := by
    simp only [intervalIntegral.integral_mul_const, div_pow, intervalIntegral.integral_div,
      integral_pow]
    field_simp
    ring
  have e₂ : (∫ s in (L / 2)..L, ((L - s) / (L / 2)) ^ 2 * ((n - 1) * k)) =
      L / 6 * ((n - 1) * k) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => (u / (L / 2)) ^ 2 * ((n - 1) * k)) L,
      sub_self, show L - L / 2 = L / 2 by ring, e₁]
  rw [e₁] at b₁
  rw [e₂] at b₂
  have h := (add_le_add b₁ b₂).trans hw
  rw [le_div_iff₀ (half_pos hL)] at h
  by_contra hkL
  nlinarith [mul_lt_mul_of_pos_left (not_le.1 hkL) hn1]

end Riemannian
