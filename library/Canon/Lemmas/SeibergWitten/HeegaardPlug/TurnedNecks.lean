/-
Fields with bent necks have turned handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BentNecks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripLengths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckRise
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedFields

/-!
# Bent necks are turned handles

The lines of a linear zero lead away from its axis, and to the plane `p 2 = 0`. So do the lines in a
neck that are not too steep. So fields with bent necks have turned handles.

## Main results

* `SeibergWitten.HeegaardPlug.Handle.fderiv_neckPoint`: the differential of the coordinates of a
  neck.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_hasTurnedHandles`: **bent necks are turned
  handles.**
-/

open Complex Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- The lines of a linear zero lead away from its axis, to the plane `p 2 = 0`. -/
theorem Handle.isOutward_linear (H : Handle w d) {l C : ℝ} (hl : 0 < l)
    (h1 : 2 ≤ C * H.radius 1 ^ 2) (h2 : 1 ≤ C * (2 * l) ^ 2) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ H.shell l C) : H.IsOutward l C p ((2⁻¹ : ℝ) • !₂[p 0, p 1, -2 * p 2]) := by
  have hC : 0 ≤ C := (norm_nonneg p).trans hp.1
  refine ⟨le_trans (le_of_sq_le_sq ?_ (norm_nonneg p)) hp.1, fun h => ?_, ?_, fun _ => ?_,
    fun h => ?_, fun _ h => ?_⟩
  · rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    change (2⁻¹ * p 0) ^ 2 + (2⁻¹ * p 1) ^ 2 + (2⁻¹ * (-2 * p 2)) ^ 2 ≤ _
    linarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  · simpa using h
  · change 0 ≤ p 0 * (2⁻¹ * p 0) + p 1 * (2⁻¹ * p 1)
    linarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  · change p 2 * (2⁻¹ * (-2 * p 2)) ≤ 0
    linarith [mul_self_nonneg (p 2)]
  · have h3 := mul_le_mul_of_nonneg_left ((Real.le_sqrt' (H.radius_pos zero_le_one)).1 h) hC
    change 1 ≤ C * (p 0 * (2⁻¹ * p 0) + p 1 * (2⁻¹ * p 1))
    linarith
  · have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hC
    rw [sq_abs] at h3
    change 1 ≤ -(C * (p 2 * (2⁻¹ * (-2 * p 2))))
    linarith

/-- The differential of the coordinates of a neck. -/
theorem Handle.fderiv_neckPoint (H : Handle w d) {q : ℂ × ℝ} (hq : 0 ≤ q.2) (v : ℂ × ℝ) :
    fderiv ℝ (neckPoint w H.radius) q v = !₂[
      deriv H.radius q.2 * v.2 * Real.cos (2 * π * q.1.re / w) -
        H.radius q.2 * (Real.sin (2 * π * q.1.re / w) * (2 * π * v.1.re / w)),
      deriv H.radius q.2 * v.2 * Real.sin (2 * π * q.1.re / w) +
        H.radius q.2 * (Real.cos (2 * π * q.1.re / w) * (2 * π * v.1.re / w)),
      w * v.1.im / (π * H.radius q.2 ^ 2) -
        2 * (w * q.1.im) * (deriv H.radius q.2 * v.2) / (π * H.radius q.2 ^ 3)] := by
  have hR := (H.radius_pos hq).ne'
  have h1 (k : Fin 3) : HasDerivAt (fun a : ℝ => neckPoint w H.radius (q + a • v) k)
      (fderiv ℝ (neckPoint w H.radius) q v k) 0 := by
    have h2 : HasDerivAt (fun a : ℝ => q + a • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have h3 : HasFDerivAt (neckPoint w H.radius) (fderiv ℝ (neckPoint w H.radius) q)
        (q + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact ((contDiffAt_neckPoint w H.contDiff_radius hR).differentiableAt (by simp)).hasFDerivAt
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h3.comp_hasDerivAt (0 : ℝ) h2)
  have h2 (x y : ℝ) : HasDerivAt (fun a : ℝ => x + a * y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  have h3 : HasDerivAt (fun a : ℝ => H.radius (q.2 + a * v.2)) (deriv H.radius q.2 * v.2) 0 :=
    ((H.contDiff_radius.differentiable (by simp) q.2).hasDerivAt.comp_of_eq 0 (h2 _ _) (by simp))
  have h4 : HasDerivAt (fun a : ℝ => 2 * π * (q.1.re + a * v.1.re) / w) (2 * π * v.1.re / w) 0 :=
    ((h2 _ _).const_mul (2 * π)).div_const w
  have h8 (a : ℝ) : neckPoint w H.radius (q + a • v) =
      !₂[H.radius (q.2 + a * v.2) * Real.cos (2 * π * (q.1.re + a * v.1.re) / w),
        H.radius (q.2 + a * v.2) * Real.sin (2 * π * (q.1.re + a * v.1.re) / w),
        w * (q.1.im + a * v.1.im) / (π * H.radius (q.2 + a * v.2) ^ 2)] := by
    simp [neckPoint_eq]
  simp only [h8] at h1
  ext k
  fin_cases k
  · refine (h1 0).unique (h3.mul h4.cos) |>.trans ?_
    simp
    ring
  · refine (h1 1).unique (h3.mul h4.sin) |>.trans ?_
    simp
  · refine (h1 2).unique (((h2 q.1.im v.1.im).const_mul w).div ((h3.pow 2).const_mul π)
      (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (by simpa using hR)))) |>.trans ?_
    simp
    field_simp

/-- The lines and the vectors in a neck. -/
private theorem Handle.exists_isOutward_neck (H : Handle w d) (hw : 0 < w) {l : ℝ}
    (hl : w / (π * H.core ^ 2) < l) : ∃ C₁, ∀ (z : ℂ) (t : ℝ), |z.im| ≤ 3 / 4 → t ∈ Icc 1 d →
      ‖neckPoint w H.radius (z, t)‖ ≤ C₁ ∧
      (∀ a : ℂ, |a.re| ≤ 1 → |a.im| ≤ 1 → (z.im = 0 → a.im = 0) → ∀ C ≥ C₁,
        H.IsOutward l C (neckPoint w H.radius (z, t))
          (fderiv ℝ (neckPoint w H.radius) (z, t) (a, 1))) ∧
      ∀ y, ∃ q, fderiv ℝ (neckPoint w H.radius) (z, t) q = y ∧
        |q.1.re| + |q.2| ≤ C₁ * ‖y‖ := by
  have hR {t : ℝ} (ht : t ∈ Icc 1 d) : 0 < H.radius t := H.radius_pos (zero_le_one.trans ht.1)
  have hR' := H.deriv_radius_pos
  have hc : Continuous H.radius := H.contDiff_radius.continuous
  have hc' : Continuous (deriv H.radius) := H.contDiff_radius.continuous_deriv (by simp)
  obtain ⟨K₁, hK₁⟩ := H.exists_forall_abs_le hw (f := fun x => ‖x.2.1‖) fun q a _ _ _ _ => by
    fun_prop
  obtain ⟨K₂, hK₂⟩ := (isCompact_Icc (a := 1) (b := d)).exists_bound_of_continuousOn
    (f := fun t => (H.radius t * deriv H.radius t)⁻¹)
    (ContinuousOn.inv₀ (by fun_prop) fun t ht => (mul_pos (hR ht) (hR' t)).ne')
  obtain ⟨K₃, hK₃⟩ := (isCompact_Icc (a := 1) (b := d)).exists_bound_of_continuousOn
    (f := fun t => w / (2 * π * H.radius t) * 2 + (deriv H.radius t)⁻¹ * 2)
    (((continuousOn_const.div (by fun_prop) fun t ht =>
      (mul_pos Real.two_pi_pos (hR ht)).ne').mul continuousOn_const).add
        ((ContinuousOn.inv₀ (by fun_prop) fun t ht => (hR' t).ne').mul continuousOn_const))
  refine ⟨H.radius d + w * (3 / 4) / (π * H.core ^ 2) + |K₁| + |K₂| + |K₃|,
    fun z t hz ht => ⟨?_, fun a ha ha' haz C hC => ?_, fun y => ?_⟩⟩
  all_goals
    have ht0 : 0 ≤ t := zero_le_one.trans ht.1
    have hRt := hR ht
    have hRt' := hR' t
    have hn := H.norm_neckPoint_le hw.le ⟨ht0, ht.2⟩ hz
    have hn0 := (norm_nonneg _).trans hn
  · linarith [abs_nonneg K₁, abs_nonneg K₂, abs_nonneg K₃]
  · set p := neckPoint w H.radius (z, t) with hp
    have hp2 : p 2 = w * z.im / (π * H.radius t ^ 2) := by simp [hp, neckPoint_eq]
    have hp3 : √(p 0 ^ 2 + p 1 ^ 2) = H.radius t := by
      rw [neckPoint_sq_add_sq, Real.sqrt_sq hRt.le]
    have hy : p 0 * fderiv ℝ (neckPoint w H.radius) (z, t) (a, 1) 0 +
        p 1 * fderiv ℝ (neckPoint w H.radius) (z, t) (a, 1) 1 =
          H.radius t * deriv H.radius t := by
      rw [H.fderiv_neckPoint (q := (z, t)) ht0, hp, neckPoint_eq]
      simp
      linear_combination H.radius t * deriv H.radius t *
        Real.sin_sq_add_cos_sq (2 * π * z.re / w)
    refine ⟨?_, fun h => ?_, ?_, fun h => ?_, fun h => ?_, fun h _ => ?_⟩
    · refine ((le_abs_self _).trans (hK₁ (z, t) a ht (by linarith) ha ha')).trans (le_trans ?_ hC)
      linarith [le_abs_self K₁, abs_nonneg K₂, abs_nonneg K₃]
    · have h1 : z.im = 0 := by
        rw [hp2] at h
        simpa [hw.ne', Real.pi_ne_zero, hRt.ne'] using h
      rw [H.fderiv_neckPoint (q := (z, t)) ht0]
      simp [h1, haz h1]
    · rw [hy]
      positivity
    · refine (h.not_gt (lt_of_le_of_lt ?_ hl)).elim
      rw [hp2, abs_div, abs_mul, abs_of_pos hw, abs_of_pos (by positivity : 0 < π * H.radius t ^ 2)]
      have h4 := H.le_radius t ht0
      have h5 := H.core_pos
      gcongr
      exact mul_le_of_le_one_right hw.le (by linarith)
    · rw [hy, ← inv_le_iff_one_le_mul₀ (by positivity)]
      refine ((le_abs_self _).trans (hK₂ t ht)).trans (le_trans ?_ hC)
      linarith [abs_nonneg K₁, le_abs_self K₂, abs_nonneg K₃]
    · exact (h.not_ge (hp3 ▸ H.strictMono_radius.monotone ht.1)).elim
  · set α := 2 * π * z.re / w
    set s := (deriv H.radius t)⁻¹ * (Real.cos α * y 0 + Real.sin α * y 1)
    set x := w / (2 * π * H.radius t) * (Real.cos α * y 1 - Real.sin α * y 0)
    refine ⟨(⟨x, π * H.radius t ^ 2 / w * (y 2 + 2 * (w * z.im) * (deriv H.radius t * s) /
      (π * H.radius t ^ 3))⟩, s), ?_, ?_⟩
    · rw [H.fderiv_neckPoint (q := (z, t)) ht0]
      have h1 : deriv H.radius t * s = Real.cos α * y 0 + Real.sin α * y 1 := by
        simp only [s]
        rw [mul_inv_cancel_left₀ hRt'.ne']
      have h2 : H.radius t * (2 * π * x / w) = Real.cos α * y 1 - Real.sin α * y 0 := by
        simp only [x]
        field_simp
      ext k
      fin_cases k
      · change deriv H.radius t * s * Real.cos α - H.radius t * (Real.sin α * (2 * π * x / w)) = y 0
        linear_combination Real.cos α * h1 - Real.sin α * h2 + y 0 * Real.sin_sq_add_cos_sq α
      · change deriv H.radius t * s * Real.sin α + H.radius t * (Real.cos α * (2 * π * x / w)) = y 1
        linear_combination Real.sin α * h1 + Real.cos α * h2 + y 1 * Real.sin_sq_add_cos_sq α
      · change w * (π * H.radius t ^ 2 / w * (y 2 + 2 * (w * z.im) * (deriv H.radius t * s) /
          (π * H.radius t ^ 3))) / (π * H.radius t ^ 2) -
            2 * (w * z.im) * (deriv H.radius t * s) / (π * H.radius t ^ 3) = y 2
        field_simp
        ring
    · have h1 (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (i j : Fin 3) :
          |a * y i + b * y j| ≤ 2 * ‖y‖ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h2 := mul_le_mul ha (PiLp.norm_apply_le y i) (norm_nonneg _) zero_le_one
        have h3 := mul_le_mul hb (PiLp.norm_apply_le y j) (norm_nonneg _) zero_le_one
        rw [Real.norm_eq_abs] at h2 h3
        linarith
      have h2 : |s| ≤ (deriv H.radius t)⁻¹ * (2 * ‖y‖) := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hRt')]
        exact mul_le_mul_of_nonneg_left (h1 _ _ (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) 0 1)
          (inv_pos.2 hRt').le
      have h3 : |x| ≤ w / (2 * π * H.radius t) * (2 * ‖y‖) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < w / (2 * π * H.radius t))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [sub_eq_add_neg] using h1 (Real.cos α) (-Real.sin α) (Real.abs_cos_le_one _)
          (by simpa using Real.abs_sin_le_one α) 1 0
      refine (add_le_add h3 h2).trans ?_
      have h4 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hK₃ t ht)) (norm_nonneg y)
      refine (le_trans (le_of_eq ?_) h4).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg y))
      · ring
      · linarith [abs_nonneg K₁, abs_nonneg K₂, le_abs_self K₃]

/-- The part of a handle in which the lines are bent. -/
private def Handle.neck (H : Handle w d) : Set (EuclideanSpace ℝ (Fin 3)) :=
  neckPoint w H.radius '' {p | |p.1.im| ≤ 3 / 4 ∧ p.2 ∈ Icc 1 d}

private theorem Handle.isCompact_neck (H : Handle w d) (hw : w ≠ 0) : IsCompact H.neck := by
  have h1 : H.neck = neckPoint w H.radius ''
      {p | |p.1.re| ≤ |w| ∧ |p.1.im| ≤ 3 / 4 ∧ p.2 ∈ Icc 1 d} := by
    refine Subset.antisymm ?_ (image_mono fun p hp => hp.2)
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨p + ((((-⌊p.1.re / w⌋ : ℤ) * w : ℝ) : ℂ), (0 : ℝ)), ⟨?_, by simpa using hp.1,
      by simpa using hp.2⟩, neckPoint_add_period hw _ _ _⟩
    have h2 : (p + ((((-⌊p.1.re / w⌋ : ℤ) * w : ℝ) : ℂ), (0 : ℝ))).1.re =
        Int.fract (p.1.re / w) * w := by
      rw [Int.fract, sub_mul, div_mul_cancel₀ _ hw]
      simp
      ring
    rw [h2, abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg w) (Int.fract_lt_one _).le
  rw [h1]
  refine IsCompact.image_of_continuousOn ?_ fun p hp => (contDiffAt_neckPoint w H.contDiff_radius
    (H.radius_pos (zero_le_one.trans hp.2.2.1)).ne').continuousAt.continuousWithinAt
  refine ((isCompact_closedBall (0 : ℂ) (|w| + 3 / 4)).prod isCompact_Icc).of_isClosed_subset ?_
    fun p hp => ⟨mem_closedBall_zero_iff.2 ((norm_le_abs_re_add_abs_im _).trans
      (add_le_add hp.1 hp.2.1)), hp.2.2⟩
  exact (isClosed_le (f := fun p : ℂ × ℝ => |p.1.re|) (by fun_prop) continuous_const).inter
    ((isClosed_le (f := fun p : ℂ × ℝ => |p.1.im|) (by fun_prop) continuous_const).inter
      (isClosed_Icc.preimage continuous_snd))

/-- The shells are off the core. -/
theorem Handle.core_lt_norm_of_mem_shell (H : Handle w d) {l C : ℝ} (hl : H.core < l)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ H.shell l C) : H.core < ‖p‖ := by
  rcases hp.2 with h | h
  · refine (H.le_radius 0 le_rfl).trans_lt ((H.strictMono_radius one_pos).trans_le (h.trans ?_))
    refine Real.sqrt_le_iff.2 ⟨norm_nonneg p, ?_⟩
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · have h1 := PiLp.norm_apply_le p 2
    rw [Real.norm_eq_abs] at h1
    linarith [H.core_pos]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace AlignedField

/-- The points of the handles have unique coordinates. -/
theorem eq_of_handle_eq_handle (N : AlignedField F A H P ν ε δ μ B) {i j : Fin g ⊕ Fin g}
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) (hq : q ∈ ball 0 B)
    (h : N.handle i p = N.handle j q) : i = j ∧ p = q := by
  have hs (i : Fin g ⊕ Fin g) : ball 0 B ⊆ (N.handle i).source := (N.isScaled i).source_eq.ge
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source (hs i hp)))
      (h ▸ .inl ((N.handle j).map_source (hs j hq)))
  exact ⟨rfl, (N.handle i).injOn (hs i hp) (hs i hq) h⟩

theorem isClosed_handle_image [T2Space M] (N : AlignedField F A H P ν ε δ μ B)
    {Q : Set (EuclideanSpace ℝ (Fin 3))} (hQ : IsCompact Q) (hQB : Q ⊆ ball 0 B)
    (j : Fin g ⊕ Fin g) : IsClosed (N.handle j '' Q) :=
  (hQ.image_of_continuousOn ((N.handle j).continuousOn.mono
    (hQB.trans (N.isScaled j).source_eq.ge))).isClosed

/-- **Fields with bent necks have turned handles.** -/
theorem exists_hasTurnedHandles [T2Space M] (H : Handle w d) (hw : 0 < w) {l : ℝ}
    (hl : H.core < l) (hl' : w / (π * H.core ^ 2) < l) : ∃ C₁, ∀ C ≥ C₁,
    ∀ {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M}
      {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
      (N : AlignedField F A H P ν ε δ μ B) (G : ExactField o), 0 < μ → C < B → N.HasBentNecks G →
      N.HasTurnedHandles l C 1 G := by
  obtain ⟨K, hK⟩ := H.exists_isOutward_neck hw hl'
  have hl0 : 0 < l := H.core_pos.trans hl
  have hR := H.radius_pos zero_le_one
  refine ⟨|K| + 2 / H.radius 1 ^ 2 + 1 / (2 * l) ^ 2,
    fun C hC thin F A P ν ε δ μ B N G hμ hB hG => ?_⟩
  have hKC : K ≤ C := by
    refine le_trans ?_ hC
    have h1 : 0 ≤ 2 / H.radius 1 ^ 2 := by positivity
    have h2 : 0 ≤ 1 / (2 * l) ^ 2 := by positivity
    linarith [le_abs_self K]
  have h1 : 2 ≤ C * H.radius 1 ^ 2 := by
    rw [← div_le_iff₀ (by positivity)]
    refine le_trans ?_ hC
    have h2 : 0 ≤ 1 / (2 * l) ^ 2 := by positivity
    linarith [abs_nonneg K]
  have h2 : 1 ≤ C * (2 * l) ^ 2 := by
    rw [← div_le_iff₀ (by positivity)]
    refine le_trans ?_ hC
    have h2 : 0 ≤ 2 / H.radius 1 ^ 2 := by positivity
    linarith [abs_nonneg K]
  have hneck : H.neck ⊆ ball 0 B := by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_ball_zero_iff.2 (((hK p.1 p.2 hp.1 hp.2).1.trans hKC).trans_lt hB)
  have hN (x : M) (hx : ∀ j, x ∉ N.handle j '' H.neck) : G.form x = N.form x :=
    hG.form_eq x fun j p hp ht h => hx j ⟨_, ⟨p, ⟨hp, ht⟩, rfl⟩, h.symm⟩
  refine ⟨hG.frame_eq, fun x hx => ?_, fun j p hp => ?_, fun j p hp y => ?_⟩
  · rw [sub_self, zero_smul, zero_add, one_smul]
    refine hN x fun j hj => hx j (image_mono ?_ hj)
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(hK p.1 p.2 hp.1 hp.2).1.trans hKC, .inl ?_⟩
    rw [neckPoint_sq_add_sq, Real.sqrt_sq (H.radius_pos (zero_le_one.trans hp.2.1)).le]
    exact H.strictMono_radius.monotone hp.2.1
  all_goals
    have hpB : p ∈ ball 0 B := mem_ball_zero_iff.2 (hp.1.trans_lt hB)
    by_cases hpn : p ∈ H.neck
  · obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ := hpn
    obtain ⟨a, k, ha, ha', haz, hk, h3⟩ := hG.exists_vector_eq j z t hz ht
    exact ⟨_, (hK z t hz ht).2.1 a ha ha' haz C hKC, k, hk, h3⟩
  · have hx : N.handle j p ∈ (⋃ i, N.handle i '' H.neck)ᶜ := by
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      rintro i ⟨q, hq, h⟩
      obtain ⟨-, rfl⟩ := N.eq_of_handle_eq_handle (hneck hq) hpB h
      exact hpn hq
    have h3 : ∀ᶠ x in 𝓝 (N.handle j p), G.form x = N.form x := by
      have h4 : IsClosed (⋃ i, N.handle i '' H.neck) := isClosed_iUnion_of_finite fun i =>
        N.isClosed_handle_image (H.isCompact_neck hw.ne') hneck i
      filter_upwards [h4.isOpen_compl.mem_nhds hx] with x hx
      exact hN x fun j hj => hx (mem_iUnion.2 ⟨j, hj⟩)
    obtain ⟨k, hk, h4⟩ := ExactField.exists_vector_eq_smul_vector (F := N.toExactField) (N := G)
      (extDeriv_congr_of_eventuallyEq h3)
    obtain ⟨k', hk', h5⟩ := H.exists_vector_eq_smul (H.core_lt_norm_of_mem_shell hl hp)
    refine ⟨_, H.isOutward_linear hl0 h1 h2 hp, k * (2 * k' / μ), by positivity, ?_⟩
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) (N.handle j) p
    let V (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) := N.vector u (N.handle j p)
    have h6 : D (H.vector (H.field p) p) = μ • V (H.field p) :=
      (N.isScaled j).mfderiv_vector hpB (H.field p)
    have h7 : V (N.field (N.handle j p)) = zeroSign j • V (H.field p) := by
      simp only [V]
      rw [(N.isScaled j).field_apply _ hpB, ← N.coord_symm_apply, ← N.coord_symm_apply]
      exact map_smul _ _ _
    have h8 : V (H.field p) = (k' / μ) • D !₂[p 0, p 1, -2 * p 2] := by
      rw [← inv_smul_smul₀ hμ.ne' (V (H.field p)), ← h6]
      change μ⁻¹ • D _ = _
      rw [h5, map_smul]
      module
    refine h4.trans ?_
    change k • V (N.field (N.handle j p)) =
      (zeroSign j * (k * (2 * k' / μ))) • D ((2⁻¹ : ℝ) • !₂[p 0, p 1, -2 * p 2])
    rw [h7, h8, map_smul]
    module
  · obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ := hpn
    obtain ⟨q, rfl, hq⟩ := (hK z t hz ht).2.2 y
    refine (hG.abs_form_sub_le j z t hz ht q).trans ?_
    have h3 : 0 ≤ |q.1.re| + |q.2| := by positivity
    calc μ ^ 2 * |z.im| * (|q.1.re| + |q.2|) ≤ μ ^ 2 * 1 * (|q.1.re| + |q.2|) := by
          gcongr
          linarith
      _ ≤ μ ^ 2 * 1 * (K * ‖fderiv ℝ (neckPoint w H.radius) (z, t) q‖) := by gcongr
      _ ≤ μ ^ 2 * 1 * (C * ‖fderiv ℝ (neckPoint w H.radius) (z, t) q‖) := by gcongr
      _ = _ := by ring
  · have h3 : G.form (N.handle j p) = N.form (N.handle j p) := hN _ fun i => by
      rintro ⟨q, hq, h⟩
      obtain ⟨-, rfl⟩ := N.eq_of_handle_eq_handle (hneck hq) hpB h
      exact hpn hq
    intro x y'
    rw [show G.form x = N.form x from h3, sub_self, abs_zero]
    have h4 := (norm_nonneg p).trans hp.1
    positivity

end AlignedField

end SeibergWitten.HeegaardPlug
