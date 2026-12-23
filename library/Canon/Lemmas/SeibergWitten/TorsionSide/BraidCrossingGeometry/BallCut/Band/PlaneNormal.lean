/-
A disc or an annulus less a point as the plane less two points.
-/
import Canon.Lemmas.Analysis.PlanarNormalisation

/-!
# Plane regions as the plane less two points

The disc less the origin and a point, and an annulus less a point, are the plane less `0` and `1`,
by diffeomorphisms which are linear on a disc about the origin, affine in the coordinate of a
given embedded disc about the point, and radial near the boundary circles.

## Main results

* `SeibergWitten.TorsionSide.BallCut.exists_discNormal`: the disc.
* `SeibergWitten.TorsionSide.BallCut.exists_annulusNormal`: the annulus.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- A diffeomorphism of the plane, a partial one and a scaling, off the points over `0` and
`1`. -/
private theorem exists_punctured (T : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
    (P : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞) {c : ℂ} (hc : c ≠ 0) :
    ∃ N : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      N.source = {u | T u ∈ P.source ∧ c * P (T u) ≠ 0 ∧ c * P (T u) ≠ 1} ∧
      N.target = {z | c⁻¹ * z ∈ P.target ∧ z ≠ 0 ∧ z ≠ 1} ∧ ∀ u, N u = c * P (T u) := by
  let N : ℂ → ℂ := fun u => c * P (T u)
  have hN : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ N (T ⁻¹' P.source) :=
    ((contDiff_const.mul contDiff_id).contMDiff.comp_contMDiffOn P.contMDiffOn_toFun).comp
      T.contMDiff.contMDiffOn Subset.rfl
  have hopen : IsOpen (T ⁻¹' P.source) := P.open_source.preimage T.contMDiff.continuous
  refine ⟨{ toFun := N
            invFun := fun z => T.symm (P.symm (c⁻¹ * z))
            source := {u | T u ∈ P.source ∧ N u ≠ 0 ∧ N u ≠ 1}
            target := {z | c⁻¹ * z ∈ P.target ∧ z ≠ 0 ∧ z ≠ 1}
            map_source' := fun u hu => ⟨?_, hu.2.1, hu.2.2⟩
            map_target' := fun z hz => ?_
            left_inv' := fun u hu => ?_
            right_inv' := fun z hz => ?_
            open_source := ?_
            open_target := ?_
            contMDiffOn_toFun := hN.mono fun u hu => hu.1
            contMDiffOn_invFun := ?_ }, rfl, rfl, fun u => rfl⟩
  · show c⁻¹ * (c * P (T u)) ∈ P.target
    rw [inv_mul_cancel_left₀ hc]
    exact P.map_source hu.1
  · have h1 : T (T.symm (P.symm (c⁻¹ * z))) ∈ P.source := by
      rw [T.apply_symm_apply]
      exact P.map_target hz.1
    have h2 : N (T.symm (P.symm (c⁻¹ * z))) = z := by
      show c * P (T (T.symm (P.symm (c⁻¹ * z)))) = z
      rw [T.apply_symm_apply, show P (P.symm (c⁻¹ * z)) = c⁻¹ * z from P.right_inv hz.1,
        mul_inv_cancel_left₀ hc]
    exact ⟨h1, h2.symm ▸ hz.2.1, h2.symm ▸ hz.2.2⟩
  · show T.symm (P.symm (c⁻¹ * (c * P (T u)))) = u
    rw [inv_mul_cancel_left₀ hc, show P.symm (P (T u)) = T u from P.left_inv hu.1,
      T.symm_apply_apply]
  · show c * P (T (T.symm (P.symm (c⁻¹ * z)))) = z
    rw [T.apply_symm_apply, show P (P.symm (c⁻¹ * z)) = c⁻¹ * z from P.right_inv hz.1,
      mul_inv_cancel_left₀ hc]
  · exact hN.continuousOn.isOpen_inter_preimage hopen
      ((isOpen_ne (x := (0 : ℂ))).inter (isOpen_ne (x := (1 : ℂ))))
  · exact (P.open_target.preimage (continuous_const.mul continuous_id)).inter
      ((isOpen_ne (x := (0 : ℂ))).inter (isOpen_ne (x := (1 : ℂ))))
  · exact T.symm.contMDiff.comp_contMDiffOn (P.contMDiffOn_invFun.comp
      (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn fun z hz => hz.1)

/-- A diffeomorphism which is the identity off a set keeps every set containing it. -/
private theorem mem_iff_of_fixed (T : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) {K U : Set ℂ}
    (h : ∀ y ∉ K, T y = y) (hKU : K ⊆ U) (u : ℂ) : T u ∈ U ↔ u ∈ U := by
  by_cases hu : u ∈ K
  · refine iff_of_true ?_ (hKU hu)
    by_contra hT
    exact hT ((T.injective (h _ fun hK => hT (hKU hK))).symm ▸ hKU hu)
  · rw [h u hu]

/-- **The disc less the origin and an embedded point is the plane less `0` and `1`.** -/
theorem exists_discNormal {d r₀ r₁ : ℝ} {μ : ℂ → ℂ} {m : ℂ} (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hμ : ∀ x ∈ ball (0 : ℂ) r₁, ContDiffAt ℝ ∞ μ x) (hinj : InjOn μ (ball 0 r₁))
    (hd : ∀ x ∈ ball (0 : ℂ) r₁, Injective (fderiv ℝ μ x)) (hm : HasDerivAt μ m 0)
    (hm0 : m ≠ 0) (hμ0 : μ 0 = d) (hd0 : 0 < d)
    (hsub : μ '' ball 0 r₁ ⊆ ball (0 : ℂ) 1 \ closedBall 0 r₀) :
    ∃ N : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      N.source = {u : ℂ | u ≠ 0 ∧ ‖u‖ < 1 ∧ u ≠ d} ∧ N.target = {z : ℂ | z ≠ 0 ∧ z ≠ 1} ∧
      ∃ k₀ k₁ : ℂ, k₀ ≠ 0 ∧ k₁ ≠ 0 ∧ ‖k₀‖ * r₀ < 1 / 2 ∧ ‖k₁‖ * r₀ < 1 / 4 ∧
        (∀ u, ‖u‖ ≤ r₀ → N u = k₀ * u) ∧ (∀ x, ‖x‖ ≤ r₀ → N (μ x) = 1 + k₁ * x) ∧
        ∃ η > (0 : ℝ), ∃ s : ℝ → ℝ, ∀ u, 1 - η < ‖u‖ → ‖u‖ < 1 →
          0 < s ‖u‖ ∧ N u = s ‖u‖ • u ∧ 2 < ‖N u‖ := by
  have hdn : ‖(d : ℂ)‖ = d := by rw [Complex.norm_real, Real.norm_of_nonneg hd0.le]
  have h0 := hsub ⟨0, mem_ball_self (hr₀.trans hr), hμ0⟩
  simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, hdn] at h0
  obtain ⟨hd1, hrd⟩ := h0
  obtain ⟨r₂, hr02, hr21⟩ := exists_between hr
  have hball : closedBall (0 : ℂ) r₂ ⊆ ball 0 r₁ := closedBall_subset_ball hr21
  obtain ⟨η₁, hη₁, hη₁d, hη₁r, hη₁4⟩ : ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ (1 - d) / 2 ∧
      η₁ ≤ (d - r₀) / 2 ∧ η₁ ≤ d / 4 :=
    ⟨min (min ((1 - d) / 2) ((d - r₀) / 2)) (d / 4),
      lt_min (lt_min (by linarith) (by linarith)) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨C, k, hk, hkη, hCfix, hC⟩ := PlanarNormalisation.exists_planeCorrection hr₀ hr02 hη₁
    (fun x hx => hμ x (hball (ball_subset_closedBall hx)))
    (hinj.mono (ball_subset_closedBall.trans hball))
    (fun x hx => hd x (hball (ball_subset_closedBall hx))) hm hm0
  obtain ⟨c, hc, hc1, hcd⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c * r₀ < d / 2 := by
    refine ⟨min 1 (d / (4 * r₀)), lt_min one_pos (by positivity), min_le_left _ _,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hr₀.le).trans_lt ?_⟩
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hr₀.ne']
    linarith
  obtain ⟨S, -, -, hSc, hSfix⟩ := SupportedLinearisation.exists_radial_shrink (E := ℂ) hc hc1
    hr₀.le (show r₀ < (r₀ + d) / 2 by linarith)
  obtain ⟨P, hPs, hPt, hPid, ⟨s, hs, hP, -⟩, hPinf⟩ :=
    PlanarNormalisation.exists_discToPlane (E := ℂ) (show (1 + d) / 2 < 1 by linarith) one_pos
  have himg : ∀ y ∈ μ '' ball 0 r₂, ‖y‖ < 1 ∧ r₀ < ‖y‖ := fun y hy => by
    have h := hsub (image_mono (ball_subset_closedBall.trans hball) hy)
    simpa using h
  have hμK : ∀ u, ‖u‖ ≤ r₀ → C u = u := fun u hu =>
    hCfix u fun h => (himg u h).2.not_ge hu
  have hT0 : S (C 0) = 0 := by
    rw [hμK 0 (by simpa using hr₀.le), hSc 0 (by simpa using hr₀.le), smul_zero]
  have hCd : C (d : ℂ) = d := by simpa [hμ0] using hC 0 (by simpa using hr₀.le)
  have hTd : S (C (d : ℂ)) = d := by
    rw [hCd]
    exact hSfix _ (by rw [hdn]; linarith)
  have hTmem : ∀ u, ‖S (C u)‖ < 1 ↔ ‖u‖ < 1 := fun u => by
    have h1 := mem_iff_of_fixed S (K := ball 0 ((r₀ + d) / 2)) (U := ball 0 1)
      (fun y hy => hSfix y (by simpa using hy)) (ball_subset_ball (by linarith)) (C u)
    have h2 := mem_iff_of_fixed C (K := μ '' ball 0 r₂) (U := ball 0 1) hCfix
      (fun y hy => mem_ball_zero_iff.2 (himg y hy).1) u
    simp only [mem_ball_zero_iff] at h1 h2
    exact h1.trans h2
  obtain ⟨N, hNs, hNt, hN⟩ :=
    exists_punctured (C.trans S) P (inv_ne_zero (Complex.ofReal_ne_zero.2 hd0.ne'))
  have hNe : ∀ u, N u = (d : ℂ)⁻¹ * P (S (C u)) := hN
  have hPd : P (d : ℂ) = d := hPid _ (by rw [hdn]; linarith)
  have hP0 : P (0 : ℂ) = 0 := hPid _ (by simp; linarith)
  have hPinj : ∀ u, ‖u‖ < 1 → ∀ w : ℂ, ‖w‖ < 1 → (P (S (C u)) = P (S (C w)) ↔ u = w) :=
    fun u hu w hw => ⟨fun h => C.injective (S.injective (P.toPartialEquiv.injOn
      (hPs ▸ mem_ball_zero_iff.2 ((hTmem u).2 hu))
      (hPs ▸ mem_ball_zero_iff.2 ((hTmem w).2 hw)) h)), fun h => h ▸ rfl⟩
  have hTsource : ∀ u, (C.trans S) u ∈ P.source ↔ ‖u‖ < 1 := fun u => by
    rw [hPs, mem_ball_zero_iff]
    exact hTmem u
  obtain ⟨η₂, hη₂, hinf⟩ := hPinf (2 * d)
  -- near the circle both corrections are the identity
  obtain ⟨ρ, hρd, hρ1, hρC⟩ : ∃ ρ, d ≤ ρ ∧ ρ < 1 ∧ ∀ u, ρ < ‖u‖ → C u = u := by
    obtain ⟨y, hy, hmax⟩ := ((isCompact_closedBall (0 : ℂ) r₂).image_of_continuousOn
      fun x hx => (hμ x (hball hx)).continuousAt.continuousWithinAt).exists_isMaxOn
      ((nonempty_closedBall.2 (hr₀.trans hr02).le).image μ) continuous_norm.continuousOn
    refine ⟨max d ‖y‖, le_max_left _ _, max_lt hd1 ?_, fun u hu => hCfix u fun hmem => ?_⟩
    · exact mem_ball_zero_iff.1 (hsub (image_mono hball hy)).1
    · exact (isMaxOn_iff.1 hmax u (image_mono ball_subset_closedBall hmem)).not_gt
        ((le_max_right _ _).trans_lt hu)
  refine ⟨N, ?_, ?_, (c : ℂ) / d, k / d, ?_, div_ne_zero hk (Complex.ofReal_ne_zero.2 hd0.ne'),
    ?_, ?_, fun u hu => ?_, fun x hx => ?_, min η₂ (1 - ρ), lt_min hη₂ (by linarith),
    fun r => s r / d, fun u hu hu1 => ?_⟩
  · rw [hNs]
    ext u
    simp only [mem_ofPred_eq, hTsource]
    constructor
    · rintro ⟨h, h0, h1⟩
      refine ⟨fun e => h0 ?_, h, fun e => h1 ?_⟩ <;> rw [e, Diffeomorph.coe_trans, comp_apply]
      · rw [hT0, hP0, mul_zero]
      · rw [hTd, hPd, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hd0.ne')]
    · rintro ⟨h0, h, h1⟩
      refine ⟨h, fun e => h0 ((hPinj u h 0 (by simp)).1 ?_),
        fun e => h1 ((hPinj u h d (by rw [hdn]; exact hd1)).1 ?_)⟩
      · rw [hT0, hP0]
        exact (mul_eq_zero.1 e).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.2 hd0.ne'))
      · rw [hTd, hPd]
        exact ((inv_mul_eq_one₀ (Complex.ofReal_ne_zero.2 hd0.ne')).1 e).symm
  · rw [hNt, hPt]
    simp
  · exact div_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (Complex.ofReal_ne_zero.2 hd0.ne')
  · rw [norm_div, hdn, Complex.norm_real, Real.norm_of_nonneg hc.le, div_mul_eq_mul_div,
      div_lt_iff₀ hd0]
    linarith
  · rw [norm_div, hdn, div_mul_eq_mul_div, div_lt_iff₀ hd0]
    linarith
  · rw [hNe, hμK u hu, hSc u hu, hPid _ ?_, Complex.real_smul, ← mul_assoc, div_eq_mul_inv,
      mul_comm (c : ℂ)]
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    nlinarith [norm_nonneg u]
  · have hkx : ‖k * x‖ ≤ η₁ := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hx (norm_nonneg k)).trans hkη.le
    have h1 : ‖(d : ℂ) + k * x‖ ≤ d + η₁ := (norm_add_le _ _).trans (by rw [hdn]; linarith)
    have h2 : d - η₁ ≤ ‖(d : ℂ) + k * x‖ := by
      have := norm_sub_le ((d : ℂ) + k * x) (k * x)
      rw [add_sub_cancel_right, hdn] at this
      linarith
    rw [hNe, hC x hx, hμ0, hSfix _ (by linarith), hPid _ (by linarith), mul_add,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hd0.ne')]
    ring
  · have hρu : ρ < ‖u‖ := by linarith [min_le_right η₂ (1 - ρ)]
    have hNu : N u = (s ‖u‖ / d) • u := by
      rw [hNe, hρC u hρu, hSfix u (by linarith), hP, Complex.real_smul, Complex.real_smul,
        Complex.ofReal_div]
      ring
    refine ⟨div_pos (hs _) hd0, hNu, ?_⟩
    rw [hNe, hρC u hρu, hSfix u (by linarith), norm_mul, norm_inv, hdn, lt_inv_mul_iff₀ hd0,
      mul_comm]
    exact hinf u (by linarith [min_le_left η₂ (1 - ρ)]) hu1

/-- **An annulus less an embedded point is the plane less `0` and `1`.** -/
theorem exists_annulusNormal {a b r₀ r₁ : ℝ} {μ : ℂ → ℂ} {m z₀ : ℂ} (ha : 0 < a)
    (hr₀ : 0 < r₀) (hr : r₀ < r₁)
    (hμ : ∀ x ∈ ball (0 : ℂ) r₁, ContDiffAt ℝ ∞ μ x) (hinj : InjOn μ (ball 0 r₁))
    (hd : ∀ x ∈ ball (0 : ℂ) r₁, Injective (fderiv ℝ μ x)) (hm : HasDerivAt μ m 0)
    (hm0 : m ≠ 0) (hμ0 : μ 0 = z₀) (hsub : μ '' ball 0 r₁ ⊆ {u | a < ‖u‖ ∧ ‖u‖ < b}) :
    ∃ N : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      N.source = {u | a < ‖u‖ ∧ ‖u‖ < b ∧ u ≠ z₀} ∧ N.target = {z | z ≠ 0 ∧ z ≠ 1} ∧
      ∃ c k : ℂ, c ≠ 0 ∧ k ≠ 0 ∧ ‖k‖ * r₀ < 1 / 4 ∧
        (∀ x, ‖x‖ ≤ r₀ → N (μ x) = 1 + k * x) ∧
        ∃ η > (0 : ℝ), ∃ s : ℝ → ℝ,
          (∀ u, b - η < ‖u‖ → ‖u‖ < b →
            0 < s ‖u‖ ∧ N u = s ‖u‖ • (c * u) ∧ 2 < ‖N u‖) ∧
          ∀ u, a < ‖u‖ → ‖u‖ < a + η →
            0 < s ‖u‖ ∧ N u = s ‖u‖ • (c * u) ∧ ‖N u‖ < 1 / 2 := by
  obtain ⟨hza, hzb⟩ := hsub ⟨0, mem_ball_self (hr₀.trans hr), hμ0⟩
  have hz : 0 < ‖z₀‖ := ha.trans hza
  have hz0 : z₀ ≠ 0 := norm_pos_iff.1 hz
  obtain ⟨r₂, hr02, hr21⟩ := exists_between hr
  have hball : closedBall (0 : ℂ) r₂ ⊆ ball 0 r₁ := closedBall_subset_ball hr21
  obtain ⟨η₁, hη₁, hη₁a, hη₁b, hη₁4⟩ : ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ (‖z₀‖ - a) / 2 ∧
      η₁ ≤ (b - ‖z₀‖) / 2 ∧ η₁ ≤ ‖z₀‖ / 4 :=
    ⟨min (min ((‖z₀‖ - a) / 2) ((b - ‖z₀‖) / 2)) (‖z₀‖ / 4),
      lt_min (lt_min (by linarith) (by linarith)) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  obtain ⟨C, k, hk, hkη, hCfix, hC⟩ := PlanarNormalisation.exists_planeCorrection hr₀ hr02 hη₁
    (fun x hx => hμ x (hball (ball_subset_closedBall hx)))
    (hinj.mono (ball_subset_closedBall.trans hball))
    (fun x hx => hd x (hball (ball_subset_closedBall hx))) hm hm0
  obtain ⟨P, hPs, hPt, hPid, ⟨s, hs, hP, -⟩, hPzero, hPinf⟩ :=
    PlanarNormalisation.exists_annulusToPlane (E := ℂ) (b := b) ha
      (show a < (a + ‖z₀‖) / 2 by linarith)
      (show (a + ‖z₀‖) / 2 ≤ (b + ‖z₀‖) / 2 by linarith) (by linarith)
  obtain ⟨η₂, hη₂, hinf⟩ := hPinf (2 * ‖z₀‖)
  obtain ⟨η₃, hη₃, hzero⟩ := hPzero (‖z₀‖ / 2) (half_pos hz)
  have hcpt := (isCompact_closedBall (0 : ℂ) r₂).image_of_continuousOn
    fun x hx => (hμ x (hball hx)).continuousAt.continuousWithinAt
  obtain ⟨η₄, hη₄, hη₄K⟩ : ∃ η₄ > 0, ∀ u, (b - η₄ < ‖u‖ ∨ ‖u‖ < a + η₄) → C u = u := by
    have hne := ((nonempty_closedBall (x := (0 : ℂ))).2 (hr₀.trans hr02).le).image μ
    obtain ⟨y, hy, hmax⟩ := hcpt.exists_isMaxOn hne continuous_norm.continuousOn
    obtain ⟨y', hy', hmin⟩ := hcpt.exists_isMinOn hne continuous_norm.continuousOn
    refine ⟨min (b - ‖y‖) (‖y'‖ - a), lt_min (sub_pos.2 (hsub (image_mono hball hy)).2)
      (sub_pos.2 (hsub (image_mono hball hy')).1), fun u hu => hCfix u fun hmem => ?_⟩
    have hmem' := image_mono (ball_subset_closedBall (x := (0 : ℂ))) hmem
    rcases hu with h | h
    · linarith [isMaxOn_iff.1 hmax u hmem', min_le_left (b - ‖y‖) (‖y'‖ - a)]
    · linarith [isMinOn_iff.1 hmin u hmem', min_le_right (b - ‖y‖) (‖y'‖ - a)]
  have hmem : ∀ u, (a < ‖C u‖ ∧ ‖C u‖ < b) ↔ (a < ‖u‖ ∧ ‖u‖ < b) :=
    mem_iff_of_fixed C (U := {u | a < ‖u‖ ∧ ‖u‖ < b}) hCfix
      ((image_mono (ball_subset_closedBall.trans hball)).trans hsub)
  obtain ⟨N, hNs, hNt, hN⟩ := exists_punctured C P (inv_ne_zero hz0)
  have hCz : C z₀ = z₀ := by simpa [hμ0] using hC 0 (by simpa using hr₀.le)
  have hPz : P z₀ = z₀ := hPid _ (by linarith) (by linarith)
  have hnorm : ∀ u, ‖N u‖ = ‖z₀‖⁻¹ * ‖P (C u)‖ := fun u => by rw [hN, norm_mul, norm_inv]
  have hrad : ∀ u, C u = u → N u = s ‖u‖ • (z₀⁻¹ * u) := fun u hu => by
    rw [hN, hu, hP, mul_smul_comm]
  refine ⟨N, ?_, ?_, z₀⁻¹, k / z₀, inv_ne_zero hz0, div_ne_zero hk hz0, ?_, fun x hx => ?_,
    min (min η₂ η₃) η₄, lt_min (lt_min hη₂ hη₃) hη₄, s, fun u hu hu1 => ?_,
    fun u hu1 hu => ?_⟩
  · rw [hNs]
    ext u
    simp only [hPs, mem_ofPred_eq]
    rw [hmem u]
    constructor
    · rintro ⟨⟨h, h'⟩, -, h1⟩
      refine ⟨h, h', fun e => h1 ?_⟩
      rw [e, hCz, hPz, inv_mul_cancel₀ hz0]
    · rintro ⟨h, h', h1⟩
      have hC' : C u ∈ P.source := by
        rw [hPs]
        exact (hmem u).2 ⟨h, h'⟩
      refine ⟨⟨h, h'⟩, mul_ne_zero (inv_ne_zero hz0) fun e => ?_, fun e => h1 (C.injective ?_)⟩
      · have := P.map_source hC'
        rw [hPt] at this
        exact this e
      · show C u = C z₀
        rw [hCz]
        refine P.toPartialEquiv.injOn hC' (hPs.symm ▸ ⟨hza, hzb⟩) ?_
        exact ((inv_mul_eq_one₀ hz0).1 e).symm.trans hPz.symm
  · rw [hNt, hPt]
    ext z
    simp [hz0]
  · rw [norm_div, div_mul_eq_mul_div, div_lt_iff₀ hz]
    linarith
  · have hkx : ‖k * x‖ ≤ η₁ := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hx (norm_nonneg k)).trans hkη.le
    have h1 : ‖z₀ + k * x‖ ≤ ‖z₀‖ + η₁ := (norm_add_le _ _).trans (by linarith)
    have h2 : ‖z₀‖ - η₁ ≤ ‖z₀ + k * x‖ := by
      have := norm_sub_le (z₀ + k * x) (k * x)
      rw [add_sub_cancel_right] at this
      linarith
    rw [hN, hC x hx, hμ0, hPid _ (by linarith) (by linarith), mul_add, inv_mul_cancel₀ hz0]
    ring
  · have hmin : min (min η₂ η₃) η₄ ≤ η₂ := (min_le_left _ _).trans (min_le_left _ _)
    have hCu := hη₄K u (Or.inl (by linarith [min_le_right (min η₂ η₃) η₄]))
    refine ⟨hs _, hrad u hCu, ?_⟩
    rw [hnorm, hCu, lt_inv_mul_iff₀ hz, mul_comm]
    exact hinf u (by linarith) hu1
  · have hmin : min (min η₂ η₃) η₄ ≤ η₃ := (min_le_left _ _).trans (min_le_right _ _)
    have hCu := hη₄K u (Or.inr (by linarith [min_le_right (min η₂ η₃) η₄]))
    refine ⟨hs _, hrad u hCu, ?_⟩
    rw [hnorm, hCu, inv_mul_lt_iff₀ hz, ← mul_div_assoc, mul_one]
    exact hzero u hu1 (by linarith)

end SeibergWitten.TorsionSide.BallCut

end
