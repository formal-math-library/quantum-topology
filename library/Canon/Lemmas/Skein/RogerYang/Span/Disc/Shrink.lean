/-
A vertical band over the unit circle of a chart shrinks to a small flat annulus round a point.
-/
import Canon.Lemmas.Skein.RogerYang.Span.StraightenArc
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shrinking a loop to a small flat annulus

In a chart centred at `v` whose target holds a closed unit disc with `0` inside, the vertical band
over the rim of this disc moves, through embedded bands off the punctures, to the flat annulus
`r ≤ ‖w‖ ≤ 2 r` round the origin: the circle shrinks while its band turns from vertical to
horizontal.

## Main statement

* `Skein.RogerYang.Disc.exists_shrink`.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set Metric Function Topology Filter Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Disc

/-- The velocity of a loop on the unit circle is orthogonal to its position. -/
theorem inner_deriv_eq_zero {z : ℝ → ℂ} (hz : Differentiable ℝ z) (hn : ∀ x, ‖z x‖ = 1)
    (x : ℝ) : ⟪z x, deriv z x⟫_ℝ = 0 := by
  have h1 := (hz x).hasDerivAt.norm_sq
  have h2 : (fun y => ‖z y‖ ^ 2) = fun _ => (1 : ℝ) := funext fun y => by rw [hn]; norm_num
  rw [h2] at h1
  linarith [h1.unique (hasDerivAt_const x (1 : ℝ))]

/-- In coordinates, a band over a round loop that widens or rises has injective differential. -/
theorem injective_fderiv_radialBand {z : ℝ → ℂ} (hz : Differentiable ℝ z) (hn : ∀ x, ‖z x‖ = 1)
    (hd : ∀ x, deriv z x ≠ 0) (a : ℂ) {R A T B x t : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (hR : R + A * t ≠ 0) :
    Injective (fderiv ℝ (fun q : ℝ × ℝ => (a + (R + A * q.2) • z q.1, T + B * q.2)) (x, t)) := by
  have hz' : HasFDerivAt (fun q : ℝ × ℝ => z q.1)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv z x)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) (x, t) :=
    ((hz x).hasDerivAt.hasFDerivAt).comp (x, t) hasFDerivAt_fst
  have hF : HasFDerivAt (fun q : ℝ × ℝ => (a + (R + A * q.2) • z q.1, T + B * q.2)) _ (x, t) :=
    (((((hasFDerivAt_snd (𝕜 := ℝ) (p := (x, t))).const_mul A).const_add R).smul hz').const_add
      a).prodMk (((hasFDerivAt_snd (𝕜 := ℝ) (p := (x, t))).const_mul B).const_add T)
  rw [hF.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun ab hab => ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
  obtain ⟨p, q⟩ := ab
  simp only [ContinuousLinearMap.prod_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_apply_eq_self, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at h1 h2
  have h3 := congrArg (fun w => ⟪z x, w⟫_ℝ) h1
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
    inner_deriv_eq_zero hz hn, inner_zero_right, one_pow, mul_zero, mul_one, zero_add] at h3
  have hq : q = 0 := hAB.elim (fun hA => (mul_eq_zero.1 h3).resolve_left hA)
    (fun hB => (mul_eq_zero.1 h2).resolve_left hB)
  subst hq
  simp only [mul_zero, zero_smul, add_zero, smul_eq_zero] at h1
  exact Prod.ext ((h1.resolve_left hR).resolve_right (hd x)) rfl

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {χ : OpenPartialHomeomorph Sbar ℂ} {v : Sbar}

/-- A band read in a chart has injective differential where its coordinates have. -/
theorem injective_mfderiv_chartBand (hχ : IsEndChart V χ v) {F : ℝ × ℝ → ℂ × ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hp : (F p).1 ∈ χ.target) (hi : Injective (fderiv ℝ F p))
    {g : ℝ × ℝ → Sbar × ℝ} (hg : g =ᶠ[𝓝 p] Prod.map χ.symm (id : ℝ → ℝ) ∘ F) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) g p) := by
  rw [hg.mfderiv_eq, mfderiv_comp p
    ((hχ.contMDiffOn_prodMap_symm.mdifferentiableOn (by simp)).mdifferentiableAt
      ((χ.open_target.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)) hF.mdifferentiableAt,
    mfderiv_eq_fderiv]
  exact (IsEndChart.injective_mfderiv_prodMap_symm hχ hp).comp hi

/-- **A vertical band over a loop round the centre shrinks** to a small flat annulus round it,
through embedded bands that avoid the punctures and stay at heights within `1` of `T`. -/
theorem exists_shrink (hχ : IsEndChart V χ v) {c₀ : ℂ} (hsub : closedBall (-c₀) 1 ⊆ χ.target)
    (hc₀ : ‖c₀‖ < 1) {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (hper : Periodic z 1)
    (hn : ∀ x, ‖z x‖ = 1) (hinj : ∀ x y, z x = z y → ∃ l : ℤ, y = x + l)
    (hd : ∀ x, deriv z x ≠ 0) (hrange : ∀ w : ℂ, ‖w‖ = 1 → ∃ x, z x = w) {r : ℝ} (hr : 0 < r)
    (hr' : 2 * r ≤ 1 - ‖c₀‖) {ε : ℝ} (hε : |ε| = 1) (T : ℝ) :
    ∃ 𝒞 : ℝ → ℝ × ℝ → Sbar × ℝ,
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ × ℝ => 𝒞 p.1 p.2) ∧
      (∀ x t, |t| ≤ 1 → 𝒞 0 (x, t) = (χ.symm (-c₀ + z x), T + ε * t)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => 𝒞 u) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandSet fun _ : Fin 1 => 𝒞 u, p.1 ∉ V ∧ |p.2 - T| ≤ 1) ∧
      bandSet (fun _ : Fin 1 => 𝒞 1) =
        (fun w => (χ.symm w, T)) '' {w | r ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * r} := by
  -- a squeeze of the plane into the target, the identity round the disc
  obtain ⟨δ, hδ, hδsub⟩ :=
    (isCompact_closedBall (-c₀) (1 : ℝ)).exists_cthickening_subset_open χ.open_target hsub
  rw [cthickening_closedBall hδ.le zero_le_one] at hδsub
  let b : ContDiffBump (-c₀) := ⟨1 + δ / 2, 1 + δ, by linarith, by linarith⟩
  set sq : ℂ → ℂ := fun w => -c₀ + b w • (w + c₀) with hsq
  have hsqs : ContDiff ℝ ∞ sq :=
    contDiff_const.add (b.contDiff.smul (contDiff_id.add contDiff_const))
  have hsqt : ∀ w, sq w ∈ χ.target := fun w => hδsub (by
    rw [mem_closedBall, dist_eq_norm, show sq w - -c₀ = b w • (w + c₀) by simp [sq], norm_smul,
      Real.norm_of_nonneg (b.nonneg' w)]
    by_cases h : ‖w + c₀‖ ≤ 1 + δ
    · linarith [mul_le_of_le_one_left (norm_nonneg (w + c₀)) (b.le_one (x := w))]
    · rw [b.zero_of_le_dist (x := w) (by
        rw [dist_eq_norm, sub_neg_eq_add]; exact (not_le.1 h).le), zero_mul]
      linarith)
  have hsqid : ∀ w, ‖w + c₀‖ ≤ 1 → sq =ᶠ[𝓝 w] id := fun w hw => by
    filter_upwards [isOpen_ball.mem_nhds (show w ∈ ball (-c₀) (1 + δ / 2) by
      rw [mem_ball, dist_eq_norm, sub_neg_eq_add]; linarith)] with y hy
    simp [sq, b.one_of_mem_closedBall (ball_subset_closedBall hy)]
  clear_value sq
  clear hsq
  -- the coordinates of the bands
  set ρ : ℝ → ℝ → ℝ := fun u t => ((1 - u) + u * r * 3 / 2) + u * r / 2 * t with hρdef
  set W : ℝ → ℝ × ℝ → ℂ := fun u q => (-(1 - u)) • c₀ + ρ u q.2 • z q.1 with hWdef
  set H : ℝ → ℝ × ℝ → ℝ := fun u q => T + (1 - u) * ε * q.2 with hHdef
  have hWs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => W p.1 p.2 := by
    simp only [W, ρ]
    fun_prop
  have hHs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => H p.1 p.2 := by
    simp only [H]
    fun_prop
  have hρ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ 1 →
      (1 - u) + u * r ≤ ρ u t ∧ ρ u t ≤ (1 - u) + 2 * (u * r) := fun u hu t ht => by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    have := mul_nonneg hu.1 hr.le
    constructor <;> simp only [ρ] <;> nlinarith
  have hρpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ 1 → (1 - u) * ‖c₀‖ < ρ u t := fun u hu t ht => by
    refine lt_of_lt_of_le ?_ (hρ u hu t ht).1
    rcases hu.2.lt_or_eq with h | rfl
    · nlinarith [mul_lt_of_lt_one_right (sub_pos.2 h) hc₀, mul_nonneg hu.1 hr.le]
    · simpa using hr
  have hρ0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ 1 → 0 < ρ u t := fun u hu t ht =>
    lt_of_le_of_lt (mul_nonneg (sub_nonneg.2 hu.2) (norm_nonneg _)) (hρpos u hu t ht)
  have hWb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x t, |t| ≤ 1 →
      ‖W u (x, t) + c₀‖ ≤ 1 ∧ W u (x, t) ≠ 0 := fun u hu x t ht => by
    have hρn : ‖ρ u t • z x‖ = ρ u t := by
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (hρ0 u hu t ht).le]
    refine ⟨?_, fun e => ?_⟩
    · have e : W u (x, t) + c₀ = u • c₀ + ρ u t • z x := by simp only [W]; module
      refine e ▸ (norm_add_le _ _).trans ?_
      rw [hρn, norm_smul, Real.norm_of_nonneg hu.1]
      nlinarith [(hρ u hu t ht).2, mul_le_mul_of_nonneg_left hr' hu.1]
    · have e' : ρ u t • z x = (1 - u) • c₀ := by
        simp only [W, neg_smul] at e
        exact neg_add_eq_zero.1 e |>.symm
      have := congrArg norm e'
      rw [hρn, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu.2)] at this
      linarith [hρpos u hu t ht]
  set F : ℝ → ℝ × ℝ → ℂ × ℝ := fun u q => (W u q, H u q) with hFdef
  have hWT : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x t, |t| ≤ 1 → W u (x, t) ∈ χ.target := fun u hu x t ht =>
    hsub (by rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]; exact (hWb u hu x t ht).1)
  set 𝒞 : ℝ → ℝ × ℝ → Sbar × ℝ := fun u q => (χ.symm (sq (W u q)), H u q) with h𝒞
  have hψ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ fun w => χ.symm (sq w) :=
    hχ.contMDiffOn_symm.comp_contMDiff hsqs.contMDiff hsqt
  have heval : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x t, |t| ≤ 1 →
      𝒞 u (x, t) = (χ.symm (W u (x, t)), H u (x, t)) := fun u hu x t ht => by
    simp only [𝒞, (hsqid _ (hWb u hu x t ht).1).eq_of_nhds, id_eq]
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ × ℝ => 𝒞 p.1 p.2 :=
    (hψ.comp hWs.contMDiff).prodMk hHs.contMDiff
  refine ⟨𝒞, hsm, fun x t ht => ?_, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · rw [heval 0 ⟨le_rfl, zero_le_one⟩ x t ht]
    simp [W, H, ρ]
  · have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ => (u, q) := contDiff_const.prodMk contDiff_id
    have hWu : ContDiff ℝ ∞ (W u) := hWs.comp hl
    have hHu : ContDiff ℝ ∞ (H u) := hHs.comp hl
    refine ⟨fun _ => (hψ.comp hWu.contMDiff).prodMk hHu.contMDiff, fun _ x t => ?_,
      fun _ x t ht => ?_,
      fun p q x t x' t' ht ht' e => ?_, fun _ x t ht => BoundarylessManifold.isInteriorPoint⟩
    · simp only [𝒞, W, H, hper x]
    · -- the differential in coordinates
      have hFs : ContDiff ℝ ∞ (F u) := hWu.prodMk hHu
      have hc : Continuous (W u) := hWu.continuous
      refine injective_mfderiv_chartBand hχ ((hFs.differentiable (by simp)) (x, t))
        (hWT u hu x t ht) (injective_fderiv_radialBand (hz.differentiable (by simp)) hn hd
          ((-(1 - u)) • c₀) ?_ (hρ0 u hu t ht).ne') ?_
      · have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
        rcases eq_or_ne u 0 with rfl | h
        · exact Or.inr (by simpa using hε0)
        · exact Or.inl (div_ne_zero (mul_ne_zero h hr.ne') two_ne_zero)
      · filter_upwards [hc.continuousAt.eventually (hsqid _ (hWb u hu x t ht).1)] with q hq
        simp only [𝒞, F, comp_apply, Prod.map, id_eq, hq]
    · simp only [heval u hu x t ht, heval u hu x' t' ht'] at e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      have e3 : ρ u t • z x = ρ u t' • z x' :=
        add_left_cancel (χ.symm.injOn (hWT u hu x t ht) (hWT u hu x' t' ht') e1)
      have e4 := congrArg norm e3
      rw [norm_smul, norm_smul, hn, hn, mul_one, mul_one, Real.norm_of_nonneg (hρ0 u hu t ht).le,
        Real.norm_of_nonneg (hρ0 u hu t' ht').le] at e4
      rw [← e4] at e3
      have e5 := smul_right_injective ℂ (hρ0 u hu t ht).ne' e3
      have e6 : (1 - u) * t = (1 - u) * t' := by
        have h := congrArg (ε * ·) (add_left_cancel e2 : (1 - u) * ε * t = (1 - u) * ε * t')
        rw [show ε * ((1 - u) * ε * t) = (ε * ε) * ((1 - u) * t) by ring,
          show ε * ((1 - u) * ε * t') = (ε * ε) * ((1 - u) * t') by ring,
          ← abs_mul_abs_self ε, hε, one_mul, one_mul, one_mul] at h
        exact h
      have e7 : u * (t - t') = 0 := by
        rcases mul_eq_zero.1 (show r * (u * (t - t')) = 0 by
          simp only [ρ] at e4; linarith) with h | h
        exacts [absurd h hr.ne', h]
      exact ⟨Subsingleton.elim _ _, by linarith, hinj x x' e5⟩
  · rintro p ⟨_, x, t, ht, rfl⟩
    simp only [heval u hu x t ht]
    refine ⟨fun hV => (hWb u hu x t ht).2 ?_, ?_⟩
    · have hsrc := χ.map_target (hWT u hu x t ht)
      have hv : χ.symm (W u (x, t)) = v := hχ.inter_subset ⟨hsrc, hV⟩
      rw [← χ.right_inv (hWT u hu x t ht), hv, hχ.map_self]
    · have h : T + (1 - u) * ε * t - T = (1 - u) * ε * t := by ring
      simp only [H, h, abs_mul, hε, mul_one, abs_of_nonneg (sub_nonneg.2 hu.2)]
      exact mul_le_one₀ (by linarith [hu.1]) (abs_nonneg t) ht
  · have hW1 : ∀ x t, W 1 (x, t) = (r * (3 + t) / 2) • z x := fun x t => by
      simp only [W, ρ]
      module
    have hH1 : ∀ q, H 1 q = T := fun q => by simp [H]
    ext p
    constructor
    · rintro ⟨_, x, t, ht, rfl⟩
      obtain ⟨h1, h2⟩ := abs_le.1 ht
      refine ⟨W 1 (x, t), ?_, ?_⟩
      · rw [mem_ofPred_eq, hW1, norm_smul, hn, mul_one,
          Real.norm_of_nonneg (by nlinarith : 0 ≤ r * (3 + t) / 2)]
        constructor <;> nlinarith
      · simp only [heval 1 ⟨zero_le_one, le_rfl⟩ x t ht, hH1]
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      have hw0 : (0 : ℝ) < ‖w‖ := hr.trans_le hw1
      obtain ⟨x, hx⟩ := hrange (‖w‖⁻¹ • w) (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hw0.ne'])
      have ht : |2 * ‖w‖ / r - 3| ≤ 1 := abs_le.2
        ⟨by linarith [(le_div_iff₀ hr).2 (show 2 * r ≤ 2 * ‖w‖ by linarith)],
          by linarith [(div_le_iff₀ hr).2 (show 2 * ‖w‖ ≤ 4 * r by linarith)]⟩
      refine ⟨0, x, _, ht, ?_⟩
      simp only [heval 1 ⟨zero_le_one, le_rfl⟩ x _ ht, hH1, hW1, hx, smul_smul]
      rw [show r * (3 + (2 * ‖w‖ / r - 3)) / 2 * ‖w‖⁻¹ = 1 by field_simp; ring, one_smul]

end Skein.RogerYang.Disc
