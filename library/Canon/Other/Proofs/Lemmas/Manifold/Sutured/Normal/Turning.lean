import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.OneWay
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Transverse
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.GeneralPosition
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.NormalRim
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Straighten
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Turning sheets

A map that crosses the sutures one way is followed by a map of the circle that is minus one off a
short arc about one. Then along each suture the angle is monotone and takes each value over one
once, and a suture without crossing goes to minus one. In general position and straightened this is
a turning sheet.

## Main results

* `Canon.Sutured.Piece.exists_isCrossingMap_monotone`
* `Canon.Sutured.Piece.exists_turning_sheet`
-/

noncomputable section

open Set Metric Function Filter Topology MeasureTheory
open scoped Manifold ContDiff Real ComplexConjugate

namespace Canon.Sutured.Piece

/-- A map of the circle, homotopic to the identity, that is minus one off a short arc about one and
turns there monotonically in the imaginary part. -/
private theorem exists_arcSnap {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ (F : ℂ → ℂ) (g : ℝ → ℝ), ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ g ∧ Monotone g ∧ g 0 = 0 ∧
      deriv g 0 ≠ 0 ∧ (∀ z : ℂ, 1 / 2 ≤ z.re → F z = (Circle.exp (g z.im) : ℂ)) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖F z‖ = 1 ∧ (F z = 1 ↔ z = 1) ∧ F z ≠ -z ∧
        (¬(0 < z.re ∧ |z.im| < η) → F z = -1) := by
  set g : ℝ → ℝ := fun u => π * (2 * Real.smoothTransition ((u / η + 1) / 2) - 1)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul ((contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (((contDiff_id.div_const _).add contDiff_const).div_const
      _))).sub contDiff_const)
  set F : ℂ → ℂ := fun z => -1 + ((Real.smoothTransition (4 * z.re - 1) : ℝ) : ℂ) *
    (1 + Complex.exp ((g z.im : ℝ) * Complex.I))
  have hF : ContDiff ℝ ∞ F := contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul Complex.reCLM.contDiff).sub
      contDiff_const))).mul (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp
        (hg.comp Complex.imCLM.contDiff)).mul contDiff_const).cexp))
  have hπ := Real.pi_pos
  have hm : Monotone g := fun a b hab => by
    have := Real.smoothTransition.monotone
      (show (a / η + 1) / 2 ≤ (b / η + 1) / 2 by gcongr)
    exact mul_le_mul_of_nonneg_left (by linarith) hπ.le
  have hg0 : g 0 = 0 := by
    show π * (2 * Real.smoothTransition (((0 : ℝ) / η + 1) / 2) - 1) = 0
    rw [zero_div, zero_add, smoothTransition_half]
    ring
  have hgne : ∀ u, u ≠ 0 → g u ≠ 0 := fun u hu h0 => by
    have he : Real.smoothTransition ((u / η + 1) / 2) = 1 / 2 := by
      have : 2 * Real.smoothTransition ((u / η + 1) / 2) - 1 = 0 :=
        (mul_eq_zero.1 h0).resolve_left hπ.ne'
      linarith
    rcases le_or_gt ((u / η + 1) / 2) 0 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos h] at he; norm_num at he
    rcases le_or_gt 1 ((u / η + 1) / 2) with h' | h'
    · rw [Real.smoothTransition.one_of_one_le h'] at he; norm_num at he
    have := smoothTransition_strictMonoOn.injOn ⟨h.le, h'.le⟩ ⟨by norm_num, by norm_num⟩
      (he.trans smoothTransition_half.symm)
    have : u / η = 0 := by linarith
    simp [hu, hη.ne'] at this
  have hgπ : ∀ u, |g u| ≤ π := fun u => by
    rw [abs_mul, abs_of_pos hπ]
    refine mul_le_of_le_one_right hπ.le (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [Real.smoothTransition.nonneg ((u / η + 1) / 2),
        Real.smoothTransition.le_one ((u / η + 1) / 2)]
  have hout : ∀ u, η ≤ |u| → Complex.exp ((g u : ℝ) * Complex.I) = -1 := fun u hu => by
    rcases le_abs'.1 hu with h | h
    · have hs : Real.smoothTransition ((u / η + 1) / 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by
          have : u / η ≤ -1 := by rw [div_le_iff₀ hη]; linarith
          linarith)
      simp [g, hs, Complex.exp_neg]
    · have hs : Real.smoothTransition ((u / η + 1) / 2) = 1 :=
        Real.smoothTransition.one_of_one_le (by
          have : 1 ≤ u / η := by rw [le_div_iff₀ hη]; linarith
          linarith)
      norm_num [g, hs]
  have hFr : ∀ z : ℂ, 1 / 2 ≤ z.re → F z = (Circle.exp (g z.im) : ℂ) := fun z hz => by
    simp [F, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * z.re - 1 by linarith),
      Circle.coe_exp]
  have hgd : deriv g 0 ≠ 0 := by
    have h1 : HasDerivAt (fun u : ℝ => (u / η + 1) / 2) ((1 / η) / 2) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).div_const η).add_const 1).div_const 2
    have h2 := (((smoothTransition_hasDerivAt_half.comp_of_eq (0 : ℝ) h1
      (by simp)).const_mul 2).sub_const 1).const_mul π
    have h3 : HasDerivAt g (π * (2 * (2 * ((1 / η) / 2)))) 0 := h2
    rw [h3.deriv]
    positivity
  refine ⟨F, g, hF, hg, hm, hg0, hgd, hFr, fun z hz => ?_⟩
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h
    linarith
  by_cases hre : 1 / 2 ≤ z.re
  · rw [hFr z hre]
    refine ⟨Circle.norm_coe _, ⟨fun h => ?_, fun h => by simp [h, hg0]⟩, fun h => ?_,
      fun h => ?_⟩
    · rw [Circle.coe_eq_one, Circle.exp_eq_one] at h
      obtain ⟨m, hm'⟩ := h
      obtain ⟨hlo, hhi⟩ := abs_le.1 (hgπ z.im)
      have h1 : (-1 : ℝ) < m := by nlinarith
      have h2 : (m : ℝ) < 1 := by nlinarith
      have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      obtain rfl : m = 0 := by omega
      have him : z.im = 0 := by_contra fun hne => hgne _ hne (by simpa using hm')
      exact Complex.ext (by rw [Complex.one_re]; nlinarith) him
    · have him : z.im = 0 := by
        have h' := congrArg Complex.im h
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.neg_im] at h'
        obtain ⟨hlo, hhi⟩ := abs_le.1 (hgπ z.im)
        rcases le_total z.im 0 with hs | hs
        · have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (hg0 ▸ hm hs) hlo
          linarith
        · have := Real.sin_nonneg_of_nonneg_of_le_pi (hg0 ▸ hm hs) hhi
          linarith
      have h' := congrArg Complex.re h
      rw [him, hg0] at h'
      simp at h'
      linarith
    · rw [Circle.coe_exp]
      exact hout _ (le_of_not_gt fun h' => h ⟨by linarith, h'⟩)
  · have hFz : F z = -1 := by
      rcases le_or_gt z.re (1 / 4) with h | h
      · simp [F, Real.smoothTransition.zero_of_nonpos (show 4 * z.re - 1 ≤ 0 by linarith)]
      · have hi : η ≤ |z.im| := by
          by_contra! hlt
          nlinarith [sq_abs z.im, abs_nonneg z.im]
        simp [F, hout _ hi]
    refine ⟨by simp [hFz], iff_of_false (by rw [hFz]; norm_num) fun h =>
      hre (by simp [h]; norm_num),
      fun h => hre ?_, fun _ => hFz⟩
    rw [hFz, neg_inj] at h
    rw [← h]
    norm_num

/-- A continuous function that is monotone near each point is monotone. -/
private theorem monotone_of_locally {θ : ℝ → ℝ} (hθ : Continuous θ)
    (h : ∀ t, ∃ ε > 0, MonotoneOn θ (Icc (t - ε) (t + ε))) : Monotone θ := by
  intro a b hab
  have key : Icc a b ⊆ {x | θ a ≤ θ x} :=
    ((isClosed_le continuous_const hθ).inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
      (le_refl (θ a)) fun x hx => by
        obtain ⟨ε, hε, hm⟩ := h x
        filter_upwards [Ioo_mem_nhdsGT (show x < x + ε by linarith)] with y hy
        exact hx.1.trans (hm ⟨by linarith, by linarith⟩
          ⟨by linarith [hy.1], hy.2.le⟩ hy.1.le)
  exact key ⟨hab, le_rfl⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- Two angles of one map on a connected set differ by a constant. -/
private theorem sub_eq_sub_of_exp_eq {θ θ' : ℝ → ℝ} {S : Set ℝ} (hS : IsPreconnected S)
    (hθ : ContinuousOn θ S) (hθ' : ContinuousOn θ' S)
    (he : ∀ z ∈ S, (Circle.exp (θ z) : ℂ) = Circle.exp (θ' z)) {z w : ℝ} (hz : z ∈ S)
    (hw : w ∈ S) : θ z - θ' z = θ w - θ' w := by
  have hcount : ((fun z => θ z - θ' z) '' S).Countable :=
    (Set.countable_range fun i : ℤ => (i : ℝ) * (2 * π)).mono <| by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (Subtype.ext (he y hy))
      exact ⟨i, by linarith⟩
  exact hcount.isTotallyDisconnected _ subset_rfl (hS.image _ (hθ.sub hθ'))
    (mem_image_of_mem _ hz) (mem_image_of_mem _ hw)

variable [T2Space N] [SigmaCompactSpace N]

/-- A class off the filled sutures has a crossing map with monotone angle along each suture, which
is minus one on the sutures it misses. -/
theorem exists_isCrossingMap_monotone (hc : HasClassOffFilled P) :
    ∃ ψ, P.IsCrossingMap ψ ∧ ∀ x ∈ P.sutures,
      ((∀ y ∈ connectedComponentIn P.sutures x, ψ y ≠ 1) →
        ∀ y ∈ connectedComponentIn P.sutures x, ψ y = -1) ∧
      ∃ (c : connectedComponentIn P.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
        ∀ t, (Circle.exp (θ t) : ℂ) = ψ (c.symm (Circle.exp t)) := by
  obtain ⟨φ, h, hway⟩ := exists_isCrossingMap_oneWay hc
  -- an arc that a suture enters only where it rises
  let Q : Set N → ℝ → Prop := fun C η =>
    ∃ (c : C ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧
      (∀ t, (Circle.exp (θ t) : ℂ) = φ (c.symm (Circle.exp t))) ∧
      ∀ t, 0 < (φ (c.symm (Circle.exp t))).re → |(φ (c.symm (Circle.exp t))).im| < 2 * η →
        (∃ ε > 0, StrictMonoOn θ (Icc (t - ε) (t + ε))) ∧ ∃ y ∈ C, φ y = 1
  have hQ : ∀ x ∈ P.sutures, ∀ᶠ η in 𝓝[>] (0 : ℝ), Q (connectedComponentIn P.sutures x) η := by
    intro x hx
    obtain ⟨c, θ, hθ, hθe, hup⟩ := hway x hx
    set p := fun t => (c.symm (Circle.exp t) : N)
    have hp : Continuous p :=
      continuous_subtype_val.comp (c.symm.continuous.comp Circle.exp.continuous)
    set G := {t | (∃ ε > 0, StrictMonoOn θ (Icc (t - ε) (t + ε))) ∧
      ∃ y ∈ connectedComponentIn P.sutures x, φ y = 1}
    have hG : IsOpen G := isOpen_iff_mem_nhds.2 fun t ⟨⟨ε, hε, hm⟩, hy⟩ => by
      filter_upwards [Ioo_mem_nhds (show t - ε / 2 < t by linarith)
        (show t < t + ε / 2 by linarith)] with z hz
      exact ⟨⟨ε / 2, half_pos hε,
        hm.mono (Icc_subset_Icc (by linarith [hz.1]) (by linarith [hz.2]))⟩, hy⟩
    have hK : IsCompact (Icc (0 : ℝ) (2 * π) \ G) := isCompact_Icc.diff hG
    have hKne : ∀ t ∈ Icc (0 : ℝ) (2 * π) \ G, φ (p t) - 1 ≠ 0 := fun t ht h0 =>
      ht.2 ⟨hup t (sub_eq_zero.1 h0), p t, (c.symm (Circle.exp t)).2, sub_eq_zero.1 h0⟩
    obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' (f := fun t => ‖φ (p t) - 1‖) (a := 0)
      ((h.contMDiff.continuous.comp hp).sub continuous_const).norm.continuousOn
      fun t ht => norm_pos_iff.2 (hKne t ht)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < m / 4 by linarith)] with η hη
    refine ⟨c, θ, hθ, hθe, fun t htre htim => ?_⟩
    obtain ⟨n, hn⟩ : ∃ n : ℤ, t + n * (2 * π) ∈ Icc (0 : ℝ) (2 * π) := by
      refine ⟨-⌊t / (2 * π)⌋, ?_⟩
      have h1 := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le (t / (2 * π)))
      have h2 := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (t / (2 * π)))
      push_cast
      constructor <;> linarith
    have hpn : p (t + n * (2 * π)) = p t := by
      simp only [p, Circle.exp_eq_exp.2 (⟨n, rfl⟩ : ∃ m : ℤ, t + n * (2 * π) = t + m * (2 * π))]
    obtain ⟨⟨ε, hε, hmono⟩, hy⟩ : t + n * (2 * π) ∈ G := by
      by_contra hnG
      have hge := hmK _ ⟨hn, hnG⟩
      rw [hpn] at hge
      set z := φ (p t)
      have hz : z.re ^ 2 + z.im ^ 2 = 1 := by
        have h' := Complex.sq_norm z
        rw [h.norm_eq_one _ (connectedComponentIn_subset _ _ (c.symm (Circle.exp t)).2).1.ge,
          Complex.normSq_apply] at h'
        linarith
      have hle : ‖z - 1‖ ≤ |(z - 1).re| + |(z - 1).im| := Complex.norm_le_abs_re_add_abs_im _
      rw [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at hle
      have h1 : |z.re - 1| ≤ |z.im| := by
        have hre : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
        have hre0 : 0 < z.re := htre
        have him : |z.im| ≤ 1 := by nlinarith [sq_abs z.im, abs_nonneg z.im, sq_nonneg z.re]
        rw [abs_of_nonpos (by linarith)]
        nlinarith [sq_abs z.im, abs_nonneg z.im]
      linarith [hη.2]
    obtain ⟨a, ha⟩ := exists_angle_shift hθ hθe n
    refine ⟨⟨ε, hε, fun s hs u hu hsu => ?_⟩, hy⟩
    have := hmono (a := s + n * (2 * π)) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      (b := u + n * (2 * π)) ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by linarith)
    rwa [ha, ha, add_lt_add_iff_right] at this
  obtain ⟨η, hη, hη4⟩ := (((P.finite_sutures_components.eventually_all (p := Q)).2
    (fun C ⟨x, hx, hC⟩ => hC ▸ hQ x hx)).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))
    ).exists
  obtain ⟨F, g, hF, hg, hgm, hg0, hgd, hFr, hFc⟩ := exists_arcSnap hη4.1 hη4.2.le
  set ψ := fun y => F (φ y)
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ := hF.contMDiff.comp h.contMDiff
  have hC : ∀ y ∈ P.side, ‖ψ y‖ = 1 ∧ (ψ y = 1 ↔ φ y = 1) ∧ ψ y ≠ -φ y ∧
      (¬(0 < (φ y).re ∧ |(φ y).im| < η) → ψ y = -1) := fun y hy =>
    hFc _ (h.norm_eq_one y hy)
  have hslit : ∀ y ∈ P.side, ψ y * conj (φ y) ∈ Complex.slitPlane := fun y hy => by
    rw [Complex.mem_slitPlane_iff]
    by_contra! h0
    set w := ψ y * conj (φ y) with hw
    have hwn : ‖w‖ = 1 := by
      rw [hw, norm_mul, Complex.norm_conj, (hC y hy).1, h.norm_eq_one y hy, one_mul]
    have hsq := Complex.sq_norm w
    rw [hwn, Complex.normSq_apply, h0.2] at hsq
    have hw1 : w = -1 := Complex.ext
      (by simp only [Complex.neg_re, Complex.one_re]; nlinarith [h0.1]) (by simp [h0.2])
    refine (hC y hy).2.2.1 ?_
    calc ψ y = w * φ y := by
          rw [hw, mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
            h.norm_eq_one y hy]
          norm_num
      _ = -φ y := by rw [hw1, neg_one_mul]
  set d := fun y => Complex.arg (ψ y * conj (φ y))
  have hd : ContinuousOn d P.side := fun y hy => ((Complex.continuousAt_arg (hslit y hy)).comp
    (f := fun z => ψ z * conj (φ z)) (hψ.continuous.mul
      (Complex.continuous_conj.comp h.contMDiff.continuous)).continuousAt).continuousWithinAt
  have hde : ∀ y ∈ P.side, ψ y = φ y * (Circle.exp (d y) : ℂ) := fun y hy => by
    have hn : ‖ψ y * conj (φ y)‖ = 1 := by
      rw [norm_mul, Complex.norm_conj, (hC y hy).1, h.norm_eq_one y hy, one_mul]
    have he : (Circle.exp (d y) : ℂ) = ψ y * conj (φ y) := by
      rw [Circle.coe_exp]
      have he' := Complex.norm_mul_exp_arg_mul_I (ψ y * conj (φ y))
      rwa [hn, Complex.ofReal_one, one_mul] at he'
    rw [he, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm_eq_one y hy]
    norm_num
  refine ⟨ψ, ⟨hψ, fun y hy => (hC y hy).1, fun y hy =>
    fun h1 => h.ne_one_of_filled y hy ((hC y (edge_subset_side (P.filled_subset hy).1)).2.1.1 h1),
    fun y hy h1 => ?_, ?_⟩, fun x hx => ?_⟩
  · have hφ1 : φ y = 1 := (hC y hy.1.ge).2.1.1 h1
    let q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v => (v.1, v.2.1, Real.sin (g v.2.2))
    have heq : (fun z => (P.height z, P.sign z, (ψ z).im)) =ᶠ[𝓝 y]
        fun z => q (P.height z, P.sign z, (φ z).im) := by
      filter_upwards [(Complex.continuous_re.comp h.contMDiff.continuous).continuousAt.eventually
        (lt_mem_nhds (show (1 / 2 : ℝ) < (φ y).re by rw [hφ1]; norm_num))] with z hz
      simp only [q, ψ, hFr _ hz.le, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rw [heq.mfderiv_eq]
    let b := deriv g 0
    let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (b • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
    have hd' : HasFDerivAt q L (P.height y, P.sign y, (φ y).im) := by
      have hs : HasDerivAt (fun u => Real.sin (g u)) b (φ y).im := by
        rw [hφ1, Complex.one_im]
        simpa [hg0, b] using ((hg.differentiable (by simp)) 0).hasDerivAt.sin
      have h2 : HasFDerivAt (fun v : ℝ × ℝ × ℝ => v.2) (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
          (P.height y, P.sign y, (φ y).im) := hasFDerivAt_snd
      exact hasFDerivAt_fst.prodMk
        ((hasFDerivAt_fst.comp (P.height y, P.sign y, (φ y).im) h2).prodMk
        (hs.comp_hasFDerivAt (f := fun v : ℝ × ℝ × ℝ => v.2.2) (P.height y, P.sign y, (φ y).im)
          (hasFDerivAt_snd.comp (P.height y, P.sign y, (φ y).im) h2)))
    refine surjective_mfderiv_comp hd'.differentiableAt
      ((P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space
        (Complex.imCLM.contDiff.contMDiff.comp h.contMDiff))) y |>.mdifferentiableAt (by simp))
      ?_ (h.transverse_sutures y hy hφ1)
    rw [hd'.fderiv]
    rintro ⟨u, v, w⟩
    exact ⟨(u, v, w / b), by
      simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, mul_div_cancel₀ _ (show b ≠ 0 from hgd)]⟩
  · rintro ⟨θ, hθ, hθe⟩
    exact no_angle_mul_exp hd h.no_angle ⟨θ, hθ, fun y hy => (hθe y hy).trans (hde y hy)⟩
  obtain ⟨c, θ, hθ, hθe, harc⟩ := hη (connectedComponentIn P.sutures x) ⟨x, hx, rfl⟩
  set p := fun t => (c.symm (Circle.exp t) : N)
  have hp : Continuous p :=
    continuous_subtype_val.comp (c.symm.continuous.comp Circle.exp.continuous)
  have hps : ∀ t, p t ∈ P.side := fun t =>
    edge_subset_side (connectedComponentIn_subset _ _ (c.symm (Circle.exp t)).2).1
  refine ⟨fun hmiss y hy => ?_, c, fun t => θ t + d (p t),
    hθ.add (hd.comp_continuous hp hps), ?_, fun t => ?_⟩
  · obtain ⟨t, ht⟩ := Circle.exp_surjective (c ⟨y, hy⟩)
    have hpy : p t = y := by simp only [p, ht, c.symm_apply_apply]
    refine (hC y (hpy ▸ hps t)).2.2.2 fun h' => ?_
    obtain ⟨-, z, hz, hz1⟩ := harc t (show 0 < (φ (p t)).re by rw [hpy]; exact h'.1)
      (show |(φ (p t)).im| < 2 * η by rw [hpy]; linarith [h'.2, hη4.1])
    exact hmiss z hz ((hC z (edge_subset_side (connectedComponentIn_subset _ _ hz).1)).2.1.2 hz1)
  · refine monotone_of_locally (hθ.add (hd.comp_continuous hp hps)) fun t => ?_
    have he : ∀ s, (Circle.exp (θ s + d (p s)) : ℂ) = ψ (p s) := fun s => by
      rw [Circle.exp_add, Circle.coe_mul, hθe, ← hde _ (hps s)]
    by_cases hin : 0 < (φ (p t)).re ∧ |(φ (p t)).im| < 2 * η
    · obtain ⟨⟨ε, hε, hmono⟩, -⟩ := harc t hin.1 hin.2
      have hbig : 1 / 2 < (φ (p t)).re := by
        have h' := Complex.sq_norm (φ (p t))
        rw [h.norm_eq_one _ (hps t), Complex.normSq_apply] at h'
        nlinarith [sq_abs (φ (p t)).im, abs_nonneg (φ (p t)).im, hin.1, hin.2, hη4.2]
      obtain ⟨e, he', heε⟩ := Metric.mem_nhds_iff.1 (((Complex.continuous_re.comp
        (h.contMDiff.continuous.comp hp)).continuousAt (x := t)).eventually (lt_mem_nhds hbig))
      set r := min ε (e / 2)
      have hr : 0 < r := lt_min hε (half_pos he')
      refine ⟨r, hr, fun a ha b hb hab => ?_⟩
      have hcos : ∀ s ∈ Icc (t - r) (t + r), 1 / 2 < Real.cos (θ s) := fun s hs => by
        have h' : 1 / 2 < (φ (p s)).re := heε (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hs.1, hs.2, min_le_right ε (e / 2)])
        rwa [← hθe, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h'
      have hsub : Icc a b ⊆ Icc (t - r) (t + r) := Icc_subset_Icc ha.1 hb.2
      have hle : θ a ≤ θ b := (hmono.mono (Icc_subset_Icc (by linarith [min_le_left ε (e / 2)])
        (by linarith [min_le_left ε (e / 2)]))).monotoneOn ha hb hab
      have hsin : Real.sin (θ a) ≤ Real.sin (θ b) := by
        refine (strictMonoOn_of_deriv_pos (convex_Icc (θ a) (θ b))
          Real.continuous_sin.continuousOn fun z hz => ?_).monotoneOn
            ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
        rw [interior_Icc] at hz
        obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hab hθ.continuousOn ⟨hz.1.le, hz.2.le⟩
        rw [Real.deriv_sin]
        linarith [hcos s (hsub hs)]
      have key := sub_eq_sub_of_exp_eq (θ := fun s => θ s + d (p s))
        (θ' := fun s => g (Real.sin (θ s))) isPreconnected_Icc
        (hθ.add (hd.comp_continuous hp hps)).continuousOn
        (hg.continuous.comp (Real.continuous_sin.comp hθ)).continuousOn
        (fun s hs => by
          rw [he, show ψ (p s) = F (φ (p s)) from rfl, hFr _ (by
            rw [← hθe, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
            exact (hcos s (hsub hs)).le), ← hθe s, Circle.coe_exp (θ s),
            Complex.exp_ofReal_mul_I_im]) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
      dsimp only at key ⊢
      linarith [hgm hsin]
    · have hev : ∀ᶠ s in 𝓝 t, ψ (p s) = -1 := by
        rcases not_and_or.1 hin with hre | him
        · filter_upwards [((Complex.continuous_re.comp
            (h.contMDiff.continuous.comp hp)).continuousAt (x := t)).eventually
              (gt_mem_nhds (show (φ (p t)).re < 1 / 4 by linarith))] with s hs
          refine (hC _ (hps s)).2.2.2 fun h' => ?_
          have hq := Complex.sq_norm (φ (p s))
          rw [h.norm_eq_one _ (hps s), Complex.normSq_apply] at hq
          simp only [comp_apply] at hs
          nlinarith [sq_abs (φ (p s)).im, abs_nonneg (φ (p s)).im, h'.1, h'.2, hη4.2]
        · filter_upwards [((Complex.continuous_im.comp
            (h.contMDiff.continuous.comp hp)).abs.continuousAt (x := t)).eventually
              (lt_mem_nhds (show η < |(φ (p t)).im| by linarith [hη4.1]))] with s hs
          exact (hC _ (hps s)).2.2.2 fun h' => hs.not_gt h'.2
      obtain ⟨e, he', hev⟩ := Metric.mem_nhds_iff.1 hev
      refine ⟨e / 2, half_pos he', fun a ha b hb hab => le_of_eq ?_⟩
      have key := sub_eq_sub_of_exp_eq (θ := fun s => θ s + d (p s)) (θ' := fun _ => π)
        isPreconnected_Icc (hθ.add (hd.comp_continuous hp hps)).continuousOn continuousOn_const
        (fun s hs => by
          rw [he, hev (show s ∈ Metric.ball t e by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [hs.1, hs.2]), Circle.coe_exp, Complex.exp_pi_mul_I]) ha hb
      dsimp only at key ⊢
      linarith
  · rw [Circle.exp_add, Circle.coe_mul, hθe, ← hde _ (hps t)]

omit [T2Space N] [SigmaCompactSpace N] in
/-- A crossing map with monotone angle along the sutures is turning on them. -/
theorem IsCrossingMap.isTurningOnSutures (h : P.IsCrossingMap φ)
    (hm : ∀ x ∈ P.sutures, ∃ (c : connectedComponentIn P.sutures x ≃ₜ Circle) (θ : ℝ → ℝ),
      Continuous θ ∧ Monotone θ ∧ ∀ t, (Circle.exp (θ t) : ℂ) = φ (c.symm (Circle.exp t))) :
    P.IsTurningOnSutures φ := by
  intro x hx
  obtain ⟨c, θ, hθ, hmono, hθe⟩ := hm x hx.1
  refine Or.inr ⟨c, θ, hθ, hθe, fun s t hst hs => ?_⟩
  set p := fun t => (c.symm (Circle.exp t) : N)
  have hp : Continuous p :=
    continuous_subtype_val.comp (c.symm.continuous.comp Circle.exp.continuous)
  have hps : ∀ t, p t ∈ P.sutures := fun t =>
    connectedComponentIn_subset _ _ (c.symm (Circle.exp t)).2
  have key : ∀ a b, a < b → θ a = θ b → φ (p a) = 1 → False := fun a b hab he ha => by
    obtain ⟨O, hO, haO, hinj⟩ := h.exists_injOn_im (hps a) ha
    have hev : ∀ᶠ z in 𝓝 a, p z ∈ O := (hO.preimage hp).mem_nhds haO
    obtain ⟨z, hzO, hz⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (show a < min b (a + 1) from lt_min hab (by linarith)))).exists
    have hz1 : φ (p z) = φ (p a) := by
      have := le_antisymm (hmono hz.1.le) ((hmono (hz.2.le.trans (min_le_left _ _))).trans he.ge)
      rw [← hθe, ← hθe, this]
    obtain ⟨m, hm'⟩ := Circle.exp_eq_exp.1 (c.symm.injective (Subtype.ext
      (hinj ⟨hps a, haO⟩ ⟨hps z, hzO⟩ (congrArg Complex.im hz1.symm))))
    have h1 := hz.1
    have h2 := hz.2.trans_le (min_le_right _ _)
    have hlo : (-1 : ℝ) < m := by nlinarith [Real.pi_gt_three]
    have hhi : (m : ℝ) < 1 := by nlinarith [Real.pi_gt_three]
    have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    obtain rfl : m = 0 := by omega
    simp at hm'
    linarith
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact (key s t hlt hst hs).elim
  · exact heq
  · refine (key t s hgt hst.symm ?_).elim
    rw [← hθe, ← hst, hθe]
    exact hs

/-- A crossing map is made transversal to the edge by a small turn away from the sutures. -/
theorem IsCrossingMap.exists_transverse_edge (h : P.IsCrossingMap φ) :
    ∃ φ', P.IsCrossingMap φ' ∧ EqOn φ' φ P.sutures ∧
      ∀ x ∈ P.edge, φ' x = 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (φ' y).im)) x) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hh := P.isCompactSide.contMDiff
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ fun y => (P.height y, (φ y).im) :=
    hh.prodMk_space (Complex.imCLM.contDiff.contMDiff.comp h.contMDiff)
  set O := {y | φ y ≠ 1} ∪
    {y | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, (φ z).im)) y)}
  have hO : IsOpen O := (isOpen_ne_fun h.contMDiff.continuous continuous_const).union
    (isOpen_iff_mem_nhds.2 fun y hy => by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
        (eventually_surjective_mfderiv_sub_smul hF hF hy)] with z hz
      have he : (fun w => (P.height w, (φ w).im) - ((0 : ℝ), z).1 • (P.height w, (φ w).im)) =
          fun w => (P.height w, (φ w).im) := funext fun w => by
        rw [show ((0 : ℝ), z).1 = 0 from rfl, zero_smul, sub_zero]
      exact he ▸ hz)
  have hsO : P.sutures ⊆ O := fun x hx => by
    by_cases h1 : φ x = 1
    · let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      exact Or.inr (surjective_mfderiv_comp L.differentiableAt
        ((hh.prodMk_space (P.contMDiff_sign.prodMk_space
          (Complex.imCLM.contDiff.contMDiff.comp h.contMDiff))) x |>.mdifferentiableAt (by simp))
        (by rw [L.fderiv]; exact fun v => ⟨(v.1, 0, v.2), rfl⟩) (h.transverse_sutures x hx h1))
    · exact Or.inl h1
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    hO.isClosed_compl P.isCompact_sutures.isClosed
    (Set.disjoint_left.2 fun y hy hy' => hy (hsO hy'))
  set β := fun y => 1 - χ y
  have hβ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ β := contMDiff_const.sub χ.contMDiff
  have hae := exists_regular_turn hh h.contMDiff hβ
    (fun y => ⟨by linarith [(hχI y).2], by linarith [(hχI y).1]⟩) (fun x hx => by
      have hne := P.isCompactSide.regular x hx
      intro r
      obtain ⟨v, hv⟩ : ∃ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v) ≠ 0 := by
        by_contra! h0
        exact hne (ContinuousLinearMap.ext h0)
      refine ⟨((show ℝ from r) / (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v)) • v, ?_⟩
      rw [map_smul]
      exact div_mul_cancel₀ _ hv)
    fun x _ hβ0 h1 => by
      rcases (show x ∈ O from by_contra fun hx => by
        have : χ x = 0 := hχ0.self_of_nhdsSet x hx
        simp [β, this] at hβ0) with h' | h'
      · exact absurd h1 h'
      · exact h'
  obtain ⟨α, -, hαt⟩ : ∃ α ∈ Ioo (0 : ℝ) 1, ∀ x, P.height x = 0 →
      φ x * (Circle.exp (-(α * β x)) : ℂ) = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (φ y * (Circle.exp (-(α * β y)) : ℂ)).im)) x) := by
    by_contra! hall
    have hnull : volume (Ioo (0 : ℝ) 1) = 0 := measure_mono_null (fun α hα => by
      obtain ⟨x, hx0, hx1, hns⟩ := hall α hα
      exact fun hP => hns (hP hα x hx0 hx1)) (ae_iff.1 hae)
    norm_num [Real.volume_Ioo] at hnull
  set φ' := fun y => φ y * (Circle.exp (-(α * β y)) : ℂ)
  have hφ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ' := (show ContDiff ℝ ∞ fun q : ℂ × ℝ =>
      q.1 * (Circle.exp (-(α * q.2)) : ℂ) by
    simp only [Circle.coe_exp]
    exact contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_snd).neg).mul contDiff_const).cexp).contMDiff.comp
        (h.contMDiff.prodMk_space hβ)
  have hnear : ∀ x ∈ P.sutures, φ' =ᶠ[𝓝 x] φ := fun x hx => by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [φ', β, hy]
  refine ⟨φ', ⟨hφ', fun x hx => by
      simp only [φ']; rw [norm_mul, h.norm_eq_one x hx, Circle.norm_coe, one_mul],
    fun x hx => by
      rw [(hnear x (P.filled_subset hx)).eq_of_nhds]
      exact h.ne_one_of_filled x hx,
    fun x hx h1 => ?_,
    no_angle_mul_exp ((continuous_const.mul hβ.continuous).neg).continuousOn h.no_angle⟩,
    fun x hx => (hnear x hx).eq_of_nhds, fun x hx h1 => hαt x hx h1⟩
  rw [(show (fun y => (P.height y, P.sign y, (φ' y).im)) =ᶠ[𝓝 x]
    fun y => (P.height y, P.sign y, (φ y).im) from
      (hnear x hx).mono fun y hy => by simp only [hy]).mfderiv_eq]
  exact h.transverse_sutures x hx ((hnear x hx).eq_of_nhds ▸ h1)

/-- A class off the filled sutures has a straight turning sheet, with monotone angle along each
suture and constant on those it misses. -/
theorem exists_turning_sheet (hc : HasClassOffFilled P) :
    ∃ φ δ, P.IsSheet φ ∧ P.IsStraight φ δ ∧ P.IsTurningOnSutures φ ∧
      (¬ ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) = φ x) ∧
      ∀ x ∈ P.sutures,
        ((∀ y ∈ connectedComponentIn P.sutures x, φ y ≠ 1) →
          ∀ y ∈ connectedComponentIn P.sutures x, φ y = -1) ∧
        ∃ (c : connectedComponentIn P.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧
          Monotone θ ∧ ∀ t, (Circle.exp (θ t) : ℂ) = φ (c.symm (Circle.exp t)) := by
  obtain ⟨ψ, hψ, hψm⟩ := exists_isCrossingMap_monotone hc
  obtain ⟨φ', hφ', he', htr⟩ := hψ.exists_transverse_edge
  obtain ⟨d₁, hd₁, hd₁0, hs₁⟩ := exists_isSheet_turn hφ'.contMDiff hφ'.norm_eq_one htr
    (fun x h0 h1 => hφ'.transverse_sutures x ⟨h0, h1⟩) hφ'.ne_one_of_filled
  obtain ⟨φ, δ, hs, hst, d₂, hd₂, hde, hd₂0⟩ := exists_isStraight hs₁
  have he : EqOn φ ψ P.sutures := fun x hx => by
    rw [hde x (edge_subset_side hx.1), hd₂0 x hx.1 (Or.inl hx.2), (hd₁0 x hx.1).eq_of_nhds,
      ← he' hx]
    simp
  have hcomp : ∀ {x}, ∀ y ∈ connectedComponentIn P.sutures x, φ y = ψ y := fun y hy =>
    he (connectedComponentIn_subset _ _ hy)
  refine ⟨φ, δ, hs, hst, (hψ.isTurningOnSutures fun x hx => (hψm x hx).2).congr he, ?_,
    fun x hx => ⟨fun hmiss y hy => ?_, ?_⟩⟩
  · rintro ⟨θ, hθ, hθe⟩
    exact no_angle_mul_exp ((continuousOn_const (c := 2 * π)).mul hd₂)
      (no_angle_mul_exp (continuous_const.mul hd₁.continuous).continuousOn hφ'.no_angle)
      ⟨θ, hθ, fun y hy => (hθe y hy).trans (hde y hy)⟩
  · rw [hcomp y hy]
    exact (hψm x hx).1 (fun z hz => hcomp z hz ▸ hmiss z hz) y hy
  · obtain ⟨c, θ, hθ, hm, hθe⟩ := (hψm x hx).2
    exact ⟨c, θ, hθ, hm, fun t => (hθe t).trans (hcomp _ (c.symm (Circle.exp t)).2).symm⟩

end Canon.Sutured.Piece

end
