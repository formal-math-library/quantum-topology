/-
The separatrix of a saddle between two opposite exits of its box.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.Bypass

/-!
# The separatrix through a saddle

At a saddle the two pieces of pushed levels which reach opposite exits of the box lie on the
critical level, and the straight line of the chart between the exits lies on it too and passes the
saddle smoothly. Joined, they are an embedded arc of the critical level.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsPushedSaddle.exists_separatrix`
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- The point at `b` of the straight branch with signs `i`, `j` of the `k`-th saddle. -/
def branchPoint (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (i j : ℝ) (k : ℤ) (b : ℝ) : ℝ × ℝ :=
  e.symm (i * b / 2, j * b / 2) + (0, (k : ℝ))

/-- The branch with opposite signs is run backwards. -/
theorem branchPoint_neg (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (i j : ℝ) (k : ℤ) (b : ℝ) :
    branchPoint e (-i) (-j) k b = branchPoint e i j k (-b) := by
  simp [branchPoint]

variable {g : ℝ × ℝ → ℝ} {t₀ t₁ d ε : ℝ} {z₀ : ℝ × ℝ}
  {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {i j : ℝ} {k : ℤ}

/-- An affine function is smooth. -/
theorem contDiff_affine (p q : ℝ) : ContDiff ℝ ∞ fun y : ℝ => p * y + q :=
  (contDiff_const.mul contDiff_id).add contDiff_const

/-- **A coordinate along the branch** from one near exit to the opposite one, falling all the
way, which is that of each exit near it. -/
theorem exists_branch_coord {d θ S R : ℝ} (hd : 0 < d) (hθ : 0 < θ) (hθ' : 3 * θ ≤ 1 / 4)
    (hS0 : 0 < S) (hR0 : 0 < R) {c₁ c₂ b₁ b₂ : ℝ → ℝ} {σ₁ σ₂ : ℝ}
    (hc₁ : ∀ y, c₁ y = S * y + σ₁) (hc₂ : ∀ y, c₂ y = -R * y + σ₂)
    (hK₁ : ∀ y, |y + 1 / 2| < 3 * θ → ContDiffAt ℝ ∞ b₁ (c₁ y) ∧ deriv b₁ (c₁ y) < 0 ∧
      3 / 2 * d < b₁ (c₁ y) ∧ b₁ (c₁ y) < 5 / 2 * d)
    (hK₂ : ∀ y, |y - 1 / 2| < 3 * θ → ContDiffAt ℝ ∞ b₂ (c₂ y) ∧ deriv b₂ (c₂ y) < 0 ∧
      3 / 2 * d < b₂ (c₂ y) ∧ b₂ (c₂ y) < 5 / 2 * d) :
    ∃ b : ℝ → ℝ, (∀ y ∈ Ioo (-(1 / 2) - θ) (1 / 2 + θ),
        ContDiffAt ℝ ∞ b y ∧ deriv b y < 0 ∧ |b y| < 5 / 2 * d) ∧
      (∀ y, y ≤ -(1 / 2) + θ → b y = b₁ (c₁ y)) ∧
      ∀ y, 1 / 2 - θ ≤ y → b y = -b₂ (c₂ y) := by
  -- the coordinate along the branch
  set A : ℝ → ℝ := fun y => Real.smoothTransition ((-(1 / 2) + 2 * θ - y) / θ)
  set Bf : ℝ → ℝ := fun y => Real.smoothTransition ((y - (1 / 2 - 2 * θ)) / θ)
  set b : ℝ → ℝ := fun y => A y * b₁ (c₁ y) + Bf y * -b₂ (c₂ y) + (1 - A y - Bf y) * (-d * y)
  set W := Ioo (-(1 / 2) - θ) (1 / 2 + θ)
  have hA1 : ∀ y, y ≤ -(1 / 2) + θ → A y = 1 := fun y hy =>
    Real.smoothTransition.one_of_one_le ((one_le_div hθ).2 (by linarith))
  have hA0 : ∀ y, -(1 / 2) + 2 * θ ≤ y → A y = 0 := fun y hy =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hθ.le)
  have hB1 : ∀ y, 1 / 2 - θ ≤ y → Bf y = 1 := fun y hy =>
    Real.smoothTransition.one_of_one_le ((one_le_div hθ).2 (by linarith))
  have hB0 : ∀ y, y ≤ 1 / 2 - 2 * θ → Bf y = 0 := fun y hy =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hθ.le)
  have hAs : ContDiff ℝ ∞ A :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hBs : ContDiff ℝ ∞ Bf :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hbW : ∀ y ∈ W, ContDiffAt ℝ ∞ b y ∧ deriv b y < 0 ∧ |b y| < 5 / 2 * d := by
    intro y hy
    have hlin : |-d * y| < d ∧ HasDerivAt (fun x => -d * x) (-d) y := by
      refine ⟨?_, by simpa using (hasDerivAt_id y).const_mul (-d)⟩
      rw [abs_mul, abs_neg, abs_of_pos hd]
      have : |y| < 1 := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      nlinarith
    rcases le_or_gt y 0 with hy0 | hy0
    · have hbev : b =ᶠ[𝓝 y] fun x => A x * b₁ (c₁ x) + (1 - A x) * (-d * x) := by
        filter_upwards [Iio_mem_nhds (show y < 1 / 2 - 2 * θ by linarith)] with x hx
        simp [b, hB0 x hx.le]
      by_cases hyA : y < -(1 / 2) + 5 / 2 * θ
      swap
      · have hbev' : b =ᶠ[𝓝 y] fun x => -d * x := by
          filter_upwards [hbev, Ioi_mem_nhds (show -(1 / 2) + 2 * θ < y by linarith)]
            with x h1 h2
          rw [h1, hA0 x (le_of_lt h2)]
          simp
        exact ⟨(contDiff_const.mul contDiff_id).contDiffAt.congr_of_eventuallyEq hbev',
          by rw [hbev'.deriv_eq, hlin.2.deriv]; linarith,
          by rw [hbev'.self_of_nhds]; linarith [hlin.1]⟩
      obtain ⟨h1, h2, h3, h4⟩ := hK₁ y (abs_lt.2
        ⟨by linarith [hy.1], by linarith⟩)
      have hb₁' : ContDiffAt ℝ ∞ (fun x => b₁ (c₁ x)) y :=
        h1.comp y (funext hc₁ ▸ (contDiff_affine S σ₁).contDiffAt)
      have hd₁ : HasDerivAt (fun x => b₁ (c₁ x)) (deriv b₁ (c₁ y) * S) y :=
        (h1.differentiableAt (by simp)).hasDerivAt.comp y
          (funext hc₁ ▸ by simpa using ((hasDerivAt_id y).const_mul S).add_const σ₁)
      have hA' := (hAs.differentiable (by simp) y).hasDerivAt
      have hA'' : deriv A y ≤ 0 := Antitone.deriv_nonpos fun u v huv =>
        Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hθ.le)
      have hAI : A y ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      refine ⟨((hAs.contDiffAt.mul hb₁').add ((contDiffAt_const.sub hAs.contDiffAt).mul
        (contDiff_const.mul contDiff_id).contDiffAt)).congr_of_eventuallyEq hbev, ?_, ?_⟩
      · rw [hbev.deriv_eq]
        refine ((hA'.mul hd₁).add ((hA'.const_sub 1).mul hlin.2)).deriv.trans_lt ?_
        have e1 : deriv A y * (b₁ (c₁ y) - -d * y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA''
          (by linarith [(abs_lt.1 hlin.1).2])
        have e2 : A y * (deriv b₁ (c₁ y) * S) + (1 - A y) * -d < 0 := by
          rcases hAI.1.eq_or_lt with h0 | h0
          · rw [← h0]; linarith
          · nlinarith [mul_pos h0 (mul_pos (neg_pos.2 h2) hS0), hAI.2]
        linarith
      · rw [hbev.self_of_nhds, abs_lt]
        obtain ⟨l1, l2⟩ := abs_lt.1 hlin.1
        constructor <;> nlinarith [hAI.1, hAI.2]
    · have hbev : b =ᶠ[𝓝 y] fun x => Bf x * -b₂ (c₂ x) + (1 - Bf x) * (-d * x) := by
        filter_upwards [Ioi_mem_nhds (show -(1 / 2) + 2 * θ < y by linarith)] with x hx
        simp [b, hA0 x (le_of_lt hx)]
      by_cases hyB : 1 / 2 - 5 / 2 * θ < y
      swap
      · have hbev' : b =ᶠ[𝓝 y] fun x => -d * x := by
          filter_upwards [hbev, Iio_mem_nhds (show y < 1 / 2 - 2 * θ by linarith)]
            with x h1 h2
          rw [h1, hB0 x (le_of_lt h2)]
          simp
        exact ⟨(contDiff_const.mul contDiff_id).contDiffAt.congr_of_eventuallyEq hbev',
          by rw [hbev'.deriv_eq, hlin.2.deriv]; linarith,
          by rw [hbev'.self_of_nhds]; linarith [hlin.1]⟩
      obtain ⟨h1, h2, h3, h4⟩ := hK₂ y (abs_lt.2
        ⟨by linarith, by linarith [hy.2]⟩)
      have hb₂' : ContDiffAt ℝ ∞ (fun x => -b₂ (c₂ x)) y :=
        (h1.comp y (funext hc₂ ▸ (contDiff_affine (-R) σ₂).contDiffAt)).neg
      have hd₂ : HasDerivAt (fun x => -b₂ (c₂ x)) (deriv b₂ (c₂ y) * R) y :=
        (((h1.differentiableAt (by simp)).hasDerivAt.comp y
          (funext hc₂ ▸ ((hasDerivAt_id y).const_mul (-R)).add_const σ₂)).fun_neg).congr_deriv
            (by simp)
      have hB' := (hBs.differentiable (by simp) y).hasDerivAt
      have hB'' : 0 ≤ deriv Bf y := Monotone.deriv_nonneg fun u v huv =>
        Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hθ.le)
      have hBI : Bf y ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      refine ⟨((hBs.contDiffAt.mul hb₂').add ((contDiffAt_const.sub hBs.contDiffAt).mul
        (contDiff_const.mul contDiff_id).contDiffAt)).congr_of_eventuallyEq hbev, ?_, ?_⟩
      · rw [hbev.deriv_eq]
        refine ((hB'.mul hd₂).add ((hB'.const_sub 1).mul hlin.2)).deriv.trans_lt ?_
        have e1 : deriv Bf y * (-b₂ (c₂ y) - -d * y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB''
          (by linarith [(abs_lt.1 hlin.1).1])
        have e2 : Bf y * (deriv b₂ (c₂ y) * R) + (1 - Bf y) * -d < 0 := by
          rcases hBI.1.eq_or_lt with h0 | h0
          · rw [← h0]; linarith
          · nlinarith [mul_pos h0 (mul_pos (neg_pos.2 h2) hR0), hBI.2]
        linarith
      · rw [hbev.self_of_nhds, abs_lt]
        obtain ⟨l1, l2⟩ := abs_lt.1 hlin.1
        constructor <;> nlinarith [hBI.1, hBI.2]
  refine ⟨b, hbW, fun y hy => ?_, fun y hy => ?_⟩
  · simp [b, hA1 y hy, hB0 y (by linarith)]
  · simp [b, hB1 y hy, hA0 y (by linarith)]

namespace IsPushedSaddle

variable (hS : IsPushedSaddle g t₀ t₁ z₀ e d ε) (hi : |i| = 1) (hj : |j| = 1)
include hS hi hj

/-- The branch near the saddle: its height, coordinates and place. -/
theorem branchPoint_spec {b : ℝ} (hb : |b| ≤ 5 / 2 * d) :
    (i * b / 2, j * b / 2) ∈ e.target ∧
      branchPoint e i j k b + (0, -(k : ℝ)) ∈ e.source ∧
      nearest z₀ (branchPoint e i j k b) = e.symm (i * b / 2, j * b / 2) ∧
      crossCoord e i j k (branchPoint e i j k b) = (b, 0) ∧
      g (branchPoint e i j k b) = g z₀ ∧ |(branchPoint e i j k b).1| < 1 := by
  have hd := hS.box.pos
  have hi2 : i ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hi)
  have hj2 : j ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hj)
  have ht : (i * b / 2, j * b / 2) ∈ e.target := by
    refine hS.box.disc _ ?_
    simp only [sqRadius, div_pow, mul_pow, hi2, hj2, one_mul]
    nlinarith [abs_le.1 hb]
  have hs := e.map_target ht
  have heq : branchPoint e i j k b + (0, -(k : ℝ)) = e.symm (i * b / 2, j * b / 2) := by
    simp [branchPoint, add_assoc, Prod.mk_zero_zero]
  have hc : crossCoord e i j k (branchPoint e i j k b) = (b, 0) := by
    simp only [crossCoord, heq, e.right_inv ht, Prod.mk.injEq]
    exact ⟨by linear_combination b / 2 * hi2 + b / 2 * hj2,
      by linear_combination b / 2 * hi2 - b / 2 * hj2⟩
  refine ⟨ht, heq ▸ hs, hS.box.nearest_eq hs k, hc, ?_,
    by simpa [branchPoint] using hS.box.inside _ hs⟩
  rw [hS.height_eq_mul hi hj (k := k) (heq ▸ hs), hc]
  simp

/-- The branch is smooth near the saddle. -/
theorem contDiffAt_branchPoint {b : ℝ → ℝ} {y : ℝ} (hb : ContDiffAt ℝ ∞ b y)
    (hy : |b y| ≤ 5 / 2 * d) : ContDiffAt ℝ ∞ (fun x => branchPoint e i j k (b x)) y :=
  (ContDiffAt.comp (g := e.symm) y
    (hS.box.smooth_symm.contDiffAt
      (e.open_target.mem_nhds (hS.branchPoint_spec (k := k) hi hj hy).1))
    (((contDiffAt_const.mul hb).div_const 2).prodMk
      ((contDiffAt_const.mul hb).div_const 2))).add contDiffAt_const

/-- Along the branch the coordinate gives the velocity away from zero. -/
theorem deriv_branchPoint_ne {b : ℝ → ℝ} {y : ℝ} (hb : ContDiffAt ℝ ∞ b y)
    (hy : |b y| < 5 / 2 * d) (hd : deriv b y ≠ 0) :
    deriv (fun x => branchPoint e i j k (b x)) y ≠ 0 := fun h0 => by
  have hL := (hS.contDiffAt_branchPoint (k := k) hi hj hb hy.le).differentiableAt (by simp)
  have he := ((hS.box.smooth.contDiffAt (e.open_source.mem_nhds
    (hS.branchPoint_spec (k := k) hi hj hy.le).2.1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt y (hL.hasDerivAt.add_const ((0 : ℝ), -(k : ℝ)))
  rw [h0, map_zero] at he
  have h1 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y he).const_mul i).add
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y he).const_mul j)
  have hev : (fun x => (crossCoord e i j k (branchPoint e i j k (b x))).1) =ᶠ[𝓝 y] b := by
    filter_upwards [(hb.continuousAt.abs).eventually (gt_mem_nhds hy)] with x hx
    rw [(hS.branchPoint_spec hi hj hx.le).2.2.2.1]
  simp only [map_zero, mul_zero, add_zero] at h1
  exact hd (hev.deriv_eq.symm.trans h1.deriv)

omit hi hj

/-- Up to its exit an arc of a pushed level lies on the critical level, and near the exit it runs
down the branch of the exit. -/
theorem exists_branch_piece {δ : ℝ} {w : ℝ → ℝ × ℝ}
    (hw : IsBandArc (boxPush g z₀ e d δ (g z₀)) 0 w) {s : ℝ} (hx : IsExit z₀ e d w s i j k) :
    (∀ y ∈ Icc (-1 : ℝ) s, g (w y) = g z₀) ∧ ∃ (η : ℝ) (b : ℝ → ℝ), 0 < η ∧ b s = 2 * d ∧
      ∀ y, |y - s| < η → ContDiffAt ℝ ∞ b y ∧ deriv b y < 0 ∧ 3 / 2 * d < b y ∧
        b y < 5 / 2 * d ∧ w y = branchPoint e i j k (b y) := by
  have hd := hS.box.pos
  have hi := hx.fst
  have hj := hx.snd
  have hi2 : i ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hi)
  have hj2 : j ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hj)
  obtain ⟨hsrc, hnear, hval, hrad⟩ := hS.box.corner_spec hi hj k
  have hrim : w s ∉ boxDisc z₀ e (d ^ 2) := by
    rw [hx.eq]
    exact hS.box.notMem_of_rim hrad
  have hlev : ∀ y ∈ Icc (-1 : ℝ) 1, w y ∉ boxDisc z₀ e (d ^ 2) → g (w y) = g z₀ := fun y hy hn => by
    have := hw.level y hy
    rw [hS.box.push_eq hn] at this
    linarith
  refine ⟨fun y hy => hlev y ⟨hy.1, hy.2.trans hx.time.2.le⟩ ?_, ?_⟩
  · rcases hy.2.eq_or_lt with rfl | hlt
    exacts [hrim, notMem_inner (hx.before y ⟨hy.1, hlt⟩)]
  set b : ℝ → ℝ := fun y => (crossCoord e i j k (w y)).1
  set a : ℝ → ℝ := fun y => (crossCoord e i j k (w y)).2
  have hws : w s + (0, -(k : ℝ)) = e.symm (i * d, j * d) := by
    simp [hx.eq, boxCorner, add_assoc, Prod.mk_zero_zero]
  have hbs : b s = 2 * d := by
    simp only [b, crossCoord, hws, ← hnear, hval]
    linear_combination d * hi2 + d * hj2
  have hcont : Continuous fun y => w y + ((0 : ℝ), -(k : ℝ)) :=
    hw.smooth.continuous.add continuous_const
  have hev : ∀ᶠ y in 𝓝 s, y ∈ Ioo (-1 : ℝ) 1 ∧ w y ∉ boxDisc z₀ e (d ^ 2) ∧
      w y + (0, -(k : ℝ)) ∈ e.source := by
    refine (show ∀ᶠ y in 𝓝 s, y ∈ Ioo (-1 : ℝ) 1 from Ioo_mem_nhds hx.time.1 hx.time.2).and
      ((hw.smooth.continuous.continuousAt.eventually
        ((hS.box.isClosed_boxDisc (by nlinarith : d ^ 2 ≤ 4 * d ^ 2)).isOpen_compl.mem_nhds
          hrim)).and (hcont.continuousAt.eventually (e.open_source.mem_nhds ?_)))
    show w s + (0, -(k : ℝ)) ∈ e.source
    rw [hws]
    exact hsrc
  have hsm : ∀ y, w y + (0, -(k : ℝ)) ∈ e.source →
      ContDiffAt ℝ ∞ b y ∧ ContDiffAt ℝ ∞ a y := fun y hy => by
    have h : ContDiffAt ℝ ∞ (fun x => e (w x + (0, -(k : ℝ)))) y :=
      ContDiffAt.comp (g := e) (f := fun x => w x + ((0 : ℝ), -(k : ℝ))) y
        (hS.box.smooth.contDiffAt (e.open_source.mem_nhds hy))
        (hw.smooth.add contDiff_const).contDiffAt
    exact ⟨(contDiffAt_const.mul (contDiff_fst.contDiffAt.comp y h)).add
        (contDiffAt_const.mul (contDiff_snd.contDiffAt.comp y h)),
      (contDiffAt_const.mul (contDiff_fst.contDiffAt.comp y h)).sub
        (contDiffAt_const.mul (contDiff_snd.contDiffAt.comp y h))⟩
  have hbc : ContinuousAt b s := (hsm s (hws ▸ hsrc)).1.continuousAt
  have hev' : ∀ᶠ y in 𝓝 s, y ∈ Ioo (-1 : ℝ) 1 ∧ w y + (0, -(k : ℝ)) ∈ e.source ∧ a y = 0 ∧
      3 / 2 * d < b y ∧ b y < 5 / 2 * d ∧ w y = branchPoint e i j k (b y) := by
    filter_upwards [hev, hbc.eventually (Ioo_mem_nhds
      (show 3 / 2 * d < b s by linarith) (show b s < 5 / 2 * d by linarith))] with y hy hb
    obtain ⟨hyI, hout, hsy⟩ := hy
    have hprod : b y * a y = 0 := by
      have := hS.height_eq_mul hi hj (k := k) hsy
      rw [hlev y (Ioo_subset_Icc_self hyI) hout] at this
      linarith [show (crossCoord e i j k (w y)).1 * (crossCoord e i j k (w y)).2 = b y * a y
        from rfl]
    have ha : a y = 0 := (mul_eq_zero.1 hprod).resolve_left (by linarith [hb.1])
    refine ⟨hyI, hsy, ha, hb.1, hb.2, ?_⟩
    have hq : (i * b y / 2, j * b y / 2) = e (w y + (0, -(k : ℝ))) := by
      simp only [a, crossCoord] at ha
      refine Prod.ext ?_ ?_ <;> simp only [b, crossCoord]
      · linear_combination (e (w y + (0, -(k : ℝ)))).1 * hi2 - i / 2 * ha
      · linear_combination (e (w y + (0, -(k : ℝ)))).2 * hj2 + j / 2 * ha
    simp [branchPoint, hq, e.left_inv hsy, add_assoc, Prod.mk_zero_zero]
  have hne : ∀ᶠ y in 𝓝 s, deriv b y ≠ 0 := by
    filter_upwards [hev'.eventually_nhds] with y hy h0
    obtain ⟨hyI, hsy, -⟩ := hy.self_of_nhds
    have hb := ((hsm y hsy).1.differentiableAt (by simp)).hasDerivAt
    rw [h0] at hb
    have hq : HasDerivAt (fun x => (i * b x / 2, j * b x / 2)) ((0 : ℝ), (0 : ℝ)) y := by
      simpa using ((hb.const_mul i).div_const 2).prodMk ((hb.const_mul j).div_const 2)
    have ht := (hS.branchPoint_spec (k := k) hi hj
      (abs_le.2 ⟨by linarith [hy.self_of_nhds.2.2.2.1], hy.self_of_nhds.2.2.2.2.1.le⟩)).1
    have hB := (((hS.box.smooth_symm.contDiffAt (e.open_target.mem_nhds ht)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt y hq).add_const ((0 : ℝ), (k : ℝ))
    rw [Prod.mk_zero_zero, map_zero] at hB
    exact hw.velocity y (Ioo_subset_Icc_self hyI)
      ((hB.congr_of_eventuallyEq (hy.mono fun x hx => hx.2.2.2.2.2)).deriv)
  have hs' := hev'.self_of_nhds
  have hneg : deriv b s < 0 := by
    refine hne.self_of_nhds.lt_of_le (le_of_tendsto
      (((((hsm s hs'.2.1).1.differentiableAt (by simp)).hasDerivAt).tendsto_slope).mono_left
        (nhdsWithin_mono s fun x (hx : x ∈ Iio s) => ne_of_lt hx)) ?_)
    filter_upwards [hev'.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsLT hx.time.1]
      with y hy hy'
    rw [slope_def_field]
    refine div_nonpos_of_nonneg_of_nonpos ?_ (by linarith [hy'.2])
    rw [hbs, sub_nonneg]
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨-, -, hn, hc, -, -⟩ := hS.branchPoint_spec (k := k) hi hj (b := b y)
      (abs_le.2 ⟨by linarith [hy.2.2.2.1], hy.2.2.2.2.1.le⟩)
    refine hx.before y ⟨hy'.1.le, hy'.2⟩ ⟨?_, ?_⟩
    · rw [hy.2.2.2.2.2, hn]
      exact e.map_target (hS.branchPoint_spec (k := k) hi hj
        (abs_le.2 ⟨by linarith [hy.2.2.2.1], hy.2.2.2.2.1.le⟩)).1
    · rw [hy.2.2.2.2.2, hn, e.right_inv (hS.branchPoint_spec (k := k) hi hj
        (abs_le.2 ⟨by linarith [hy.2.2.2.1], hy.2.2.2.2.1.le⟩)).1]
      simp only [sqRadius, div_pow, mul_pow, hi2, hj2, one_mul]
      nlinarith [hy.2.2.2.1]
  have hder : ∀ᶠ y in 𝓝 s, deriv b y < 0 :=
    ((((hsm s hs'.2.1).1.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).congr
        (Eventually.of_forall fun y => fderiv_apply_one_eq_deriv)).eventually
        (gt_mem_nhds hneg)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hev'.and hder)
  refine ⟨η, b, hη, hbs, fun y hy => ?_⟩
  obtain ⟨⟨-, hsy, -, h1, h2, h3⟩, h4⟩ := hball (by rwa [Real.dist_eq])
  exact ⟨(hsm y hsy).1, h4, h1, h2, h3⟩

/-- **The separatrix.** Opposite exits of two arcs whose first ends are apart are joined through
the saddle by an embedded arc of the critical level. -/
theorem exists_separatrix {w₁ w₂ : ℝ → ℝ × ℝ}
    (h₁ : IsBandArc (boxPush g z₀ e d ε (g z₀)) 0 w₁)
    (h₂ : IsBandArc (boxPush g z₀ e d (-ε) (g z₀)) 0 w₂) {s r : ℝ}
    (hx₁ : IsExit z₀ e d w₁ s i j k) (hx₂ : IsExit z₀ e d w₂ r (-i) (-j) k)
    (hne : ∀ m : ℤ, w₂ (-1) + (0, (m : ℝ)) ≠ w₁ (-1) ∧ w₂ (-1) + (0, (m : ℝ)) ≠ w₁ 1) :
    ∃ Λ, IsBandArc g (g z₀) Λ ∧ Λ (-1) = w₁ (-1) ∧ Λ 1 = w₂ (-1) := by
  have hd := hS.box.pos
  have hi := hx₁.fst
  have hj := hx₁.snd
  obtain ⟨hlev₁, η₁, b₁, hη₁, hb₁, hK₁⟩ := hS.exists_branch_piece h₁ hx₁
  obtain ⟨hlev₂, η₂, b₂, hη₂, hb₂, hK₂⟩ := hS.exists_branch_piece h₂ hx₂
  set S := 2 * (s + 1)
  set R := 2 * (r + 1)
  have hS0 : 0 < S := by linarith [hx₁.time.1, show S = 2 * (s + 1) from rfl]
  have hR0 : 0 < R := by linarith [hx₂.time.1, show R = 2 * (r + 1) from rfl]
  set p₁ : ℝ → ℝ := fun y => S * y + (s + S / 2)
  set p₂ : ℝ → ℝ := fun y => -R * y + (r + R / 2)
  set θ := min (min (η₁ / S) (η₂ / R)) (1 / 4) / 3 with hθdef
  have hθ : 0 < θ := by positivity
  have hθ' : 3 * θ ≤ 1 / 4 := by
    linarith [min_le_right (min (η₁ / S) (η₂ / R)) (1 / 4), hθdef]
  have hθ₁ : 3 * θ * S ≤ η₁ := (le_div_iff₀ hS0).1 (by
    linarith [min_le_left (min (η₁ / S) (η₂ / R)) (1 / 4), min_le_left (η₁ / S) (η₂ / R), hθdef])
  have hθ₂ : 3 * θ * R ≤ η₂ := (le_div_iff₀ hR0).1 (by
    linarith [min_le_left (min (η₁ / S) (η₂ / R)) (1 / 4), min_le_right (η₁ / S) (η₂ / R), hθdef])
  have hnear₁ : ∀ y, |y + 1 / 2| < 3 * θ → |p₁ y - s| < η₁ := fun y hy => by
    rw [show p₁ y - s = S * (y + 1 / 2) by simp only [p₁]; ring, abs_mul, abs_of_pos hS0]
    calc S * |y + 1 / 2| < S * (3 * θ) := mul_lt_mul_of_pos_left hy hS0
      _ ≤ η₁ := by linarith
  have hnear₂ : ∀ y, |y - 1 / 2| < 3 * θ → |p₂ y - r| < η₂ := fun y hy => by
    rw [show p₂ y - r = -(R * (y - 1 / 2)) by simp only [p₂]; ring, abs_neg, abs_mul,
      abs_of_pos hR0]
    calc R * |y - 1 / 2| < R * (3 * θ) := mul_lt_mul_of_pos_left hy hR0
      _ ≤ η₂ := by linarith
  obtain ⟨b, hbW, hbA, hbB⟩ := exists_branch_coord hd hθ hθ' hS0 hR0 (c₁ := p₁) (c₂ := p₂)
    (fun _ => rfl) (fun _ => rfl)
    (fun y hy => (hK₁ _ (hnear₁ y hy)).imp_right fun h => ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun y hy => (hK₂ _ (hnear₂ y hy)).imp_right fun h => ⟨h.1, h.2.1, h.2.2.1⟩)
  set W := Ioo (-(1 / 2) - θ) (1 / 2 + θ)
  set Λ : ℝ → ℝ × ℝ := fun y =>
    if y < -(1 / 2) then w₁ (p₁ y) else if y ≤ 1 / 2 then branchPoint e i j k (b y) else w₂ (p₂ y)
  have hΛ₁ : ∀ y, y < -(1 / 2) → Λ y = w₁ (p₁ y) := fun y hy => if_pos hy
  have hΛ₂ : ∀ y, 1 / 2 < y → Λ y = w₂ (p₂ y) := fun y hy => by
    simp only [Λ, if_neg (show ¬y < -(1 / 2) by linarith), if_neg hy.not_ge]
  have hΛW : ∀ y ∈ W, Λ y = branchPoint e i j k (b y) := by
    intro y hy
    by_cases h : y < -(1 / 2)
    · obtain ⟨-, -, -, -, h5⟩ := hK₁ (p₁ y)
        (hnear₁ y (abs_lt.2 ⟨by linarith [hy.1], by linarith⟩))
      rw [hΛ₁ y h, h5]
      rw [hbA y (by linarith)]
    by_cases h' : y ≤ 1 / 2
    · simp only [Λ, if_neg h, if_pos h']
    · obtain ⟨-, -, -, -, h5⟩ := hK₂ (p₂ y)
        (hnear₂ y (abs_lt.2 ⟨by linarith, by linarith [hy.2]⟩))
      rw [hΛ₂ y (not_le.1 h'), h5, branchPoint_neg]
      rw [hbB y (by linarith)]
  have hWn : ∀ y ∈ W, Λ =ᶠ[𝓝 y] fun x => branchPoint e i j k (b x) := fun y hy =>
    eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) hΛW
  have htri : ∀ y, y < -(1 / 2) ∨ y ∈ W ∨ 1 / 2 < y := fun y => by
    rcases lt_or_ge y (-(1 / 2)) with h | h
    · exact Or.inl h
    · rcases le_or_gt y (1 / 2) with h' | h'
      exacts [Or.inr (Or.inl ⟨by linarith, by linarith⟩), Or.inr (Or.inr h')]
  have hp₁ : ∀ y, -1 ≤ y → y < -(1 / 2) → p₁ y ∈ Ico (-1 : ℝ) s := fun y h h' => by
    simp only [p₁, S, mem_Ico]
    constructor <;> nlinarith [hx₁.time.1]
  have hp₂ : ∀ y, y ≤ 1 → 1 / 2 < y → p₂ y ∈ Ico (-1 : ℝ) r := fun y h h' => by
    simp only [p₂, R, mem_Ico]
    constructor <;> nlinarith [hx₂.time.1]
  have hI₁ : ∀ y, -1 ≤ y → y < -(1 / 2) → p₁ y ∈ Icc (-1 : ℝ) 1 := fun y h h' =>
    ⟨(hp₁ y h h').1, (hp₁ y h h').2.le.trans hx₁.time.2.le⟩
  have hI₂ : ∀ y, y ≤ 1 → 1 / 2 < y → p₂ y ∈ Icc (-1 : ℝ) 1 := fun y h h' =>
    ⟨(hp₂ y h h').1, (hp₂ y h h').2.le.trans hx₂.time.2.le⟩
  have hΛa : Λ (-1) = w₁ (-1) := by
    rw [hΛ₁ _ (by norm_num)]
    exact congrArg w₁ (by simp only [p₁, S]; ring)
  have hΛb : Λ 1 = w₂ (-1) := by
    rw [hΛ₂ _ (by norm_num)]
    exact congrArg w₂ (by simp only [p₂, R]; ring)
  refine ⟨Λ, ⟨contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => ?_, fun y hy => ?_,
    by rw [hΛa]; exact h₁.start, by rw [hΛb]; exact h₂.start, fun y hy => ?_,
    fun y hy x hx m he => ?_⟩, hΛa, hΛb⟩
  · rcases htri y with h | h | h
    · exact ((h₁.smooth.comp (contDiff_affine _ _)).contDiffAt).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds h) hΛ₁)
    · exact (hS.contDiffAt_branchPoint hi hj (hbW y h).1 (hbW y h).2.2.le).congr_of_eventuallyEq
        (hWn y h)
    · exact ((h₂.smooth.comp (contDiff_affine _ _)).contDiffAt).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds h) hΛ₂)
  · rcases htri y with h | h | h
    · rw [hΛ₁ y h]
      exact hlev₁ _ (Ico_subset_Icc_self (hp₁ y hy.1 h))
    · rw [hΛW y h]
      exact (hS.branchPoint_spec hi hj (hbW y h).2.2.le).2.2.2.2.1
    · rw [hΛ₂ y h]
      exact hlev₂ _ (Ico_subset_Icc_self (hp₂ y hy.2 h))
  · rcases htri y with h | h | h
    · rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iio_mem_nhds h) hΛ₁)]
      have := ((h₁.smooth.differentiable (by simp) (p₁ y)).hasDerivAt.scomp y
        (((hasDerivAt_id y).const_mul S).add_const (s + S / 2)))
      rw [show deriv (fun x => w₁ (p₁ x)) y = _ from this.deriv]
      exact smul_ne_zero (by simpa using hS0.ne') (h₁.velocity _ (hI₁ y hy.1 h))
    · rw [(hWn y h).deriv_eq]
      exact hS.deriv_branchPoint_ne hi hj (hbW y h).1 (hbW y h).2.2 (hbW y h).2.1.ne
    · rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds h) hΛ₂)]
      have := ((h₂.smooth.differentiable (by simp) (p₂ y)).hasDerivAt.scomp y
        (((hasDerivAt_id y).const_mul (-R)).add_const (r + R / 2)))
      rw [show deriv (fun x => w₂ (p₂ x)) y = _ from this.deriv]
      exact smul_ne_zero (by simpa using hR0.ne') (h₂.velocity _ (hI₂ y hy.2 h))
  · rcases htri y with h | h | h
    · rw [hΛ₁ y h]
      refine h₁.inside _ ⟨?_, (hp₁ y hy.1.le h).2.trans hx₁.time.2⟩
      simp only [p₁, S]
      nlinarith [hy.1, hx₁.time.1]
    · rw [hΛW y h]
      exact (hS.branchPoint_spec hi hj (hbW y h).2.2.le).2.2.2.2.2
    · rw [hΛ₂ y h]
      refine h₂.inside _ ⟨?_, (hp₂ y hy.2.le h).2.trans hx₂.time.2⟩
      simp only [p₂, R]
      nlinarith [hy.2, hx₂.time.1]
  -- the pieces meet neither each other nor the box
  have hbd : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), |b x| ≤ 2 * d := by
    have hanti : StrictAntiOn b (Icc (-(1 / 2)) (1 / 2)) := strictAntiOn_of_deriv_neg
      (convex_Icc _ _) (fun x hx => ((hbW x ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
        ).continuousAt.continuousWithinAt) fun x hx => by
      rw [interior_Icc] at hx
      exact (hbW x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2.1
    have ha : b (-(1 / 2)) = 2 * d := by
      rw [hbA _ (by linarith), show p₁ (-(1 / 2)) = s by simp only [p₁]; ring, hb₁]
    have hb : b (1 / 2) = -(2 * d) := by
      rw [hbB _ (by linarith), show p₂ (1 / 2) = r by simp only [p₂]; ring, hb₂]
    exact fun x hx => abs_le.2
      ⟨hb ▸ hanti.antitoneOn hx (right_mem_Icc.2 (by norm_num)) hx.2,
        ha ▸ hanti.antitoneOn (left_mem_Icc.2 (by norm_num)) hx hx.1⟩
  have hin : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ m : ℤ, (Λ x + (0, (m : ℝ)) ∈ boxDisc z₀ e (2 * d ^ 2) ↔
      x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    intro x hx m
    rw [show Λ x + (0, (m : ℝ)) ∈ boxDisc z₀ e (2 * d ^ 2) ↔ Λ x ∈ boxDisc z₀ e (2 * d ^ 2) by
      simp [boxDisc, nearest_add_int]]
    rcases lt_or_ge x (-(1 / 2)) with h | h
    · rw [hΛ₁ x h]
      exact iff_of_false (hx₁.before _ (hp₁ x hx.1 h)) fun hm => h.not_ge hm.1
    rcases le_or_gt x (1 / 2) with h' | h'
    · refine iff_of_true ?_ ⟨h, h'⟩
      rw [hΛW x ⟨by linarith, by linarith⟩]
      obtain ⟨ht, -, hn, -⟩ := hS.branchPoint_spec (k := k) hi hj (b := b x)
        ((hbd x ⟨h, h'⟩).trans (by linarith))
      refine ⟨hn ▸ e.map_target ht, ?_⟩
      have hi2 : i ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hi)
      have hj2 : j ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq zero_le_one).1 hj)
      simp only [hn, e.right_inv ht, sqRadius, div_pow, mul_pow, hi2, hj2, one_mul]
      nlinarith [abs_le.1 (hbd x ⟨h, h'⟩)]
    · rw [hΛ₂ x h']
      exact iff_of_false (hx₂.before _ (hp₂ x hx.2 h')) fun hm => h'.not_ge hm.2
  have hcross : ∀ u ∈ Ico (-1 : ℝ) s, ∀ v ∈ Ico (-1 : ℝ) r, ∀ n : ℤ,
      w₁ u ≠ w₂ v + (0, (n : ℝ)) := by
    intro u hu v hv n h
    have hper : ∀ z, boxPush g z₀ e d (-ε) (g z₀) (z + (0, 1)) =
        boxPush g z₀ e d (-ε) (g z₀) z := fun z => by
      have := boxBump_add_int z₀ e d z 1
      simp only [Int.cast_one] at this
      simp only [boxPush, hS.period, this]
    have hx' := hx₂.add_int n
    have hrim : sqRadius (e (nearest z₀ (w₂ r + (0, (n : ℝ))))) = 2 * d ^ 2 := by
      rw [hx'.eq]
      exact (hS.box.corner_spec hx'.fst hx'.snd _).2.2.2
    obtain ⟨hP, hsub⟩ :=
      hS.box.piece_level (h₂.add_int hper n) hx'.time hrim hx'.before ε
    have hmem := h₁.subset_image hS.regular hP hsub ⟨w₁ u, ⟨v, ⟨hv.1, hv.2.le⟩, h.symm⟩,
      mem_image_of_mem w₁ ⟨hu.1, hu.2.le.trans hx₁.time.2.le⟩⟩
      (mem_image_of_mem _ (left_mem_Icc.2 hx₂.time.1.le))
    rcases h₁.eq_or_eq_of_edge hmem (by simpa using h₂.start) with h' | h'
    exacts [(hne n).1 h', (hne n).2 h']
  have hiff : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ↔ y ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    rw [← hin x hx m, ← he, ← hin y hy 0]
    simp [Prod.mk_zero_zero]
  by_cases hyM : y ∈ Icc (-(1 / 2) : ℝ) (1 / 2)
  · have hxM := hiff.2 hyM
    have hyW : y ∈ W := ⟨by linarith [hyM.1], by linarith [hyM.2]⟩
    have hxW : x ∈ W := ⟨by linarith [hxM.1], by linarith [hxM.2]⟩
    rw [hΛW y hyW, hΛW x hxW] at he
    obtain ⟨hty, -, hny, -⟩ := hS.branchPoint_spec (k := k) hi hj (hbW y hyW).2.2.le
    obtain ⟨htx, -, hnx, -⟩ := hS.branchPoint_spec (k := k) hi hj (hbW x hxW).2.2.le
    have h1 := congrArg (nearest z₀) he
    rw [nearest_add_int, hny, hnx] at h1
    have h2 : (i * b y / 2, j * b y / 2) = (i * b x / 2, j * b x / 2) := by
      rw [← e.right_inv hty, h1, e.right_inv htx]
    have hij : i ≠ 0 := fun h => by simp [h] at hi
    have hbxy : b y = b x := mul_left_cancel₀ hij (by linarith [(Prod.mk.inj h2).1])
    have hanti : StrictAntiOn b W := strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun z hz => (hbW z hz).1.continuousAt.continuousWithinAt) fun z hz => by
      rw [interior_Ioo] at hz
      exact (hbW z hz).2.1
    refine ⟨hanti.injOn hyW hxW hbxy, ?_⟩
    have h3 := congrArg Prod.snd he
    simp only [branchPoint, hbxy, Prod.snd_add] at h3
    exact_mod_cast (by linarith : (m : ℝ) = 0)
  · have hxM := mt hiff.1 hyM
    simp only [mem_Icc, not_and_or, not_le] at hyM hxM
    have hinj : ∀ {w : ℝ → ℝ × ℝ} {G : ℝ × ℝ → ℝ} {a₀ a₁ : ℝ}, IsBandArc G 0 w → a₀ ≠ 0 →
        a₀ * y + a₁ ∈ Icc (-1 : ℝ) 1 → a₀ * x + a₁ ∈ Icc (-1 : ℝ) 1 →
        w (a₀ * y + a₁) = w (a₀ * x + a₁) + (0, (m : ℝ)) → y = x ∧ m = 0 :=
      fun hw ha hy' hx' h => (hw.injOn _ hy' _ hx' m h).imp_left fun h =>
        mul_left_cancel₀ ha (add_right_cancel h)
    rcases hyM with h | h <;> rcases hxM with h' | h'
    · rw [hΛ₁ y h, hΛ₁ x h'] at he
      exact hinj h₁ hS0.ne' (hI₁ y hy.1 h) (hI₁ x hx.1 h') he
    · rw [hΛ₁ y h, hΛ₂ x h'] at he
      exact absurd he (hcross _ (hp₁ y hy.1 h) _ (hp₂ x hx.2 h') m)
    · rw [hΛ₂ y h, hΛ₁ x h'] at he
      refine absurd ?_ (hcross _ (hp₁ x hx.1 h') _ (hp₂ y hy.2 h) (-m))
      rw [he]
      simp [add_assoc, Prod.mk_zero_zero]
    · rw [hΛ₂ y h, hΛ₂ x h'] at he
      exact hinj h₂ (neg_ne_zero.2 hR0.ne') (hI₂ y hy.2 h) (hI₂ x hx.2 h') he

end IsPushedSaddle

end Manifold3.SeifertIsotopy.Thin

end
