import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RealisesTransport
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.ChordCurve
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.EllipseTube
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.OffState
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing

/-!
# The three slam-dunks of a Y-graph

The lines left out of the handlebody are bent, off the six curves, to chords in the tubes about
the ellipses. The slam-dunk in each tube makes its chord the image of a finger's profile, and the
fingers are drawn back and slid: surgery on the six curves gives space back by a map of compact
support which fixes the first and third line and carries the second to the slid finger.

## Main definitions

* `Canon.YGraphModel.SendsLines`: surgery on given tubes gives space back and carries the lines
  to given curves.

## Main results

* `Canon.YGraphModel.exists_slamModel`
-/

noncomputable section

open Set Topology Function Complex Filter
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.YGraphModel

open UnknotTube (V)
open BorromeanTubes (squeeze)
open SlamDunk (pairTube shiftMap)

/-! ### The inverse of a rising function -/

/-- A smooth function with positive derivative which is the identity far out has such an
inverse. -/
theorem exists_risingInverse {Y : ℝ → ℝ} (hY : ContDiff ℝ ∞ Y) (hd : ∀ t, 0 < deriv Y t) {M : ℝ}
    (hfar : ∀ t, M ≤ |t| → Y t = t) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ b, Y (τ b) = b) ∧ (∀ b, 0 < deriv τ b) ∧
      (∀ b, M ≤ |b| → τ b = b) := by
  have hm := strictMono_of_deriv_pos hd
  have hsurj : Surjective Y := fun b => by
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc
      (show -(|b| + |M|) ≤ |b| + |M| by linarith [abs_nonneg b, abs_nonneg M])
      hY.continuous.continuousOn (show b ∈ Icc _ _ by
        rw [hfar _ (by
            rw [abs_neg, abs_of_nonneg (by positivity)]; linarith [le_abs_self M, abs_nonneg b]),
          hfar _ (by rw [abs_of_nonneg (by positivity)]; linarith [le_abs_self M, abs_nonneg b])]
        exact ⟨by linarith [neg_abs_le b, abs_nonneg M], by linarith [le_abs_self b, abs_nonneg M]⟩)
    exact ⟨t, ht⟩
  let e : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective Y hm hsurj).toHomeomorph
  have he : ⇑e = Y := rfl
  have hτ : ContDiff ℝ ∞ e.symm := e.contDiff_symm_deriv (f' := deriv Y) (fun t => (hd t).ne')
    (fun t => (hY.differentiable (by simp) t).hasDerivAt) hY
  have hinv : ∀ b, Y (e.symm b) = b := fun b => e.apply_symm_apply b
  refine ⟨e.symm, hτ, hinv, fun b => ?_, fun b hb => ?_⟩
  · have h := ((hY.differentiable (by simp) (e.symm b)).hasDerivAt.comp b
      (hτ.differentiable (by simp) b).hasDerivAt)
    rw [show Y ∘ e.symm = id from funext hinv] at h
    have h1 := h.unique (hasDerivAt_id b)
    by_contra hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (hd (e.symm b)).le (not_lt.1 hle)]
  · apply hm.injective
    rw [hinv, hfar b hb]

/-! ### The plane of an ellipse in its tube -/

/-- The plane outside an ellipse is the imaginary axis of the disc in polar coordinates. -/
theorem ellipseTube_polar (j : Fin 3) {u : ℂ} (hu : u ≠ 0) :
    ellipseTube j (Circle.exp u.arg, (‖u‖ : ℂ) * I) =
      planar j (2 * (ringFactor (u.re ^ 2 + u.im ^ 2) * u.re))
        (u.im * ringFactor (u.re ^ 2 + u.im ^ 2)) := by
  obtain ⟨a, b, c⟩ := ellipseTube_apply j (Circle.exp u.arg, (‖u‖ : ℂ) * I)
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hv : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have hK : ringFactor (u.re ^ 2 + u.im ^ 2) * ‖u‖ =
      1 + discFactor ((‖u‖ : ℂ) * I) * ‖u‖ := by
    rw [hv, ringFactor, discFactor, Real.sqrt_sq hn.le, norm_mul, norm_real, norm_I, mul_one,
      Real.norm_of_nonneg hn.le, add_mul, inv_mul_cancel₀ hn.ne']
  have hre : ‖u‖ * (Circle.exp u.arg : ℂ).re = u.re := by
    rw [Circle.coe_exp, ← re_ofReal_mul, norm_mul_exp_arg_mul_I]
  have him : ‖u‖ * (Circle.exp u.arg : ℂ).im = u.im := by
    rw [Circle.coe_exp, ← im_ofReal_mul, norm_mul_exp_arg_mul_I]
  simp only [discSqueeze_eq, smul_re, smul_im, smul_eq_mul, mul_re, mul_im, ofReal_re, ofReal_im,
    I_re, I_im, mul_zero, mul_one, zero_sub, add_zero, neg_zero, ← hK] at a b c
  ext i
  have key : ∀ j i : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
  rcases key j i with rfl | rfl | rfl
  · rw [a, planar_apply_self]
    linear_combination (2 * ringFactor (u.re ^ 2 + u.im ^ 2)) * hre
  · rw [b, planar_apply_one]
    linear_combination ringFactor (u.re ^ 2 + u.im ^ 2) * him
  · rw [c, planar_apply_two]

/-- The shift of the slam-dunk in the plane of an ellipse. -/
theorem shiftMap_polar (g : ℂ → ℂ) {u : ℂ} (hu : u ≠ 0) :
    shiftMap g (Circle.exp u.arg, (‖u‖ : ℂ) * I) =
      (Circle.exp (g u).arg, (‖g u‖ : ℂ) * I) := by
  have h : exchangeCircles (Circle.exp u.arg, (‖u‖ : ℂ) * I) =
      (Circle.exp (Real.pi / 2), u) := by
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    simp [exchangeCircles, arg_real_mul I hn, arg_I, Circle.coe_exp, norm_mul_exp_arg_mul_I]
  rw [shiftMap, h]
  simp [exchangeCircles, Circle.coe_exp, Complex.exp_mul_I]

/-- A chord in the middle is a point of the tube. -/
theorem chordAt_eq_tube (j : Fin 3) {T : ℝ} (hT : 0 < T) {x t : ℝ} (ht : |t| ≤ T)
    (h : 0 < x ^ 2 + t ^ 2) :
    chordAt j T x t =
      ellipseTube j (Circle.exp (Complex.arg ⟨x, t⟩), (‖(⟨x, t⟩ : ℂ)‖ : ℂ) * I) := by
  obtain ⟨e₁, e₂⟩ := chord_middle hT x ht
  rw [ellipseTube_polar j (fun e => by simp [Complex.ext_iff] at e; simp [e] at h), chordAt, e₁, e₂]

/-- The support of a slam-dunk is low in the plane of its ellipse. -/
theorem abs_ellipseTube_le (j : Fin 3) {R : ℝ} (hR : 0 < R) {q : Circle × ℂ} (hq : ‖q.2‖ ≤ R) :
    |ellipseTube j q (j + 1)| ≤ ringRadius ((R + 2) ^ 2) := by
  have hv : 0 < (R + 2) ^ 2 := by positivity
  have hbound : ‖discSqueeze q.2‖ ≤ 25 / 4 * √((R + 2) ^ 2 / (49 + 576 * (R + 2) ^ 2)) := by
    rw [discSqueeze_eq, norm_smul, Real.norm_of_nonneg (discFactor_pos _).le, discFactor,
      div_mul_eq_mul_div, mul_div_assoc, Real.sqrt_div' _ (by positivity), Real.sqrt_sq
        (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hn := norm_nonneg q.2
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))]
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [mul_self_le_mul_self hn (show ‖q.2‖ ≤ R + 2 by linarith)]
  rw [ringRadius_eq hv, (ellipseTube_apply j q).2.1, abs_mul]
  have h1 : |(q.1 : ℂ).im| ≤ 1 := (abs_im_le_norm _).trans (Circle.norm_coe q.1).le
  have h2 : |1 + (discSqueeze q.2).im| ≤ 1 + ‖discSqueeze q.2‖ :=
    (abs_add_le _ _).trans (by rw [abs_one]; linarith [abs_im_le_norm (discSqueeze q.2)])
  calc |1 + (discSqueeze q.2).im| * |(q.1 : ℂ).im| ≤ (1 + ‖discSqueeze q.2‖) * 1 :=
        mul_le_mul h2 h1 (abs_nonneg _) (by linarith [norm_nonneg (discSqueeze q.2)])
    _ ≤ _ := by linarith

/-- A chord misses the tubes about the other ellipses. -/
theorem IsChordProfile.notMem_ellipseTube {c R T : ℝ} {Ξ : ℝ → ℝ} (hΞ : IsChordProfile c R Ξ)
    (hS : IsChordSize c R T) {j k : Fin 3} (hjk : k ≠ j) (t : ℝ) :
    chord j T Ξ t ∉ range (ellipseTube k) := by
  rintro ⟨⟨z, w⟩, e⟩
  obtain ⟨a₀, a₁, a₂⟩ := ellipseTube_apply k (z, w)
  rw [e] at a₀ a₁ a₂
  simp only at a₀ a₁ a₂
  obtain ⟨hr, hi⟩ := abs_discSqueeze w
  rw [abs_lt] at hr hi
  have hz := Circle.normSq_coe z
  rw [normSq_apply] at hz
  have key : ∀ j k : Fin 3, k ≠ j → k = j + 1 ∨ k = j + 2 := by decide
  rcases key j k hjk with rfl | rfl
  · rw [show j + 1 + 1 = j + 2 by fin_cases j <;> rfl] at a₁
    rw [show j + 1 + 2 = j by fin_cases j <;> rfl] at a₂
    simp only [chord, chordAt, planar_apply_self, planar_apply_one, planar_apply_two] at a₀ a₁ a₂
    rcases chordSide_eq_or (show 0 < T by linarith [hS.two_le, hS.le]) (Ξ t) t (hΞ.sq_pos t) with h
        | h
    · rw [h] at a₂; linarith
    · have him : (z : ℂ).im = 0 := by
        rcases mul_eq_zero.1 a₁.symm with h' | h'
        · linarith
        · exact h'
      rw [him, mul_zero, add_zero] at hz
      rw [a₀, abs_lt] at h
      rcases mul_self_eq_one_iff.1 hz with h' | h' <;> rw [h'] at h <;> linarith [h.1, h.2]
  · rw [show j + 2 + 1 = j by fin_cases j <;> rfl] at a₁
    rw [show j + 2 + 2 = j + 1 by fin_cases j <;> rfl] at a₂
    simp only [chord, chordAt, planar_apply_self, planar_apply_one, planar_apply_two] at a₀ a₁ a₂
    have hre : (z : ℂ).re = 0 := by
      rcases mul_eq_zero.1 a₀.symm with h' | h'
      · linarith
      · exact h'
    rw [hre, mul_zero, zero_add] at hz
    have h := hΞ.one_lt hS t
    rw [a₁, a₂] at h
    rcases mul_self_eq_one_iff.1 hz with h' | h' <;> rw [h'] at h <;> nlinarith

/-! ### The slam-dunk at one ellipse -/

/-- The profile of the image of the chord at `c` under the shift `g`. -/
def shiftProfile (g : ℂ → ℂ) (c t : ℝ) : ℝ := (g ⟨c, t⟩).re

variable {g : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {c R T : ℝ}

theorem isChordProfile_shiftProfile (hS : IsChordSize c R T) (hg : ∀ x, ‖x‖ ≤ 2 → g x = x - 1)
    (hfar : ∀ x, R ≤ ‖x‖ → g x = x) (hbd : ∀ x, |(g x).re - x.re| ≤ 1) :
    IsChordProfile c R (shiftProfile g c) ∧ shiftProfile g c 0 = c - 1 := by
  have h0 : shiftProfile g c 0 = c - 1 := by
    rw [shiftProfile, hg]
    · simp
    · calc ‖(⟨c, 0⟩ : ℂ)‖ ≤ |c| + |(0 : ℝ)| := Complex.norm_le_abs_re_add_abs_im ⟨c, 0⟩
        _ ≤ 2 := by rw [abs_zero, abs_of_pos hS.pos]; linarith [hS.lt_one]
  refine ⟨⟨?_, fun t ht => ?_, fun t => ?_, by rw [h0]; linarith [hS.lt_one]⟩, h0⟩
  · exact reCLM.contDiff.comp (g.contMDiff.contDiff.comp
      (UnknotTube.contDiff_mk contDiff_const contDiff_id))
  · rw [shiftProfile, hfar _ (ht.trans (abs_im_le_norm ⟨c, t⟩))]
  · have h : |shiftProfile g c t - c| ≤ 1 := hbd ⟨c, t⟩
    rw [abs_le] at h ⊢
    constructor <;> linarith [hS.pos, hS.lt_one]

/-- A map which is the slam-dunk in the tube about an ellipse carries the chord to the chord of
the shifted profile. -/
theorem map_chordAt {ψ : V → V} {j : Fin 3} (hS : IsChordSize c R T)
    (hg : ∀ x, ‖x‖ ≤ 2 → g x = x - 1) (him : ∀ x, (g x).im = x.im)
    (hfar : ∀ x, R ≤ ‖x‖ → g x = x) (hbd : ∀ x, |(g x).re - x.re| ≤ 1)
    (hψ : ∀ q, ψ (ellipseTube j q) = ellipseTube j (shiftMap g q))
    (hfix : ∀ p, p ∉ ellipseTube j '' {q | ‖q.2‖ ≤ R} → ψ p = p) (t : ℝ) :
    ψ (chordAt j T c t) = chord j T (shiftProfile g c) t := by
  obtain ⟨hΞ, -⟩ := isChordProfile_shiftProfile hS hg hfar hbd
  have hT : 0 < T := by linarith [hS.two_le, hS.le]
  have hc := hS.pos
  rcases le_or_gt |t| T with ht | ht
  · have hu : (⟨c, t⟩ : ℂ) ≠ 0 := fun e => hc.ne' (congrArg Complex.re e)
    have hgu : g ⟨c, t⟩ = ⟨shiftProfile g c t, t⟩ := Complex.ext rfl (him _)
    rw [chordAt_eq_tube j hT ht (by positivity), hψ, shiftMap_polar g hu, hgu, chord,
      chordAt_eq_tube j hT ht (hΞ.sq_pos t)]
  · rw [chord, hΞ.eq_far t (by linarith [hS.le])]
    refine hfix _ ?_
    rintro ⟨q, hq, e⟩
    have := abs_ellipseTube_le j (by linarith [hS.two_le]) hq
    rw [e, chordAt, planar_apply_one] at this
    linarith [IsChordProfile.clear_far hS ht]

/-! ### Moving the lines -/

/-- Surgery on the tubes `θ` gives space back by a map of compact support about them that carries
the three lines to the curves `F`. -/
def SendsLines (θ : Bool × Fin 3 → Circle × ℂ → V) (F : Fin 3 → ℝ → V) : Prop :=
  ∃ (σ : Bool × Fin 3 → Circle × ℂ → V) (ψ : V → V) (K : Set V),
    IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3) θ σ ψ ∧
      IsCompact K ∧ (∀ p ∉ K, ψ p = p) ∧ (∀ c, range (θ c) ⊆ K) ∧ ∀ j b, ψ (line j b) = F j b

/-- The curves reached may be moved along a line family. -/
theorem SendsLines.move {θ : Bool × Fin 3 → Circle × ℂ → V} {F : ℝ → Fin 3 → ℝ → V}
    {G : Fin 3 → ℝ → V} (hθ : SendsLines θ G) (hF : IsLineFamily F) (e : ∀ j b, G j b = F 0 j b) :
    SendsLines θ (F 1) := by
  obtain ⟨σ, ψ, K, hψ, hK, hfix, hθK, hline⟩ := hθ
  obtain ⟨A, R, hA, -, hAfar⟩ := hF.exists_ambientIsotopy isClosed_empty isOpen_empty subset_rfl
    (fun _ _ _ _ h => absurd h (notMem_empty _))
  refine ⟨_, _, K ∪ Metric.closedBall 0 R, hψ.postcomp_diffeomorph A.endDiffeomorph
    (fun p => A.preservesOrientationAt_toFun 1 p), hK.union (isCompact_closedBall _ _),
    fun p hp => ?_, fun c => (hθK c).trans subset_union_left, fun j b => ?_⟩
  · show A.toFun 1 (ψ p) = p
    rw [hfix p fun h => hp (.inl h)]
    exact hAfar p (le_of_lt (not_le.1 fun h => hp (.inr (mem_closedBall_zero_iff.2 h))))
  · show A.toFun 1 (ψ (line j b)) = F 1 j b
    rw [hline, e, hA]

/-- The lines are bent to chords, off the six curves. -/
theorem exists_bend (hS : IsChordSize c R T) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hY : ∀ b, chordHeight T c (τ b) = b) (hfar : ∀ b, 3 * T ≤ |b| → τ b = b) :
    ∃ (S : Set V) (F : ℝ → Fin 3 → ℝ → V), IsClosed S ∧ yGraphDomainᶜ ⊆ S ∧
      (∀ d, Disjoint S (yGraphComponent d)) ∧ IsLineFamily F ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ j b, F s j b ∈ S) ∧
      (∀ j b, F 0 j b = line j b) ∧ ∀ j b, F 1 j b = chordAt j T c (τ b) := by
  have hc := hS.pos
  have hT : 0 < T := by linarith [hS.two_le, hS.le]
  have hΞ : IsChordProfile c R fun _ => c := isChordProfile_const hc (by linarith [hS.lt_one])
  let a : ℝ → ℝ → ℝ := fun s b => (1 - s) * (7 / 3) + s * chordSide T c (τ b)
  let F : ℝ → Fin 3 → ℝ → V := fun s j b => planar j (a s b) b
  have hline : ∀ j b, F 0 j b = line j b := fun j b => by simp [F, a, line]
  have hfarF : ∀ s, ∀ j b, 3 * T ≤ |b| → F s j b = line j b := fun s j b hb => by
    simp only [F, a, hfar b hb, chordSide_far hT c (show 3 / 2 * T ≤ |b| by linarith), line]
    congr 1
    ring
  -- where the moving points are
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ b, 0 < a s b ∧ 1 < (a s b / 2) ^ 2 + b ^ 2 ∧
      (a s b = 7 / 3 ∨ |b| < 121 / 96) ∧ (b = 0 → 2 < a s b ∧ a s b < 5 / 2) := by
    rintro s ⟨hs₀, hs₁⟩ b
    have hpos := chordSide_pos (T := T) (t := τ b) hc
    have h1 := hΞ.one_lt hS (τ b)
    rw [hY] at h1
    have hmin : min (chordSide T c (τ b)) (7 / 3) ≤ a s b := by
      simp only [a]
      rcases le_total (chordSide T c (τ b)) (7 / 3) with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    have hmin0 : 0 < min (chordSide T c (τ b)) (7 / 3) := lt_min hpos (by norm_num)
    refine ⟨hmin0.trans_le hmin, ?_, ?_, fun hb => ?_⟩
    · rcases min_choice (chordSide T c (τ b)) (7 / 3) with h | h <;> rw [h] at hmin
      · nlinarith [pow_le_pow_left₀ hpos.le hmin 2]
      · nlinarith
    · rcases chordSide_eq_or hT c (τ b) (by positivity) with h | h
      · left; simp only [a, h]; ring
      · right; rwa [hY] at h
    · have ht : τ b = 0 := (chordHeight_eq_zero (T := T) (x := c) (by positivity)).1 (by rw [hY,
        hb])
      obtain ⟨u, -, w⟩ := chord_zero_bounds hT (x := c)
      have := u hc
      have := w hc hS.lt_one
      simp only [a, ht]
      constructor <;> nlinarith
  have hsm : ∀ j, ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 j x.2 := fun j =>
    contDiff_planar j (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul (contDiff_iff_contDiffAt.2 fun x => (contDiffAt_chord (T := T)
        contDiffAt_const (hτ.comp contDiff_snd).contDiffAt (by positivity)).1))) contDiff_snd
  have hfamily : IsLineFamily F :=
    { contDiff := hsm
      eq_line := ⟨3 * T, fun s _ j b hb => hfarF s j b hb⟩
      deriv_ne_zero := fun s _ j b => by
        have hd : DifferentiableAt ℝ (fun b' => a s b') b := by
          have h : ContDiff ℝ ∞ fun b' => a s b' := contDiff_const.add (contDiff_const.mul
            (contDiff_iff_contDiffAt.2 fun x => (contDiffAt_chord (T := T) contDiffAt_const
              hτ.contDiffAt (by positivity)).1))
          exact h.differentiable (by simp) b
        show deriv (fun b' => planar j (a s b') b') b ≠ 0
        rw [(hasDerivAt_planar j hd.hasDerivAt (hasDerivAt_id' b)).deriv]
        exact fun e => one_ne_zero (planar_eq_zero e).2
      injective := fun s hs => by
        rintro ⟨j, b⟩ ⟨k, b'⟩ e
        obtain ⟨rfl, -, rfl⟩ := planar_eq_planar (hpt s hs b).1 (hpt s hs b').1 e
        rfl }
  refine ⟨(⋃ j, (fun x : ℝ × ℝ => F x.1 j x.2) '' (Icc 0 1 ×ˢ Icc (-(3 * T)) (3 * T))) ∪
      yGraphDomainᶜ, F, ?_, subset_union_right, fun d => ?_, hfamily, fun s hs j b => ?_,
    hline, fun j b => by simp [F, a, chordAt, hY]⟩
  · exact (isClosed_iUnion_of_finite fun j =>
      ((isCompact_Icc.prod isCompact_Icc).image (hsm j).continuous).isClosed).union
      isOpen_yGraphDomain.isClosed_compl
  · obtain ⟨b₀, k⟩ := d
    refine disjoint_left.2 fun p hp hpd => ?_
    obtain ⟨j, s, b, hs, rfl⟩ : ∃ j s b, s ∈ Icc (0 : ℝ) 1 ∧ F s j b = p := by
      rcases hp with hp | hp
      · obtain ⟨j, ⟨s, b⟩, ⟨hs, -⟩, e⟩ := mem_iUnion.1 hp
        exact ⟨j, s, b, hs, e⟩
      · obtain ⟨j, b, e⟩ := notMem_yGraphDomain_iff.1 hp
        exact ⟨j, 0, b, left_mem_Icc.2 zero_le_one, (hline j b).trans e⟩
    obtain ⟨ha, hel, hside, hzero⟩ := hpt s hs b
    have key : ∀ j k : Fin 3, k = j ∨ k = j + 1 ∨ k = j + 2 := by decide
    rcases key j k with rfl | rfl | rfl <;> cases b₀ <;> obtain ⟨h₁, h₂⟩ := hpd <;>
      simp only [F] at h₁ h₂ <;>
      simp only [show ∀ i : Fin 3, i + 1 + 1 = i + 2 by decide,
        show ∀ i : Fin 3, i + 1 + 2 = i by decide, show ∀ i : Fin 3, i + 2 + 1 = i by decide,
        show ∀ i : Fin 3, i + 2 + 2 = i + 1 by decide, planar_apply_self, planar_apply_one,
        planar_apply_two] at h₁ h₂
    · nlinarith
    · obtain ⟨u, w⟩ := hzero h₂; nlinarith
    · linarith
    · rcases hside with h | h
      · rw [h] at h₁; nlinarith
      · rw [abs_lt] at h; nlinarith
    · obtain ⟨u, w⟩ := hzero h₂; nlinarith
    · linarith
  · by_cases hb : |b| ≤ 3 * T
    · exact .inl (mem_iUnion.2 ⟨j, (s, b), ⟨hs, abs_le.1 hb⟩, rfl⟩)
    · refine .inr fun hm => ?_
      rw [hfarF s j b (le_of_not_ge hb)] at hm
      exact notMem_yGraphDomain_iff.2 ⟨j, b, rfl⟩ hm

/-- The family from the shifted chords to the fingers. -/
theorem exists_fingerFamily {Ξ : ℝ → ℝ} (hΞ : IsChordProfile c R Ξ) (hΞ₀ : Ξ 0 < 0)
    (hS : IsChordSize c R T) {τ₀ τ₁ : ℝ → ℝ}
    (hτ₀ : ContDiff ℝ ∞ τ₀ ∧ (∀ b, 0 < deriv τ₀ b) ∧ ∀ b, 3 * T ≤ |b| → τ₀ b = b)
    (hτ₁ : ContDiff ℝ ∞ τ₁ ∧ (∀ b, 0 < deriv τ₁ b) ∧ ∀ b, 3 * T ≤ |b| → τ₁ b = b)
    (hY₁ : ∀ b, chordHeight T (fingerProfile c (τ₁ b)) (τ₁ b) = b) :
    ∃ (F : ℝ → Fin 3 → ℝ → V) (G : ℝ → ℝ), IsLineFamily F ∧ IsFinger G ∧
      (∀ j b, F 0 j b = chord j T Ξ (τ₀ b)) ∧ ∀ j b, F 1 j b = planar j (G b) b := by
  have hT : 0 < T := by linarith [hS.two_le, hS.le]
  have hΦ := isChordProfile_fingerProfile hS.pos (by linarith [hS.lt_one]) hS.two_le
  have hΦ0 : fingerProfile c 0 = -c := by
    rw [fingerProfile, bump_eq_one (by norm_num)]; ring
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let prof : ℝ → ℝ → ℝ := fun s t => (1 - σ s) * Ξ t + σ s * fingerProfile c t
  have hprof : ∀ s, IsChordProfile c R (prof s) := fun s =>
    hΞ.combine hΦ (by rw [hΦ0]; nlinarith [hS.pos]) (hσ s)
  have hneg : ∀ s, prof s 0 < 0 := fun s => by
    obtain ⟨h₀, h₁⟩ := hσ s
    simp only [prof, hΦ0]
    rcases eq_or_lt_of_le h₀ with e | e
    · rw [← e]; linarith
    · nlinarith [hS.pos, mul_pos e hS.pos]
  let time : ℝ → ℝ → ℝ := fun s b => (1 - σ s) * τ₀ b + σ s * τ₁ b
  have htime : ∀ s b, 0 < deriv (time s) b := fun s b => by
    obtain ⟨h₀, h₁⟩ := hσ s
    have hd : HasDerivAt (time s) ((1 - σ s) * deriv τ₀ b + σ s * deriv τ₁ b) b :=
      (((hτ₀.1.differentiable (by simp) b).hasDerivAt).const_mul (1 - σ s)).add
        (((hτ₁.1.differentiable (by simp) b).hasDerivAt).const_mul (σ s))
    rw [hd.deriv]
    rcases eq_or_lt_of_le h₀ with e | e
    · rw [← e]; simpa using hτ₀.2.1 b
    · nlinarith [mul_pos e (hτ₁.2.1 b), hτ₀.2.1 b]
  let F : ℝ → Fin 3 → ℝ → V := fun s j b => chord j T (prof s) (time s b)
  have hσs : ContDiff ℝ ∞ fun x : ℝ × ℝ => σ x.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have htime' : ContDiff ℝ ∞ fun x : ℝ × ℝ => time x.1 x.2 :=
    ((contDiff_const.sub hσs).mul (hτ₀.1.comp contDiff_snd)).add
      (hσs.mul (hτ₁.1.comp contDiff_snd))
  have hprof' : ContDiff ℝ ∞ fun x : ℝ × ℝ => prof x.1 (time x.1 x.2) :=
    ((contDiff_const.sub hσs).mul (hΞ.contDiff.comp htime')).add
      (hσs.mul (hΦ.contDiff.comp htime'))
  have hpos : ∀ x : ℝ × ℝ, 0 < prof x.1 (time x.1 x.2) ^ 2 + time x.1 x.2 ^ 2 := fun x =>
    (hprof x.1).sq_pos _
  have hfarF : ∀ s j b, 3 * T ≤ |b| → F s j b = line j b := fun s j b hb => by
    have hb' : time s b = b := by simp only [time, hτ₀.2.2 b hb, hτ₁.2.2 b hb]; ring
    simp only [F, hb', chord, chordAt, chordSide_far hT _ (show 3 / 2 * T ≤ |b| by linarith),
      chordHeight_far hT _ hb, line]
  refine ⟨F, fun b => chordSide T (fingerProfile c (τ₁ b)) (τ₁ b), ⟨fun j => ?_,
    ⟨3 * T, fun s _ j b hb => hfarF s j b hb⟩, fun s _ j b => ?_, fun s _ => ?_⟩,
    ⟨?_, ⟨3 * T, fun b hb => ?_⟩, ?_, fun b hb => ?_⟩, fun j b => ?_, fun j b => ?_⟩
  · exact contDiff_planar j
      (contDiff_iff_contDiffAt.2 fun x =>
        (contDiffAt_chord hprof'.contDiffAt htime'.contDiffAt (hpos x)).1)
      (contDiff_iff_contDiffAt.2 fun x =>
        (contDiffAt_chord hprof'.contDiffAt htime'.contDiffAt (hpos x)).2)
  · have hd : DifferentiableAt ℝ (time s) b := differentiableAt_of_deriv_ne_zero (htime s b).ne'
    show deriv (chord j T (prof s) ∘ time s) b ≠ 0
    rw [((((hprof s).contDiff_chord j).differentiable (by simp) _).hasDerivAt.scomp b
      hd.hasDerivAt).deriv]
    exact smul_ne_zero (htime s b).ne' ((hprof s).deriv_chord_ne_zero hS j _)
  · refine injective_of_succ (C := F s)
      (fun j => ((hprof s).injective_chord hS j).comp
        (strictMono_of_deriv_pos (htime s)).injective) fun j b b' e => ?_
    simp only [F, chord, chordAt] at e
    obtain ⟨h0, h1, h2⟩ := planar_eq_succ e
    have ht : time s b' = 0 := (chordHeight_eq_zero ((hprof s).sq_pos _)).1 h2
    rw [ht] at h1
    have hlt := (chord_zero_bounds hT (x := prof s 0)).2.1 (hneg s)
    rcases chordSide_eq_or hT _ (time s b) ((hprof s).sq_pos _) with h | h
    · rw [h] at h0; norm_num at h0
    · rw [h1, abs_lt] at h; linarith
  · exact contDiff_iff_contDiffAt.2 fun b =>
      (contDiffAt_chord (hΦ.contDiff.comp hτ₁.1).contDiffAt hτ₁.1.contDiffAt (hΦ.sq_pos _)).1
  · rw [hτ₁.2.2 b hb]
    exact chordSide_far hT _ (by linarith)
  · have ht : τ₁ 0 = 0 := (chordHeight_eq_zero (hΦ.sq_pos _)).1 (hY₁ 0)
    rw [ht]
    exact (chord_zero_bounds hT).2.1 (by rw [hΦ0]; linarith [hS.pos])
  · rcases chordSide_eq_or hT _ (τ₁ b) (hΦ.sq_pos _) with h | h
    · rw [h]; norm_num
    · rw [hY₁] at h; linarith
  · simp [F, prof, time, σ, Real.smoothTransition.zero]
  · simp [F, prof, time, σ, Real.smoothTransition.one, chord, chordAt, hY₁]

/-- The three slam-dunks together. -/
theorem exists_slams (hS : IsChordSize c R T) (hg : ∀ x, ‖x‖ ≤ 2 → g x = x - 1)
    (him : ∀ x, (g x).im = x.im) (hfar : ∀ x, R ≤ ‖x‖ → g x = x)
    (hbd : ∀ x, |(g x).re - x.re| ≤ 1) :
    ∃ (σ : Bool × Fin 3 → Circle × ℂ → V) (ψ : V → V) (K : Set V),
      IsFramedSurgeryGluing (standardOrientation 3) (standardOrientation 3)
        (fun d : Bool × Fin 3 => ellipseTube d.2 ∘ pairTube d.1) σ ψ ∧
      IsCompact K ∧ (∀ p ∉ K, ψ p = p) ∧ (∀ d : Bool × Fin 3, range (ellipseTube d.2 ∘ pairTube
          d.1) ⊆ K) ∧
      ∀ j t, ψ (chordAt j T c t) = chord j T (shiftProfile g c) t := by
  choose ψ hψ hΦψ hfix using fun j =>
    SlamDunk.exists_isFramedSurgeryGluing_shiftMap (isOrientedTube_ellipseTube j) hS.two_le hg hfar
  set K : Fin 3 → Set V := fun j => ellipseTube j '' {q | ‖q.2‖ ≤ R} with hKdef
  have hK : ∀ j, IsCompact (K j) := fun j => by
    have : {q : Circle × ℂ | ‖q.2‖ ≤ R} = univ ×ˢ Metric.closedBall (0 : ℂ) R := by ext q; simp
    exact (this ▸ isCompact_univ.prod (isCompact_closedBall _ _)).image
      (isOrientedTube_ellipseTube j).isOpenEmbedding.continuous
  have hτK : ∀ j b, range (ellipseTube j ∘ pairTube b) ⊆ K j := fun j b => by
    rintro _ ⟨q, rfl⟩
    exact ⟨pairTube b q, (SlamDunk.pairTube_props.2.2.2 b q).trans hS.two_le, rfl⟩
  have hoff : ∀ {i k : Fin 3}, i ≠ k → ∀ q, ellipseTube k q ∉ K i := fun h q hm =>
    disjoint_left.1 (disjoint_ellipseTube h) (image_subset_range _ _ hm) (mem_range_self q)
  have hd : ∀ {i k : Fin 3}, i ≠ k → ∀ a b,
      Disjoint (range (ellipseTube i ∘ pairTube a)) (range (ellipseTube k ∘ pairTube b)) :=
    fun h a b => (disjoint_ellipseTube h).mono (range_comp_subset_range _ _)
      (range_comp_subset_range _ _)
  obtain ⟨σ₀₁, h₀₁⟩ := (hψ 0).combine_of_fixed (hψ 1) (hd (by decide))
    fun b q => hfix 0 _ (hoff (by decide) _)
  obtain ⟨σ, h⟩ := h₀₁.combine_of_fixed (hψ 2)
    (fun a b => match a with
      | .inl a => hd (by decide) a b
      | .inr a => hd (by decide) a b)
    fun b q => by
      simp only [comp_apply]
      rw [hfix 0 _ (hoff (by decide) _), hfix 1 _ (hoff (by decide) _)]
  let e : Bool × Fin 3 ≃ (Bool ⊕ Bool) ⊕ Bool :=
    { toFun := fun d => ![Sum.inl (.inl d.1), Sum.inl (.inr d.1), Sum.inr d.1] d.2
      invFun := fun x => x.elim (fun y => y.elim (fun b => (b, 0)) fun b => (b, 1)) fun b => (b, 2)
      left_inv := fun ⟨b, j⟩ => by fin_cases j <;> rfl
      right_inv := fun x => by rcases x with (b | b) | b <;> rfl }
  have he : (fun d : Bool × Fin 3 => ellipseTube d.2 ∘ pairTube d.1) =
      Sum.elim (Sum.elim (fun b => ellipseTube 0 ∘ pairTube b) fun b => ellipseTube 1 ∘ pairTube b)
        (fun b => ellipseTube 2 ∘ pairTube b) ∘ e := by
    funext ⟨b, j⟩
    fin_cases j <;> rfl
  refine ⟨σ ∘ e, ψ 2 ∘ ψ 1 ∘ ψ 0, ⋃ j, K j, he ▸ h.reindex e, isCompact_iUnion hK,
    fun p hp => ?_, fun d => (hτK d.2 d.1).trans (subset_iUnion K d.2), fun j t => ?_⟩
  · simp only [mem_iUnion, not_exists] at hp
    simp only [comp_apply, hfix 0 p (hp 0), hfix 1 p (hp 1), hfix 2 p (hp 2)]
  · have hΞ := (isChordProfile_shiftProfile hS hg hfar hbd).1
    have hC : IsChordProfile c R fun _ => c :=
      isChordProfile_const hS.pos (by linarith [hS.lt_one])
    have f₀ : ∀ i, i ≠ j → ψ i (chordAt j T c t) = chordAt j T c t := fun i hi =>
      hfix i _ fun hm => hC.notMem_ellipseTube hS hi t (image_subset_range _ _ hm)
    have f₁ : ∀ i, i ≠ j →
        ψ i (chord j T (shiftProfile g c) t) = chord j T (shiftProfile g c) t := fun i hi =>
      hfix i _ fun hm => hΞ.notMem_ellipseTube hS hi t (image_subset_range _ _ hm)
    have hm := map_chordAt hS hg him hfar hbd (hΦψ j) (hfix j) t
    have key : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases key j with rfl | rfl | rfl
    · show ψ 2 (ψ 1 (ψ 0 _)) = _
      rw [hm, f₁ 1 (by decide), f₁ 2 (by decide)]
    · show ψ 2 (ψ 1 (ψ 0 _)) = _
      rw [f₀ 0 (by decide), hm, f₁ 2 (by decide)]
    · show ψ 2 (ψ 1 (ψ 0 _)) = _
      rw [f₀ 0 (by decide), f₀ 1 (by decide), hm]

/-- Surgery on the six curves gives space back by a map of compact support that fixes the first
and the third line and carries the second to the slid finger. -/
theorem exists_slamModel : ∃ θ : Bool × Fin 3 → Circle × ℂ → V, IsStandardYGraphTubes θ ∧
    (∃ C, IsCompact C ∧ C ⊆ yGraphDomain ∧ ∀ d, range (θ d) ⊆ C) ∧
    SendsLines θ ![line 0, finalCurve, line 2] := by
  obtain ⟨g, R, hR, hg, him, hfar, hbd⟩ := SlamDunk.exists_discShift
  obtain ⟨c, T, hS, hder⟩ := exists_chordSize hR
  have hT : 0 < T := by linarith [hS.two_le, hS.le]
  have hc := hS.pos
  -- the two changes of parameter
  obtain ⟨τ₀, hτ₀, hY₀, hτ₀d, hτ₀far⟩ := exists_risingInverse (Y := chordHeight T c)
    (contDiff_iff_contDiffAt.2 fun t =>
      (contDiffAt_chord contDiffAt_const contDiffAt_id (by positivity)).2)
    (fun t => deriv_chordHeight_pos (by linarith [hS.two_le, hS.le]) (by positivity))
    (fun t ht => chordHeight_far hT c ht)
  have hΦ := isChordProfile_fingerProfile hc (by linarith [hS.lt_one]) hS.two_le
  obtain ⟨τ₁, hτ₁, hY₁, hτ₁d, hτ₁far⟩ := exists_risingInverse
    (Y := fun t => chordHeight T (fingerProfile c t) t)
    (contDiff_iff_contDiffAt.2 fun t =>
      (contDiffAt_chord hΦ.contDiff.contDiffAt contDiffAt_id (hΦ.sq_pos t)).2)
    hder (fun t ht => chordHeight_far hT _ ht)
  -- the tubes, inside a compact part of the handlebody off the bending
  obtain ⟨S, F, hSc, hSd, hSdisj, hF, hFS, hF₀, hF₁⟩ := exists_bend hS hτ₀ hY₀ hτ₀far
  obtain ⟨σ, ψ, K, hψ, hK, hfix, hτK, hchord⟩ := exists_slams hS hg him hfar hbd
  have hcores : IsCompact (⋃ d : Bool × Fin 3, yGraphComponent d) :=
    isCompact_iUnion fun d => coreCircle_slamTube d.2 d.1 ▸ isCompact_range
      ((hψ.link.tube d).isOpenEmbedding.continuous.comp (by fun_prop))
  obtain ⟨C, hC, hcC, hCS⟩ := exists_compact_between hcores hSc.isOpen_compl
    (iUnion_subset fun d => subset_compl_iff_disjoint_left.2 (hSdisj d))
  obtain ⟨ε, hε, hlS, hεC, hεc⟩ := hψ.link.exists_squeeze (W := fun _ => interior C)
    (fun _ => isOpen_interior) fun d => by
      rw [show coreCircle (ellipseTube d.2 ∘ pairTube d.1) = yGraphComponent d from
        coreCircle_slamTube d.2 d.1]
      exact (subset_iUnion yGraphComponent d).trans hcC
  set θ : Bool × Fin 3 → Circle × ℂ → V := fun d =>
    (ellipseTube d.2 ∘ pairTube d.1) ∘ fun q => (q.1, squeeze (ε d) q.2) with hθ
  have hθC : ∀ d, range (θ d) ⊆ C := fun d => (hεC d).trans interior_subset
  have hCdom : C ⊆ yGraphDomain := fun p hp => by
    by_contra h
    exact hCS hp (hSd h)
  have hseif : ∀ d, IsSeifertFramedTube (standardOrientation 3) (yGraphComponent d) (θ d) := by
    rintro ⟨b, j⟩
    have hcore : coreCircle (θ (b, j)) = yGraphComponent (b, j) :=
      (hεc (b, j)).trans (coreCircle_slamTube j b)
    have ht := hlS.tube (b, j)
    cases b
    · exact isSeifertFramedTube_ellipse j (hε _) ht
    · rw [← hcore]
      refine isSeifertFramedTube_of_plane ht (j + 1) (fun p hp => ?_) fun z => ?_
      · exact (hcore ▸ hp).2
      · show ellipseTube j (pairTube true (z, squeeze (ε (true, j)) 1)) (j + 1) = 0
        rw [← ofReal_one, squeeze_ofReal]
        exact ellipseTube_meridian j z _
  refine ⟨θ, ⟨fun d => ⟨hseif d, (hθC d).trans hCdom⟩, hlS.disjoint⟩, ⟨C, hC, hCdom, hθC⟩, ?_⟩
  -- bend, slam
  obtain ⟨A, RA, hA, hAfix, hAfar⟩ := hF.exists_ambientIsotopy hC.isClosed hSc.isOpen_compl hCS
    fun s hs j b h => absurd (hFS s hs j b) h
  set D := A.endDiffeomorph
  have hDθ : ∀ d, (fun q => D.symm (θ d q)) = θ d := fun d => funext fun q =>
    D.injective ((D.apply_symm_apply _).trans (hAfix _ (hθC d (mem_range_self q))).symm)
  have hDor : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) D.symm :=
    fun p => by
      have h := PreservesOrientationAt.of_comp_right (f := D) (g := D.symm)
        (o := standardOrientation 3) (o' := standardOrientation 3) (o'' := standardOrientation 3)
        (A.preservesOrientationAt_toFun 1 (D.symm p))
        ((preservesOrientationAt_id _).congr
          (Filter.Eventually.of_forall fun q => D.symm_apply_apply q))
        (D.symm.contMDiff.mdifferentiable (by simp) _)
        (D.contMDiff.mdifferentiable (by simp) _)
      rwa [D.apply_symm_apply] at h
  have hgl := ((hψ.comp_squeeze hε hlS).comp_diffeomorph D.symm hDor)
  rw [show (fun d => D.symm ∘ θ d) = θ from funext hDθ] at hgl
  have hfirst : SendsLines θ fun j b => chord j T (shiftProfile g c) (τ₀ b) := by
    refine ⟨_, _, K ∪ Metric.closedBall 0 RA, hgl, hK.union (isCompact_closedBall _ _),
      fun p hp => ?_, fun d => ?_, fun j b => ?_⟩
    · show ψ (A.toFun 1 p) = p
      rw [hAfar p (le_of_lt (not_le.1 fun h => hp (.inr (mem_closedBall_zero_iff.2 h))))]
      exact hfix p fun h => hp (.inl h)
    · exact (range_comp_subset_range _ _).trans ((hτK d).trans subset_union_left)
    · show ψ (A.toFun 1 (line j b)) = _
      rw [← hF₀, hA, hF₁, hchord]
  -- to the fingers, which are drawn back and slid
  obtain ⟨hΞ, hΞ₀⟩ := isChordProfile_shiftProfile hS hg hfar hbd
  obtain ⟨F₁, G, hF₁', hG, hG₀, hG₁⟩ := exists_fingerFamily hΞ
    (by rw [hΞ₀]; linarith [hS.lt_one]) hS ⟨hτ₀, hτ₀d, hτ₀far⟩ ⟨hτ₁, hτ₁d, hτ₁far⟩ hY₁
  have h₁ := hfirst.move hF₁' fun j b => (hG₀ j b).symm
  have h₂ := h₁.move (isLineFamily_fingers (G := fun _ => G) (G' := fun _ => standardFinger)
    (fun _ => hG) fun _ => isFinger_standardFinger) fun j b => by simp [hG₁, fingers]
  have h₃ := h₂.move isLineFamily_retractThird fun j b => by
    simp [retractThird_zero, fingers]
  have h₄ := h₃.move isLineFamily_retractFirst fun j b => by rw [retractFirst_zero]
  exact h₄.move isLineFamily_slide fun j b => by rw [slide_zero]

end Canon.YGraphModel
