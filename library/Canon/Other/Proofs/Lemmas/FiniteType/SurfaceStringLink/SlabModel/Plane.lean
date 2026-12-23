import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Canon.Other.Proofs.Lemmas.Analysis.RadialScale

/-!
# Squeezing a plane with holes under humps and out of discs

The plane without the points `n + j + 1`, `j < h`, of the first axis is embedded into itself so
that the image avoids the closed discs of radius `1 / 8` round those points and lies below the
height `1 / 128` outside the columns of half width `1 / 3` over them. Points away from the discs
that lie low, or in the middle of a column below height `1`, are fixed. With a point the image
holds the points away from the discs that lie no higher over the same or a more central point of
the line, and those of a disc of radius `1 / 6` that are farther from its centre.

## Main results

* `Canon.SlabModel.exists_planeSqueeze`
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Real

namespace Canon.SlabModel

/-- The centre of the hole `j`. -/
def holeCentre (n : ℕ) {h : ℕ} (j : Fin h) : ℂ := (((n + j : ℕ) : ℝ) + 1 : ℝ)

lemma holeCentre_im (n : ℕ) {h : ℕ} (j : Fin h) : (holeCentre n j).im = 0 := Complex.ofReal_im _

lemma holeCentre_re (n : ℕ) {h : ℕ} (j : Fin h) : (holeCentre n j).re = ((n + j : ℕ) : ℝ) + 1 :=
  Complex.ofReal_re _

/-- Different holes are at least one apart. -/
lemma one_le_abs_holeCentre_sub (n : ℕ) {h : ℕ} {i j : Fin h} (hij : i ≠ j) :
    1 ≤ |(holeCentre n i).re - (holeCentre n j).re| := by
  have h' : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| :=
    Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast Fin.val_ne_of_ne hij))
  rw [holeCentre_re, holeCentre_re]
  push_cast
  rw [show ((n : ℝ) + (i : ℕ) + 1) - ((n : ℝ) + (j : ℕ) + 1) =
    ((((i : ℕ) : ℤ) - (j : ℕ) : ℤ) : ℝ) by push_cast; ring, ← Int.cast_abs]
  exact_mod_cast h'

/-- A point of the line is over at most one column. -/
lemma eq_of_abs_sub_holeCentre_lt (n : ℕ) {h : ℕ} {i j : Fin h} {y : ℝ}
    (hi : |y - (holeCentre n i).re| < 1 / 3) (hj : |y - (holeCentre n j).re| < 1 / 3) : i = j := by
  by_contra hij
  have := one_le_abs_holeCentre_sub n hij
  have h2 := abs_sub_le (holeCentre n i).re y (holeCentre n j).re
  rw [abs_sub_comm (holeCentre n i).re y] at h2
  linarith

/-- Different holes are at least one apart. -/
lemma one_le_norm_holeCentre_sub (n : ℕ) {h : ℕ} {i j : Fin h} (hij : i ≠ j) :
    1 ≤ ‖holeCentre n i - holeCentre n j‖ :=
  (one_le_abs_holeCentre_sub n hij).trans
    (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _)

/-- The plane without the holes. -/
def holeDomain (n h : ℕ) : Set ℂ := {z | ∀ j : Fin h, z ≠ holeCentre n j}

lemma isOpen_holeDomain (n h : ℕ) : IsOpen (holeDomain n h) := by
  simp only [holeDomain, ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_ne

/-- The hump over each hole. -/
private def hump (n h : ℕ) (x : ℝ) : ℝ :=
  1 / 128 + 2 * ∑ j : Fin h, smoothTransition (24 * (1 / 9 - (x - (holeCentre n j).re) ^ 2))

private lemma contDiff_hump (n h : ℕ) : ContDiff ℝ ∞ (hump n h) :=
  contDiff_const.add (contDiff_const.mul (ContDiff.sum fun _ _ => smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)))))

private lemma hump_ge (n h : ℕ) (x : ℝ) : 1 / 128 ≤ hump n h x := by
  have := Finset.sum_nonneg fun (j : Fin h) (_hj : j ∈ Finset.univ) =>
    smoothTransition.nonneg (24 * (1 / 9 - (x - (holeCentre n j).re) ^ 2))
  unfold hump
  linarith

private lemma two_le_hump (n : ℕ) {h : ℕ} (j : Fin h) {x : ℝ}
    (hx : |x - (holeCentre n j).re| ≤ 1 / 4) : 2 ≤ hump n h x := by
  have h1 : smoothTransition (24 * (1 / 9 - (x - (holeCentre n j).re) ^ 2)) = 1 :=
    smoothTransition.one_of_one_le (by
      nlinarith [sq_abs (x - (holeCentre n j).re), abs_nonneg (x - (holeCentre n j).re)])
  have := Finset.single_le_sum (f := fun i : Fin h =>
    smoothTransition (24 * (1 / 9 - (x - (holeCentre n i).re) ^ 2)))
    (fun i _ => smoothTransition.nonneg _) (Finset.mem_univ j)
  simp only [h1] at this
  unfold hump
  linarith

private lemma hump_eq (n h : ℕ) {x : ℝ}
    (hx : ∀ j : Fin h, 1 / 3 ≤ |x - (holeCentre n j).re|) : hump n h x = 1 / 128 := by
  have : ∀ j : Fin h, smoothTransition (24 * (1 / 9 - (x - (holeCentre n j).re) ^ 2)) = 0 :=
    fun j => smoothTransition.zero_of_nonpos (by
      nlinarith [hx j, sq_abs (x - (holeCentre n j).re)])
  simp only [hump, this, Finset.sum_const_zero, mul_zero, add_zero]

private lemma hump_le_of_abs_le (n : ℕ) {h : ℕ} (j : Fin h) {x x' : ℝ}
    (h1 : |x' - (holeCentre n j).re| ≤ |x - (holeCentre n j).re|)
    (h2 : |x - (holeCentre n j).re| ≤ 2 / 3) : hump n h x ≤ hump n h x' := by
  have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin h)))
    (f := fun i => smoothTransition (24 * (1 / 9 - (x - (holeCentre n i).re) ^ 2)))
    (g := fun i => smoothTransition (24 * (1 / 9 - (x' - (holeCentre n i).re) ^ 2))) fun i _ => by
      by_cases hij : i = j
      · subst hij
        refine smoothTransition.monotone ?_
        nlinarith [sq_abs (x - (holeCentre n i).re), sq_abs (x' - (holeCentre n i).re),
          mul_le_mul h1 h1 (abs_nonneg _) (abs_nonneg _)]
      · have h3 := one_le_abs_holeCentre_sub n hij
        have h4 := abs_sub_le (holeCentre n i).re x (holeCentre n j).re
        rw [abs_sub_comm (holeCentre n i).re x] at h4
        rw [smoothTransition.zero_of_nonpos (by
          nlinarith [sq_abs (x - (holeCentre n i).re), abs_nonneg (x - (holeCentre n i).re)])]
        exact smoothTransition.nonneg _
  unfold hump
  linarith

/-- An embedding of the plane without the holes into itself below the humps and off the discs
round the holes. -/
structure PlaneSqueeze (n h : ℕ) where
  /-- The embedding. -/
  toFun : ℂ → ℂ
  smooth : ContDiffOn ℝ ∞ toFun (holeDomain n h)
  injOn : InjOn toFun (holeDomain n h)
  differential_injective : ∀ z ∈ holeDomain n h, Function.Injective (fderiv ℝ toFun z)
  lt_dist : ∀ z ∈ holeDomain n h, ∀ j : Fin h, 1 / 8 < ‖toFun z - holeCentre n j‖
  exists_column : ∀ z ∈ holeDomain n h, 1 / 128 ≤ (toFun z).im →
    ∃ j : Fin h, |(toFun z).re - (holeCentre n j).re| < 1 / 3
  eq_self : ∀ z : ℂ, (∀ j : Fin h, 1 / 6 ≤ ‖z - holeCentre n j‖) →
    (z.im ≤ 1 / 256 ∨ ∃ j : Fin h, |z.re - (holeCentre n j).re| ≤ 1 / 4 ∧ z.im ≤ 1) →
    toFun z = z
  /-- The image holds the lower and more central points away from the discs. -/
  mem_image_of_le : ∀ z ∈ toFun '' holeDomain n h, ∀ z' : ℂ,
    (∀ j : Fin h, 1 / 6 ≤ ‖z' - holeCentre n j‖) → z'.im ≤ z.im →
    (z'.re = z.re ∨ ∃ j : Fin h, |z'.re - (holeCentre n j).re| ≤ |z.re - (holeCentre n j).re| ∧
      |z.re - (holeCentre n j).re| ≤ 2 / 3) →
    z' ∈ toFun '' holeDomain n h
  /-- Near a hole the image holds the points farther from it. -/
  mem_image_of_dist_le : ∀ z ∈ toFun '' holeDomain n h, ∀ (j : Fin h) (z' : ℂ),
    ‖z - holeCentre n j‖ ≤ ‖z' - holeCentre n j‖ → ‖z' - holeCentre n j‖ < 1 / 6 →
    z' ∈ toFun '' holeDomain n h

/-- The plane without the holes squeezes below the humps and off the discs round the holes. -/
theorem exists_planeSqueeze (n h : ℕ) : Nonempty (PlaneSqueeze n h) := by
  obtain ⟨f, hf, hfd, hff, hfb⟩ := exists_bounded_squeeze (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨k, hk, hkd, hkf, hkb⟩ :=
    exists_bounded_squeeze (show (-(1 / 6) : ℝ) < -(1 / 8) by norm_num)
  let G : ℝ → ℝ := fun r => -k (-r)
  have hG : ContDiff ℝ ∞ G := (hk.comp contDiff_neg).neg
  have hGd : ∀ r, 0 < deriv G r := fun r => by
    have h : HasDerivAt G (-(deriv k (-r) * -1)) r :=
      ((hk.differentiable (by simp) (-r)).hasDerivAt.comp r (hasDerivAt_neg r)).neg
    rw [h.deriv]; linarith [hkd (-r)]
  have hGm : StrictMono G := strictMono_of_deriv_pos hGd
  have hGb : ∀ r, 1 / 8 < G r := fun r => by simp only [G]; linarith [hkb (-r)]
  have hGf : ∀ r, 1 / 6 ≤ r → G r = r := fun r hr => by
    simp only [G, hkf (-r) (by linarith), neg_neg]
  have hGp : ∀ r, 0 < r → 0 < G r := fun r _ => lt_trans (by norm_num) (hGb r)
  let c : Fin h → ℂ := holeCentre n
  -- the radial expansion at the holes
  let R : ℂ → ℂ := fun z => z + ∑ j, (rescaleRadius G (z - c j) - (z - c j))
  have hfar : ∀ (j : Fin h) (z : ℂ), 1 / 6 ≤ ‖z - c j‖ →
      rescaleRadius G (z - c j) - (z - c j) = 0 := fun j z hz => by
    rw [rescaleRadius_eq_self (hGf _ hz), sub_self]
  have hoth : ∀ {i j : Fin h}, j ≠ i → ∀ z : ℂ, ‖z - c i‖ ≤ 5 / 6 → 1 / 6 ≤ ‖z - c j‖ := by
    intro i j hij z hz
    have h1 : 1 ≤ ‖c i - c j‖ := one_le_norm_holeCentre_sub n hij.symm
    have : c i - c j = (z - c j) - (z - c i) := by ring
    rw [this] at h1
    linarith [norm_sub_le (z - c j) (z - c i)]
  have hone : ∀ (i : Fin h) (z : ℂ), ‖z - c i‖ ≤ 5 / 6 →
      R z = c i + rescaleRadius G (z - c i) := fun i z hz => by
    simp only [R]
    rw [Finset.sum_eq_single i (fun j _ hj => hfar j z (hoth hj z hz))
      (fun h => absurd (Finset.mem_univ i) h)]
    ring
  have hid : ∀ z : ℂ, (∀ j, 1 / 6 ≤ ‖z - c j‖) → R z = z := fun z hz => by
    simp only [R]
    rw [Finset.sum_eq_zero fun j _ => hfar j z (hz j), add_zero]
  have hmove : ∀ z ∈ holeDomain n h, (∀ j, 1 / 6 ≤ ‖z - c j‖) ∨
      ∃ i, ‖z - c i‖ < 1 / 6 ∧ ‖R z - c i‖ = G ‖z - c i‖ ∧ ‖R z - c i‖ < 1 / 6 := by
    intro z hz
    by_cases hd : ∀ j, 1 / 6 ≤ ‖z - c j‖
    · exact Or.inl hd
    obtain ⟨i, hi⟩ := not_forall.1 hd
    rw [not_le] at hi
    have e : ‖R z - c i‖ = G ‖z - c i‖ := by
      rw [hone i z (by linarith), add_sub_cancel_left, norm_rescaleRadius (sub_ne_zero.2 (hz i))
        (hGp _ (norm_pos_iff.2 (sub_ne_zero.2 (hz i)))).le]
    exact Or.inr ⟨i, hi, e, by rw [e, ← hGf (1 / 6) le_rfl]; exact hGm hi⟩
  have hRs : ∀ z ∈ holeDomain n h, ContDiffAt ℝ ∞ R z := fun z hz =>
    contDiffAt_id.add (ContDiffAt.sum fun j _ =>
      ((contDiffAt_rescaleRadius hG (sub_ne_zero.2 (hz j))).comp z
        (contDiffAt_id.sub contDiffAt_const)).sub (contDiffAt_id.sub contDiffAt_const))
  have hRi : InjOn R (holeDomain n h) := by
    intro a ha b hb hab
    rcases hmove a ha with h1 | ⟨i, h1, e1, l1⟩ <;> rcases hmove b hb with h2 | ⟨j, h2, e2, l2⟩
    · rwa [hid a h1, hid b h2] at hab
    · rw [hid a h1] at hab; exact absurd (hab ▸ l2) (h1 j).not_gt
    · rw [hid b h2] at hab; exact absurd (hab ▸ l1) (h2 i).not_gt
    · obtain rfl : i = j := by
        by_contra hij
        linarith [hoth (Ne.symm hij) (R a) (by linarith), hab ▸ l2]
      rw [hone i a (by linarith), hone i b (by linarith)] at hab
      have := injOn_rescaleRadius hGm hGp (sub_ne_zero.2 (ha i)) (sub_ne_zero.2 (hb i))
        (add_left_cancel hab)
      linear_combination this
  have hRd : ∀ z ∈ holeDomain n h, Function.Injective (fderiv ℝ R z) := by
    intro z hz
    by_cases hd : ∃ i, ‖z - c i‖ < 5 / 6
    · obtain ⟨i, hi⟩ := hd
      have e : R =ᶠ[𝓝 z] fun w => c i + rescaleRadius G (w - c i) := by
        filter_upwards [(continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt
          (x := z) |>.eventually (eventually_lt_nhds hi)] with w hw
        exact hone i w hw.le
      have hw : z - c i ≠ 0 := sub_ne_zero.2 (hz i)
      have hD : HasFDerivAt (fun w => c i + rescaleRadius G (w - c i))
          (fderiv ℝ (rescaleRadius G) (z - c i)) z :=
        ((((contDiffAt_rescaleRadius hG hw).differentiableAt (by simp)).hasFDerivAt).comp
          (f := fun w : ℂ => w - c i) z ((hasFDerivAt_id z).sub_const (c i)) |>.congr_fderiv
            (ContinuousLinearMap.comp_id _)).const_add (c i)
      rw [e.fderiv_eq, hD.fderiv]
      exact (LinearMap.equivOfDetNeZero _ (det_fderiv_rescaleRadius_pos
        (hG.differentiable (by simp) _) (hGp _ (norm_pos_iff.2 hw)) (hGd _) hw).ne').injective
    · push Not at hd
      have e : R =ᶠ[𝓝 z] id := by
        have : ∀ᶠ w in 𝓝 z, ∀ j, 1 / 6 < ‖w - c j‖ := eventually_all.2 fun j =>
          (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt (x := z)
            |>.eventually (eventually_gt_nhds (show 1 / 6 < ‖z - c j‖ by linarith [hd j]))
        filter_upwards [this] with w hw
        exact hid w fun j => (hw j).le
      rw [e.fderiv_eq, fderiv_id]
      exact fun a b h => h
  -- the push below the humps
  let g := hump n h
  have hg : ∀ x, 0 < g x := fun x => lt_of_lt_of_le (by norm_num) (hump_ge n h x)
  let P : ℂ → ℂ := fun z => ⟨z.re, g z.re * f (z.im / g z.re)⟩
  have hPs : ContDiff ℝ ∞ P := by
    have hgr : ContDiff ℝ ∞ fun z : ℂ => g z.re :=
      (contDiff_hump n h).comp Complex.reCLM.contDiff
    exact Complex.equivRealProdCLM.symm.contDiff.comp (Complex.reCLM.contDiff.prodMk
      (hgr.mul (hf.comp (Complex.imCLM.contDiff.div hgr fun z => (hg z.re).ne'))))
  have hPi : Function.Injective P := fun a b hab => by
    have h1 := congrArg Complex.re hab
    have h2 := congrArg Complex.im hab
    have hr : a.re = b.re := h1
    have hi : g a.re * f (a.im / g a.re) = g b.re * f (b.im / g b.re) := h2
    rw [← hr] at hi
    have := (strictMono_of_deriv_pos hfd).injective (mul_left_cancel₀ (hg a.re).ne' hi)
    exact Complex.ext hr ((div_left_inj' (hg a.re).ne').1 this)
  have hPd : ∀ z, Function.Injective (fderiv ℝ P z) := fun z => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hdP := ((hPs.differentiable (by simp)) z).hasFDerivAt
    have h1 := (Complex.reCLM.hasFDerivAt.comp z hdP).unique
      (show HasFDerivAt (fun w => (P w).re) Complex.reCLM z from Complex.reCLM.hasFDerivAt)
    have hre : v.re = 0 := by
      have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h1
      simpa [hv] using this.symm
    have hline : HasDerivAt (fun t : ℝ => (P (z + t • Complex.I)).im)
        (deriv f (z.im / g z.re)) 0 := by
      have e : (fun t : ℝ => (P (z + t • Complex.I)).im) =
          fun t => g z.re * f ((z.im + t) / g z.re) := by
        funext t; simp [P]
      rw [e]
      refine (((hf.differentiable (by simp) _).hasDerivAt.comp 0
        (((hasDerivAt_id' (0 : ℝ)).const_add z.im).div_const (g z.re))).const_mul
          (g z.re)).congr_deriv ?_
      rw [add_zero]
      field_simp [(hg z.re).ne']
    have hcomp : HasDerivAt (fun t : ℝ => (P (z + t • Complex.I)).im)
        ((fderiv ℝ P z Complex.I).im) 0 := by
      have hl : HasDerivAt (fun t : ℝ => z + t • Complex.I) Complex.I 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const Complex.I).const_add z
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0
        (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hdP) hl)
    have hv' : v = v.im • Complex.I := Complex.ext (by simp [hre]) (by simp)
    rw [hv', map_smul] at hv
    rcases smul_eq_zero.1 hv with h0 | h0
    · exact Complex.ext hre h0
    · have := hcomp.unique hline
      rw [h0, Complex.zero_im] at this
      exact absurd this.symm (hfd _).ne'
  have hPc : ∀ z ∈ holeDomain n h, P z ∈ holeDomain n h := fun z hz j hj => hz j (hPi (by
    rw [hj]
    exact Complex.ext rfl (by
      simp only [P, holeCentre_im, zero_div, hff 0 (by norm_num), mul_zero])))
  refine ⟨⟨R ∘ P, fun z hz => ((hRs _ (hPc z hz)).comp z hPs.contDiffAt).contDiffWithinAt,
    fun a ha b hb hab => hPi (hRi (hPc a ha) (hPc b hb) hab), fun z hz => ?_, fun z hz j => ?_,
    fun z hz him => ?_, fun z hz hcase => ?_, ?_, ?_⟩⟩
  · rw [((hRs _ (hPc z hz)).differentiableAt (by simp)).hasFDerivAt.comp z
      (hPs.differentiable (by simp) z).hasFDerivAt |>.fderiv]
    exact (hRd _ (hPc z hz)).comp (hPd z)
  · rcases hmove _ (hPc z hz) with h1 | ⟨i, h1, e1, l1⟩
    · simp only [Function.comp_apply, hid _ h1]
      linarith [h1 j]
    · by_cases hji : j = i
      · rw [hji]
        show 1 / 8 < ‖R (P z) - c i‖
        rw [e1]
        exact hGb _
      · have := hoth hji (R (P z)) (by linarith)
        show 1 / 8 < ‖R (P z) - c j‖
        linarith
  · rcases hmove _ (hPc z hz) with h1 | ⟨i, h1, e1, l1⟩
    · simp only [Function.comp_apply, hid _ h1] at him ⊢
      by_contra hc
      push Not at hc
      have hgz : g z.re = 1 / 128 := hump_eq n h hc
      have := mul_lt_mul_of_pos_left (hfb (z.im / g z.re)) (hg z.re)
      simp only [P] at him
      rw [hgz] at him this
      linarith
    · refine ⟨i, ?_⟩
      show |(R (P z)).re - (c i).re| < 1 / 3
      have := Complex.abs_re_le_norm (R (P z) - c i)
      rw [Complex.sub_re] at this
      linarith
  · have hlow : z.im / g z.re ≤ 1 / 2 := by
      rw [div_le_iff₀ (hg z.re)]
      rcases hcase with h' | ⟨j, hj, h'⟩
      · linarith [show 1 / 128 ≤ g z.re from hump_ge n h z.re]
      · linarith [show 2 ≤ g z.re from two_le_hump n j hj]
    have hP : P z = z := Complex.ext rfl (by
      simp only [P, hff _ hlow]
      field_simp [(hg z.re).ne'])
    simp only [Function.comp_apply, hP]
    exact hid z hz
  · rintro _ ⟨a, ha, rfl⟩ z' hd him hre
    have hv : z'.im / g z'.re ≤ 1 / 2 ∨ z'.im / g z'.re ≤ f (a.im / g a.re) := by
      rcases le_or_gt z'.im 0 with h0 | h0
      · exact Or.inl ((div_nonpos_of_nonpos_of_nonneg h0 (hg _).le).trans (by norm_num))
      rcases hmove _ (hPc a ha) with h1 | ⟨i, h1, e1, l1⟩
      · simp only [Function.comp_apply, hid _ h1] at him hre
        refine Or.inr ?_
        rw [div_le_iff₀ (hg _)]
        have hgg : g a.re ≤ g z'.re := by
          rcases hre with hre | ⟨j, h2, h3⟩
          · rw [hre]
          · exact hump_le_of_abs_le n j h2 h3
        have him' : z'.im ≤ g a.re * f (a.im / g a.re) := him
        have hf0 : 0 < f (a.im / g a.re) :=
          (mul_pos_iff_of_pos_left (hg a.re)).1 (h0.trans_le him')
        nlinarith [mul_le_mul_of_nonneg_right hgg hf0.le]
      · refine Or.inl ?_
        have hre1 := Complex.abs_re_le_norm (R (P a) - c i)
        have him1 := Complex.abs_im_le_norm (R (P a) - c i)
        rw [Complex.sub_re] at hre1
        simp only [Complex.sub_im, c, holeCentre_im, sub_zero] at him1
        have hX : |z'.re - (c i).re| ≤ 1 / 4 := by
          rcases hre with hre | ⟨j, h2, h3⟩
          · rw [hre]; simp only [Function.comp_apply]; linarith
          · have hji : j = i := by
              by_contra hji
              have h4 := one_le_abs_holeCentre_sub n hji
              have h5 := abs_sub_le (holeCentre n j).re (R (P a)).re (holeCentre n i).re
              rw [abs_sub_comm (holeCentre n j).re (R (P a)).re] at h5
              simp only [Function.comp_apply] at h3
              simp only [c] at hre1 l1
              linarith
            subst hji
            simp only [Function.comp_apply] at h2
            simp only [c] at hre1 ⊢
            linarith
        rw [div_le_iff₀ (hg _)]
        simp only [Function.comp_apply] at him
        linarith [show 2 ≤ g z'.re from two_le_hump n i hX, le_abs_self (R (P a)).im]
    obtain ⟨t, ht⟩ : ∃ t, f t = z'.im / g z'.re := by
      rcases le_or_gt (z'.im / g z'.re) (1 / 2) with h0 | h0
      · exact ⟨_, hff _ h0⟩
      · have hv' := hv.resolve_left (not_le.2 h0)
        have hta : 1 / 2 ≤ a.im / g a.re := by
          by_contra hc
          rw [hff _ (not_le.1 hc).le] at hv'
          linarith
        obtain ⟨t, -, ht⟩ := intermediate_value_Icc hta hf.continuous.continuousOn
          ⟨(hff _ le_rfl).trans_le h0.le, hv'⟩
        exact ⟨t, ht⟩
    have hP : P ⟨z'.re, g z'.re * t⟩ = z' := Complex.ext rfl (by
      simp only [P, mul_div_cancel_left₀ _ (hg z'.re).ne', ht]
      field_simp [(hg z'.re).ne'])
    refine ⟨⟨z'.re, g z'.re * t⟩, fun j hj => ?_, by simp only [Function.comp_apply, hP, hid z' hd]⟩
    have := hd j
    rw [← hP, hj, show P (holeCentre n j) = holeCentre n j from Complex.ext rfl (by
      simp only [P, holeCentre_im, zero_div, hff 0 (by norm_num), mul_zero]), sub_self,
      norm_zero] at this
    linarith
  · rintro _ ⟨a, ha, rfl⟩ j z' hle hlt
    have hin : ‖(R ∘ P) a - c j‖ < 1 / 6 := hle.trans_lt hlt
    rcases hmove _ (hPc a ha) with h1 | ⟨i, h1, e1, l1⟩
    · simp only [Function.comp_apply, hid _ h1] at hin
      exact absurd hin (h1 j).not_gt
    obtain rfl : j = i := by
      by_contra hji
      have := hoth hji (R (P a)) (by linarith)
      simp only [Function.comp_apply] at hin
      linarith
    have hρ : 0 < ‖P a - c j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hPc a ha j))
    obtain ⟨r, hr, hrG⟩ := intermediate_value_Icc h1.le hG.continuous.continuousOn
      (show ‖z' - c j‖ ∈ Icc (G ‖P a - c j‖) (G (1 / 6)) from
        ⟨e1 ▸ hle, by rw [hGf _ le_rfl]; exact hlt.le⟩)
    have hr0 : 0 < r := hρ.trans_le hr.1
    have hz0 : 0 < ‖z' - c j‖ := hrG ▸ hGp r hr0
    set w : ℂ := c j + ((r / ‖z' - c j‖ : ℝ) : ℂ) * (z' - c j)
    have hwn : ‖w - c j‖ = r := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_pos hr0 hz0).le, div_mul_cancel₀ _ hz0.ne']
    have hw0 : w - c j ≠ 0 := norm_pos_iff.1 (hwn ▸ hr0)
    have hRw : R w = z' := by
      rw [hone j w (by rw [hwn]; linarith [hr.2]), rescaleRadius, hwn, hrG, add_sub_cancel_left,
        Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        div_mul_div_cancel₀ hr0.ne', div_self hz0.ne', Complex.ofReal_one, one_mul,
        add_sub_cancel]
    have hwd : w ∈ holeDomain n h := fun k hk => by
      by_cases hkj : k = j
      · exact hw0 (by rw [hk, hkj]; exact sub_self _)
      · have := hoth hkj w (by rw [hwn]; linarith [hr.2])
        rw [hk] at this
        simp only [c, sub_self, norm_zero] at this
        linarith
    have hPw : P w = w := Complex.ext rfl (by
      have h1' := Complex.abs_re_le_norm (w - c j)
      have h2' := Complex.abs_im_le_norm (w - c j)
      rw [Complex.sub_re] at h1'
      simp only [Complex.sub_im, c, holeCentre_im, sub_zero] at h2'
      have hg2 : 2 ≤ g w.re := two_le_hump n j (show |w.re - (c j).re| ≤ 1 / 4 by linarith [hr.2])
      simp only [P]
      rw [hff _ (by
        rw [div_le_iff₀ (hg _)]
        simp only [c] at hwn
        linarith [le_abs_self w.im, hr.2])]
      field_simp [(hg w.re).ne'])
    exact ⟨w, hwd, by simp only [Function.comp_apply, hPw, hRw]⟩

end Canon.SlabModel
