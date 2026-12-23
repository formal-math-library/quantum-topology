/-
Vertical and horizontal motions of framed tangles of the plane.
-/
import Canon.Lemmas.PlaneTangle.Push
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Slide

/-!
# Vertical and horizontal motions of plane tangles

The preimage of a framed tangle of the plane under a map which increases along the vertical lines,
or along the horizontal lines, is isotopic to it.

## Main results

* `PlaneTangle.exists_vertical`: vertical motions.
* `PlaneTangle.exists_horizontal`: horizontal motions.
-/

open Set Filter Topology FurtherTheorems FurtherTheorems.FramedCurves FurtherNotions.PlanarIsotopy
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PlaneTangle

variable {a b : List Bool}

/-- The derivative of a family of maps of the plane in the directions of the plane. -/
theorem fderiv_plane {V : ℂ × ℝ → ℂ} (hV : ContDiff ℝ ∞ V) {f g : ℂ → ℝ} {f' g' : ℂ →L[ℝ] ℝ}
    {u : ℝ} (hf : ∀ z, (V (z, u)).re = f z) (hg : ∀ z, (V (z, u)).im = g z) {z : ℂ}
    (hf' : HasFDerivAt f f' z) (hg' : HasFDerivAt g g' z) (v : ℂ) :
    fderiv ℝ V (z, u) (v, 0) = ⟨f' v, g' v⟩ := by
  have h1 := (hV.differentiable (by simp) (z, u)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z u)
  have h2 : HasFDerivAt (fun z => V (z, u))
      ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp (f'.prod g')) z :=
    ((Complex.equivRealProdCLM.symm.hasFDerivAt).comp z (hf'.prodMk hg')).congr_of_eventuallyEq
      (.of_forall fun z => Complex.ext (hf z) (hg z))
  have h3 : fderiv ℝ V (z, u) (v, 0) = Complex.equivRealProdCLM.symm (f' v, g' v) := by
    simpa using DFunLike.congr_fun (h1.unique h2) v
  exact h3

/-- The horizontal part of the normal vectors of a preimage. -/
theorem re_pull {V : ℂ × ℝ → ℂ} (n : ℂ → ℂ) (y : ℂ × ℝ) :
    (pull V n y).re = (n (V y)).re * (fderiv ℝ V y (1, 0)).re +
      (n (V y)).im * (fderiv ℝ V y (1, 0)).im := by
  have h := inner_pull (V := V) n y 1
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im] at h
  linarith

/-- **Vertical motions.** -/
theorem exists_vertical {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ z, 0 < fderiv ℝ g z Complex.I)
    (h0 : ∀ z : ℂ, z.im ≤ 0 → g z ≤ 0) (h1 : ∀ z : ℂ, 1 ≤ z.im → 1 ≤ g z)
    (M : FramedCurves 0 a b) : ∃ M' : FramedCurves 0 a b, M.IsIsotopic M' ∧
      pic M' = {z | (⟨z.re, g z⟩ : ℂ) ∈ pic M} ∧ ∀ z ∈ pic M', fderiv ℝ g z 1 = 0 →
        ∃ c : ℝ, 0 < c ∧ (nor M' z).re = c * (nor M ⟨z.re, g z⟩).re := by
  let s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  have hs1 : s 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  let V : ℂ × ℝ → ℂ := fun y => ⟨y.1.re, (1 - s y.2) * y.1.im + s y.2 * g y.1⟩
  have hV : ContDiff ℝ ∞ V := by
    have hre : ContDiff ℝ ∞ fun y : ℂ × ℝ => y.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ fun y : ℂ × ℝ => y.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    exact Complex.equivRealProdCLM.symm.contDiff.comp (hre.prodMk
      (((contDiff_const.sub (hs.comp contDiff_snd)).mul him).add
        ((hs.comp contDiff_snd).mul (hg.comp contDiff_fst))))
  have hd : ∀ z u v, fderiv ℝ V (z, u) (v, 0) =
      ⟨v.re, (1 - s u) * v.im + s u * fderiv ℝ g z v⟩ := fun z u v =>
    fderiv_plane hV (g := fun z => (1 - s u) * z.im + s u * g z)
      (g' := (1 - s u) • Complex.imCLM + s u • fderiv ℝ g z) (fun _ => rfl) (fun _ => rfl)
      Complex.reCLM.hasFDerivAt
      ((Complex.imCLM.hasFDerivAt.const_mul _).add
        ((hg.differentiable (by simp) z).hasFDerivAt.const_mul _)) v
  have hlevel : ∀ {r : Set ℝ}, Convex ℝ r → (∀ z : ℂ, z.im ∈ r → g z ∈ r) → IsLevel V r :=
    fun hr h u => ⟨OrderIso.refl ℝ, fun z hz => ⟨hr hz (h z hz)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _)
      (sub_add_cancel _ _), rfl, 1, one_pos, fun v => by rw [hd, one_mul]⟩⟩
  have hP : IsPush V := by
    refine ⟨hV, fun z => ?_, fun y v => ?_, fun y hy => hy, hlevel (convex_Iic 0) h0,
      hlevel (convex_Ici 1) h1⟩
    · refine Complex.ext rfl ?_
      change (1 - s 0) * z.im + s 0 * g z = z.im
      rw [show s 0 = 0 from Real.smoothTransition.zero_of_nonpos le_rfl]
      ring
    · obtain ⟨p, q, hq, hpq⟩ : ∃ p q : ℝ, 0 < q ∧
          ∀ w : ℂ, fderiv ℝ g y.1 w = w.re * p + w.im * q := by
        refine ⟨fderiv ℝ g y.1 1, _, hg' y.1, fun w => ?_⟩
        rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
        congr 1
        apply Complex.ext <;> simp
      have h2 : 0 < (1 - s y.2) + s y.2 * q := by
        have h3 : 0 ≤ s y.2 := Real.smoothTransition.nonneg _
        have h4 : s y.2 ≤ 1 := Real.smoothTransition.le_one _
        rcases h3.eq_or_lt with h | h
        · rw [← h]; norm_num
        · have := mul_pos h hq
          linarith
      refine ⟨⟨v.re, (v.im - s y.2 * (v.re * p)) / ((1 - s y.2) + s y.2 * q)⟩, ?_⟩
      rw [hd y.1 y.2, hpq]
      refine Complex.ext rfl ?_
      have h6 := div_mul_cancel₀ (v.im - s y.2 * (v.re * p)) h2.ne'
      linear_combination h6
  obtain ⟨M', hM, hM'⟩ := hP.exists_shows M
  have hV1 : ∀ z, V (z, 1) = ⟨z.re, g z⟩ := fun z => Complex.ext rfl (by
    change (1 - s 1) * z.im + s 1 * g z = g z
    rw [hs1]
    ring)
  refine ⟨M', hM, by simpa only [hV1] using hM'.1, fun z hz hgz => ?_⟩
  obtain ⟨c, hc, h⟩ := hM'.2 z (hM'.1 ▸ hz)
  refine ⟨c, hc, ?_⟩
  rw [h, Complex.smul_re, re_pull, hd, hV1, hgz]
  simp

/-- A function that does not depend on the height has no derivative in its direction. -/
theorem fderiv_I_eq_zero {F : ℂ → ℝ} (hF : Differentiable ℝ F) {r : Set ℝ} (hr : UniqueDiffOn ℝ r)
    {z : ℂ} (hz : z.im ∈ r) (h : ∀ y ∈ r, F ⟨z.re, y⟩ = F z) : fderiv ℝ F z Complex.I = 0 := by
  have h1 : HasDerivAt (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) Complex.I z.im := by
    have h2 := ((Complex.ofRealCLM.hasDerivAt (x := z.im)).mul_const Complex.I).const_add (z.re : ℂ)
    refine (h2.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv (by simp)
    apply Complex.ext <;> simp
  have h2 : HasDerivAt (fun y : ℝ => F ⟨z.re, y⟩) (fderiv ℝ F z Complex.I) z.im :=
    (hF z).hasFDerivAt.comp_hasDerivAt z.im h1
  have h3 : HasDerivWithinAt (fun y : ℝ => F ⟨z.re, y⟩) 0 r z.im :=
    (hasDerivWithinAt_const z.im r (F z)).congr h rfl
  exact (hr _ hz).eq_deriv _ h2.hasDerivWithinAt h3

/-- **Horizontal motions.** -/
theorem exists_horizontal {F : ℂ → ℝ} (hF : IsSlide (1 / 2) F)
    (h0 : ∀ z : ℂ, z.im ≤ 0 → F z = F ⟨z.re, 0⟩) (h1 : ∀ z : ℂ, 1 ≤ z.im → F z = F ⟨z.re, 1⟩)
    (M : FramedCurves 0 a b) : ∃ M' : FramedCurves 0 a b, M.IsIsotopic M' ∧
      pic M' = {z | (⟨F z, z.im⟩ : ℂ) ∈ pic M} ∧ ∀ z ∈ pic M',
        ∃ c : ℝ, 0 < c ∧ (nor M' z).re = c * (nor M ⟨F z, z.im⟩).re := by
  let s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  have hs0 : ∀ u, 0 ≤ s u := Real.smoothTransition.nonneg
  have hs1 : ∀ u, s u ≤ 1 := Real.smoothTransition.le_one
  let V : ℂ × ℝ → ℂ := fun y => ⟨(1 - s y.2) * y.1.re + s y.2 * F y.1, y.1.im⟩
  have hV : ContDiff ℝ ∞ V := by
    have hre : ContDiff ℝ ∞ fun y : ℂ × ℝ => y.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ fun y : ℂ × ℝ => y.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((((contDiff_const.sub (hs.comp contDiff_snd)).mul hre).add
        ((hs.comp contDiff_snd).mul (hF.contDiff.comp contDiff_fst))).prodMk him)
  have hFd : Differentiable ℝ F := hF.contDiff.differentiable (by simp)
  have hd : ∀ z u v, fderiv ℝ V (z, u) (v, 0) =
      ⟨(1 - s u) * v.re + s u * fderiv ℝ F z v, v.im⟩ := fun z u v =>
    fderiv_plane hV (f := fun z => (1 - s u) * z.re + s u * F z)
      (f' := (1 - s u) • Complex.reCLM + s u • fderiv ℝ F z) (fun _ => rfl) (fun _ => rfl)
      ((Complex.reCLM.hasFDerivAt.const_mul _).add ((hFd z).hasFDerivAt.const_mul _))
      Complex.imCLM.hasFDerivAt v
  have hF' : ∀ z (w : ℂ),
      fderiv ℝ F z w = w.re * fderiv ℝ F z 1 + w.im * fderiv ℝ F z Complex.I := fun z w => by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have hpos : ∀ z u, 0 < (1 - s u) + s u * fderiv ℝ F z 1 := fun z u => by
    rcases (hs0 u).eq_or_lt with h | h
    · rw [← h]; norm_num
    · have := mul_pos h (hF.deriv_pos z)
      linarith [hs1 u]
  have hmix : ∀ u, IsSlide (1 / 2) fun z => (1 - s u) * z.re + s u * F z := fun u =>
    (isSlide_re _).mix hF (χ := fun _ => s u) contDiff_const (fun _ => hs0 u) fun _ => hs1 u
  have hlevel : ∀ {r : Set ℝ} (y₀ : ℝ), UniqueDiffOn ℝ r → y₀ ∈ r →
      (∀ z : ℂ, z.im ∈ r → F z = F ⟨z.re, y₀⟩) → IsLevel V r := fun {r} y₀ hr hy₀ hFr u => by
    refine ⟨StrictMono.orderIsoOfSurjective _ ((hmix u).strictMono y₀) ((hmix u).surjective y₀),
      fun z hz => ⟨hz, ?_, _, hpos z u, fun v => ?_⟩⟩
    · change (1 - s u) * z.re + s u * F z = _
      rw [hFr z hz]
      rfl
    · rw [hd, hF', fderiv_I_eq_zero hFd hr hz fun y hy => (hFr ⟨z.re, y⟩ hy).trans (hFr z hz).symm]
      ring
  have hP : IsPush V := by
    refine ⟨hV, fun z => ?_, fun y v => ?_, fun y hy => ?_,
      hlevel 0 (uniqueDiffOn_Iic 0) self_mem_Iic h0, hlevel 1 (uniqueDiffOn_Ici 1) self_mem_Ici h1⟩
    · refine Complex.ext ?_ rfl
      change (1 - s 0) * z.re + s 0 * F z = z.re
      rw [show s 0 = 0 from Real.smoothTransition.zero_of_nonpos le_rfl]
      ring
    · obtain ⟨p, q, hpq⟩ : ∃ p q : ℝ, p = fderiv ℝ F y.1 1 ∧ q = fderiv ℝ F y.1 Complex.I :=
        ⟨_, _, rfl, rfl⟩
      have h2 := hpos y.1 y.2
      have h3 := hF' y.1
      rw [← hpq.1] at h2
      rw [← hpq.1, ← hpq.2] at h3
      refine ⟨⟨(v.re - s y.2 * (v.im * q)) / ((1 - s y.2) + s y.2 * p), v.im⟩, ?_⟩
      rw [hd y.1 y.2, h3]
      refine Complex.ext ?_ rfl
      have h6 := div_mul_cancel₀ (v.re - s y.2 * (v.im * q)) h2.ne'
      linear_combination h6
    · exact hy.trans_eq (congrArg abs ((hmix y.2).eq_re _ hy).symm)
  obtain ⟨M', hM, hM'⟩ := hP.exists_shows M
  have hV1 : ∀ z, V (z, 1) = ⟨F z, z.im⟩ := fun z => Complex.ext (by
    change (1 - s 1) * z.re + s 1 * F z = F z
    rw [show s 1 = 1 from Real.smoothTransition.one_of_one_le le_rfl]
    ring) rfl
  refine ⟨M', hM, by simpa only [hV1] using hM'.1, fun z hz => ?_⟩
  obtain ⟨c, hc, h⟩ := hM'.2 z (hM'.1 ▸ hz)
  refine ⟨c * ((1 - s 1) + s 1 * fderiv ℝ F z 1), mul_pos hc (hpos z 1), ?_⟩
  rw [h, Complex.smul_re, re_pull, hd, hV1]
  simp only [Complex.one_re, Complex.one_im, smul_eq_mul]
  ring

end PlaneTangle
