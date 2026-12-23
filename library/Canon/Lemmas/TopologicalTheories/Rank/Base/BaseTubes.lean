/-
Tubes in the two bands of the surface of a base knot, inside the band of the knot.
-/
import Canon.Knot.LinkingNumber
import Canon.Lemmas.TopologicalTheories.Rank.Base.BandTubes
import Canon.Lemmas.TopologicalTheories.Rank.Base.SolidRotation
import Canon.Lemmas.TopologicalTheories.Rank.Base.TorusPoint
import Canon.Lemmas.Knot.MeridianLinking

/-!
# Tubes in the bands of a base knot

On the surface of a base knot, in coordinates of the cut standard torus, the band of the oval
`a = 0` and the band of the rim `s = π` lie where the band of the knot is the normal push.  At
every small height each holds a tube about the pushed core that is a product in the coordinates of
the band of the knot, and the pushed cores link as the cores link their push-offs.

## Main results

* `FarTopology.Rank.Base.torusPoint_eq_rotate`: the coordinates as turns of the meridian.
* `FarTopology.Rank.Base.exists_baseTubes`: the tubes and the linking numbers of their cores.
-/

open Set Filter Function Metric Topology Real Knot Knot.IsSeifertMatrix
open scoped Manifold ContDiff
open Surface (StandardCut.carrier)
open Surface.StandardSolid (meridianPoint)

noncomputable section

namespace FarTopology.Rank.Base

/-- The point of angles `(w, t)` is the point `t` of the meridian turned by `w`. -/
theorem torusPoint_eq_rotate (w t : ℝ) :
    torusPoint (w, t) = rotate (Circle.exp w) (meridianPoint (0 : Fin 1) t 0) := by
  rw [← torusPoint_zero_eq t]
  ext i
  fin_cases i <;>
    simp [rotate, torusPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring

/-- A point of the band about the oval is a point of the cut torus. -/
theorem torusPoint_oval_mem {w : ℝ} (hw : |w| < 1 / 4) (t : ℝ) :
    torusPoint (w, t) ∈ StandardCut.carrier 1 :=
  ⟨torusPoint_mem _, (torusPoint_zero_lt_level (Or.inl (by linarith))).le⟩

/-- A point of the band about the rim is a point of the cut torus. -/
theorem torusPoint_rim_mem {w : ℝ} (hw : |w| < 1 / 4) (t : ℝ) :
    torusPoint (t - π / 2, π + w) ∈ StandardCut.carrier 1 :=
  ⟨torusPoint_mem _,
    (torusPoint_zero_lt_level (Or.inr (by rw [add_sub_cancel_left]; linarith))).le⟩

/-- The parameter at which the band of width `δ` of a knot has height `u`. -/
def bandParam (δ u : ℝ) : ℝ := u / (δ - |u|)

/-- The band has height `u` at its parameter. -/
theorem bandHeight_bandParam {δ u : ℝ} (hu : |u| < δ) :
    δ * (bandParam δ u / (1 + |bandParam δ u|)) = u := by
  have h0 : 0 < δ - |u| := by linarith
  have hδ : 0 < δ := by linarith [abs_nonneg u]
  rw [bandParam, abs_div, abs_of_pos h0]
  field_simp
  ring

/-- The parameter increases with the height. -/
theorem bandParam_strictMonoOn (δ : ℝ) : StrictMonoOn (bandParam δ) (Ioo (-δ) δ) := by
  intro u hu v hv huv
  have hu0 : 0 < δ - |u| := sub_pos.2 (abs_lt.2 ⟨hu.1, hu.2⟩)
  have hv0 : 0 < δ - |v| := sub_pos.2 (abs_lt.2 ⟨hv.1, hv.2⟩)
  rw [bandParam, bandParam, div_lt_div_iff₀ hu0 hv0]
  rcases abs_cases u with ⟨h, hs⟩ | ⟨h, hs⟩ <;> rcases abs_cases v with ⟨h', hs'⟩ | ⟨h', hs'⟩ <;>
    rw [h, h'] <;> nlinarith [hu.1, hu.2, hv.1, hv.2, mul_pos (sub_pos.2 huv) hu0,
      mul_pos (sub_pos.2 huv) hv0]

/-- Up to half the width the parameter has absolute value below one. -/
theorem abs_bandParam_lt_one {δ u : ℝ} (hu : |u| < δ / 2) : |bandParam δ u| < 1 := by
  have h0 : 0 < δ - |u| := by linarith [abs_nonneg u]
  rw [bandParam, abs_div, abs_of_pos h0, div_lt_one h0]
  linarith

/-- Two small numbers that differ by a multiple of a full turn are equal. -/
theorem eq_of_sub_eq_mul_two_pi {w w' : ℝ} {m : ℤ} (hw : |w| < 1 / 4) (hw' : |w'| < 1 / 4)
    (h : w - w' = m * (2 * π)) : w = w' := by
  have h1 : |(m : ℝ)| * (2 * π) < 1 := by
    calc |(m : ℝ)| * (2 * π) = |(m : ℝ) * (2 * π)| := by
          rw [abs_mul _ (2 * π), abs_of_pos two_pi_pos]
      _ = |w - w'| := by rw [h]
      _ ≤ |w| + |w'| := abs_sub _ _
      _ < 1 := by linarith
  have h2 : |m| < 1 := by
    have : |(m : ℝ)| < 1 := by nlinarith [abs_nonneg (m : ℝ), pi_gt_three]
    exact_mod_cast this
  rw [Int.abs_lt_one_iff.1 h2] at h
  simpa [sub_eq_zero] using h

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- At every small height a band in the coordinates `φ` holds a product tube of the band of the
knot, whose parallel links the core as a higher push-off does. -/
theorem exists_coordTube (hor : IsOrientedSurface k F ν) (e : StandardCut.carrier 1 ≃ₜ F)
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ p (hp : torusPoint p 0 < Surface.StandardCut.level 1),
      σ p = e ⟨torusPoint p, torusPoint_mem p, hp.le⟩ ∧ ContDiffAt ℝ ∞ σ p ∧
        Injective (fderiv ℝ σ p) ∧ σ p ∉ k.carrier)
    {T : Tube k.toSphere} {δ : ℝ} (hδ : 0 < δ) {β : C(StandardCut.carrier 1 × ℝ, T.exterior)}
    (hβ : ∀ (x : StandardCut.carrier 1) s, (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2 →
      (β (x, s)).1 = stereoInv ((e x : EuclideanSpace ℝ (Fin 3)) +
        (δ * (s / (1 + |s|))) • ν (e x)))
    (hinj : ∀ x y : StandardCut.carrier 1, (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2 →
      (y : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2 → ∀ u v : ℝ, |u| < δ → |v| < δ →
      (e x : EuclideanSpace ℝ (Fin 3)) + u • ν (e x) = e y + v • ν (e y) → x = y ∧ u = v)
    {φ : ℝ × ℝ → ℝ × ℝ} (hφs : ContDiff ℝ ∞ φ) (hφd : ∀ p, Injective (fderiv ℝ φ p))
    (hφc : ∀ t w, |w| < 1 / 4 → torusPoint (φ (t, w)) 0 ≤ 1 / 2)
    (hφp : ∀ t w, torusPoint (φ (t + 2 * π, w)) = torusPoint (φ (t, w)))
    (hφi : ∀ t t' w w', |w| < 1 / 4 → |w'| < 1 / 4 →
      torusPoint (φ (t, w)) = torusPoint (φ (t', w')) →
        w = w' ∧ ∃ m : ℤ, t - t' = m * (2 * π))
    (hφm : ∀ w, |w| < 1 / 4 → ∀ t, torusPoint (φ (t, w)) ∈ StandardCut.carrier 1) :
    ∃ η > 0, η ≤ δ / 2 ∧ ∃ sg : SignType, ∀ c r, 0 < r → |c| + r < η →
      ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (Tk : Tube K) (ρ s : ℝ → ℝ)
        (hρ : ∀ x, |ρ x| < 1 / 4),
        IsOpenEmbedding ρ ∧ StrictMono ρ ∧ ρ 0 = 0 ∧
        IsOpenEmbedding s ∧ StrictMono s ∧ s 0 = bandParam δ c ∧
        (∀ y, bandParam δ (c - r) < s y ∧ s y < bandParam δ (c + r) ∧ |s y| < 1) ∧
        (K 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = pushOff ν c (fun t => σ (φ (t, 0))) ∧
        (∀ t z, stereoInv (Tk 0 (t, z)) =
          (β (⟨torusPoint (φ (t, ρ z.re)), hφm _ (hρ z.re) t⟩, s z.im)).1) ∧
        SignType.sign (Tk.coreFrameDet 0) = sg ∧
        ∃ v, c < v ∧ |v| < δ ∧ curveLinkingNumber (K 0) (fun t => Tk 0 (t, 1)) =
          curveLinkingNumber (pushOff ν c fun t => σ (φ (t, 0)))
            (pushOff ν v fun t => σ (φ (t, 0))) := by
  have hlt : ∀ t w, |w| < 1 / 4 → torusPoint (φ (t, w)) 0 < Surface.StandardCut.level 1 :=
    fun t w hw => (hφc t w hw).trans_lt half_lt_level
  have hσe : ∀ t w (hw : |w| < 1 / 4),
      σ (φ (t, w)) = e ⟨torusPoint (φ (t, w)), hφm w hw t⟩ :=
    fun t w hw => (hσ _ (hlt t w hw)).1
  obtain ⟨η, hη, -, sg, htube⟩ := exists_bandTube hor (σ := σ ∘ φ) (b := 1 / 4) (by norm_num)
    (fun t w hw => (hσ _ (hlt t w hw)).2.1.comp _ hφs.contDiffAt)
    (fun t w hw => by
      rw [fderiv_comp _ ((hσ _ (hlt t w hw)).2.1.differentiableAt (by simp))
        (hφs.differentiable (by simp) _)]
      exact (hσ _ (hlt t w hw)).2.2.1.comp (hφd _))
    (fun t w hw => by
      rw [comp_apply, hσe t w hw]
      exact (e _).2)
    (fun t w hw => by
      simp only [comp_apply, hσe _ w hw]
      exact congrArg (fun x => (e x : EuclideanSpace ℝ (Fin 3))) (Subtype.ext (hφp t w)))
    (fun t t' w w' hw hw' h => by
      simp only [comp_apply, hσe _ w hw, hσe _ w' hw'] at h
      exact hφi t t' w w' hw hw'
        (congrArg Subtype.val (e.injective (Subtype.ext h))))
    hδ
    (fun t t' w w' u v hw hw' hu hv h => by
      simp only [comp_apply, hσe _ w hw, hσe _ w' hw'] at h ⊢
      obtain ⟨hx, huv⟩ := hinj _ _ (hφc t w hw) (hφc t' w' hw') u v hu hv h
      exact ⟨by rw [hx], huv⟩)
  refine ⟨min η (δ / 2), lt_min hη (half_pos hδ), min_le_right _ _, sg, fun c r hr hcr => ?_⟩
  obtain ⟨K, Tk, ρ, υ, hρo, hρm, hρ0, hρb, hυo, hυm, hυ0, hυr, hT, hsg⟩ :=
    htube c r hr (hcr.trans_le (min_le_left _ _))
  have hbound : |c| + r < δ / 2 := hcr.trans_le (min_le_right _ _)
  have habs : ∀ u, |u - c| ≤ r → |u| < δ / 2 := fun u hu => by
    linarith [abs_sub_abs_le_abs_sub u c]
  have hυ2 : ∀ y, |υ y| < δ / 2 := fun y => habs _ (hυr y).le
  have hmem : ∀ {u}, |u| < δ / 2 → u ∈ Ioo (-δ) δ := fun hu => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hu
    exact ⟨by linarith, by linarith⟩
  have hsm : StrictMono fun y => bandParam δ (υ y) := fun x y hxy =>
    bandParam_strictMonoOn δ (hmem (hυ2 x)) (hmem (hυ2 y)) (hυm hxy)
  have hsc : Continuous fun y => bandParam δ (υ y) := by
    unfold bandParam
    exact hυo.continuous.div (continuous_const.sub hυo.continuous.abs)
      fun y => by linarith [hυ2 y, abs_nonneg (υ y)]
  have hcore : (K 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = pushOff ν c fun t => σ (φ (t, 0)) :=
    funext fun t => by
      rw [← Tk.core 0 t, hT]
      simp [pushOff, hρ0, hυ0]
  refine ⟨K, Tk, ρ, fun y => bandParam δ (υ y), hρb, hρo, hρm, hρ0,
    IntervalSqueeze.isOpenEmbedding_of_strictMono hsc hsm, hsm, congrArg (bandParam δ) hυ0,
    fun y => ?_, hcore, fun t z => ?_, hsg, υ 1, ?_, (hυ2 1).trans (half_lt_self hδ), ?_⟩
  · obtain ⟨h1, h2⟩ := abs_lt.1 (hυr y)
    refine ⟨?_, ?_, abs_bandParam_lt_one (hυ2 y)⟩
    · exact bandParam_strictMonoOn δ (hmem (habs _ (by simp [abs_of_pos hr]))) (hmem (hυ2 y))
        (by linarith)
    · exact bandParam_strictMonoOn δ (hmem (hυ2 y)) (hmem (habs _ (by simp [abs_of_pos hr])))
        (by linarith)
  · rw [hT, hβ _ _ (hφc t _ (hρb z.re))]
    simp only [comp_apply, hσe _ _ (hρb z.re),
      bandHeight_bandParam ((hυ2 z.im).trans (half_lt_self hδ))]
  · exact hυ0 ▸ hυm zero_lt_one
  · -- turn the disc coordinate from `1` to `i`, off the core
    have hTs : ContDiff ℝ ∞ (Tk 0) := Tk.contDiff_apply 0
    have key := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ => K 0)
      (g₂ := fun s t => Tk 0 (t, ((1 - s : ℝ) : ℂ) + (s : ℂ) * Complex.I))
      ((K.contDiff 0).comp contDiff_snd |>.of_le (by norm_cast))
      ((hTs.comp (contDiff_snd.prodMk ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.sub contDiff_fst)).add ((Complex.ofRealCLM.contDiff.comp
          contDiff_fst).mul contDiff_const)))).of_le (by norm_cast))
      (fun _ t => K.periodic 0 t) (fun s t => Tk.periodic 0 t _)
      (u := 0) (u' := 1) fun s _ a b he => by
        rw [← Tk.core] at he
        have h := (Tk.injective he).2.1
        have hre := congrArg Complex.re h
        have him := congrArg Complex.im h
        simp at hre him
        linarith
    simp only [Complex.ofReal_zero, zero_mul, add_zero, sub_zero, Complex.ofReal_one, one_mul,
      sub_self, zero_add] at key
    rw [curveLinkingNumber, curveLinkingNumber, key, hcore]
    congr 3
    funext t
    rw [hT]
    simp [pushOff, hρ0]

/-- **Tubes in the bands of a base knot.**  At every small height the bands about the oval and
about the rim hold tubes about the pushed cores that are products in the band of the knot; the
parallel about the oval links it `b` times, and the pushed cores link as the cores link their
push-offs, by their order of heights. -/
theorem exists_baseTubes (hor : IsOrientedSurface k F ν) (e : StandardCut.carrier 1 ≃ₜ F)
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ p (hp : torusPoint p 0 < Surface.StandardCut.level 1),
      σ p = e ⟨torusPoint p, torusPoint_mem p, hp.le⟩ ∧ ContDiffAt ℝ ∞ σ p ∧
        Injective (fderiv ℝ σ p) ∧ σ p ∉ k.carrier)
    {b n ε₀ : ℤ} (hlk : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber (fun t => σ (0, t)) (pushOff ν ε fun t => σ (0, t)) = b ∧
      curveLinkingNumber (fun t => σ (t - π / 2, π))
          (pushOff ν ε fun t => σ (t - π / 2, π)) = n ∧
      curveLinkingNumber (fun t => σ (0, t)) (pushOff ν ε fun t => σ (t - π / 2, π)) = -ε₀ ∧
      curveLinkingNumber (fun t => σ (t - π / 2, π)) (pushOff ν ε fun t => σ (0, t)) = 0)
    {T : Tube k.toSphere} {δ : ℝ} (hδ : 0 < δ) {β : C(StandardCut.carrier 1 × ℝ, T.exterior)}
    (hβ : ∀ (x : StandardCut.carrier 1) s, (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2 →
      (β (x, s)).1 = stereoInv ((e x : EuclideanSpace ℝ (Fin 3)) +
        (δ * (s / (1 + |s|))) • ν (e x)))
    (hinj : ∀ x y : StandardCut.carrier 1, (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2 →
      (y : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2 → ∀ u v : ℝ, |u| < δ → |v| < δ →
      (e x : EuclideanSpace ℝ (Fin 3)) + u • ν (e x) = e y + v • ν (e y) → x = y ∧ u = v) :
    ∃ η > 0, η ≤ δ / 2 ∧ ∃ sx sy : SignType,
      (∀ c r, 0 < r → |c| + r < η →
        ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (Tk : Tube K) (ρ s : ℝ → ℝ)
          (hρ : ∀ x, |ρ x| < 1 / 4),
          IsOpenEmbedding ρ ∧ StrictMono ρ ∧ ρ 0 = 0 ∧
          IsOpenEmbedding s ∧ StrictMono s ∧ s 0 = bandParam δ c ∧
          (∀ y, bandParam δ (c - r) < s y ∧ s y < bandParam δ (c + r) ∧ |s y| < 1) ∧
          (K 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = pushOff ν c (fun t => σ (0, t)) ∧
          (∀ t z, stereoInv (Tk 0 (t, z)) =
            (β (⟨torusPoint (ρ z.re, t), torusPoint_oval_mem (hρ z.re) t⟩, s z.im)).1) ∧
          curveLinkingNumber (K 0) (fun t => Tk 0 (t, 1)) = b ∧
          SignType.sign (Tk.coreFrameDet 0) = sx) ∧
      (∀ c r, 0 < r → |c| + r < η →
        ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (Tk : Tube K) (ρ s : ℝ → ℝ)
          (hρ : ∀ x, |ρ x| < 1 / 4),
          IsOpenEmbedding ρ ∧ StrictMono ρ ∧ ρ 0 = 0 ∧
          IsOpenEmbedding s ∧ StrictMono s ∧ s 0 = bandParam δ c ∧
          (∀ y, bandParam δ (c - r) < s y ∧ s y < bandParam δ (c + r) ∧ |s y| < 1) ∧
          (K 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = pushOff ν c (fun t => σ (t - π / 2, π)) ∧
          (∀ t z, stereoInv (Tk 0 (t, z)) =
            (β (⟨torusPoint (t - π / 2, π + ρ z.re), torusPoint_rim_mem (hρ z.re) t⟩,
              s z.im)).1) ∧
          SignType.sign (Tk.coreFrameDet 0) = sy) ∧
      ∀ c c', |c| < η → |c'| < η →
        (c ≠ c' →
          curveLinkingNumber (pushOff ν c fun t => σ (0, t))
              (pushOff ν c' fun t => σ (0, t)) = b ∧
          curveLinkingNumber (pushOff ν c fun t => σ (t - π / 2, π))
              (pushOff ν c' fun t => σ (t - π / 2, π)) = n) ∧
        (c < c' → curveLinkingNumber (pushOff ν c fun t => σ (0, t))
          (pushOff ν c' fun t => σ (t - π / 2, π)) = -ε₀) ∧
        (c' < c → curveLinkingNumber (pushOff ν c fun t => σ (0, t))
          (pushOff ν c' fun t => σ (t - π / 2, π)) = 0) := by
  obtain ⟨ηo, hηo, hηoδ, sx, hoval⟩ := exists_coordTube hor e hσ hδ hβ hinj
    (φ := fun p => (p.2, p.1)) (contDiff_snd.prodMk contDiff_fst)
    (fun p => by
      rw [((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).prodMk (hasFDerivAt_fst (p := p))).fderiv]
      exact fun x y h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun t w hw => torusPoint_zero_le (Or.inl (by linarith)))
    (fun t w => (torusPoint_add_two_pi w t).2)
    (fun t t' w w' hw hw' h => by
      obtain ⟨⟨m, hm⟩, ht⟩ := eq_of_torusPoint_eq h
      exact ⟨eq_of_sub_eq_mul_two_pi hw hw' hm, ht⟩)
    fun w hw t => torusPoint_oval_mem hw t
  obtain ⟨ηr, hηr, -, sy, hrim⟩ := exists_coordTube hor e hσ hδ hβ hinj
    (φ := fun p => (p.1 - π / 2, π + p.2))
    ((contDiff_fst.sub contDiff_const).prodMk (contDiff_const.add contDiff_snd))
    (fun p => by
      rw [(((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const (π / 2)).prodMk
        ((hasFDerivAt_snd (p := p)).const_add π)).fderiv]
      exact fun x y h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    (fun t w hw => torusPoint_zero_le (Or.inr (by rw [add_sub_cancel_left]; linarith)))
    (fun t w => by rw [add_sub_right_comm]; exact (torusPoint_add_two_pi _ _).1)
    (fun t t' w w' hw hw' h => by
      obtain ⟨⟨l, hl⟩, m, hm⟩ := eq_of_torusPoint_eq h
      exact ⟨eq_of_sub_eq_mul_two_pi hw hw' (by linarith), l, by linarith⟩)
    fun w hw t => torusPoint_rim_mem hw t
  -- the cores and the linking numbers of their push-offs
  have hν : ContDiff ℝ ∞ ν := hor.2.2.2.1
  set cx : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => σ (0, t) with hcx
  set cy : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => σ (t - π / 2, π) with hcy
  have hx0 : ∀ t, torusPoint (0, t) 0 ≤ 1 / 2 := fun t => torusPoint_zero_le (Or.inl (by norm_num))
  have hy0 : ∀ t, torusPoint (t - π / 2, π) 0 ≤ 1 / 2 :=
    fun t => torusPoint_zero_le (Or.inr (by simp))
  have hsx : ContDiff ℝ ∞ cx := contDiff_iff_contDiffAt.2 fun t =>
    (hσ _ ((hx0 t).trans_lt half_lt_level)).2.1.comp t (contDiffAt_const.prodMk contDiffAt_id)
  have hsy : ContDiff ℝ ∞ cy := contDiff_iff_contDiffAt.2 fun t =>
    (hσ _ ((hy0 t).trans_lt half_lt_level)).2.1.comp t
      ((contDiffAt_id.sub contDiffAt_const).prodMk contDiffAt_const)
  have hpx : Periodic cx (2 * π) := fun t => by
    show σ (0, t + 2 * π) = σ (0, t)
    rw [(hσ _ ((hx0 _).trans_lt half_lt_level)).1, (hσ _ ((hx0 t).trans_lt half_lt_level)).1]
    exact congrArg (fun x => (e x : EuclideanSpace ℝ (Fin 3)))
      (Subtype.ext (torusPoint_add_two_pi 0 t).2)
  have hpy : Periodic cy (2 * π) := fun t => by
    show σ (t + 2 * π - π / 2, π) = σ (t - π / 2, π)
    rw [(hσ _ ((hy0 _).trans_lt half_lt_level)).1, (hσ _ ((hy0 t).trans_lt half_lt_level)).1]
    exact congrArg (fun x => (e x : EuclideanSpace ℝ (Fin 3)))
      (Subtype.ext ((congrArg (fun a => torusPoint (a, π))
        (add_sub_right_comm t (2 * π) (π / 2))).trans (torusPoint_add_two_pi _ _).1))
  have hpush : ∀ p q : ℝ → ℝ × ℝ, (∀ t, torusPoint (p t) 0 ≤ 1 / 2) →
      (∀ t, torusPoint (q t) 0 ≤ 1 / 2) → ∀ s t u v, |u| < δ → |v| < δ →
      σ (p s) + u • ν (σ (p s)) = σ (q t) + v • ν (σ (q t)) → u = v := by
    intro p q hp hq s t u v hu hv h
    rw [(hσ _ ((hp s).trans_lt half_lt_level)).1, (hσ _ ((hq t).trans_lt half_lt_level)).1] at h
    exact (hinj _ _ (hp s) (hq t) u v hu hv h).2
  have hxx := fun {u v : ℝ} (hu : |u| < δ) (hv : |v| < δ) =>
    curveLinkingNumber_push hν hsx hsx hpx hpx (hpush _ _ hx0 hx0)
      (hlk.mono fun _ h => h.1) (hlk.mono fun _ h => h.1) hu hv
  have hyy := fun {u v : ℝ} (hu : |u| < δ) (hv : |v| < δ) =>
    curveLinkingNumber_push hν hsy hsy hpy hpy (hpush _ _ hy0 hy0)
      (hlk.mono fun _ h => h.2.1) (hlk.mono fun _ h => h.2.1) hu hv
  have hxy := fun {u v : ℝ} (hu : |u| < δ) (hv : |v| < δ) =>
    curveLinkingNumber_push hν hsx hsy hpx hpy (hpush _ _ hx0 hy0)
      (hlk.mono fun _ h => h.2.2.1) (hlk.mono fun _ h => h.2.2.2) hu hv
  refine ⟨min ηo ηr, lt_min hηo hηr, (min_le_left _ _).trans hηoδ, sx, sy, fun c r hr hcr => ?_,
    fun c r hr hcr => ?_, fun c c' hc hc' => ?_⟩
  · obtain ⟨K, Tk, ρ, s, hρ, h1, h2, h3, h4, h5, h6, h7, hK, h8, hsg, v, hcv, hv, hpar⟩ :=
      hoval c r hr (hcr.trans_le (min_le_left _ _))
    refine ⟨K, Tk, ρ, s, hρ, h1, h2, h3, h4, h5, h6, h7, hK, h8, hpar.trans ?_, hsg⟩
    exact (hxx (by linarith [hcr.trans_le ((min_le_left _ _).trans hηoδ), abs_nonneg c]) hv).1 hcv
  · obtain ⟨K, Tk, ρ, s, hρ, h1, h2, h3, h4, h5, h6, h7, hK, h8, hsg, -⟩ :=
      hrim c r hr (hcr.trans_le (min_le_right _ _))
    refine ⟨K, Tk, ρ, s, hρ, h1, h2, h3, h4, h5, h6, h7, ?_, h8, hsg⟩
    simpa using hK
  · have hu : |c| < δ := by linarith [hc.trans_le ((min_le_left _ _).trans hηoδ)]
    have hu' : |c'| < δ := by linarith [hc'.trans_le ((min_le_left _ _).trans hηoδ)]
    refine ⟨fun hne => ?_, (hxy hu hu').1, (hxy hu hu').2⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(hxx hu hu').1 h, (hyy hu hu').1 h⟩
    · exact ⟨(hxx hu hu').2 h, (hyy hu hu').2 h⟩

end FarTopology.Rank.Base

end
