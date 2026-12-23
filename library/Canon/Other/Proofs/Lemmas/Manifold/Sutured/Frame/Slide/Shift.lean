import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChartFlow

/-!
# The translation of a slide

A translation along the real axis of the coordinates `(z, x)` by `L x` for `-1 ≤ im z ≤ 1`, that
fades out up to `|im z| = 2` and is cut off inside the box `|re z| < Λ`, `|im z| < 3`, `|x| < 1`.

## Main results

* `Canon.Sutured.exists_slideShift`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A flow on the line of speed at most one, which is one on `[a, b]`, with
support in `(a', b')`. -/
private theorem exists_cutTranslation {a b a' b' : ℝ} (ha : a' < a) (hb : b < b') :
    ∃ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ y, Φ (0, y) = y) ∧
      (∀ c d y, Φ (c + d, y) = Φ (c, Φ (d, y))) ∧
      (∃ C ⊆ Ioo a' b', IsCompact C ∧ ∀ c, ∀ y ∉ C, Φ (c, y) = y) ∧
      ∀ c y, 0 ≤ c → a ≤ y → y + c ≤ b → Φ (c, y) = y + c := by
  obtain ⟨χ, hχ, hχ1, hχc, hχs⟩ := exists_contDiff_bump (isCompact_Icc (a := a) (b := b))
    (isOpen_Ioo (a := a') (b := b')) fun x hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  obtain ⟨g, hgs, hg0, hga, -, hgfix, hguniq⟩ := exists_fieldFlow hχ hχc
  refine ⟨fun p => g p.1 p.2, hgs, hg0, hga, ⟨tsupport χ, hχs, hχc, hgfix⟩,
    fun c y hc hy hyc => ?_⟩
  have h := hguniq (fun s => y + s) c hc fun s hs => ((hasDerivAt_id' s).const_add y).congr_deriv
    (hχ1.self_of_nhdsSet _ ⟨by linarith [hs.1], by linarith [hs.2]⟩).symm
  simpa using h

/-- **The translation of a slide.** -/
theorem exists_slideShift {Λ : ℝ} {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L)
    (hrange : ∀ x, L x ∈ Icc 0 (Λ - 1)) (htop : ∀ x, 3 / 4 ≤ x → L x = 0) :
    ∃ (g : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (C : Set (ℂ × ℝ)), IsCompact C ∧
      C ⊆ {p | |p.1.re| < Λ ∧ |p.1.im| < 3 ∧ |p.2| < 1} ∧ (∀ p ∉ C, g p = p) ∧
      (∀ p, (g p).1.im = p.1.im ∧ (g p).2 = p.2) ∧
      (∀ p : ℂ × ℝ, 2 ≤ |p.1.im| ∨ 3 / 4 ≤ p.2 → g p = p) ∧ (∀ p, L p.2 = 0 → g p = p) ∧
      ∀ p : ℂ × ℝ, 0 ≤ p.2 → -(Λ / 2) ≤ p.1.re →
        p.1.re + L p.2 * smoothTransition (2 - p.1.im) ≤ Λ - 3 / 4 → -1 ≤ p.1.im →
        g p = (p.1 + ((L p.2 * smoothTransition (2 - p.1.im) : ℝ) : ℂ), p.2) := by
  have hΛ : 1 ≤ Λ := by linarith [(hrange 0).1, (hrange 0).2]
  obtain ⟨Φ, hΦ, h0, hadd, ⟨C₁, hC₁, hC₁c, hfix⟩, htr⟩ := exists_cutTranslation
    (a := -(Λ / 2)) (b := Λ - 3 / 4) (a' := -(3 * Λ / 4)) (b' := Λ - 1 / 2) (by linarith)
    (by linarith)
  set c : ℂ × ℝ → ℝ := fun p => L p.2 *
    (smoothTransition (2 - p.1.im) * smoothTransition (2 + p.1.im)) * smoothTransition (4 * p.2 + 1)
    with hc
  have hre : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hcs : ContDiff ℝ ∞ c := ((hL.comp contDiff_snd).mul
    ((smoothTransition.contDiff.comp (contDiff_const.sub him)).mul
      (smoothTransition.contDiff.comp (contDiff_const.add him)))).mul
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_snd).add contDiff_const))
  have hcsupp : ∀ p : ℂ × ℝ, c p ≠ 0 →
      |p.1.im| < 2 ∧ -(1 / 4) < p.2 ∧ p.2 < 3 / 4 := fun p hp => by
    simp only [hc, mul_ne_zero_iff] at hp
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hp
    have hh : ∀ {v : ℝ}, smoothTransition v ≠ 0 → 0 < v := fun {v} hv =>
      not_le.1 fun h => hv (smoothTransition.zero_of_nonpos h)
    refine ⟨abs_lt.2 ⟨by linarith [hh h3], by linarith [hh h2]⟩, by linarith [hh h4],
      not_le.1 fun h => h1 (htop _ h)⟩
  set T : (ℝ → ℝ) → ℂ × ℝ → ℂ × ℝ := fun s p =>
    (⟨Φ (s (c p), p.1.re), p.1.im⟩, p.2) with hT
  have hTs : ∀ {s : ℝ → ℝ}, ContDiff ℝ ∞ s → ContDiff ℝ ∞ (T s) := fun {s} hs => by
    have : ContDiff ℝ ∞ fun p : ℂ × ℝ =>
        (Complex.equivRealProdCLM.symm (Φ (s (c p), p.1.re), p.1.im), p.2) :=
      (Complex.equivRealProdCLM.symm.contDiff.comp
        ((hΦ.comp ((hs.comp hcs).prodMk hre)).prodMk him)).prodMk contDiff_snd
    convert this using 1
    funext p
    exact Prod.ext (Complex.ext (by simp [hT]) (by simp [hT])) rfl
  let g : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
    { toFun := T id
      invFun := T fun v => -v
      left_inv := fun p => by
        refine Prod.ext (Complex.ext ?_ rfl) rfl
        show Φ (-c p, Φ (c p, p.1.re)) = p.1.re
        rw [← hadd, neg_add_cancel, h0]
      right_inv := fun p => by
        refine Prod.ext (Complex.ext ?_ rfl) rfl
        show Φ (c p, Φ (-c p, p.1.re)) = p.1.re
        rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := (hTs contDiff_id).contMDiff
      contMDiff_invFun := (hTs contDiff_neg).contMDiff }
  set C : Set (ℂ × ℝ) := (Complex.equivRealProdCLM.symm '' (C₁ ×ˢ Icc (-2 : ℝ) 2)) ×ˢ
    Icc (-(1 / 4) : ℝ) (3 / 4)
  have hgfix : ∀ p, c p = 0 → g p = p := fun p hp => by
    refine Prod.ext (Complex.ext ?_ rfl) rfl
    show Φ (c p, p.1.re) = p.1.re
    rw [hp, h0]
  refine ⟨g, C, ((hC₁c.prod isCompact_Icc).image
    Complex.equivRealProdCLM.symm.continuous).prod isCompact_Icc, ?_, fun p hp => ?_,
    fun p => ⟨rfl, rfl⟩, fun p hp => hgfix p (by_contra fun h => ?_),
    fun p hp => hgfix p (by simp [hc, hp]), fun p hx hy hy' ht => ?_⟩
  · rintro ⟨z, x⟩ ⟨⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, hx⟩
    have hu' := hC₁ hu
    exact ⟨by simpa using abs_lt.2 ⟨by linarith [hu'.1], by linarith [hu'.2]⟩,
      by simpa using abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩,
      abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩
  · by_cases h : c p = 0
    · exact hgfix p h
    · obtain ⟨h1, h2, h3⟩ := hcsupp p h
      refine Prod.ext (Complex.ext (hfix _ _ fun hu => hp ⟨⟨(p.1.re, p.1.im), ⟨hu,
        abs_le.1 h1.le⟩, Complex.ext (by simp) (by simp)⟩, h2.le, h3.le⟩) rfl) rfl
  · obtain ⟨h1, -, h3⟩ := hcsupp p h
    rcases hp with hp | hp <;> linarith
  · have hcp : c p = L p.2 * smoothTransition (2 - p.1.im) := by
      simp [hc, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 + p.1.im by linarith),
        smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 4 * p.2 + 1 by linarith)]
    refine Prod.ext (Complex.ext ?_ (show p.1.im = _ by simp)) rfl
    show Φ (c p, p.1.re) = _
    rw [htr (c p) p.1.re (hcp ▸ mul_nonneg (hrange _).1 (smoothTransition.nonneg _)) hy
      (hcp ▸ hy'), hcp]
    simp

end Canon.Sutured

end
