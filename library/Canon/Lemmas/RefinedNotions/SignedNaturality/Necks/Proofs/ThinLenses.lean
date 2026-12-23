/-
The two lenses between the lower circles of a thin triple.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.ThinDiscs
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkTimes

/-!
# The lenses of a thin triple

On the circles of a thin triple the holomorphic discs of the torus with different corners are the
translates of two injective ones, with the same corners.  Each is in a chart, and they meet at the
corners alone.

## Main definitions and results

* `RefinedNotions.SignedNecks.AreLenses`: two such discs.
* `RefinedNotions.SignedNecks.exists_areLenses`: the circles of a thin triple have them.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab AngleTorus
open FurtherProofs.NeckTriangles
open scoped Real Manifold

noncomputable section

namespace RefinedNotions.SignedNecks

/-- Two injective discs of the torus on the first two circles, from `p` to `q`, that are in charts
and meet at `p` and `q` alone, such that all discs with different corners are their translates. -/
structure AreLenses (T : MarkedCircles) (p q : AngleTorus)
    (e : Bool → C(closedBall (0 : ℂ) 1, AngleTorus)) : Prop where
  /-- They are discs. -/
  mem_discs : ∀ s, e s ∈ T.discs 0 1 p q
  /-- They are injective. -/
  injective : ∀ s, Function.Injective (e s)
  /-- Each is in the chart at one of its points. -/
  subset_chart : ∀ s, ∃ z, range (e s) ⊆ (chartAt ℂ (e s z)).source
  /-- They meet at the corners alone. -/
  eq_or_eq : ∀ r ∈ range (e true), r ∈ range (e false) → r = p ∨ r = q
  /-- There are no others. -/
  isTranslate : ∀ i j, i < j → ∀ x y, x ≠ y → ∀ v ∈ T.discs i j x y,
    i = 0 ∧ j = 1 ∧ x = p ∧ y = q ∧ ∃ s, IsTranslate (e s) v

variable {h R : ℝ} {q : Fin 3 → ℂ} (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R)

/-- **The lenses of a thin triple.** -/
theorem exists_areLenses : ∃ e, AreLenses (thinCircles h0 h1 hq) (proj (-(π / 2 : ℝ)))
    (proj (π / 2 : ℝ)) e := by
  have hπ := Real.pi_gt_three
  obtain ⟨e, he, hd⟩ := exists_thinDiscs h0 (h1.trans (by norm_num))
  have him : ∀ {w : ℂ}, w.im ∈ uIcc 0 (h * thinHeight w.re) → |w.im| ≤ 1 := fun {w} hw => by
    have h2 := abs_sub_left_of_mem_uIcc hw
    rw [sub_zero, sub_zero, abs_mul, abs_of_pos h0] at h2
    exact h2.trans (mul_le_one₀ (h1.trans (by norm_num)) (abs_nonneg _) (abs_thinHeight_le_one _))
  -- the middle of a lens
  have hchart : ∀ k, ∃ z, range (e k) ⊆ (chartAt ℂ (e k z)).source := fun k => by
    set m : ℝ := ![0, -π] k
    have hm : (∀ x ∈ uIcc (-(π / 2)) (![π / 2, -(3 * π / 2)] k), |x - m| ≤ π / 2) ∧
        m ∈ uIcc (-(π / 2)) (![π / 2, -(3 * π / 2)] k) := by
      fin_cases k
      · simp only [m, Fin.zero_eta, Matrix.cons_val_zero, mem_uIcc, abs_le]
        exact ⟨fun x hx => by rcases hx with hx | hx <;> constructor <;> linarith [hx.1, hx.2],
          Or.inl ⟨by linarith, by linarith⟩⟩
      · simp only [m, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_uIcc, abs_le]
        exact ⟨fun x hx => by rcases hx with hx | hx <;> constructor <;> linarith [hx.1, hx.2],
          Or.inr ⟨by linarith, by linarith⟩⟩
    obtain ⟨z, hz⟩ : proj (m : ℂ) ∈ range (e k) := by
      rw [(he k).2.2.2]
      exact ⟨m, ⟨by simpa using hm.2, by simp⟩, rfl⟩
    refine ⟨z, ?_⟩
    rw [hz, (he k).2.2.2]
    rintro _ ⟨w, ⟨hre, hw⟩, rfl⟩
    refine (chartAt_proj_eq_sub ?_).1
    have h2 := Complex.norm_le_abs_re_add_abs_im (w - m)
    rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at h2
    linarith [hm.1 _ hre, him hw]
  refine ⟨fun s => e (cond s 0 1), fun s => ⟨(he _).1, (he _).2.1⟩, fun s => (he _).2.2.1,
    fun s => hchart _, fun r hr hr' => ?_, fun i j hij x y hxy v ⟨hv, hol⟩ => ?_⟩
  · rw [(he _).2.2.2] at hr hr'
    obtain ⟨w, ⟨hw, hwi⟩, rfl⟩ := hr
    obtain ⟨u, ⟨hu, -⟩, huw⟩ := hr'
    have h2 : Real.cos u.re = Real.cos w.re := by
      have h3 : Circle.exp u.re = Circle.exp w.re := congrArg Prod.fst huw
      have h4 := congrArg (fun t : Circle => (t : ℂ).re) h3
      rwa [Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_re] at h4
    replace hw : w.re ∈ uIcc (-(π / 2)) (π / 2) := hw
    replace hu : u.re ∈ uIcc (-(π / 2)) (-(3 * π / 2)) := hu
    rw [uIcc_of_le (by linarith)] at hw
    rw [uIcc_of_ge (by linarith)] at hu
    have h3 : Real.cos w.re = 0 := by
      refine le_antisymm ?_ (Real.cos_nonneg_of_mem_Icc hw)
      rw [← h2, ← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hu.2]) (by linarith [hu.1])
    have h4 : w.im = 0 := by simpa [thinHeight_eq_zero_iff.2 h3] using hwi
    have h5 : w = (w.re : ℝ) := Complex.ext (by simp) (by simp [h4])
    have h6 : |w.re| = π / 2 := by
      refine Real.injOn_cos ⟨abs_nonneg _, (abs_le.2 hw).trans (by linarith)⟩
        ⟨by linarith, by linarith⟩ ?_
      rw [Real.cos_abs, h3, Real.cos_pi_div_two]
    rw [h5]
    rcases (abs_eq (by linarith)).1 h6 with h7 | h7 <;> rw [h7]
    exacts [Or.inr rfl, Or.inl (by rw [Complex.ofReal_neg])]
  · have hx := hv.1 ⟨-Complex.I, by simp⟩ rfl
    have hy := hv.2.1 ⟨Complex.I, by simp⟩ rfl
    by_cases hj : j = 2
    · subst hj
      exact absurd (hx.symm.trans ((eq_of_thinTriple_upper hij hv hol _ _).trans hy)) hxy
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    rcases hd v ⟨⟨x, y, hv⟩, hol⟩ with hc | ⟨k, hk⟩
    · exact absurd (hx.symm.trans ((hc _ _).trans hy)) hxy
    · obtain ⟨⟨hm, hp⟩, -⟩ := corners_of_isTranslate hk
      refine ⟨rfl, rfl, hx.symm.trans (hm.trans ((he k).1.1 _ rfl)),
        hy.symm.trans (hp.trans ((he k).1.2.1 _ rfl)), ?_⟩
      fin_cases k
      exacts [⟨true, hk⟩, ⟨false, hk⟩]

end RefinedNotions.SignedNecks
