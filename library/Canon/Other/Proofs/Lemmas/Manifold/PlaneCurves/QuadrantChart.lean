import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfDiscChart

/-!
# A disc with two sides as a quadrant

A disc of the plane cut out by `A ≤ 0 ≤ B`, whose rim is one arc of zeros of `A` and one of zeros
of `B`, is read as the closed quadrant with one corner at infinity.

Route: the disc has half disc coordinates, and the Cayley map carries the quadrant onto the half
disc less one of its ends.

## Main results

* `Canon.PlaneCurves.exists_quadrantChart`
-/

noncomputable section

open Complex Set Filter Function Metric Topology
open scoped ContDiff ComplexConjugate

namespace Canon.PlaneCurves

/-- The Cayley map, from the plane less `-1` onto the plane less `1`. -/
private def cayley : OpenPartialHomeomorph ℂ ℂ where
  toFun w := (w - 1) / (w + 1)
  invFun z := (1 + z) / (1 - z)
  source := {-1}ᶜ
  target := {1}ᶜ
  map_source' w hw h := by
    have h0 : w + 1 ≠ 0 := fun e => hw (eq_neg_of_add_eq_zero_left e)
    rw [mem_singleton_iff, div_eq_one_iff_eq h0] at h
    exact two_ne_zero (α := ℂ) (by linear_combination -h)
  map_target' z hz h := by
    have h0 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    rw [mem_singleton_iff, div_eq_iff h0] at h
    exact two_ne_zero (α := ℂ) (by linear_combination h)
  left_inv' w hw := by
    have h0 : w + 1 ≠ 0 := fun e => hw (eq_neg_of_add_eq_zero_left e)
    field_simp
    ring
  right_inv' z hz := by
    have h0 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    field_simp
    ring
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := (continuousOn_id.sub continuousOn_const).div
    (continuousOn_id.add continuousOn_const) fun w hw e => hw (eq_neg_of_add_eq_zero_left e)
  continuousOn_invFun := (continuousOn_const.add continuousOn_id).div
    (continuousOn_const.sub continuousOn_id) fun z hz => sub_ne_zero.2 (Ne.symm hz)

/-- The Cayley map sends the right half plane to the disc and keeps the sign of the imaginary
part. -/
private theorem cayley_signs {w : ℂ} (hw : w ≠ -1) :
    (‖cayley w‖ < 1 ↔ 0 < w.re) ∧ (‖cayley w‖ = 1 ↔ w.re = 0) ∧
      (0 < (cayley w).im ↔ 0 < w.im) ∧ ((cayley w).im = 0 ↔ w.im = 0) := by
  have h0 : w + 1 ≠ 0 := fun e => hw (eq_neg_of_add_eq_zero_left e)
  have hn := normSq_pos.2 h0
  have hnorm : ‖w + 1‖ ^ 2 - ‖w - 1‖ ^ 2 = 4 * w.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, sub_re, sub_im, one_re,
      one_im]
    ring
  have him : (cayley w).im = 2 * w.im / normSq (w + 1) := by
    show ((w - 1) / (w + 1)).im = _
    rw [Complex.div_im, ← sub_div]
    congr 1
    simp
    ring
  have hpos := norm_pos_iff.2 h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · show ‖(w - 1) / (w + 1)‖ < 1 ↔ _
    rw [norm_div, div_lt_one hpos, ← sq_lt_sq₀ (norm_nonneg _) hpos.le]
    constructor <;> intro h <;> linarith
  · show ‖(w - 1) / (w + 1)‖ = 1 ↔ _
    rw [norm_div, div_eq_one_iff_eq hpos.ne', ← sq_eq_sq₀ (norm_nonneg _) hpos.le]
    constructor <;> intro h <;> linarith
  · rw [him, div_pos_iff_of_pos_right hn, mul_pos_iff_of_pos_left two_pos]
  · rw [him, div_eq_zero_iff, or_iff_left hn.ne', mul_eq_zero, or_iff_right two_ne_zero]

/-- A disc bounded by one arc of regular zeros of `A` and by zeros of `B` crossing it, with
`A ≤ 0 ≤ B` on it, is in smooth coordinates the closed quadrant with one corner at infinity. -/
theorem exists_quadrantChart {A B : ℂ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    {d : ℂ → ℂ} (hd : IsDiscMap d)
    (hΔ : d '' closedBall 0 1 = {w | A w ≤ 0 ∧ 0 ≤ B w})
    (hrA : ∀ w, A w = 0 → fderiv ℝ A w ≠ 0) (hrB : ∀ w, B w = 0 → fderiv ℝ B w ≠ 0)
    (hcross : ∀ w, A w = 0 → B w = 0 →
      Surjective (fderiv ℝ (fun u => (A u, B u)) w))
    (hconn : IsPreconnected {w | A w = 0 ∧ 0 ≤ B w})
    (hbottom : ∃ w, A w = 0 ∧ 0 < B w) (hedge : ∃ w, A w < 0 ∧ B w = 0)
    {c₀ : ℂ} (hc₀ : A c₀ = 0 ∧ B c₀ = 0) :
    ∃ (Q : OpenPartialHomeomorph ℂ ℂ) (c : ℂ), ContDiffOn ℝ ∞ Q Q.source ∧
      ContDiffOn ℝ ∞ Q.symm Q.target ∧ {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} ⊆ Q.source ∧ Q 0 = c₀ ∧
      c ≠ c₀ ∧ A c = 0 ∧ B c = 0 ∧
      Q '' {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} = {w | A w ≤ 0 ∧ 0 ≤ B w} \ {c} ∧
      (∀ z ∈ Q.source, (0 < B (Q z) ↔ 0 < z.im) ∧ (B (Q z) = 0 ↔ z.im = 0)) ∧
      ∀ z ∈ Q.source, 0 ≤ z.im →
        (A (Q z) < 0 ↔ 0 < z.re) ∧ (A (Q z) = 0 ↔ z.re = 0) := by
  obtain ⟨e, V, he, he', hV, hHV, hVS, heH, hsigns⟩ := exists_halfDiscChart hA hB hd
    (fun w hw => (hΔ.subset hw).symm)
    (fun w _ => Eventually.of_forall fun v h1 h2 => hΔ.superset ⟨h2, h1⟩) hrA hrB hcross
    (by
      convert hconn using 1
      rw [hΔ]
      exact Set.ext fun w => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩)
    (hbottom.imp fun w h => ⟨hΔ.superset ⟨h.1.le, h.2.le⟩, h.1⟩)
    (hedge.imp fun w h => ⟨hΔ.superset ⟨h.1.le, h.2.ge⟩, h.2⟩)
  have hmem : ∀ {z : ℂ}, z ∈ upperHalfBall ↔ ‖z‖ ≤ 1 ∧ 0 ≤ z.im := fun {z} => by
    simp [upperHalfBall]
  -- put the given corner at `-1`
  obtain ⟨m, hm, hm', hmn, hmi, hm0⟩ : ∃ m : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ m ∧ ContDiff ℝ ∞ m.symm ∧
      (∀ z, ‖m z‖ = ‖z‖) ∧ (∀ z, (m z).im = z.im) ∧ e (m (-1)) = c₀ := by
    obtain ⟨u, hu, huc⟩ := heH.superset
      (hΔ.superset (show A c₀ ≤ 0 ∧ 0 ≤ B c₀ from ⟨hc₀.1.le, hc₀.2.ge⟩))
    obtain ⟨⟨-, hi⟩, hrest⟩ := hsigns u (hHV hu)
    have hi0 : u.im = 0 := hi.1 (huc ▸ hc₀.2)
    have hu1 : |u.re| = 1 := by
      rw [Complex.abs_re_eq_norm.2 hi0]
      exact (hrest hi0.ge).2.1 (huc ▸ hc₀.1)
    rcases eq_or_eq_neg_of_abs_eq hu1 with h | h
    · let R : ℂ ≃ₜ ℂ :=
        { toFun := fun w => -conj w
          invFun := fun w => -conj w
          left_inv := fun w => by simp
          right_inv := fun w => by simp
          continuous_toFun := continuous_conj.neg
          continuous_invFun := continuous_conj.neg }
      refine ⟨R, conjCLE.contDiff.neg, conjCLE.contDiff.neg, fun z => by simp [R],
        fun z => by simp [R], ?_⟩
      rw [← huc]
      exact congrArg e (Complex.ext (by simp [R, h]) (by simp [R, hi0]))
    · refine ⟨.refl ℂ, contDiff_id, contDiff_id, fun z => rfl, fun z => rfl, ?_⟩
      rw [← huc]
      exact congrArg e (Complex.ext (by simp [h]) (by simp [hi0]))
  set T := (cayley.trans m.toOpenPartialHomeomorph).trans (e.restrOpen V hV)
  have hTsrc : T.source = {w | w ≠ -1 ∧ m (cayley w) ∈ V} := Set.ext fun w =>
    ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, trivial⟩, hVS h.2, h.2⟩⟩
  have hquad : ∀ w : ℂ, 0 ≤ w.re ∧ 0 ≤ w.im ↔
      w ≠ -1 ∧ m (cayley w) ∈ upperHalfBall := fun w => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hne : w ≠ -1 := fun e => by
        rw [e] at h
        norm_num at h
      obtain ⟨h1, h2, h3, h4⟩ := cayley_signs hne
      refine ⟨hne, hmem.2 ⟨?_, ?_⟩⟩
      · rw [hmn]
        rcases h.1.eq_or_lt with hr | hr
        exacts [(h2.2 hr.symm).le, (h1.2 hr).le]
      · rw [hmi]
        rcases h.2.eq_or_lt with hi | hi
        exacts [(h4.2 hi.symm).ge, (h3.2 hi).le]
    · obtain ⟨hn, hi⟩ := hmem.1 h.2
      rw [hmn] at hn
      rw [hmi] at hi
      obtain ⟨h1, h2, h3, h4⟩ := cayley_signs h.1
      constructor
      · rcases hn.eq_or_lt with hr | hr
        exacts [(h2.1 hr).ge, (h1.1 hr).le]
      · rcases hi.eq_or_lt with hr | hr
        exacts [(h4.1 hr.symm).ge, (h3.1 hr).le]
  have h1 : m 1 ∈ upperHalfBall := hmem.2 ⟨by rw [hmn, norm_one], by rw [hmi, one_im]⟩
  obtain ⟨⟨-, hB1⟩, hA1⟩ := hsigns _ (hHV h1)
  refine ⟨T, e (m 1), ?_, ?_, fun w hw => ?_, ?_, fun h => ?_,
    (hA1 (hmem.1 h1).2).2.2 (by rw [hmn, norm_one]), hB1.2 (by rw [hmi, one_im]), ?_,
    fun w hw => ?_, fun w hw hi => ?_⟩
  · show ContDiffOn ℝ ∞ (fun w => e (m ((w - 1) * (w + 1)⁻¹))) T.source
    exact he.comp (hm.comp_contDiffOn ((contDiffOn_id.sub contDiffOn_const).mul
      ((contDiffOn_id.add contDiffOn_const).inv fun w (hw : w ∈ T.source) e =>
        hw.1.1 (eq_neg_of_add_eq_zero_left e)))) fun w hw => hVS hw.2.2
  · show ContDiffOn ℝ ∞ (fun z => (1 + m.symm (e.symm z)) * (1 - m.symm (e.symm z))⁻¹) T.target
    have hsymm : ContDiffOn ℝ ∞ (fun z => m.symm (e.symm z)) T.target :=
      hm'.comp_contDiffOn (he'.mono fun z hz => hz.1.1)
    exact (contDiffOn_const.add hsymm).mul ((contDiffOn_const.sub hsymm).inv
      fun z (hz : z ∈ T.target) => sub_ne_zero.2 (Ne.symm hz.2.2))
  · rw [hTsrc]
    exact ⟨((hquad w).1 hw).1, hHV ((hquad w).1 hw).2⟩
  · show e (m (((0 : ℂ) - 1) / (0 + 1))) = c₀
    rw [show ((0 : ℂ) - 1) / (0 + 1) = -1 by norm_num]
    exact hm0
  · rw [← hm0] at h
    have hm1 : m (-1) ∈ upperHalfBall :=
      hmem.2 ⟨by rw [hmn, norm_neg, norm_one], by rw [hmi]; simp⟩
    have := m.injective (e.injOn (hVS (hHV h1)) (hVS (hHV hm1)) h)
    norm_num at this
  · rw [← hΔ, ← heH]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hne, hH⟩ := (hquad w).1 hw
      refine ⟨⟨_, hH, rfl⟩, fun h => ?_⟩
      exact cayley.map_source hne (m.injective (e.injOn (hVS (hHV hH)) (hVS (hHV h1)) h))
    · rintro ⟨⟨u, hu, rfl⟩, hne⟩
      have hu1 : m.symm u ≠ 1 := fun h => hne (by rw [← h, m.apply_symm_apply]; rfl)
      refine ⟨cayley.symm (m.symm u), (hquad _).2 ⟨cayley.map_target hu1, ?_⟩, ?_⟩
      · rwa [cayley.right_inv hu1, m.apply_symm_apply]
      · show e (m (cayley (cayley.symm (m.symm u)))) = e u
        rw [cayley.right_inv hu1, m.apply_symm_apply]
  · rw [hTsrc] at hw
    obtain ⟨-, -, h3, h4⟩ := cayley_signs hw.1
    obtain ⟨⟨hpos, hzero⟩, -⟩ := hsigns _ hw.2
    exact ⟨hpos.trans (by rw [hmi]; exact h3), hzero.trans (by rw [hmi]; exact h4)⟩
  · rw [hTsrc] at hw
    obtain ⟨h1', h2', h3, h4⟩ := cayley_signs hw.1
    have hi' : 0 ≤ (m (cayley w)).im := by
      rw [hmi]
      rcases hi.eq_or_lt with h | h
      exacts [(h4.2 h.symm).ge, (h3.2 h).le]
    obtain ⟨hApos, hAzero⟩ := (hsigns _ hw.2).2 hi'
    rw [hmn] at hApos hAzero
    refine ⟨?_, hAzero.trans h2'⟩
    show A (e (m (cayley w))) < 0 ↔ _
    rw [← h1', lt_iff_le_and_ne, ← not_lt, hApos, Ne, hAzero, not_lt, ← lt_iff_le_and_ne]

end Canon.PlaneCurves

end
