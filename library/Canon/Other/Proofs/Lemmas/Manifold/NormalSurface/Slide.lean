import Canon.Other.Proofs.Lemmas.Manifold.NormalSurface.ElementaryDisc
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Elementary discs by sliding along joins

A tetrahedron is the join of the part cut off and the part left, and sliding along the segments of
the join keeps every face. So a disc that is met once by each of these segments, in particular the
zero set of the largest of linear forms that separate the two parts, is an elementary disc.

## Main results

* `Canon.exists_homeomorph_slide`
* `Canon.Triangulation.isElementaryDisc_of_forms`
-/

open Set Topology Filter

namespace Canon

variable {V : Type*} [Fintype V] [DecidableEq V] {s U : Finset V}

/-- The mass of a point on a set of vertices. -/
private def mass (U : Finset V) (x : V → ℝ) : ℝ := ∑ v ∈ U, x v

private theorem mass_add_mass (hU : U ⊆ s) {x : V → ℝ} (hx : x ∈ closedSimplex s) :
    mass U x + mass (s \ U) x = 1 := by
  rw [mass, mass, add_comm, Finset.sum_sdiff hU,
    Finset.sum_subset (Finset.subset_univ s) fun v _ hv ↦ hx.2 v hv]
  exact hx.1.2

omit [DecidableEq V] in
private theorem mass_nonneg (W : Finset V) {x : V → ℝ} (hx : x ∈ closedSimplex s) :
    0 ≤ mass W x :=
  Finset.sum_nonneg fun v _ ↦ hx.1.1 v

omit [Fintype V] [DecidableEq V] in
private theorem continuous_mass (W : Finset V) : Continuous (mass W) :=
  continuous_finsetSum _ fun v _ ↦ continuous_apply v

/-- The middle point on the segment of the join through a point. -/
private noncomputable def middle (U s : Finset V) (x : V → ℝ) : V → ℝ :=
  fun v ↦ if v ∈ U then x v / (2 * mass U x) else x v / (2 * mass (s \ U) x)

/-- The weight of a vertex when the part cut off has weight `c` and the rest `1 - c`. -/
private def slideWeight (U : Finset V) (c : ℝ) (v : V) : ℝ := if v ∈ U then c else 1 - c

/-- The denominator of a slide. -/
private def slideTotal (U s : Finset V) (c : ℝ) (x : V → ℝ) : ℝ :=
  c * mass U x + (1 - c) * mass (s \ U) x

/-- The point slid along its segment by the weights `c` and `1 - c`. -/
private noncomputable def slide (U s : Finset V) (c : ℝ) (x : V → ℝ) : V → ℝ :=
  fun v ↦ slideWeight U c v * x v / slideTotal U s c x

private theorem slideTotal_pos (hU : U ⊆ s) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {x : V → ℝ}
    (hx : x ∈ closedSimplex s) : 0 < slideTotal U s c x := by
  obtain ⟨hc0, hc1⟩ := hc
  have h1 := mass_add_mass hU hx
  have hA := mass_nonneg U hx
  have hB := mass_nonneg (s \ U) hx
  unfold slideTotal
  rcases hA.eq_or_lt with h | h
  · rw [← h] at h1 ⊢
    simp only [zero_add] at h1
    rw [h1]
    linarith
  · nlinarith [mul_pos hc0 h, mul_nonneg (sub_nonneg.2 hc1.le) hB]

omit [Fintype V] in
private theorem mass_slide (c : ℝ) (x : V → ℝ) :
    mass U (slide U s c x) = c * mass U x / slideTotal U s c x ∧
      mass (s \ U) (slide U s c x) = (1 - c) * mass (s \ U) x / slideTotal U s c x := by
  simp only [mass, slide, ← Finset.sum_div, Finset.mul_sum]
  exact ⟨congrArg (· / _) (Finset.sum_congr rfl fun v hv ↦ by rw [slideWeight, if_pos hv]),
    congrArg (· / _) (Finset.sum_congr rfl fun v hv ↦ by
      rw [slideWeight, if_neg (Finset.mem_sdiff.1 hv).2])⟩

private theorem slide_mem (hU : U ⊆ s) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {x : V → ℝ}
    (hx : x ∈ closedSimplex s) (t : Finset V) :
    slide U s c x ∈ closedSimplex s ∧
      (slide U s c x ∈ closedSimplex t ↔ x ∈ closedSimplex t) := by
  obtain ⟨hc0, hc1⟩ := hc
  have hT := slideTotal_pos hU ⟨hc0, hc1⟩ hx
  have hw : ∀ v, 0 < slideWeight U c v := fun v ↦ by
    unfold slideWeight; split_ifs <;> linarith
  have h0 : ∀ v, slide U s c x v = 0 ↔ x v = 0 := fun v ↦ by
    simp [slide, (hw v).ne', hT.ne']
  have hstd : slide U s c x ∈ stdSimplex ℝ V := by
    refine ⟨fun v ↦ div_nonneg (mul_nonneg (hw v).le (hx.1.1 v)) hT.le, ?_⟩
    rw [← Finset.sum_subset (Finset.subset_univ s) fun v _ hv ↦ (h0 v).2 (hx.2 v hv),
      ← Finset.sum_sdiff hU]
    change mass (s \ U) (slide U s c x) + mass U (slide U s c x) = 1
    rw [(mass_slide c x).1, (mass_slide c x).2, ← add_div, div_eq_one_iff_eq hT.ne', slideTotal]
    ring
  exact ⟨⟨hstd, fun v hv ↦ (h0 v).2 (hx.2 v hv)⟩,
    ⟨fun h ↦ ⟨hx.1, fun v hv ↦ (h0 v).1 (h.2 v hv)⟩,
      fun h ↦ ⟨hstd, fun v hv ↦ (h0 v).2 (h.2 v hv)⟩⟩⟩

private theorem middle_mem (hU : U ⊆ s) {x : V → ℝ} (hx : x ∈ closedSimplex s)
    (hA : 0 < mass U x) (hB : 0 < mass (s \ U) x) :
    middle U s x ∈ closedSimplex s ∧ mass U (middle U s x) = 1 / 2 := by
  have hs : ∀ v ∉ s, middle U s x v = 0 := fun v hv ↦ by simp [middle, hx.2 v hv]
  have eU : mass U (middle U s x) = 1 / 2 := by
    have : mass U (middle U s x) = mass U x / (2 * mass U x) := by
      simp only [mass, Finset.sum_div]
      exact Finset.sum_congr rfl fun v hv ↦ if_pos hv
    rw [this]
    field_simp
  have eW : mass (s \ U) (middle U s x) = 1 / 2 := by
    have : mass (s \ U) (middle U s x) = mass (s \ U) x / (2 * mass (s \ U) x) := by
      simp only [mass, Finset.sum_div]
      exact Finset.sum_congr rfl fun v hv ↦ if_neg (Finset.mem_sdiff.1 hv).2
    rw [this]
    field_simp
  refine ⟨⟨⟨fun v ↦ ?_, ?_⟩, hs⟩, eU⟩
  · have := hx.1.1 v
    simp only [middle]
    split_ifs <;> positivity
  · rw [← Finset.sum_subset (Finset.subset_univ s) fun v _ hv ↦ hs v hv, ← Finset.sum_sdiff hU]
    change mass (s \ U) _ + mass U _ = 1
    rw [eU, eW]
    norm_num

/-- A slide moves a point by a bounded multiple of the product of the two masses. -/
private theorem abs_slide_sub_le (hU : U ⊆ s) {ε c : ℝ} (hε : 0 < ε)
    (hc : c ∈ Icc ε (1 - ε)) {x : V → ℝ} (hx : x ∈ closedSimplex s) (v : V) :
    |slide U s c x v - x v| ≤ mass U x * mass (s \ U) x / ε := by
  obtain ⟨hc0, hc1⟩ := hc
  have h1 := mass_add_mass hU hx
  have hA := mass_nonneg U hx
  have hB := mass_nonneg (s \ U) hx
  have hT := slideTotal_pos hU (c := c) ⟨by linarith, by linarith⟩ hx
  have hTε : ε ≤ slideTotal U s c x := by
    unfold slideTotal
    nlinarith [mul_le_mul_of_nonneg_right hc0 hA,
      mul_le_mul_of_nonneg_right (show ε ≤ 1 - c by linarith) hB]
  have e : slide U s c x v - x v =
      x v * (slideWeight U c v - slideTotal U s c x) / slideTotal U s c x := by
    rw [slide]
    field_simp
  have hnum : |x v * (slideWeight U c v - slideTotal U s c x)| ≤ mass U x * mass (s \ U) x := by
    rw [abs_mul, abs_of_nonneg (hx.1.1 v)]
    by_cases hv : v ∈ U
    · rw [show slideWeight U c v - slideTotal U s c x = (2 * c - 1) * mass (s \ U) x by
        rw [slideWeight, if_pos hv, slideTotal]; linear_combination -c * h1, abs_mul,
        abs_of_nonneg hB]
      refine mul_le_mul (Finset.single_le_sum (fun u _ ↦ hx.1.1 u) hv) ?_ (by positivity) hA
      exact mul_le_of_le_one_left hB (abs_le.2 ⟨by linarith, by linarith⟩)
    · rw [show slideWeight U c v - slideTotal U s c x = (1 - 2 * c) * mass U x by
        rw [slideWeight, if_neg hv, slideTotal]; linear_combination -(1 - c) * h1, abs_mul,
        abs_of_nonneg hA, mul_comm (mass U x) (mass (s \ U) x)]
      by_cases hvs : v ∈ s
      · refine mul_le_mul (Finset.single_le_sum (fun u _ ↦ hx.1.1 u)
          (Finset.mem_sdiff.2 ⟨hvs, hv⟩)) ?_ (by positivity) hB
        exact mul_le_of_le_one_left hA (abs_le.2 ⟨by linarith, by linarith⟩)
      · rw [hx.2 v hvs, zero_mul]
        positivity
  rw [e, abs_div, abs_of_pos hT]
  exact (div_le_div_of_nonneg_right hnum hT.le).trans
    (div_le_div_of_nonneg_left (by positivity) hε hTε)

private theorem continuous_slide (hU : U ⊆ s) {ε : ℝ} (hε : 0 < ε)
    {c : closedSimplex s → ℝ} (hc : ∀ x, c x ∈ Icc ε (1 - ε))
    (hcont : ∀ x : closedSimplex s, mass U x.1 * mass (s \ U) x.1 ≠ 0 → ContinuousAt c x) :
    Continuous fun x : closedSimplex s ↦ slide U s (c x) x.1 := by
  have hm : ∀ W : Finset V, Continuous fun x : closedSimplex s ↦ mass W x.1 :=
    fun W ↦ (continuous_mass W).comp continuous_subtype_val
  refine continuous_pi fun v ↦ continuous_iff_continuousAt.2 fun x ↦ ?_
  have hxv : ContinuousAt (fun y : closedSimplex s ↦ y.1 v) x :=
    ((continuous_apply v).comp continuous_subtype_val).continuousAt
  by_cases h0 : mass U x.1 * mass (s \ U) x.1 = 0
  · have hlim : Tendsto (fun y : closedSimplex s ↦ slide U s (c y) y.1 v - y.1 v) (𝓝 x) (𝓝 0) := by
      refine squeeze_zero_norm (fun y ↦ abs_slide_sub_le hU hε (hc y) y.2 v) ?_
      simpa [h0] using ((((hm U).mul (hm (s \ U))).div_const ε).tendsto x)
    have hval : slide U s (c x) x.1 v = x.1 v := by
      have := abs_slide_sub_le hU hε (hc x) x.2 v
      rw [h0, zero_div, abs_nonpos_iff, sub_eq_zero] at this
      exact this
    have := hlim.add hxv.tendsto
    simpa [ContinuousAt, hval] using this
  · have hT := slideTotal_pos hU (c := c x) ⟨hε.trans_le (hc x).1,
      (hc x).2.trans_lt (by linarith)⟩ x.2
    have hcx := hcont x h0
    refine ((?_ : ContinuousAt (fun y ↦ slideWeight U (c y) v) x).mul hxv).div
      ((hcx.mul (hm U).continuousAt).add ((continuousAt_const.sub hcx).mul (hm _).continuousAt))
      hT.ne'
    simp only [slideWeight]
    split_ifs
    exacts [hcx, continuousAt_const.sub hcx]

/-- Sliding along the segments of a join by a continuous amount given on the middle of the join
is a homeomorphism of the simplex that keeps every face. -/
theorem exists_homeomorph_slide (hU : U ⊆ s) {g : (V → ℝ) → ℝ}
    (hg : ContinuousOn g {x ∈ closedSimplex s | ∑ v ∈ U, x v = 1 / 2})
    (hg' : ∀ x ∈ closedSimplex s, ∑ v ∈ U, x v = 1 / 2 → g x ∈ Ioo 0 1) :
    ∃ h : closedSimplex s ≃ₜ closedSimplex s,
      (∀ t, ∀ x, (h x).1 ∈ closedSimplex t ↔ x.1 ∈ closedSimplex t) ∧
        ∀ x : closedSimplex s, ∑ v ∈ U, x.1 v = 1 / 2 →
          (h x).1 = fun v ↦ 2 * (if v ∈ U then g x.1 else 1 - g x.1) * x.1 v := by
  set Φ := {x ∈ closedSimplex s | ∑ v ∈ U, x v = 1 / 2}
  have hΦ : IsCompact Φ :=
    ((isCompact_stdSimplex ℝ V).of_isClosed_subset (isClosed_closedSimplex s) fun _ h ↦ h.1)
      |>.inter_right (isClosed_eq (continuous_mass U) continuous_const)
  obtain ⟨ε, hε, hε2, hgε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 - ε ∧ ∀ x ∈ Φ, g x ∈ Icc ε (1 - ε) := by
    rcases Φ.eq_empty_or_nonempty with h | h
    · exact ⟨1 / 2, one_half_pos, by norm_num, fun x hx ↦ absurd (h ▸ hx) (notMem_empty x)⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hΦ.exists_isMinOn h hg
    obtain ⟨x₁, hx₁, hmax⟩ := hΦ.exists_isMaxOn h hg
    refine ⟨min (1 / 2) (min (g x₀) (1 - g x₁)), lt_min one_half_pos
      (lt_min (hg' _ hx₀.1 hx₀.2).1 (sub_pos.2 (hg' _ hx₁.1 hx₁.2).2)), ?_, fun x hx ↦ ?_⟩
    · linarith [min_le_left (1 / 2 : ℝ) (min (g x₀) (1 - g x₁))]
    · have hm := min_le_right (1 / 2 : ℝ) (min (g x₀) (1 - g x₁))
      have h2 : g x ≤ g x₁ := hmax hx
      exact ⟨(hm.trans (min_le_left _ _)).trans (hmin hx),
        by linarith [hm.trans (min_le_right (g x₀) (1 - g x₁))]⟩
  let c : closedSimplex s → ℝ := fun x ↦ projIcc ε (1 - ε) hε2 (g (middle U s x.1))
  have hc : ∀ x, c x ∈ Icc ε (1 - ε) := fun x ↦ (projIcc ε (1 - ε) hε2 _).2
  have hc' : ∀ x, c x ∈ Ioo 0 1 := fun x ↦
    ⟨hε.trans_le (hc x).1, (hc x).2.trans_lt (by linarith)⟩
  have hd : ∀ x, 1 - c x ∈ Ioo 0 1 := fun x ↦
    ⟨sub_pos.2 (hc' x).2, sub_lt_self _ (hc' x).1⟩
  have hmid : ∀ x : closedSimplex s, mass U x.1 * mass (s \ U) x.1 ≠ 0 → middle U s x.1 ∈ Φ :=
    fun x hx ↦ middle_mem hU x.2 ((mass_nonneg U x.2).lt_of_ne' (mul_ne_zero_iff.1 hx).1)
      ((mass_nonneg _ x.2).lt_of_ne' (mul_ne_zero_iff.1 hx).2)
  have hcont : ∀ x : closedSimplex s, mass U x.1 * mass (s \ U) x.1 ≠ 0 → ContinuousAt c x := by
    intro x hx
    have hopen : IsOpen {y : closedSimplex s | mass U y.1 * mass (s \ U) y.1 ≠ 0} :=
      isOpen_ne_fun (((continuous_mass U).comp continuous_subtype_val).mul
        ((continuous_mass _).comp continuous_subtype_val)) continuous_const
    have hmc : ContinuousOn (fun y : closedSimplex s ↦ middle U s y.1)
        {y | mass U y.1 * mass (s \ U) y.1 ≠ 0} := by
      refine continuousOn_pi.2 fun v ↦ ?_
      have hv : Continuous fun y : closedSimplex s ↦ y.1 v :=
        (continuous_apply v).comp continuous_subtype_val
      unfold middle
      split_ifs
      · exact hv.continuousOn.div (((continuous_mass U).comp continuous_subtype_val).const_mul 2
          |>.continuousOn) fun y hy ↦ mul_ne_zero two_ne_zero (mul_ne_zero_iff.1 hy).1
      · exact hv.continuousOn.div (((continuous_mass _).comp continuous_subtype_val).const_mul 2
          |>.continuousOn) fun y hy ↦ mul_ne_zero two_ne_zero (mul_ne_zero_iff.1 hy).2
    exact ((continuous_subtype_val.comp continuous_projIcc).continuousAt).comp
      (f := fun y : closedSimplex s ↦ g (middle U s y.1))
      (((hg.comp hmc hmid).continuousAt (hopen.mem_nhds hx)))
  let h₁ : closedSimplex s → closedSimplex s :=
    fun x ↦ ⟨slide U s (c x) x.1, (slide_mem hU (hc' x) x.2 s).1⟩
  let h₂ : closedSimplex s → closedSimplex s :=
    fun x ↦ ⟨slide U s (1 - c x) x.1, (slide_mem hU (hd x) x.2 s).1⟩
  have hkey : ∀ (x : closedSimplex s) (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1),
      let y : closedSimplex s := ⟨slide U s a x.1, (slide_mem hU ha x.2 s).1⟩
      slide U s (c y) y.1 = slide U s (c x) (slide U s a x.1) ∧
        slide U s (1 - c y) y.1 = slide U s (1 - c x) (slide U s a x.1) := by
    intro x a ha y
    have hz : ∀ b ∈ Ioo (0 : ℝ) 1, mass U y.1 * mass (s \ U) y.1 = 0 →
        slide U s b y.1 = y.1 := fun b hb h0 ↦ funext fun v ↦ by
      have := abs_slide_sub_le hU (ε := min b (1 - b)) (lt_min hb.1 (sub_pos.2 hb.2))
        ⟨min_le_left _ _, by linarith [min_le_right b (1 - b)]⟩ y.2 v
      rw [h0, zero_div, abs_nonpos_iff, sub_eq_zero] at this
      exact this
    by_cases h0 : mass U y.1 * mass (s \ U) y.1 = 0
    · exact ⟨(hz _ (hc' y) h0).trans (hz _ (hc' x) h0).symm,
        (hz _ (hd y) h0).trans (hz _ (hd x) h0).symm⟩
    have hy : c y = c x := by
      obtain ⟨hA, hB⟩ := mul_ne_zero_iff.1 h0
      simp only [y, (mass_slide a x.1).1, (mass_slide a x.1).2] at hA hB
      obtain ⟨⟨-, hA⟩, hT⟩ : (a ≠ 0 ∧ mass U x.1 ≠ 0) ∧ slideTotal U s a x.1 ≠ 0 := by
        simpa [div_eq_zero_iff, not_or] using hA
      have : middle U s y.1 = middle U s x.1 := funext fun v ↦ by
        simp only [middle, y, (mass_slide a x.1).1, (mass_slide a x.1).2, slide, slideWeight]
        split_ifs
        · field_simp [ha.1.ne']
        · field_simp [(sub_pos.2 ha.2).ne']
      simp only [c, this]
    exact ⟨by rw [hy], by rw [hy]⟩
  have hinv : ∀ (x : closedSimplex s) (a : ℝ), a ∈ Ioo (0 : ℝ) 1 →
      slide U s (1 - a) (slide U s a x.1) = x.1 := by
    intro x a ha
    have hT := slideTotal_pos hU ha x.2
    have h1 := mass_add_mass hU x.2
    have ha0 := ha.1.ne'
    have ha1 := (sub_pos.2 ha.2).ne'
    have hTT : slideTotal U s (1 - a) (slide U s a x.1) = a * (1 - a) / slideTotal U s a x.1 := by
      rw [slideTotal, (mass_slide a x.1).1, (mass_slide a x.1).2]
      field_simp
      linear_combination a * h1
    funext v
    rw [slide, hTT, slide]
    simp only [slideWeight]
    split_ifs
    · field_simp
    · field_simp
      ring
  have h21 : ∀ x, h₂ (h₁ x) = x := fun x ↦ Subtype.ext (by
    simpa [h₁, h₂] using (hkey x (c x) (hc' x)).2.trans (hinv x (c x) (hc' x)))
  have h12 : ∀ x, h₁ (h₂ x) = x := fun x ↦ Subtype.ext (by
    have := hinv x (1 - c x) (hd x)
    rw [sub_sub_cancel] at this
    simpa [h₁, h₂] using (hkey x (1 - c x) (hd x)).1.trans this)
  have hcont₁ : Continuous h₁ := (continuous_slide hU hε hc hcont).subtype_mk _
  have hcont₂ : Continuous h₂ := (continuous_slide hU hε (c := fun x ↦ 1 - c x)
    (fun x ↦ ⟨by linarith [(hc x).2], by linarith [(hc x).1]⟩)
    fun x hx ↦ continuousAt_const.sub (hcont x hx)).subtype_mk _
  refine ⟨⟨⟨h₁, h₂, h21, h12⟩, hcont₁, hcont₂⟩,
    fun t x ↦ (slide_mem hU (hc' x) x.2 t).2, fun x hx ↦ funext fun v ↦ ?_⟩
  have h1 := mass_add_mass hU x.2
  have hA : mass U x.1 = 1 / 2 := hx
  have hB : mass (s \ U) x.1 = 1 / 2 := by linarith
  have hm : middle U s x.1 = x.1 := funext fun u ↦ by simp [middle, hA, hB]
  have hcg : c x = g x.1 := by
    simp only [c, hm]
    rw [projIcc_of_mem hε2 (hgε x.1 ⟨x.2, hx⟩)]
  change slide U s (c x) x.1 v = _
  rw [slide, slideTotal, hA, hB, hcg, slideWeight]
  ring

omit [Fintype V] in
/-- A form on the segment through a middle point. -/
private theorem sum_line (hU : U ⊆ s) (γ x : V → ℝ) (a : ℝ) :
    ∑ v ∈ s, γ v * (2 * (if v ∈ U then a else 1 - a) * x v) =
      2 * ((1 - a) * ∑ v ∈ s \ U, γ v * x v) + 2 * (a * ∑ v ∈ U, γ v * x v) := by
  rw [← Finset.sum_sdiff hU]
  simp only [Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun v hv ↦ ?_
  · rw [if_neg (Finset.mem_sdiff.1 hv).2]
    ring
  · rw [if_pos hv]
    ring

omit [DecidableEq V] in
/-- A form positive on a set of vertices is positive on points with mass there. -/
private theorem sum_pos_of_mass_pos {W : Finset V} {γ x : V → ℝ} (hx : x ∈ closedSimplex s)
    (hγ : ∀ v ∈ W, 0 < γ v) (h : 0 < mass W x) : 0 < ∑ v ∈ W, γ v * x v := by
  obtain ⟨v, hv, hxv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact Finset.sum_pos' (fun u hu ↦ mul_nonneg (hγ u hu).le (hx.1.1 u))
    ⟨v, hv, mul_pos (hγ v hv) ((hx.1.1 v).lt_of_ne' hxv)⟩

/-- The point of the segment through a middle point at which a form vanishes. -/
private noncomputable def root (U s : Finset V) (γ x : V → ℝ) : ℝ :=
  (∑ v ∈ s \ U, γ v * x v) / (∑ v ∈ s \ U, γ v * x v - ∑ v ∈ U, γ v * x v)

private theorem root_spec (hU : U ⊆ s) {γ x : V → ℝ} (hx : x ∈ closedSimplex s)
    (hm : mass U x = 1 / 2) (hneg : ∀ v ∈ U, γ v < 0) (hpos : ∀ v ∈ s \ U, 0 < γ v) :
    root U s γ x ∈ Ioo (0 : ℝ) 1 ∧ ∀ a : ℝ,
      ((∑ v ∈ s, γ v * (2 * (if v ∈ U then a else 1 - a) * x v)) ≤ 0 ↔ root U s γ x ≤ a) ∧
      (root U s γ x = a → ∑ v ∈ s, γ v * (2 * (if v ∈ U then a else 1 - a) * x v) = 0) ∧
      (∑ v ∈ s, γ v * (2 * (if v ∈ U then a else 1 - a) * x v) = 0 → root U s γ x = a) := by
  have h1 := mass_add_mass hU hx
  have hB := sum_pos_of_mass_pos hx hpos (by linarith)
  have hA : (∑ v ∈ U, γ v * x v) < 0 := by
    have := sum_pos_of_mass_pos (γ := fun v ↦ -γ v) hx (fun v hv ↦ neg_pos.2 (hneg v hv))
      (show 0 < mass U x by linarith)
    simpa [neg_mul, Finset.sum_neg_distrib] using this
  rw [root]
  simp only [sum_line hU γ x]
  set A := ∑ v ∈ U, γ v * x v
  set B := ∑ v ∈ s \ U, γ v * x v
  have hd : 0 < B - A := by linarith
  refine ⟨⟨div_pos hB hd, (div_lt_one hd).2 (by linarith)⟩, fun a ↦ ?_⟩
  refine ⟨⟨fun h ↦ (div_le_iff₀ hd).2 (by linarith), fun h ↦ ?_⟩, ?_, fun h ↦ ?_⟩
  · linarith [(div_le_iff₀ hd).1 h]
  · rintro rfl
    field_simp
    ring
  · rw [div_eq_iff hd.ne']
    linarith

/-- Of linear forms negative on the part cut off and positive on the rest, the zero set of the
largest is met once on each segment of the join, so it is the flat middle slid along them. -/
theorem exists_homeomorph_forms (hU : U ⊆ s) (G : Finset (V → ℝ)) (hG : G.Nonempty)
    (hneg : ∀ γ ∈ G, ∀ v ∈ U, γ v < 0) (hpos : ∀ γ ∈ G, ∀ v ∈ s \ U, 0 < γ v) :
    ∃ h : closedSimplex s ≃ₜ closedSimplex s,
      (∀ t, ∀ x, (h x).1 ∈ closedSimplex t ↔ x.1 ∈ closedSimplex t) ∧
        (fun x ↦ (h x).1) '' {x | ∑ v ∈ U, x.1 v = 1 / 2} =
          {z ∈ closedSimplex s | G.sup' hG (fun γ ↦ ∑ v ∈ s, γ v * z v) = 0} := by
  set g : (V → ℝ) → ℝ := fun x ↦ G.sup' hG fun γ ↦ root U s γ x with hgdef
  have hroot := fun {x} (hx : x ∈ closedSimplex s) (hm : mass U x = 1 / 2) γ hγ ↦
    root_spec hU (γ := γ) hx hm (hneg γ hγ) (hpos γ hγ)
  have hgI : ∀ x ∈ closedSimplex s, ∑ v ∈ U, x v = 1 / 2 → g x ∈ Ioo 0 1 := fun x hx h ↦
    ⟨let ⟨γ, hγ⟩ := hG; (hroot hx h γ hγ).1.1.trans_le (Finset.le_sup' (root U s · x) hγ),
      (Finset.sup'_lt_iff hG).2 fun γ hγ ↦ (hroot hx h γ hγ).1.2⟩
  have hgc : ContinuousOn g {x ∈ closedSimplex s | ∑ v ∈ U, x v = 1 / 2} := by
    refine ContinuousOn.finset_sup'_apply hG fun γ hγ ↦ ?_
    have hc : ∀ W : Finset V, Continuous fun x : V → ℝ ↦ ∑ v ∈ W, γ v * x v := fun W ↦
      continuous_finsetSum _ fun v _ ↦ continuous_const.mul (continuous_apply v)
    refine (hc _).continuousOn.div ((hc _).sub (hc _)).continuousOn fun x hx h0 ↦ ?_
    have := (hroot hx.1 hx.2 γ hγ).1.1
    rw [root, h0, div_zero] at this
    exact lt_irrefl _ this
  obtain ⟨h, hh, hform⟩ := exists_homeomorph_slide hU hgc hgI
  refine ⟨h, hh, ?_⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(h x).2, ?_⟩
    simp only [hform x hx]
    refine le_antisymm ((Finset.sup'_le_iff hG _).2 fun γ hγ ↦
      ((hroot x.2 hx γ hγ).2 _).1.2 (Finset.le_sup' (root U s · x.1) hγ)) ?_
    obtain ⟨γ, hγ, hmax⟩ := G.exists_mem_eq_sup' hG (root U s · x.1)
    exact (((hroot x.2 hx γ hγ).2 _).2.1 hmax.symm).ge.trans (Finset.le_sup'
      (fun γ ↦ ∑ v ∈ s, γ v * (2 * (if v ∈ U then g x.1 else 1 - g x.1) * x.1 v)) hγ)
  · rintro ⟨hz, hz0⟩
    have h1 := mass_add_mass hU hz
    have hmU : 0 < mass U z := (mass_nonneg U hz).lt_of_ne' fun h0 ↦ by
      obtain ⟨γ, hγ⟩ := hG
      refine hz0.not_gt (lt_of_lt_of_le ?_ (Finset.le_sup' (fun γ ↦ ∑ v ∈ s, γ v * z v) hγ))
      rw [← Finset.sum_sdiff hU, Finset.sum_eq_zero (s := U) fun v hv ↦ by
        rw [(Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hz.1.1 v).1 h0 v hv, mul_zero], add_zero]
      exact sum_pos_of_mass_pos hz (hpos γ hγ) (by linarith)
    have hmW : 0 < mass (s \ U) z := (mass_nonneg _ hz).lt_of_ne' fun h0 ↦ by
      refine hz0.not_lt ((Finset.sup'_lt_iff hG).2 fun γ hγ ↦ ?_)
      rw [← Finset.sum_sdiff hU, Finset.sum_eq_zero (s := s \ U) fun v hv ↦ by
        rw [(Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hz.1.1 v).1 h0 v hv, mul_zero], zero_add]
      simpa [neg_mul, Finset.sum_neg_distrib] using sum_pos_of_mass_pos (γ := fun v ↦ -γ v) hz
        (fun v hv ↦ neg_pos.2 (hneg γ hγ v hv)) hmU
    obtain ⟨hxs, hx⟩ := middle_mem hU hz hmU hmW
    set x := middle U s z with hxdef
    have hzline : z = fun v ↦ 2 * (if v ∈ U then mass U z else 1 - mass U z) * x v := by
      funext v
      simp only [hxdef, middle]
      split_ifs
      · field_simp
      · rw [show 1 - mass U z = mass (s \ U) z by linarith]
        field_simp
    have hle : ∀ γ ∈ G, root U s γ x ≤ mass U z := fun γ hγ ↦ by
      refine ((hroot hxs hx γ hγ).2 _).1.1 ?_
      have := (Finset.le_sup' (fun γ ↦ ∑ v ∈ s, γ v * z v) hγ).trans_eq hz0
      rw [hzline] at this
      exact this
    have hgz : g x = mass U z := by
      refine le_antisymm ((Finset.sup'_le_iff hG _).2 hle) ?_
      obtain ⟨γ, hγ, hmax⟩ := G.exists_mem_eq_sup' hG fun γ ↦ ∑ v ∈ s, γ v * z v
      rw [hz0, hzline] at hmax
      exact (((hroot hxs hx γ hγ).2 _).2.2 hmax.symm).ge.trans
        (Finset.le_sup' (root U s · x) hγ)
    refine ⟨⟨x, hxs⟩, hx, ?_⟩
    change (h ⟨x, hxs⟩).1 = z
    rw [hform ⟨x, hxs⟩ hx, hgz, ← hzline]

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M}

/-- The zero set in a tetrahedron of the largest of linear forms which are negative on the part
cut off and positive on the rest is an elementary disc. -/
theorem isElementaryDisc_of_forms (d : T.NormalDiscType) (G : Finset (Fin T.numVertices → ℝ))
    (hG : G.Nonempty) (hneg : ∀ γ ∈ G, ∀ v ∈ d.part, γ v < 0)
    (hpos : ∀ γ ∈ G, ∀ v ∈ d.tetrahedron \ d.part, 0 < γ v) :
    T.IsElementaryDisc d {z ∈ closedSimplex d.tetrahedron |
      G.sup' hG (fun γ ↦ ∑ v ∈ d.tetrahedron, γ v * z v) = 0} := by
  obtain ⟨h, hh, hE⟩ := exists_homeomorph_forms d.2.2.1 G hG hneg hpos
  exact ⟨h, fun t _ x ↦ hh t x, hE.symm⟩

end Triangulation

end Canon
