import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionRates

/-!
# The window of the squeezed zigzag is universal

In the coordinate `σ (h - h₀) / δ` of the strand, the levels of the band and the rates of the
zigzag depend only on the sign `σ` of the slope, up to the factor `δ`. Hence the terms of the
windows of any two insertions with the same sign are the same.
-/

noncomputable section

open Set Filter Function Topology MeasureTheory
open scoped ContDiff

namespace Canon.Kontsevich

open FiniteType LevelSplit

variable {n n' : ℕ}

/-- The tilt of the strand in the coordinate of the zigzag. -/
def tiltProfile (u : ℝ) : ℝ := zigzagBlend (u / 4) * u

/-- The tilt profile is smooth. -/
lemma contDiff_tiltProfile : ContDiff ℝ ∞ tiltProfile :=
  (contDiff_zigzagBlend.comp (contDiff_id.div_const 4)).mul contDiff_id

/-- The signed rate of a chord of the model zigzag on a rising (`σ = 1`) or falling (`σ = -1`)
strand, in the coordinates of its ends. -/
def zigzagRate (σ u w : ℝ) : ℂ :=
  (if σ * deriv zigzag u < 0 then -1 else 1) * (if σ * deriv zigzag w < 0 then -1 else 1) *
    ((((deriv tiltProfile u / deriv zigzag u - deriv tiltProfile w / deriv zigzag w) /
      (σ * (tiltProfile u - tiltProfile w)) : ℝ)) : ℂ)

namespace InsertionData

variable {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin n} (D : InsertionData γ i)

/-- The coordinate of the zigzag on the strand. -/
def coord (s : ℝ) : ℝ := D.σ * D.offset i s / D.δ

/-- The derivative of the coordinate. -/
lemma hasDerivAt_coord (s : ℝ) :
    HasDerivAt D.coord (D.σ * deriv (height ∘ γ i) s / D.δ) s :=
  (((((D.contDiff_height_comp i).differentiable (by simp) s).hasDerivAt).sub_const _).const_mul
    _).div_const _

/-- The parameters `[a, b]` of the strand in the band, with the coordinates `±4` at the ends. -/
structure IsZigzagWindow (a b : ℝ) : Prop where
  left : D.s₀ - D.ρ < a
  le : a ≤ b
  right : b < D.s₀ + D.ρ
  char : ∀ s, |s - D.s₀| ≤ D.ρ → (|D.offset i s| ≤ 4 * D.δ ↔ s ∈ Icc a b) ∧
    (|D.offset i s| < 4 * D.δ ↔ s ∈ Ioo a b)
  coord_left : D.coord a = -4
  coord_right : D.coord b = 4

/-- There is a window. -/
lemma exists_isZigzagWindow : ∃ a b, D.IsZigzagWindow a b := by
  obtain ⟨a, b, ha, ha', hb', hb, hch, hFa, hFb⟩ :=
    D.exists_interval (k := 4) ⟨by norm_num, le_rfl⟩
  exact ⟨a, b, ha, (ha'.trans hb').le, hb, hch,
    by rw [coord, hFa]; field_simp [D.delta_pos.ne'],
    by rw [coord, hFb]; field_simp [D.delta_pos.ne']⟩

variable {D} {a b : ℝ}

/-- The points of a window are on the strand, in the band. -/
lemma IsZigzagWindow.mem (h : D.IsZigzagWindow a b) {s : ℝ} (hs : s ∈ Icc a b) :
    |s - D.s₀| < D.ρ ∧ |D.offset i s| ≤ 4 * D.δ ∧ D.P i s = 1 ∧
      0 < D.σ * deriv (height ∘ γ i) s := by
  have hn : |s - D.s₀| < D.ρ :=
    abs_lt.2 ⟨by linarith [hs.1, h.left], by linarith [hs.2, h.right]⟩
  have hx := ((h.char s hn.le).1).2 hs
  exact ⟨hn, hx, D.straight.strand s hn.le
    (show |D.offset i s| ≤ D.η by linarith [D.small.2.1, D.delta_pos]), D.slope s hn.le⟩

/-- The coordinate maps a window increasingly onto `[-4, 4]`. -/
lemma IsZigzagWindow.coord_bijOn (h : D.IsZigzagWindow a b) :
    StrictMonoOn D.coord (Icc a b) ∧ BijOn D.coord (Icc a b) (Icc (-4) 4) := by
  have hc : Continuous D.coord :=
    (continuous_const.mul (D.contDiff_offset i).continuous).div_const _
  have hmono : StrictMonoOn D.coord (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hc.continuousOn fun s hs => by
      rw [(D.hasDerivAt_coord s).deriv]
      exact div_pos (h.mem (interior_subset hs)).2.2.2 D.delta_pos
  refine ⟨hmono, ⟨fun s hs => ?_, hmono.injOn, ?_⟩⟩
  · rw [← h.coord_left, ← h.coord_right]
    exact ⟨hmono.monotoneOn (left_mem_Icc.2 h.le) hs hs.1,
      hmono.monotoneOn hs (right_mem_Icc.2 h.le) hs.2⟩
  · rw [SurjOn, ← h.coord_left, ← h.coord_right]
    exact intermediate_value_Icc h.le hc.continuousOn

variable (D)

/-- Near a point of the strand in the band the height and the tilt are given by the models. -/
lemma strand_germ {s : ℝ} (hP : D.P i s = 1) (hx : |D.offset i s| ≤ 4 * D.δ) :
    (D.newHeight =ᶠ[𝓝 s] fun y => height (γ i D.s₀) + D.σ * D.δ * zigzag (D.coord y)) ∧
      D.tilt i =ᶠ[𝓝 s] fun y => ((D.σ * D.δ * tiltProfile (D.coord y) : ℝ) : ℂ) * D.v := by
  have h1 := (D.straight.const i s
    (show |D.offset i s| ≤ D.η by linarith [D.small.2.1, D.delta_pos])).2
  refine ⟨?_, ?_⟩ <;> filter_upwards [h1] with y hy
  · simp only [newHeight, coord, hy, hP, offset]; ring
  · have hσ : D.σ * D.σ = 1 := by rcases D.sign with e | e <;> simp [e]
    have hB : zigzagBlend (D.coord y / 4) = zigzagBlend (D.offset i y / (4 * D.δ)) := by
      rcases D.sign with e | e
      · rw [coord, e, one_mul, div_div, mul_comm D.δ]
      · rw [coord, e, zigzagBlend, zigzagBlend]; ring_nf
    simp only [tilt, tiltProfile, hy, hP, hB]
    congr 2
    rw [coord]
    field_simp [D.delta_pos.ne']
    rw [sq, hσ, mul_one]

/-- The new height of a point of the strand in the band. -/
lemma height_strand (ε : ℝ) {s : ℝ} (hP : D.P i s = 1) (hx : |D.offset i s| ≤ 4 * D.δ) :
    height (D.zigzagCurves ε i s) = height (γ i D.s₀) + D.σ * D.δ * zigzag (D.coord s) := by
  have := congrFun (D.height_comp_zigzagCurves ε i) s
  rw [if_pos rfl] at this
  exact this.trans (D.strand_germ hP hx).1.eq_of_nhds

/-- The speed of the height at a point of the strand in the band. -/
lemma heightSpeed_strand (ε : ℝ) {s : ℝ} (hP : D.P i s = 1) (hx : |D.offset i s| ≤ 4 * D.δ) :
    heightSpeed (D.zigzagCurves ε) (i, s) =
      deriv zigzag (D.coord s) * deriv (height ∘ γ i) s := by
  have hσ : D.σ * D.σ = 1 := by rcases D.sign with e | e <;> simp [e]
  have hg := ((contDiff_zigzag.differentiable (by simp) (D.coord s)).hasDerivAt.comp s
    (D.hasDerivAt_coord s)).const_mul (D.σ * D.δ) |>.const_add (height (γ i D.s₀))
  rw [heightSpeed, D.height_comp_zigzagCurves, if_pos rfl, (D.strand_germ hP hx).1.deriv_eq]
  refine hg.deriv.trans ?_
  field_simp [D.delta_pos.ne']
  linear_combination (deriv zigzag (D.coord s) * deriv (height ∘ γ i) s) * hσ

/-- The rate of the tilt at a point of the strand in the band. -/
lemma tiltRate_strand {s : ℝ} (hP : D.P i s = 1) (hx : |D.offset i s| ≤ 4 * D.δ) :
    D.tiltRate (i, s) =
      ((deriv tiltProfile (D.coord s) / deriv zigzag (D.coord s) : ℝ) : ℂ) * D.v := by
  have hσ : D.σ * D.σ = 1 := by rcases D.sign with e | e <;> simp [e]
  have hh : deriv (height ∘ γ i) s ≠ 0 := D.straight.slope i s
    (show |D.offset i s| ≤ D.η by linarith [D.small.2.1, D.delta_pos])
  have hf := ((contDiff_tiltProfile.differentiable (by simp) (D.coord s)).hasDerivAt.comp s
    (D.hasDerivAt_coord s)).const_mul (D.σ * D.δ)
  simp only [Function.comp_apply] at hf
  rw [tiltRate, D.heightSpeed_strand 1 hP hx, (D.strand_germ hP hx).2.deriv_eq,
    (hf.ofReal_comp.mul_const D.v).deriv]
  rw [show D.σ * D.δ * (deriv tiltProfile (D.coord s) * (D.σ * deriv (height ∘ γ i) s / D.δ)) =
    deriv tiltProfile (D.coord s) * deriv (height ∘ γ i) s from by
      field_simp [D.delta_pos.ne']
      linear_combination deriv tiltProfile (D.coord s) * hσ]
  rw [mul_div_right_comm, ← Complex.ofReal_div, mul_div_mul_right _ _ hh]

/-- The limiting rate of a chord in a window is the rate of the model, scaled. -/
lemma limitRate_strand (h : D.IsZigzagWindow a b) {s s' : ℝ} (hs : s ∈ Icc a b)
    (hs' : s' ∈ Icc a b) :
    D.limitRate a b ((i, s), (i, s')) = zigzagRate D.σ (D.coord s) (D.coord s') / D.δ := by
  classical
  obtain ⟨-, hx, hP, hh⟩ := h.mem hs
  obtain ⟨-, hx', hP', hh'⟩ := h.mem hs'
  have hlt : 4 * D.δ < D.η / 2 := by linarith [D.small.2.1, D.delta_pos]
  have hT : ∀ {y}, D.P i y = 1 → |D.offset i y| ≤ 4 * D.δ → D.T i y = horizontal (γ i D.s₀) :=
    fun {y} e hy => by
      rcases D.band_cases hy with ⟨-, h⟩ | ⟨-, -, h, -⟩
      · exact h
      · rw [e] at h; exact absurd h one_ne_zero
  have hsgn : ∀ {y}, D.P i y = 1 → |D.offset i y| ≤ 4 * D.δ →
      0 < D.σ * deriv (height ∘ γ i) y → downSign (D.zigzagCurves 1) (i, y) =
        if D.σ * deriv zigzag (D.coord y) < 0 then -1 else 1 := fun {y} e hy hpos => by
    refine if_congr ?_ rfl rfl
    rw [D.heightSpeed_strand 1 e hy]
    rcases D.sign with hσ | hσ <;> rw [hσ] at hpos ⊢
    · rw [one_mul] at hpos ⊢
      exact mul_neg_iff.trans ⟨fun h => h.elim (fun h => absurd h.2 hpos.le.not_gt) And.left,
        fun h => .inr ⟨h, hpos⟩⟩
    · rw [neg_one_mul, neg_pos] at hpos
      rw [neg_one_mul, neg_lt_zero]
      exact mul_neg_iff.trans ⟨fun h => h.elim And.left (fun h => absurd h.2 hpos.le.not_gt),
        fun h => .inl ⟨h, hpos⟩⟩
  rw [limitRate, if_neg fun h => h.2 ⟨⟨rfl, hs⟩, rfl, hs'⟩,
    D.signedRate_zigzagCurves 1 (c := ((i, s), (i, s'))) (hx.trans_lt hlt) (hx'.trans_lt hlt),
    hsgn hP hx hh, hsgn hP' hx' hh', zigzagRate]
  simp only [hT hP hx, hT hP' hx', sub_self, zero_add, Complex.ofReal_one, one_mul,
    D.tiltRate_strand hP hx, D.tiltRate_strand hP' hx', (D.strand_germ hP hx).2.eq_of_nhds,
    (D.strand_germ hP' hx').2.eq_of_nhds, ← sub_mul, mul_div_mul_right _ _ D.v_ne]
  rw [mul_div_assoc]
  congr 1
  push_cast
  rw [← mul_sub, div_div]
  ring

/-- The levels of the zigzag in the band, in the coordinate of the zigzag. -/
theorem levels_inter_band :
    levels (D.zigzagCurves 1) ∩ D.band =
      (fun u => D.δ * u + height (γ i D.s₀)) ''
        (Ioo (-4) 4 \ {D.σ * zigzag (1 / 4), D.σ * zigzag (-(1 / 4))}) := by
  obtain ⟨a, b, h⟩ := D.exists_isZigzagWindow
  have hδ := D.delta_pos
  have hpt : ∀ u ∈ Icc (-4 : ℝ) 4, ∃ s ∈ Icc a b,
      height (D.zigzagCurves 1 i s) = height (γ i D.s₀) + D.σ * D.δ * zigzag u ∧
        D.coord s = u := fun u hu => by
    obtain ⟨s, hs, rfl⟩ := h.coord_bijOn.2.surjOn hu
    exact ⟨s, hs, D.height_strand 1 (h.mem hs).2.2.1 (h.mem hs).2.1, rfl⟩
  have hcrit : ∀ u : ℝ, u = 1 / 4 ∨ u = -(1 / 4) → ∃ p : Fin n × ℝ,
      heightAt (D.zigzagCurves 1) p = height (γ i D.s₀) + D.σ * D.δ * zigzag u ∧
        heightSpeed (D.zigzagCurves 1) p = 0 := fun u hu => by
    obtain ⟨s, hs, he, rfl⟩ := hpt u (by rcases hu with rfl | rfl <;> norm_num)
    exact ⟨(i, s), he, by
      rw [D.heightSpeed_strand 1 (h.mem hs).2.2.1 (h.mem hs).2.1, deriv_zigzag_eq_zero.2 hu,
        zero_mul]⟩
  ext t
  simp only [band, mem_inter_iff, mem_Ioo, mem_image, Set.mem_sdiff, mem_insert_iff,
    mem_singleton_iff, not_or]
  constructor
  · rintro ⟨ht, h1, h2⟩
    refine ⟨(t - height (γ i D.s₀)) / D.δ,
      ⟨⟨by rw [lt_div_iff₀ hδ]; linarith, by rw [div_lt_iff₀ hδ]; linarith⟩, ?_, ?_⟩,
      by field_simp; ring⟩ <;> intro e <;> rw [div_eq_iff hδ.ne'] at e
    · obtain ⟨p, hp, hp0⟩ := hcrit _ (.inl rfl)
      exact ht.2 p (by rw [hp]; linarith) hp0
    · obtain ⟨p, hp, hp0⟩ := hcrit _ (.inr rfl)
      exact ht.2 p (by rw [hp]; linarith) hp0
  · rintro ⟨u, ⟨⟨hu1, hu2⟩, hne1, hne2⟩, rfl⟩
    refine ⟨⟨?_, fun p hp hp0 => ?_⟩, by constructor <;> nlinarith⟩
    · obtain ⟨sa, hsa, ea, -⟩ := hpt (-4) (by norm_num)
      obtain ⟨sb, hsb, eb, -⟩ := hpt 4 (by norm_num)
      rw [zigzag_eq_self (by norm_num)] at ea eb
      have hc : Continuous fun s => height (D.zigzagCurves 1 i s) := by
        have := congrArg Continuous (D.height_comp_zigzagCurves 1 i)
        rw [if_pos rfl] at this
        exact this.mpr D.contDiff_newHeight.1.continuous
      obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hc.continuousOn (show
        D.δ * u + height (γ i D.s₀) ∈
          uIcc (height (D.zigzagCurves 1 i sa)) (height (D.zigzagCurves 1 i sb)) from by
        rw [ea, eb, mem_uIcc]
        rcases D.sign with e | e <;> simp only [e] <;>
          [left; right] <;> constructor <;> nlinarith)
      exact ⟨(i, s), hs⟩
    · obtain ⟨c, s⟩ := p
      have hx : |D.offset c s| ≤ 4 * D.δ := D.abs_offset_le (a := (c, s)) (ε := 1)
        (by rw [hp, mem_Icc]; constructor <;> nlinarith)
      have hη : |D.offset c s| ≤ D.η := by linarith [D.small.2.1]
      rcases D.straight.ind c s hη with ⟨hP, -, hc, -⟩ | ⟨hP, -⟩
      · subst hc
        rw [D.heightSpeed_strand 1 hP hx] at hp0
        rcases mul_eq_zero.1 hp0 with h0 | h0
        · rw [heightAt, D.height_strand 1 hP hx] at hp
          rcases deriv_zigzag_eq_zero.1 h0 with e | e <;> rw [e] at hp
          · exact hne1 (mul_left_cancel₀ hδ.ne' (by linarith))
          · exact hne2 (mul_left_cancel₀ hδ.ne' (by linarith))
        · exact D.straight.slope _ s hη h0
      · refine D.straight.slope c s hη ?_
        rw [← hp0, heightSpeed, D.height_comp_zigzagCurves]
        rcases eq_or_ne c i with rfl | hc
        · rw [if_pos rfl]
          refine EventuallyEq.deriv_eq ?_
          filter_upwards [(D.straight.const c s hη).2] with y hy
          exact (D.newHeight_eq_self (.inr (hy.trans hP))).symm
        · rw [if_neg hc]

/-- The terms of a window depend only on the sign of the slope. -/
theorem IsWindowTerm.of_sign_eq {γ' : Fin n' → ℝ → EuclideanSpace ℝ (Fin 3)} {i' : Fin n'}
    {D' : InsertionData γ' i'} {a' b' : ℝ} {X : ∀ l, ChordSpace ℂ Skeleton.circle l}
    (hX : D'.IsWindowTerm a' b' X) (h : D.IsZigzagWindow a b) (h' : D'.IsZigzagWindow a' b')
    (hσ : D.σ = D'.σ) : D.IsWindowTerm a b X := by
  intro l ψ
  obtain ⟨hint, heq⟩ := hX l ψ
  have hδ := D.delta_pos
  have hδ' := D'.delta_pos
  obtain ⟨hm, hb⟩ := h.coord_bijOn
  obtain ⟨hm', hb'⟩ := h'.coord_bijOn
  set θ : ℝ → ℝ := fun s => invFunOn D'.coord (Icc a' b') (D.coord s)
  have hθ : ∀ s ∈ Icc a b, θ s ∈ Icc a' b' ∧ D'.coord (θ s) = D.coord s := fun s hs => by
    have hex := hb'.surjOn (hb.mapsTo hs)
    exact ⟨invFunOn_mem hex, invFunOn_eq hex⟩
  have hW : IsWindowMap (D.zigzagCurves 1) (D'.zigzagCurves 1) (D.limitRate a b)
      (D'.limitRate a' b') i i' a b a' b' (D.δ / D'.δ)
      (height (γ i D.s₀) - D.δ / D'.δ * height (γ' i' D'.s₀)) θ :=
    { pos := div_pos hδ hδ'
      subset := ⟨fun s hs => ⟨by linarith [hs.1, h.left, D.mem.1],
          by linarith [hs.2, h.right, D.mem.2]⟩,
        fun s hs => ⟨by linarith [hs.1, h'.left, D'.mem.1],
          by linarith [hs.2, h'.right, D'.mem.2]⟩⟩
      mono := fun x hx y hy hxy => (hm'.lt_iff_lt (hθ x hx).1 (hθ y hy).1).1 (by
        rw [(hθ x hx).2, (hθ y hy).2]; exact hm hx hy hxy)
      bijOn := ⟨fun s hs => (hθ s hs).1, fun x hx y hy e => hb.injOn hx hy (by
          rw [← (hθ x hx).2, ← (hθ y hy).2, e]), fun y hy => by
        obtain ⟨s, hs, e⟩ := hb.surjOn (hb'.mapsTo hy)
        exact ⟨s, hs, hb'.injOn (hθ s hs).1 hy ((hθ s hs).2.trans e)⟩⟩
      height_eq := fun s hs => by
        rw [heightAt, heightAt, D.height_strand 1 (h.mem hs).2.2.1 (h.mem hs).2.1,
          D'.height_strand 1 (h'.mem (hθ s hs).1).2.2.1 (h'.mem (hθ s hs).1).2.1, (hθ s hs).2, hσ]
        field_simp
        ring
      rate_eq := fun s hs t ht _ _ => by
        rw [D.limitRate_strand h hs ht, D'.limitRate_strand h' (hθ s hs).1 (hθ t ht).1,
          (hθ s hs).2, (hθ t ht).2, hσ, Complex.ofReal_div, div_div, ← mul_div_assoc,
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hδ'.ne')] }
  have himg : (fun u => D.δ / D'.δ * u +
      (height (γ i D.s₀) - D.δ / D'.δ * height (γ' i' D'.s₀))) ''
        (levels (D'.zigzagCurves 1) ∩ D'.band) = levels (D.zigzagCurves 1) ∩ D.band := by
    rw [D.levels_inter_band, D'.levels_inter_band, image_image, hσ]
    refine congrArg (· '' _) (funext fun u => ?_)
    field_simp
    ring
  have hL : MeasurableSet (levels (D'.zigzagCurves 1) ∩ D'.band) := by
    rw [D'.levels_inter_band]
    exact ((measurableEmbedding_addRight _).comp
      (measurableEmbedding_mulLeft₀ hδ'.ne')).measurableSet_image.2
        (measurableSet_Ioo.diff (Set.toFinite _).measurableSet)
  have hlev : ∀ u ∈ levels (D'.zigzagCurves 1) ∩ D'.band, D.δ / D'.δ * u +
      (height (γ i D.s₀) - D.δ / D'.δ * height (γ' i' D'.s₀)) ∈ levels (D.zigzagCurves 1) :=
    fun u hu => (himg.subset (mem_image_of_mem _ hu)).1
  obtain ⟨h1, h2⟩ := hW.setIntegral_eq (D.deformation_zigzagCurves ⟨one_pos, le_rfl⟩).right.smooth
    hL hlev ψ hint
  rw [himg] at h1 h2
  exact ⟨h1, by rw [heq, h2]⟩

end InsertionData

end Canon.Kontsevich
