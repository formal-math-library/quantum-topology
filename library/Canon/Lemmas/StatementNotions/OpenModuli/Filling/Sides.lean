/-
The two sides of an arc between two cusps of the universal cover of a surface.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FareySet.LiftedArc
import Canon.Lemmas.Jordan.Annulus

/-!
# The two sides of an arc between cusps

An arc with a strip around it, between two cusps of the universal cover of a surface, cuts the cover
into two sides, and two other cusps lie on one side if and only if their pair does not cross the
pair of the ends. This is the Jordan curve theorem for the arc drawn in the disc and completed by an
arc of the circle.

## Main results

* `StatementNotions.OpenModuli.exists_cusp_sides`.
-/

open Filter Topology Set FareySet Jordan

noncomputable section

namespace StatementNotions.OpenModuli

/-- The strip of the parameters. -/
def stripSquare : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo 0 1

theorem isOpen_stripSquare : IsOpen stripSquare := isOpen_Ioo.prod isOpen_Ioo

/-- The left half of the strip. -/
theorem isPreconnected_stripSquare_left : IsPreconnected {q ∈ stripSquare | q.1 < 0} := by
  have h : {q ∈ stripSquare | q.1 < 0} = Ioo (-1 : ℝ) 0 ×ˢ Ioo (0 : ℝ) 1 := by
    ext q
    simp only [stripSquare, mem_prod, mem_Ioo, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h1, h4⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨h1, by linarith⟩, h3⟩, h2⟩
  rw [h]
  exact isPreconnected_Ioo.prod isPreconnected_Ioo

/-- The right half of the strip. -/
theorem isPreconnected_stripSquare_right : IsPreconnected {q ∈ stripSquare | 0 < q.1} := by
  have h : {q ∈ stripSquare | 0 < q.1} = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    ext q
    simp only [stripSquare, mem_prod, mem_Ioo, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨⟨h4, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨by linarith, h2⟩, h3⟩, h1⟩
  rw [h]
  exact isPreconnected_Ioo.prod isPreconnected_Ioo

/-- A strip whose middle line is its part on a Jordan curve has one half inside and the other half
outside the curve. -/
theorem exists_inside_outside {J : Set ℂ} (hJ : IsJordanCurve J) {f : ℝ × ℝ → ℂ}
    (hf : ContinuousOn f stripSquare) (hinj : InjOn f stripSquare)
    (hfJ : ∀ q ∈ stripSquare, f q ∈ J ↔ q.1 = 0) :
    ((∀ q ∈ stripSquare, q.1 < 0 → f q ∈ inside J) ∧
      ∀ q ∈ stripSquare, 0 < q.1 → f q ∈ outside J) ∨
    ((∀ q ∈ stripSquare, q.1 < 0 → f q ∈ outside J) ∧
      ∀ q ∈ stripSquare, 0 < q.1 → f q ∈ inside J) := by
  have hcl := hJ.isCompact.isClosed
  -- each half lies on one side
  have hhalf : ∀ H ⊆ stripSquare, IsPreconnected H → (∀ q ∈ H, q.1 ≠ 0) →
      (∀ q ∈ H, f q ∈ inside J) ∨ ∀ q ∈ H, f q ∈ outside J := by
    intro H hH hHc hH0
    rcases H.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
    · exact Or.inl fun q hq => hq.elim
    have him : IsPreconnected (f '' H) := hHc.image f (hf.mono hH)
    have hdisj : Disjoint (f '' H) J := by
      rw [disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ h
      exact hH0 q hq ((hfJ q (hH hq)).1 h)
    rcases mem_inside_or_mem_outside fun h => hdisj.le_bot ⟨mem_image_of_mem f hq₀, h⟩ with h | h
    · exact Or.inl fun q hq =>
        subset_inside_of_isPreconnected him hdisj (mem_image_of_mem f hq₀) h (mem_image_of_mem f hq)
    · exact Or.inr fun q hq =>
        subset_outside_of_isPreconnected him hdisj (mem_image_of_mem f hq₀) h
          (mem_image_of_mem f hq)
  have hl := hhalf {q ∈ stripSquare | q.1 < 0} (fun q h => h.1) isPreconnected_stripSquare_left
    fun q h => h.2.ne
  have hr := hhalf {q ∈ stripSquare | 0 < q.1} (fun q h => h.1) isPreconnected_stripSquare_right
    fun q h => h.2.ne'
  -- both sides are near the middle point
  have hm : ((0, 1 / 2) : ℝ × ℝ) ∈ stripSquare := by
    simp only [stripSquare, mem_prod, mem_Ioo]
    norm_num
  have hopen : IsOpen (f '' stripSquare) := Brouwer.isOpen_image_of_injOn_of_finrank_eq
    (by rw [Module.finrank_prod, Complex.finrank_real_complex]; simp) isOpen_stripSquare hf hinj
  have hfr : ∀ V : Set ℂ, frontier V = J → ∃ q ∈ stripSquare, f q ∈ V := by
    intro V hV
    have h0 : f (0, 1 / 2) ∈ closure V := by
      refine frontier_subset_closure ?_
      rw [hV]
      exact (hfJ _ hm).2 rfl
    obtain ⟨_, ⟨q, hq, rfl⟩, hqV⟩ :=
      mem_closure_iff_nhds.1 h0 _ (hopen.mem_nhds (mem_image_of_mem f hm))
    exact ⟨q, hq, hqV⟩
  have hin : ∃ q ∈ stripSquare, q.1 ≠ 0 ∧ f q ∈ inside J := by
    obtain ⟨q, hq, h⟩ := hfr _ hJ.frontier_inside
    exact ⟨q, hq, fun h0 => h.1 ((hfJ q hq).2 h0), h⟩
  have hout : ∃ q ∈ stripSquare, q.1 ≠ 0 ∧ f q ∈ outside J := by
    obtain ⟨q, hq, h⟩ := hfr _ hJ.frontier_outside
    exact ⟨q, hq, fun h0 => h.1 ((hfJ q hq).2 h0), h⟩
  have hno : ∀ z, z ∈ inside J → z ∉ outside J := fun z h h' =>
    (disjoint_inside_outside J).le_bot ⟨h, h'⟩
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · obtain ⟨q, hq, h0, h⟩ := hout
    rcases lt_or_gt_of_ne h0 with h0 | h0
    exacts [(hno _ (hl q ⟨hq, h0⟩) h).elim, (hno _ (hr q ⟨hq, h0⟩) h).elim]
  · exact Or.inl ⟨fun q hq h => hl q ⟨hq, h⟩, fun q hq h => hr q ⟨hq, h⟩⟩
  · exact Or.inr ⟨fun q hq h => hl q ⟨hq, h⟩, fun q hq h => hr q ⟨hq, h⟩⟩
  · obtain ⟨q, hq, h0, h⟩ := hin
    rcases lt_or_gt_of_ne h0 with h0 | h0
    exacts [(hno _ h (hl q ⟨hq, h0⟩)).elim, (hno _ h (hr q ⟨hq, h0⟩)).elim]

/-- Reals that differ by less than a turn and give the same point of the circle are equal. -/
theorem eq_of_toCircle_eq {s t : ℝ} (h : |s - t| < 2 * Real.pi)
    (he : ((s : Real.Angle).toCircle : ℂ) = (t : Real.Angle).toCircle) : s = t := by
  have h1 : (s : Real.Angle) = t := toCircle_coe_injective he
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h1
  rw [abs_lt] at h
  have hp := Real.pi_pos
  have h2 : (n : ℝ) < 1 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have h3 : (-1 : ℝ) < n := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have h4 : n = 0 := by
    have h2' : n < 1 := by exact_mod_cast h2
    have h3' : -1 < n := by exact_mod_cast h3
    omega
  rw [h4] at hn
  simp at hn
  linarith

/-- The arc of the circle of the angles between `α` and `β`. -/
def circleArc (α β : ℝ) : Set ℂ := (fun t : ℝ => ((t : Real.Angle).toCircle : ℂ)) '' Icc α β

/-- An interval of angles shorter than a turn is an arc of the circle. -/
theorem isArc_circleArc {α β : ℝ} (h : α < β) (h' : β < α + 2 * Real.pi) :
    IsArc (circleArc α β) ((α : Real.Angle).toCircle : ℂ) ((β : Real.Angle).toCircle : ℂ) := by
  refine ⟨fun t => (((α + t * (β - α) : ℝ) : Real.Angle).toCircle : ℂ), ?_, ?_, ?_, by simp,
    by simp⟩
  · simp only [Real.Angle.toCircle_coe]
    exact (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop))).continuousOn
  · intro s hs t ht he
    have h1 := eq_of_toCircle_eq (s := α + s * (β - α)) (t := α + t * (β - α)) (by
      rw [abs_lt]
      have := hs.1; have := hs.2; have := ht.1; have := ht.2
      constructor <;> nlinarith) he
    have h2 : (s - t) * (β - α) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · linarith
  · ext z
    simp only [circleArc, mem_image, mem_Icc]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      exact ⟨α + t * (β - α), ⟨by nlinarith, by nlinarith⟩, rfl⟩
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      refine ⟨(t - α) / (β - α), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      rw [div_mul_cancel₀ _ (by linarith : β - α ≠ 0)]
      simp

/-- Two points cut the circle into two arcs, and a third point that lies between them in one
direction is not on the arc of the other direction. -/
theorem exists_circle_arcs {a b : Real.Angle} (hab : a ≠ b) :
    ∃ K₁ K₂ : Set ℂ, IsArc K₁ a.toCircle b.toCircle ∧ IsArc K₂ a.toCircle b.toCircle ∧
      K₁ ∪ K₂ = Metric.sphere 0 1 ∧ K₁ ∩ K₂ = {(a.toCircle : ℂ), (b.toCircle : ℂ)} ∧
      (∀ x, sbtw a x b → (x.toCircle : ℂ) ∉ K₂) ∧ ∀ x, sbtw b x a → (x.toCircle : ℂ) ∉ K₁ := by
  have hp := Real.two_pi_pos
  obtain ⟨A, rfl⟩ : ∃ A : ℝ, (A : Real.Angle) = a := ⟨a.toReal, a.coe_toReal⟩
  have hrep : ∀ w : Real.Angle, ∃ r : ℝ, (r : Real.Angle) = w ∧ A ≤ r ∧ r < A + 2 * Real.pi := by
    intro w
    exact ⟨toIcoMod hp A w.toReal, by rw [Real.Angle.coe_toIcoMod, Real.Angle.coe_toReal],
      left_le_toIcoMod _ _ _, toIcoMod_lt_right _ _ _⟩
  obtain ⟨B, rfl, hB, hB'⟩ := hrep b
  have hAB : A < B := lt_of_le_of_ne hB fun e => hab (congrArg _ e)
  have abs_lt' : ∀ {s t : ℝ}, A ≤ s → s < A + 2 * Real.pi → A ≤ t → t < A + 2 * Real.pi →
      |s - t| < 2 * Real.pi := fun h1 h2 h3 h4 => abs_lt.2 ⟨by linarith, by linarith⟩
  have hA : A < A + 2 * Real.pi := by linarith
  have hturn : ((A + 2 * Real.pi : ℝ) : Real.Angle) = A := by simp
  refine ⟨circleArc A B, circleArc B (A + 2 * Real.pi), isArc_circleArc hAB hB', ?_, ?_, ?_, ?_, ?_⟩
  · have h := (isArc_circleArc (α := B) (β := A + 2 * Real.pi) hB' (by linarith)).symm
    rwa [hturn] at h
  · ext z
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) <;> exact Circle.norm_coe _
    · intro hz
      obtain ⟨r, hr, h1, h2⟩ := hrep (Complex.arg z)
      have hz' : ((r : Real.Angle).toCircle : ℂ) = z := by
        rw [hr, Real.Angle.toCircle_coe, Circle.coe_exp, ← one_mul (Complex.exp _),
          ← Complex.ofReal_one, ← hz]
        exact Complex.norm_mul_exp_arg_mul_I z
      rcases le_total r B with h | h
      · exact Or.inl ⟨r, ⟨h1, h⟩, hz'⟩
      · exact Or.inr ⟨r, ⟨h, h2.le⟩, hz'⟩
  · ext z
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, t, ht, he⟩
      rcases ht.2.eq_or_lt with h | h
      · left
        rw [← he, h]
        simp only [hturn]
      · have h1 := eq_of_toCircle_eq (abs_lt' (hB.trans ht.1) h hs.1 (hs.2.trans_lt hB')) he
        right
        simp only [mem_singleton_iff]
        rw [le_antisymm hs.2 (h1 ▸ ht.1)]
    · rintro (rfl | rfl)
      · exact ⟨⟨A, ⟨le_rfl, hB⟩, rfl⟩, A + 2 * Real.pi, ⟨hB'.le, le_rfl⟩, by simp only [hturn]⟩
      · exact ⟨⟨B, ⟨hB, le_rfl⟩, rfl⟩, B, ⟨le_rfl, hB'.le⟩, rfl⟩
  · rintro x hx ⟨t, ht, he⟩
    obtain ⟨X, rfl, hX, hX'⟩ := hrep x
    rw [sbtw_coe_angle_iff_of_abs_sub_lt (abs_lt' le_rfl hA hX hX') (abs_lt' hX hX' hB hB')
      (abs_lt' le_rfl hA hB hB')] at hx
    have h1 : A < X ∧ X < B := by
      rcases hx with h | h | h <;> constructor <;> linarith [h.1, h.2]
    have h2 := eq_of_toCircle_eq (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) he
    linarith [ht.1]
  · rintro x hx ⟨t, ht, he⟩
    obtain ⟨X, rfl, hX, hX'⟩ := hrep x
    rw [sbtw_coe_angle_iff_of_abs_sub_lt (abs_lt' hB hB' hX hX') (abs_lt' hX hX' le_rfl hA)
      (abs_lt' hB hB' le_rfl hA)] at hx
    have h1 : B < X := by
      rcases hx with h | h | h <;> linarith [h.1, h.2]
    have h2 := eq_of_toCircle_eq (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) he
    linarith [ht.2]

/-- The closure of an open arc of the disc with ends on the circle: an arc, or a Jordan curve if the
ends agree. -/
theorem isArc_or_isJordanCurve {g : ℝ → ℂ} (hg : ContinuousOn g (Ioo 0 1))
    (hinj : InjOn g (Ioo 0 1)) (hg1 : ∀ t ∈ Ioo (0 : ℝ) 1, ‖g t‖ < 1) {z w : ℂ}
    (hz : Tendsto g (𝓝[>] 0) (𝓝 z)) (hw : Tendsto g (𝓝[<] 1) (𝓝 w)) (hz1 : ‖z‖ = 1)
    (hw1 : ‖w‖ = 1) :
    (z ≠ w → IsArc (g '' Ioo 0 1 ∪ {z, w}) z w) ∧
      (z = w → IsJordanCurve (g '' Ioo 0 1 ∪ {z, w})) := by
  set γ := extendFrom (Ioo 0 1) g with hγ
  have hc : ContinuousOn γ (Icc 0 1) := continuousOn_Icc_extendFrom_Ioo hg hz hw
  have h0 : γ 0 = z := eq_lim_at_left_extendFrom_Ioo zero_lt_one hz
  have h1 : γ 1 = w := eq_lim_at_right_extendFrom_Ioo zero_lt_one hw
  have hio : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = g t := extendFrom_extends hg
  clear_value γ
  have hcases : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · rcases ht.2.eq_or_lt with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h, h'⟩)
  have hn : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u, ‖u‖ = 1 → γ t ≠ u := by
    intro t ht u hu e
    have := hg1 t ht
    rw [← hio t ht, e, hu] at this
    exact this.false
  have himg : γ '' Icc 0 1 = g '' Ioo 0 1 ∪ {z, w} := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      rcases hcases t ht with rfl | rfl | h
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h1)
      · exact Or.inl ⟨t, h, (hio t h).symm⟩
    · rintro (⟨t, ht, rfl⟩ | rfl | rfl)
      · exact ⟨t, Ioo_subset_Icc_self ht, hio t ht⟩
      · exact ⟨0, left_mem_Icc.2 zero_le_one, h0⟩
      · exact ⟨1, right_mem_Icc.2 zero_le_one, h1⟩
  have hinj' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨
      (s = 1 ∧ t = 0) := by
    intro s hs t ht e
    rcases hcases s hs with rfl | rfl | hs' <;> rcases hcases t ht with rfl | rfl | ht'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact (hn t ht' _ hz1 (e.symm.trans h0)).elim
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact (hn t ht' _ hw1 (e.symm.trans h1)).elim
    · exact (hn s hs' _ hz1 (e.trans h0)).elim
    · exact (hn s hs' _ hw1 (e.trans h1)).elim
    · rw [hio s hs', hio t ht'] at e
      exact Or.inl (hinj hs' ht' e)
  constructor
  · intro hzw
    refine ⟨γ, hc, fun s hs t ht e => ?_, himg, h0, h1⟩
    rcases hinj' s hs t ht e with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact (hzw (h0.symm.trans (e.trans h1))).elim
    · exact (hzw (h0.symm.trans (e.symm.trans h1))).elim
  · rintro rfl
    -- the two halves
    have hA : IsArc (γ '' Icc 0 (1 / 2)) (γ 0) (γ (1 / 2)) := by
      refine ⟨fun t => γ (t / 2), hc.comp (by fun_prop) fun t ht => ?_, fun s hs t ht e => ?_, ?_,
        by simp, by simp⟩
      · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · rcases hinj' (s / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (t / 2)
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ e with h | ⟨-, h⟩ | ⟨h, -⟩
        · linarith
        · linarith [ht.2]
        · linarith [hs.2]
      · ext u
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨2 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp⟩
    have hB : IsArc (γ '' Icc (1 / 2) 1) (γ (1 / 2)) (γ 0) := by
      refine ⟨fun t => γ ((1 + t) / 2), hc.comp (by fun_prop) fun t ht => ?_,
        fun s hs t ht e => ?_, ?_, by simp, ?_⟩
      · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · rcases hinj' ((1 + s) / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩ ((1 + t) / 2)
          ⟨by linarith [ht.1], by linarith [ht.2]⟩ e with h | ⟨h, -⟩ | ⟨-, h⟩
        · linarith
        · linarith [hs.1]
        · linarith [ht.1]
      · ext u
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨(1 + t) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by
            simp only
            congr 1
            ring⟩
      · norm_num
        rw [h1, h0]
    have h := hA.isJordanCurve_union hB (by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨s, hs, rfl⟩, t, ht, e⟩
        rcases hinj' t ⟨by linarith [ht.1], ht.2⟩ s ⟨hs.1, by linarith [hs.2]⟩ e with
          h | ⟨h, -⟩ | ⟨-, h⟩
        · have : s = 1 / 2 := le_antisymm hs.2 (h ▸ ht.1)
          rw [this]
          exact Or.inr rfl
        · linarith [ht.1]
        · rw [h]
          exact Or.inl rfl
      · rintro _ (rfl | rfl)
        · exact ⟨hA.left_mem, hB.right_mem⟩
        · exact ⟨hA.right_mem, hB.left_mem⟩)
    rwa [← image_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num), himg] at h

/-- Points of the unit circle off a closed part of the disc are outside it. -/
theorem mem_outside_of_norm_eq_one {J : Set ℂ} (hJ : IsClosed J) (hJ1 : J ⊆ Metric.closedBall 0 1)
    {z : ℂ} (hz : ‖z‖ = 1) (hzJ : z ∉ J) : z ∈ outside J := by
  refine (mem_inside_or_mem_outside hzJ).resolve_left fun h => ?_
  have h1 : z ∈ closure (Metric.closedBall (0 : ℂ) 1)ᶜ := by
    rw [closure_compl, interior_closedBall _ one_ne_zero]
    simp [hz]
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h1 _ (isOpen_inside hJ) h
  exact (disjoint_inside_outside J).le_bot ⟨hw, compl_closedBall_subset_outside hJ1 hw'⟩

variable {S E G C ι : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group G] [CircularOrder C]
  [MulAction G C] [MulAction G E]

/-- The middle line of a strip. -/
def midLine (ψ : ℝ × ℝ → E) : Set E := ψ '' {q ∈ stripSquare | q.1 = 0}

/-- **The two sides of an arc between cusps**: an arc with a strip around it cuts the universal
cover into two sides, and two cusps are on the same side if and only if their pair does not cross
the pair of the ends. -/
theorem exists_cusp_sides [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
    (T : IdealTriangulation G p cusp ι) {ψ : ℝ × ℝ → E} (hψ : ContinuousOn ψ stripSquare)
    (hinj : InjOn ψ stripSquare) {a b : C}
    (ha : Tendsto (fun t => ψ (0, t)) (𝓝[>] 0) (cusp a))
    (hb : Tendsto (fun t => ψ (0, t)) (𝓝[<] 1) (cusp b)) :
    ∃ A B : Set E, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ A ∪ B = (midLine ψ)ᶜ ∧
      ψ '' {q ∈ stripSquare | q.1 < 0} ⊆ A ∧ ψ '' {q ∈ stripSquare | 0 < q.1} ⊆ B ∧
      (∀ x, x ≠ a → x ≠ b → A ∈ cusp x ∨ B ∈ cusp x) ∧
      ∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b →
        (Crosses s(a, b) s(x, y) ↔ ¬ (A ∈ cusp x ↔ A ∈ cusp y)) := by
  obtain ⟨h, θ, hc, hi, h1, hlim, hθ⟩ := T.exists_disc
  have hne : ∀ {x y : C}, x ≠ y → ((θ x).toCircle : ℂ) ≠ (θ y).toCircle := fun hxy e =>
    hxy (angle_injective_of_sbtw_iff hθ T.exists_three (toCircle_coe_injective e))
  have hz1 : ∀ x : C, ‖((θ x).toCircle : ℂ)‖ = 1 := fun x => Circle.norm_coe _
  have hmid : ∀ t ∈ Ioo (0 : ℝ) 1, ((0, t) : ℝ × ℝ) ∈ stripSquare := fun t ht =>
    ⟨by norm_num, ht⟩
  set f : ℝ × ℝ → ℂ := h ∘ ψ with hf
  have hfc : ContinuousOn f stripSquare := hc.comp_continuousOn hψ
  have hfi : InjOn f stripSquare := hi.injOn.comp hinj (mapsTo_univ _ _)
  set g : ℝ → ℂ := fun t => f (0, t) with hg
  have hgc : ContinuousOn g (Ioo 0 1) := hfc.comp (by fun_prop) hmid
  have hgi : InjOn g (Ioo 0 1) := fun s hs t ht e =>
    congrArg Prod.snd (hfi (hmid s hs) (hmid t ht) e)
  have hg1 : ∀ t ∈ Ioo (0 : ℝ) 1, ‖g t‖ < 1 := fun t _ => h1 _
  obtain ⟨hL, hL'⟩ := isArc_or_isJordanCurve hgc hgi hg1 ((hlim a).comp ha) ((hlim b).comp hb)
    (hz1 a) (hz1 b)
  set L : Set ℂ := g '' Ioo 0 1 ∪ {((θ a).toCircle : ℂ), ((θ b).toCircle : ℂ)} with hLdef
  have hLmem : ∀ e, h e ∈ L ↔ e ∈ midLine ψ := by
    intro e
    constructor
    · rintro (⟨t, ht, he⟩ | he | he)
      · exact ⟨(0, t), ⟨hmid t ht, rfl⟩, hi he⟩
      · exact ((h1 e).ne (he ▸ hz1 a)).elim
      · exact ((h1 e).ne (he ▸ hz1 b)).elim
    · rintro ⟨⟨s, t⟩, ⟨hst, rfl⟩, rfl⟩
      exact Or.inl ⟨t, hst.2, rfl⟩
  have hLcirc : ∀ x, x ≠ a → x ≠ b → ((θ x).toCircle : ℂ) ∉ L := by
    rintro x hxa hxb (⟨t, ht, he⟩ | he | he)
    · exact (hg1 t ht).ne (he ▸ hz1 x)
    · exact hne hxa he
    · exact hne hxb he
  have hLball : L ⊆ Metric.closedBall 0 1 := by
    rintro _ (⟨t, ht, rfl⟩ | rfl | rfl)
    · simpa using (hg1 t ht).le
    · simp only [mem_closedBall_zero_iff, hz1, le_refl]
    · simp only [mem_closedBall_zero_iff, hz1, le_refl]
  have hfL : ∀ q ∈ stripSquare, f q ∈ L ↔ q.1 = 0 := by
    intro q hq
    rw [hf, Function.comp_apply, hLmem]
    constructor
    · rintro ⟨r, ⟨hr, h0⟩, e⟩
      rwa [← hinj hr hq e]
    · exact fun h0 => ⟨q, ⟨hq, h0⟩, rfl⟩
  have hnb : ∀ x, (cusp x).NeBot := T.cusp_neBot
  -- reduction: two sides whose names do not matter
  suffices key : ∃ A B : Set E, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ A ∪ B = (midLine ψ)ᶜ ∧
      ((ψ '' {q ∈ stripSquare | q.1 < 0} ⊆ A ∧ ψ '' {q ∈ stripSquare | 0 < q.1} ⊆ B) ∨
        (ψ '' {q ∈ stripSquare | q.1 < 0} ⊆ B ∧ ψ '' {q ∈ stripSquare | 0 < q.1} ⊆ A)) ∧
      (∀ x, x ≠ a → x ≠ b → sbtw a x b → A ∈ cusp x) ∧
      ∀ x, x ≠ a → x ≠ b → ¬ sbtw a x b → B ∈ cusp x by
    obtain ⟨A, B, hA, hB, hAB, hun, hhalf, hxA, hxB⟩ := key
    have hnot : ∀ x, A ∈ cusp x → B ∉ cusp x := fun x h h' => by
      have := (hnb x).nonempty_of_mem (inter_mem h h')
      exact this.ne_empty hAB.inter_eq
    have hA' : ∀ x, x ≠ a → x ≠ b → (A ∈ cusp x ↔ sbtw a x b) := fun x ha hb =>
      ⟨fun h => by_contra fun hc => hnot x h (hxB x ha hb hc), hxA x ha hb⟩
    have hB' : ∀ x, x ≠ a → x ≠ b → (B ∈ cusp x ↔ ¬ sbtw a x b) := fun x ha hb =>
      ⟨fun h hc => hnot x (hxA x ha hb hc) h, hxB x ha hb⟩
    have hcr : ∀ x y, x ≠ a → x ≠ b → y ≠ a → y ≠ b →
        (Crosses s(a, b) s(x, y) ↔ ¬ (sbtw a x b ↔ sbtw a y b)) := by
      intro x y hxa hxb hya hyb
      obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw a
      simp only [crosses_iff, hL] at *
      grind
    rcases hhalf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨A, B, hA, hB, hAB, hun, h1, h2, fun x hxa hxb => ?_, fun x y hxa hxb hya hyb => ?_⟩
      · rw [hA' x hxa hxb, hB' x hxa hxb]
        exact em _
      · rw [hcr x y hxa hxb hya hyb, hA' x hxa hxb, hA' y hya hyb]
    · refine ⟨B, A, hB, hA, hAB.symm, by rwa [union_comm], h1, h2, fun x hxa hxb => ?_,
        fun x y hxa hxb hya hyb => ?_⟩
      · rw [hA' x hxa hxb, hB' x hxa hxb]
        exact (em _).symm
      · rw [hcr x y hxa hxb hya hyb, hB' x hxa hxb, hB' y hya hyb]
        tauto
  by_cases hab : a = b
  · -- an arc from a cusp to itself
    subst hab
    have hJ := hL' rfl
    refine ⟨h ⁻¹' inside L, h ⁻¹' outside L, hJ.isOpen_inside.preimage hc,
      hJ.isOpen_outside.preimage hc, (disjoint_inside_outside L).preimage h, ?_, ?_, ?_, ?_⟩
    · rw [← preimage_union, inside_union_outside]
      ext e
      exact not_congr (hLmem e)
    · rcases exists_inside_outside hJ hfc hfi hfL with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        constructor <;> rintro _ ⟨q, ⟨hq, h0⟩, rfl⟩
        exacts [h1 q hq h0, h2 q hq h0]
      · right
        constructor <;> rintro _ ⟨q, ⟨hq, h0⟩, rfl⟩
        exacts [h1 q hq h0, h2 q hq h0]
    · intro x _ _ hx
      exact (sbtw_irrefl_left_right hx).elim
    · intro x hxa _ _
      exact hlim x (hJ.isOpen_outside.mem_nhds (mem_outside_of_norm_eq_one hJ.isCompact.isClosed
        hLball (hz1 x) (hLcirc x hxa hxa)))
  · have hθab : θ a ≠ θ b := fun e => hne hab (by rw [e])
    obtain ⟨K₁, K₂, hK₁, hK₂, hK, hK', hx₁, hx₂⟩ := exists_circle_arcs hθab
    have hLa := hL (hne hab)
    have hLin : L ⊆ inside (Metric.sphere 0 1) ∪ {((θ a).toCircle : ℂ), ((θ b).toCircle : ℂ)} := by
      rw [inside_sphere one_pos]
      refine union_subset_union_left _ ?_
      rintro _ ⟨t, ht, rfl⟩
      simpa using hg1 t ht
    obtain ⟨hJ₁, hJ₂, hdisj, hin⟩ := inside_eq_union_of_crosscut (isJordanCurve_sphere one_pos)
      hK₁ hK₂ hK hK' hLa hLin
    rw [inside_sphere one_pos] at hin
    have hKn : ∀ z ∈ K₁ ∪ K₂, ‖z‖ = 1 := fun z hz => by
      rw [hK] at hz
      simpa using hz
    have hball : ∀ {K}, (∀ z ∈ K, ‖z‖ = 1) → K ∪ L ⊆ Metric.closedBall 0 1 := fun hK =>
      union_subset (fun z hz => by simp [hK z hz]) hLball
    have hKL : ∀ {K}, (∀ z ∈ K, ‖z‖ = 1) → ∀ e, h e ∈ K ∪ L ↔ e ∈ midLine ψ := fun hK e => by
      rw [← hLmem]
      exact ⟨fun h => h.resolve_left fun h' => (h1 e).ne (hK _ h'), Or.inr⟩
    have hn₁ : ∀ z ∈ K₁, ‖z‖ = 1 := fun z hz => hKn z (Or.inl hz)
    have hn₂ : ∀ z ∈ K₂, ‖z‖ = 1 := fun z hz => hKn z (Or.inr hz)
    have hcover : ∀ e, e ∉ midLine ψ → h e ∈ inside (K₁ ∪ L) ∨ h e ∈ inside (K₂ ∪ L) := by
      intro e he
      have h2 : h e ∈ Metric.ball (0 : ℂ) 1 := by simpa using h1 e
      rw [hin] at h2
      exact h2.resolve_right fun h3 => he ((hLmem e).1 h3.1)
    have hpass₁ : ∀ e, h e ∈ outside (K₁ ∪ L) → h e ∈ inside (K₂ ∪ L) := fun e he =>
      (hcover e fun hm => he.1 ((hKL hn₁ e).2 hm)).resolve_left fun h' =>
        (disjoint_inside_outside _).le_bot ⟨h', he⟩
    have hpass₂ : ∀ e, h e ∈ outside (K₂ ∪ L) → h e ∈ inside (K₁ ∪ L) := fun e he =>
      (hcover e fun hm => he.1 ((hKL hn₂ e).2 hm)).resolve_right fun h' =>
        (disjoint_inside_outside _).le_bot ⟨h', he⟩
    refine ⟨h ⁻¹' inside (K₁ ∪ L), h ⁻¹' inside (K₂ ∪ L), hJ₁.isOpen_inside.preimage hc,
      hJ₂.isOpen_inside.preimage hc, hdisj.preimage h, ?_, ?_, ?_, ?_⟩
    · ext e
      refine ⟨?_, hcover e⟩
      rintro (he | he) hm
      · exact he.1 ((hKL hn₁ e).2 hm)
      · exact he.1 ((hKL hn₂ e).2 hm)
    · rcases exists_inside_outside hJ₁ hfc hfi (fun q hq => by
        rw [← hfL q hq, hf, Function.comp_apply, hKL hn₁, hLmem]) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        constructor <;> rintro _ ⟨q, ⟨hq, h0⟩, rfl⟩
        exacts [h1 q hq h0, hpass₁ _ (h2 q hq h0)]
      · right
        constructor <;> rintro _ ⟨q, ⟨hq, h0⟩, rfl⟩
        exacts [hpass₁ _ (h1 q hq h0), h2 q hq h0]
    · intro x hxa hxb hx
      have h2 : ((θ x).toCircle : ℂ) ∈ outside (K₂ ∪ L) :=
        mem_outside_of_norm_eq_one hJ₂.isCompact.isClosed (hball hn₂) (hz1 x)
          fun h' => h'.elim (hx₁ _ ((hθ _ _ _).1 hx)) (hLcirc x hxa hxb)
      exact mem_of_superset (hlim x (hJ₂.isOpen_outside.mem_nhds h2)) fun e he => hpass₂ e he
    · intro x hxa hxb hx
      have hx' : sbtw b x a := by
        rcases sbtw_or_sbtw (Ne.symm hxa) hab hxb with h3 | h3
        · exact (hx h3).elim
        · exact sbtw_cyclic_left h3
      have h2 : ((θ x).toCircle : ℂ) ∈ outside (K₁ ∪ L) :=
        mem_outside_of_norm_eq_one hJ₁.isCompact.isClosed (hball hn₁) (hz1 x)
          fun h' => h'.elim (hx₂ _ ((hθ _ _ _).1 hx')) (hLcirc x hxa hxb)
      exact mem_of_superset (hlim x (hJ₁.isOpen_outside.mem_nhds h2)) fun e he => hpass₁ e he

end StatementNotions.OpenModuli
