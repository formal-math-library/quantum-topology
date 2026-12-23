import Canon.Lemmas.Topology.CWComplex.OrbiCells
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Path

/-!
# A plane whose compactification is not path connected

The plane embeds in `ℝ³` as a capped tube of radius `O(x)` around the curve `y = sin (1 / x)`,
`0 < x ≤ 1`.  Its closure adds a segment of the plane `x = 0`, so it is compact and is cut into
the plane, one open interval and two points, with the frontier of each in pieces of lower
dimension.  The closure is not path connected, so the plane is no cell of a cell complex on it.
-/

namespace Topology

open Set Filter

open scoped Topology

/-- The plane in `ℝ³` as a tube around `y = sin (1 / x)` which is capped at `x = 1`. -/
noncomputable def sineTube (v : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ × ℝ :=
  ((1 + ‖v‖)⁻¹, Real.sin (1 + ‖v‖) + (1 + ‖v‖)⁻¹ ^ 2 * v 0, (1 + ‖v‖)⁻¹ ^ 2 * v 1)

/-- The segment which the tube approaches. -/
def sineSegment : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 = 0 ∧ p.2.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2.2 = 0}

/-- The closure of the tube: the tube and the segment. -/
def sineTubeSpace : Set (ℝ × ℝ × ℝ) :=
  range sineTube ∪ sineSegment

/-- The first coordinate of a point of the tube is positive. -/
theorem sineTube_fst_pos (v : EuclideanSpace ℝ (Fin 2)) : 0 < (sineTube v).1 := by
  simp only [sineTube]
  positivity

/-- The tube is a continuous map of the plane. -/
theorem continuous_sineTube : Continuous sineTube := by
  have h : Continuous fun v : EuclideanSpace ℝ (Fin 2) => (1 + ‖v‖)⁻¹ :=
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 2) => 1 + ‖v‖).inv₀ fun v => by
      positivity
  unfold sineTube
  fun_prop

/-- The plane is recovered from the tube. -/
noncomputable def sineTubeInv (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.2.1 - Real.sin p.1⁻¹) / p.1 ^ 2, p.2.2 / p.1 ^ 2]

/-- The tube has a left inverse. -/
theorem sineTubeInv_sineTube (v : EuclideanSpace ℝ (Fin 2)) : sineTubeInv (sineTube v) = v := by
  have h : (1 + ‖v‖) ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp [sineTubeInv, sineTube] <;> field_simp

/-- The tube is a copy of the plane. -/
noncomputable def sineTubeHomeomorph :
    EuclideanSpace ℝ (Fin 2) ≃ₜ ((↑) ⁻¹' range sineTube : Set sineTubeSpace) where
  toFun v := ⟨⟨sineTube v, Or.inl ⟨v, rfl⟩⟩, v, rfl⟩
  invFun p := sineTubeInv p.1.1
  left_inv v := sineTubeInv_sineTube v
  right_inv := by
    rintro ⟨⟨p, hp⟩, hv⟩
    obtain ⟨v, rfl⟩ : p ∈ range sineTube := hv
    simp [sineTubeInv_sineTube]
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_sineTube _) _
  continuous_invFun := by
    have hc : Continuous fun p : ((↑) ⁻¹' range sineTube : Set sineTubeSpace) => p.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    have hne : ∀ p : ((↑) ⁻¹' range sineTube : Set sineTubeSpace), p.1.1.1 ≠ 0 := by
      rintro ⟨⟨p, hp⟩, hv⟩
      obtain ⟨v, rfl⟩ : p ∈ range sineTube := hv
      exact (sineTube_fst_pos v).ne'
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Continuous.div (hc.snd.fst.sub (Real.continuous_sin.comp (hc.fst.inv₀ hne)))
        (hc.fst.pow 2) fun p => pow_ne_zero 2 (hne p)
    · exact Continuous.div hc.snd.snd (hc.fst.pow 2) fun p => pow_ne_zero 2 (hne p)

/-- The last two coordinates of a point of the tube are within its first coordinate of the sine
curve. -/
theorem abs_sineTube_sub_le (v : EuclideanSpace ℝ (Fin 2)) :
    |(sineTube v).2.1 - Real.sin (sineTube v).1⁻¹| ≤ (sineTube v).1 ∧
      |(sineTube v).2.2| ≤ (sineTube v).1 := by
  have h : ∀ i, (1 + ‖v‖)⁻¹ ^ 2 * |v i| ≤ (1 + ‖v‖)⁻¹ := fun i => by
    have h1 : |v i| ≤ 1 + ‖v‖ := by
      have := PiLp.norm_apply_le v i
      rw [Real.norm_eq_abs] at this
      linarith
    calc (1 + ‖v‖)⁻¹ ^ 2 * |v i| ≤ (1 + ‖v‖)⁻¹ ^ 2 * (1 + ‖v‖) := by gcongr
      _ = (1 + ‖v‖)⁻¹ := by field_simp
  have h2 : (0 : ℝ) ≤ (1 + ‖v‖)⁻¹ ^ 2 := by positivity
  constructor
  · simp only [sineTube, inv_inv, add_sub_cancel_left, abs_mul, abs_of_nonneg h2]
    exact h 0
  · simp only [sineTube, abs_mul, abs_of_nonneg h2]
    exact h 1

/-- The tube with the segment is compact. -/
theorem isCompact_sineTubeSpace : IsCompact sineTubeSpace := by
  have hsub : sineTubeSpace ⊆ Icc (0 : ℝ) 1 ×ˢ (Icc (-2 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1) := by
    rintro p (⟨v, rfl⟩ | ⟨h1, h2, h3⟩)
    · obtain ⟨hy, hz⟩ := abs_sineTube_sub_le v
      have hx : (sineTube v).1 ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg v])
      rw [abs_le] at hy hz
      have := Real.sin_le_one (sineTube v).1⁻¹
      have := Real.neg_one_le_sin (sineTube v).1⁻¹
      refine ⟨⟨(sineTube_fst_pos v).le, hx⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · exact ⟨by simp [h1], ⟨by linarith [h2.1], by linarith [h2.2]⟩, by simp [h3]⟩
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset ?_ hsub
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hp
  have hp0 : 0 ≤ p.1 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim.fst_nhds) fun n => (hsub (hu n)).1.1
  rcases hp0.eq_or_lt with h0 | h0
  · have hbd : ∀ q ∈ sineTubeSpace, |q.2.1| ≤ 1 + q.1 ∧ |q.2.2| ≤ q.1 := by
      rintro q (⟨v, rfl⟩ | ⟨h1, h2, h3⟩)
      · obtain ⟨hy, hz⟩ := abs_sineTube_sub_le v
        have := Real.abs_sin_le_one (sineTube v).1⁻¹
        exact ⟨by rw [abs_le] at *; constructor <;> linarith, hz⟩
      · rw [h1, h3, add_zero, abs_zero]
        exact ⟨abs_le.2 h2, le_rfl⟩
    have hy : |p.2.1| ≤ 1 + p.1 :=
      le_of_tendsto_of_tendsto' hlim.snd_nhds.fst_nhds.abs (hlim.fst_nhds.const_add 1)
        fun n => (hbd _ (hu n)).1
    have hz : |p.2.2| ≤ p.1 :=
      le_of_tendsto_of_tendsto' hlim.snd_nhds.snd_nhds.abs hlim.fst_nhds
        fun n => (hbd _ (hu n)).2
    rw [← h0] at hy hz
    exact Or.inr ⟨h0.symm, abs_le.1 (by simpa using hy), abs_nonpos_iff.1 hz⟩
  · have hev : ∀ᶠ n in atTop, sineTube (sineTubeInv (u n)) = u n := by
      filter_upwards [hlim.fst_nhds.eventually (eventually_gt_nhds h0)] with n hn
      rcases hu n with ⟨v, hv⟩ | ⟨h1, -⟩
      · rw [← hv, sineTubeInv_sineTube]
      · exact absurd h1 hn.ne'
    have hc : ContinuousAt sineTubeInv p := by
      refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
      fin_cases i
      · exact ContinuousAt.div (continuousAt_snd.fst.sub
          (Real.continuous_sin.continuousAt.comp (continuousAt_fst.inv₀ h0.ne')))
          (continuousAt_fst.pow 2) (pow_ne_zero 2 h0.ne')
      · exact ContinuousAt.div continuousAt_snd.snd (continuousAt_fst.pow 2)
          (pow_ne_zero 2 h0.ne')
    exact Or.inl ⟨sineTubeInv p, tendsto_nhds_unique
      (((continuous_sineTube.continuousAt.comp hc).tendsto.comp hlim).congr' hev) hlim⟩

/-- The tube is dense. -/
theorem mem_closure_sineTube (x : sineTubeSpace) :
    x ∈ closure ((↑) ⁻¹' range sineTube : Set sineTubeSpace) := by
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage,
    Subtype.image_preimage_coe,
    inter_eq_right.2 (show range sineTube ⊆ sineTubeSpace from subset_union_left)]
  obtain ⟨p, hp | ⟨h1, h2, h3⟩⟩ := x
  · exact subset_closure hp
  let s : ℕ → ℝ := fun m => Real.arcsin p.2.1 + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi)
  have hs : ∀ m, 1 ≤ s m := fun m => by
    have := Real.neg_pi_div_two_le_arcsin p.2.1
    have := Real.two_le_pi
    have : (0 : ℝ) ≤ m * (2 * Real.pi) := by positivity
    simp only [s]
    push_cast
    linarith
  let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun m => WithLp.toLp 2 ![0, s m - 1]
  have hv : ∀ m, sineTube (v m) = ((s m)⁻¹, p.2.1, (s m)⁻¹ ^ 2 * (s m - 1)) := fun m => by
    have hn : ‖v m‖ = s m - 1 := by
      simp [v, EuclideanSpace.norm_eq, Real.sqrt_sq (show (0 : ℝ) ≤ s m - 1 by linarith [hs m])]
    simp only [sineTube, hn, add_sub_cancel]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp [v]
    simp only [s, Real.sin_add_nat_mul_two_pi, Real.sin_arcsin h2.1 h2.2]
  have hlim : Tendsto (fun m => (s m)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ ?_)
    exact ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).atTop_mul_const
      (by positivity)
  refine mem_closure_of_tendsto (f := fun m => sineTube (v m)) (b := atTop) ?_
    (Eventually.of_forall fun m => mem_range_self _)
  obtain ⟨a, b, c⟩ := p
  simp only at h1 h3
  subst h1 h3
  simp only [hv]
  refine hlim.prodMk_nhds (tendsto_const_nhds.prodMk_nhds ?_)
  refine squeeze_zero (fun m => ?_) (fun m => ?_) hlim
  · exact mul_nonneg (sq_nonneg _) (by linarith [hs m])
  · have h := hs m
    calc (s m)⁻¹ ^ 2 * (s m - 1) ≤ (s m)⁻¹ ^ 2 * s m := by gcongr; linarith
      _ = (s m)⁻¹ := by field_simp

/-- No path in the tube with the segment joins the segment to the tube. -/
theorem not_pathConnected_sineTubeSpace :
    ¬ ∀ p q : sineTubeSpace, Joined p q := by
  intro h
  obtain ⟨γ⟩ := h ⟨(0, 0, 0), Or.inr ⟨rfl, by norm_num, rfl⟩⟩ ⟨sineTube 0, Or.inl ⟨0, rfl⟩⟩
  let g : ℝ → ℝ × ℝ × ℝ := fun t => (γ.extend t : ℝ × ℝ × ℝ)
  have hg : Continuous g := continuous_subtype_val.comp γ.continuous_extend
  let A : Set ℝ := Icc 0 1 ∩ {t | (g t).1 = 0}
  have hA : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_eq hg.fst continuous_const)
  have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, zero_le_one⟩, by simp [g]⟩
  obtain ⟨T, ⟨hTI, hT⟩, hmax⟩ := hA.exists_isGreatest ⟨0, hA0⟩
  have hg1 : 0 < (g 1).1 := by simpa [g] using sineTube_fst_pos 0
  have hT1 : T < 1 := hTI.2.lt_of_ne fun e => by
    rw [mem_ofPred_eq, e] at hT
    linarith
  have hpos : ∀ t ∈ Ioc T 1, |(g t).2.1 - Real.sin (g t).1⁻¹| ≤ (g t).1 ∧ 0 < (g t).1 := by
    intro t ht
    rcases (γ.extend t).2 with ⟨v, hv⟩ | ⟨h1, -⟩
    · simp only [g, ← hv]
      exact ⟨(abs_sineTube_sub_le v).1, sineTube_fst_pos v⟩
    · exact absurd (hmax ⟨⟨hTI.1.trans ht.1.le, ht.2⟩, h1⟩) (not_le_of_gt ht.1)
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := T)) (1 / 4)
    (by norm_num)
  obtain ⟨T', hT', hT'1, hT'δ⟩ : ∃ T', T < T' ∧ T' ≤ 1 ∧ T' < T + δ :=
    ⟨min 1 (T + δ / 2), lt_min hT1 (by linarith), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  have hx' := (hpos T' ⟨hT', hT'1⟩).2
  have key : ∀ c : ℝ, c = 1 ∨ c = -1 → |(g T).2.1 - c| < 1 / 2 := by
    intro c hc
    obtain ⟨φ, hφ⟩ : ∃ φ, Real.sin φ = c := by
      rcases hc with rfl | rfl
      · exact ⟨_, Real.sin_pi_div_two⟩
      · exact ⟨-(Real.pi / 2), by rw [Real.sin_neg, Real.sin_pi_div_two]⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ((max ((g T').1)⁻¹ 4 - φ) / (2 * Real.pi))
    have hs : max ((g T').1)⁻¹ 4 < φ + k * (2 * Real.pi) := by
      rw [div_lt_iff₀ (by positivity)] at hk
      linarith
    set s := φ + k * (2 * Real.pi)
    have hs4 : 4 < s := (le_max_right _ _).trans_lt hs
    have hmem : s⁻¹ ∈ Ioo (g T).1 (g T').1 := by
      rw [hT]
      exact ⟨inv_pos.2 (by linarith), inv_lt_of_inv_lt₀ hx' ((le_max_left _ _).trans_lt hs)⟩
    obtain ⟨t, ht, htx⟩ := intermediate_value_Ioo hT'.le hg.fst.continuousOn hmem
    obtain ⟨hb, -⟩ := hpos t ⟨ht.1, ht.2.le.trans hT'1⟩
    rw [show (g t).1 = s⁻¹ from htx, inv_inv,
      show Real.sin s = c by rw [Real.sin_add_nat_mul_two_pi, hφ]] at hb
    have hd := hnear (x := t) (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2])
    have hy : |(g t).2.1 - (g T).2.1| < 1 / 4 := by
      refine lt_of_le_of_lt ?_ hd
      rw [Prod.dist_eq, Prod.dist_eq, ← Real.dist_eq]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have h4 : s⁻¹ < 1 / 4 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) hs4
    calc |(g T).2.1 - c| ≤ |(g T).2.1 - (g t).2.1| + |(g t).2.1 - c| := abs_sub_le _ _ _
      _ < 1 / 2 := by rw [abs_sub_comm]; linarith
  have h1 := abs_lt.1 (key 1 (Or.inl rfl))
  have h2 := abs_lt.1 (key (-1) (Or.inr rfl))
  linarith

end Topology
