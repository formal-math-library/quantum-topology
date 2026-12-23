/-
A model of a disc cut along a chord, built from two half discs.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Chord
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Model

/-!
# Chord models from two half discs

The two sides of a chord are half discs, the second put below by the half turn or, when the
height is turned, by the reflection.  A map of the round disc which is affine in the angle on the
two half circles carries them into any disc with two given points on its rim.

## Main results

* `SkeinStructure.Guts.exists_chordModel`: the model, with its effect on the angles.
-/

open Set Topology Metric
open scoped unitInterval Real ComplexConjugate

noncomputable section

namespace SkeinStructure.Guts

open Surface (upperHalfDisc)

section Half

variable {f l : ℝ} {u : closedBall (0 : ℂ) 1 ≃ₜ ↥upperHalfDisc}

/-- The half disc model on the arc, in its parameter. -/
theorem halfDisc_rimArc (hfl : f ≠ l)
    (hd : ∀ θ ∈ Icc (min f l) (max f l),
      (u (anglePoint θ) : ℂ) = ((2 * (θ - min f l) / (max f l - min f l) - 1 : ℝ) : ℂ))
    (t : I) :
    (u (rimArc f l t) : ℂ) = ((if f < l then 2 * (t : ℝ) - 1 else 1 - 2 * t : ℝ) : ℂ) := by
  have hmem : f + (t : ℝ) * (l - f) ∈ Icc (min f l) (max f l) := by
    rcases le_total f l with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
    · rw [min_eq_right h, max_eq_left h]
      exact ⟨by nlinarith [t.2.2], by nlinarith [t.2.1]⟩
  rw [rimArc, hd _ hmem]
  congr 1
  split_ifs with h
  · have : l - f ≠ 0 := by linarith
    rw [min_eq_left h.le, max_eq_right h.le]
    field_simp
    ring
  · have : f - l ≠ 0 := sub_ne_zero.2 hfl
    rw [min_eq_right (not_lt.1 h), max_eq_left (not_lt.1 h)]
    field_simp
    ring

/-- A point of the rim is on the arc or has an angle in the rest of the turn. -/
theorem mem_rimArc_or_angle (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) :
    z ∈ range (rimArc f l) ∨
      ∃ θ ∈ Ioo (max f l) (min f l + 2 * π), anglePoint θ = z := by
  obtain ⟨θ, hθ, rfl⟩ := exists_anglePoint_eq hz (min f l)
  by_cases h : θ ≤ max f l
  · exact Or.inl (range_rimArc f l ▸ mem_image_of_mem _ ⟨hθ.1, h⟩)
  · exact Or.inr ⟨θ, ⟨not_le.1 h, hθ.2⟩, rfl⟩

/-- On the rest of the rim the half disc model is off the diameter. -/
theorem halfDisc_im_pos
    (hc : ∀ θ ∈ Icc (max f l) (min f l + 2 * π), (u (anglePoint θ) : ℂ) =
      Circle.exp (π * (θ - max f l) / (min f l + 2 * π - max f l)))
    {θ : ℝ} (hθ : θ ∈ Ioo (max f l) (min f l + 2 * π)) : 0 < (u (anglePoint θ) : ℂ).im := by
  have hM : 0 < min f l + 2 * π - max f l := by linarith [hθ.1, hθ.2]
  rw [hc θ ⟨hθ.1.le, hθ.2.le⟩, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos (by linarith [hθ.1])) hM) ?_
  rw [div_lt_iff₀ hM]
  exact mul_lt_mul_of_pos_left (by linarith [hθ.2]) Real.pi_pos

/-- The diameter is the image of the arc. -/
theorem halfDisc_im_eq_zero
    (hc : ∀ θ ∈ Icc (max f l) (min f l + 2 * π), (u (anglePoint θ) : ℂ) =
      Circle.exp (π * (θ - max f l) / (min f l + 2 * π - max f l)))
    (hf : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ↔ (u z : ℂ) ∈ frontier upperHalfDisc)
    {z : closedBall (0 : ℂ) 1} (hz : (u z : ℂ).im = 0) : ∃ t, rimArc f l t = z := by
  have hn : ‖(z : ℂ)‖ = 1 :=
    (hf z).2 (Surface.mem_frontier_upperHalfDisc.2 ⟨(u z).2, Or.inr hz⟩)
  rcases mem_rimArc_or_angle (f := f) (l := l) z hn with h | ⟨θ, hθ, rfl⟩
  · exact h
  · exact absurd hz (halfDisc_im_pos hc hθ).ne'

end Half

/-- A linear run from one end of the horizontal diameter to the other fills it. -/
theorem range_diameter (c : Bool) {g : I → closedBall (0 : ℂ) 1}
    (hg : ∀ t : I, (g t : ℂ) = ((if c then 2 * (t : ℝ) - 1 else 1 - 2 * t : ℝ) : ℂ)) :
    range g = {w : closedBall (0 : ℂ) 1 | (w : ℂ).im = 0} := by
  ext w
  refine ⟨fun ⟨t, ht⟩ => ?_, fun hw => ?_⟩
  · show (w : ℂ).im = 0
    rw [← ht, hg, Complex.ofReal_im]
  · have hre := (Complex.abs_re_le_norm (w : ℂ)).trans (mem_closedBall_zero_iff.1 w.2)
    rw [abs_le] at hre
    refine ⟨⟨if c then ((w : ℂ).re + 1) / 2 else (1 - (w : ℂ).re) / 2,
      by split_ifs <;> constructor <;> linarith⟩, Subtype.ext (Complex.ext ?_ ?_)⟩
    · rw [hg, Complex.ofReal_re]
      cases c <;> simp <;> ring
    · rw [hg, Complex.ofReal_im]
      exact hw.symm

/-- The lower half of the disc as the image of the upper one. -/
def lowerMap (fl : Bool) (w : ℂ) : ℂ :=
  if fl then conj w else -w

/-- The map to the lower half is an involution. -/
theorem lowerMap_lowerMap (fl : Bool) (w : ℂ) : lowerMap fl (lowerMap fl w) = w := by
  cases fl <;> simp [lowerMap]

/-- The map to the lower half keeps the norm. -/
theorem norm_lowerMap (fl : Bool) (w : ℂ) : ‖lowerMap fl w‖ = ‖w‖ := by
  cases fl <;> simp [lowerMap]

/-- The map to the lower half turns the height over. -/
theorem im_lowerMap (fl : Bool) (w : ℂ) : (lowerMap fl w).im = -w.im := by
  cases fl <;> simp [lowerMap]

/-- The map to the lower half is continuous. -/
theorem continuous_lowerMap (fl : Bool) : Continuous (lowerMap fl) := by
  cases fl
  · exact (continuous_neg : Continuous fun w : ℂ => -w)
  · exact Complex.continuous_conj

/-- The angle on the half circle to which the share `x` of the rest of the rim of a side goes. -/
def sideShare (fl o : Bool) (x : ℝ) : ℝ :=
  if o && fl then 1 - x else x

/-- A share stays a share. -/
theorem sideShare_mem (fl o : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    sideShare fl o x ∈ Icc (0 : ℝ) 1 := by
  unfold sideShare
  split
  · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · exact hx

/-- The half circle of a side, placed in the round disc. -/
theorem placeSide_exp (fl o : Bool) (y : ℝ) :
    (if o then lowerMap fl (Circle.exp (π * y)) else (Circle.exp (π * y) : ℂ)) =
      Circle.exp ((if o then π else 0) + π * sideShare fl o y) := by
  cases o
  · simp [sideShare]
  · cases fl
    · simp [lowerMap, sideShare, Circle.exp_add, Circle.coe_exp π]
    · simp only [lowerMap, sideShare, if_true, Bool.and_self]
      rw [show π + π * (1 - y) = 2 * π + -(π * y) by ring, Circle.exp_add,
        Circle.exp_two_pi, one_mul, Circle.exp_neg,
        Circle.coe_inv_eq_conj]

/-- **A chord model from two half discs.**  The map `K` of the round disc sends the half circles
affinely in the angle to the angles from `A o` over `π * B o`. -/
theorem exists_chordModel {b : ℕ} {side : Bool → Fin (b + 1)} {f l : Bool → ℝ}
    (hne : side false ≠ side true) (hfl : ∀ o, f o ≠ l o ∧ |l o - f o| < 2 * π) (fl : Bool)
    (horient : f false < l false ↔ (f true < l true ↔ fl = true))
    (index : Fin (b + 1) → Fin b) (hindex : index (side false) = index (side true))
    (hindexi : ∀ r r', index r = index r' → r = r' ∨ ∃ o, r = side o ∧ r' = side !o)
    (hindexs : Function.Surjective index)
    (K : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (hK : ∀ z, ‖(K z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1) (A B : Bool → ℝ)
    (hB : ∀ o, 0 < B o ∧ B o ≤ 2)
    (hKA : ∀ o : Bool, ∀ x ∈ Icc (0 : ℝ) 1,
      K (anglePoint ((if o then π else 0) + π * x)) = anglePoint (A o + π * B o * x)) :
    ∃ M : ChordModel side f l, M.index = index ∧
      (∀ r, M.turn r = if r = side true then fl else false) ∧
      (∀ r, (∀ o, r ≠ side o) → M.map r = ContinuousMap.id _) ∧
      range (fun t => K.symm (M.map (side false) (rimArc (f false) (l false) t))) =
        {w : closedBall (0 : ℂ) 1 | (w : ℂ).im = 0} ∧
      ∀ o : Bool, ∀ θ ∈ Icc (max (f o) (l o)) (min (f o) (l o) + 2 * π),
        M.map (side o) (anglePoint θ) = anglePoint (A o + π * B o * sideShare fl o
          ((θ - max (f o) (l o)) / (min (f o) (l o) + 2 * π - max (f o) (l o)))) := by
  classical
  have hab : ∀ o, min (f o) (l o) < max (f o) (l o) := fun o => min_lt_max.2 (hfl o).1
  have hlt : ∀ o, max (f o) (l o) < min (f o) (l o) + 2 * π := fun o => by
    have := (hfl o).2
    rw [← max_sub_min_eq_abs] at this
    linarith
  choose u hd hc hf using fun o => exists_halfDisc_model (hab o) (hlt o)
  let post : Bool → ℂ → ℂ := fun o w => if o then lowerMap fl w else w
  have hpostn : ∀ o w, ‖post o w‖ = ‖w‖ := fun o w => by
    cases o <;> simp [post, norm_lowerMap]
  let half : Bool → C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) := fun o =>
    ⟨fun z => ⟨post o (u o z), mem_closedBall_zero_iff.2
      ((hpostn o _).trans_le (mem_closedBall_zero_iff.1 (u o z).2.1))⟩, by
      refine Continuous.subtype_mk ?_ _
      cases o
      · exact continuous_subtype_val.comp (u false).continuous
      · exact (continuous_lowerMap fl).comp (continuous_subtype_val.comp (u true).continuous)⟩
  let map : Fin (b + 1) → C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) := fun r =>
    if r = side false then (K : C(_, _)).comp (half false)
    else if r = side true then (K : C(_, _)).comp (half true) else ContinuousMap.id _
  let turn : Fin (b + 1) → Bool := fun r => if r = side true then fl else false
  have hmap : ∀ o z, map (side o) z = K (half o z) := by
    intro o z
    cases o
    · simp [map]
    · simp [map, hne.symm]
  have hmap' : ∀ r, (∀ o, r ≠ side o) → map r = ContinuousMap.id _ := fun r hr => by
    simp [map, hr false, hr true]
  have hinj : ∀ o, Function.Injective (map (side o)) := fun o z z' h => by
    rw [hmap, hmap] at h
    have h' : post o (u o z) = post o (u o z') := congrArg Subtype.val (K.injective h)
    cases o
    · exact (u false).injective (Subtype.ext h')
    · refine (u true).injective (Subtype.ext ?_)
      simpa [post, lowerMap_lowerMap] using congrArg (lowerMap fl) h'
  have hx : ∀ o t, post o (u o (rimArc (f o) (l o) t)) =
      ((if f false < l false then 2 * (t : ℝ) - 1 else 1 - 2 * t : ℝ) : ℂ) := by
    intro o t
    rw [halfDisc_rimArc (hfl o).1 (hd o) t]
    cases o
    · rfl
    · cases fl <;> simp only [post, lowerMap, if_true, Bool.false_eq_true, if_false,
        Complex.conj_ofReal, iff_false, iff_true] at horient ⊢
      · by_cases h : f true < l true <;> simp [h, horient]
      · simp only [horient]
  have hchord : ∀ t, map (side false) (rimArc (f false) (l false) t) =
      map (side true) (rimArc (f true) (l true) t) := fun t => by
    rw [hmap, hmap]
    exact congrArg K (Subtype.ext ((hx false t).trans (hx true t).symm))
  have hreal : ∀ z z', half false z = half true z' →
      ∃ t, rimArc (f false) (l false) t = z ∧ rimArc (f true) (l true) t = z' := by
    intro z z' h
    have h' : post false (u false z) = post true (u true z') := congrArg Subtype.val h
    simp only [post, Bool.false_eq_true, if_false, if_true] at h'
    have him := congrArg Complex.im h'
    rw [im_lowerMap] at him
    have h1 := (u false z).2.2
    have h2 := (u true z').2.2
    simp only [mem_ofPred_eq] at h1 h2
    obtain ⟨t, ht⟩ := halfDisc_im_eq_zero (hc false) (hf false) (z := z) (by linarith)
    obtain ⟨t', ht'⟩ := halfDisc_im_eq_zero (hc true) (hf true) (z := z') (by linarith)
    subst ht ht'
    have e1 := hx false t
    have e2 := hx true t'
    simp only [post, Bool.false_eq_true, if_false, if_true] at e1 e2
    rw [e1, e2, Complex.ofReal_inj] at h'
    refine ⟨t, rfl, ?_⟩
    congr 1
    apply Subtype.ext
    split_ifs at h' <;> linarith
  refine ⟨{
    index := index
    map := map
    turn := turn
    ne := hne
    surjective := ?_
    index_side := hindex
    map_chord := hchord
    eq_of_map_eq := ?_
    norm_map := ?_
    arcImage := ?_ }, rfl, fun _ => rfl, hmap', ?_, ?_⟩
  · intro r' w
    by_cases hr : r' = index (side false)
    · rcases le_total 0 ((K.symm w : ℂ).im) with h | h
      · refine ⟨side false, (u false).symm ⟨(K.symm w : ℂ), (K.symm w).2, h⟩, hr.symm, ?_⟩
        rw [hmap, ← K.eq_symm_apply]
        apply Subtype.ext
        simp [half, post]
      · refine ⟨side true, (u true).symm ⟨lowerMap fl (K.symm w : ℂ),
          mem_closedBall_zero_iff.2 ((norm_lowerMap fl _).trans_le
            (mem_closedBall_zero_iff.1 (K.symm w).2)),
          show 0 ≤ (lowerMap fl _).im by rw [im_lowerMap]; linarith⟩,
          by rw [hr, hindex], ?_⟩
        rw [hmap, ← K.eq_symm_apply]
        apply Subtype.ext
        simp [half, post, lowerMap_lowerMap]
    · obtain ⟨r, rfl⟩ := hindexs r'
      refine ⟨r, w, rfl, ?_⟩
      rw [hmap' r fun o h => hr (by cases o <;> simp [h, hindex])]
      rfl
  · intro r r' z z' hi hm
    rcases hindexi r r' hi with rfl | ⟨o, rfl, rfl⟩
    · by_cases h : ∃ o, r = side o
      · obtain ⟨o, rfl⟩ := h
        exact Or.inl ⟨rfl, hinj o hm⟩
      · rw [hmap' r fun o ho => h ⟨o, ho⟩] at hm
        exact Or.inl ⟨rfl, hm⟩
    · right
      rw [hmap, hmap] at hm
      have hm' := K.injective hm
      cases o
      · obtain ⟨t, ht, ht'⟩ := hreal z z' hm'
        exact ⟨false, t, rfl, ht.symm, rfl, ht'.symm⟩
      · obtain ⟨t, ht', ht⟩ := hreal z' z hm'.symm
        exact ⟨true, t, rfl, ht.symm, rfl, ht'.symm⟩
  · intro r z
    by_cases h : ∃ o, r = side o
    · obtain ⟨o, rfl⟩ := h
      rw [hmap, hK]
      change ‖post o (u o z)‖ = 1 ↔ _
      rw [hpostn]
      constructor
      · intro hz
        refine ⟨(hf o z).2 (Surface.mem_frontier_upperHalfDisc.2 ⟨(u o z).2, Or.inl hz⟩),
          fun o' t ho ht => ?_⟩
        obtain rfl : o = o' := by
          cases o <;> cases o' <;>
            first | rfl | exact absurd ho hne | exact absurd ho.symm hne
        subst ht
        rw [← hpostn o, hx, Complex.norm_real, Real.norm_eq_abs] at hz
        rcases eq_or_eq_neg_of_abs_eq hz with h | h <;> split_ifs at h <;>
          first
            | exact Or.inl (Subtype.ext (show (t : ℝ) = 0 by linarith))
            | exact Or.inr (Subtype.ext (show (t : ℝ) = 1 by linarith))
      · rintro ⟨hz, hch⟩
        rcases mem_rimArc_or_angle (f := f o) (l := l o) z hz with ⟨t, rfl⟩ | ⟨θ, hθ, rfl⟩
        · rw [← hpostn o, hx, Complex.norm_real, Real.norm_eq_abs]
          rcases hch o t rfl rfl with rfl | rfl <;> split_ifs <;> norm_num
        · rw [hc o θ ⟨hθ.1.le, hθ.2.le⟩, Circle.norm_coe]
    · rw [hmap' r fun o ho => h ⟨o, ho⟩]
      exact ⟨fun hz => ⟨hz, fun o t ho => absurd ⟨o, ho⟩ h⟩, fun hz => hz.1⟩
  · intro r a a' ha ha2 hoff
    by_cases h : ∃ o, r = side o
    · obtain ⟨o, rfl⟩ := h
      obtain ⟨n, hn⟩ := exists_shift (hab o).le (a := a) (b := a') (by
        rw [← range_rimArc]
        refine (hoff o rfl).mono_right ?_
        rw [range_rimArc]
        rfl)
      have hM : 0 < min (f o) (l o) + 2 * π - max (f o) (l o) := sub_pos.2 (hlt o)
      let T : ℝ → ℝ := fun θ => A o + π * B o * sideShare fl o
        ((θ - max (f o) (l o)) / (min (f o) (l o) + 2 * π - max (f o) (l o)))
      have hTd : T (a' + n * (2 * π)) - T (a + n * (2 * π)) =
          π * B o * (if (o && fl) then -1 else 1) * ((a' - a) /
            (min (f o) (l o) + 2 * π - max (f o) (l o))) := by
        simp only [T, sideShare]
        split_ifs <;> field_simp <;> ring
      have hq : |(a' - a) / (min (f o) (l o) + 2 * π - max (f o) (l o))| < 1 := by
        rw [abs_div, abs_of_pos hM, div_lt_one hM]
        have h1 := hn left_mem_uIcc
        have h2 := hn right_mem_uIcc
        rw [abs_lt]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have hs : π * B o * |(if (o && fl) then (-1 : ℝ) else 1)| ≤ 2 * π := by
        split_ifs <;> simp <;> nlinarith [(hB o).2, Real.pi_pos]
      refine ⟨T (a + n * (2 * π)), T (a' + n * (2 * π)), ?_, ?_, fun t => ?_, ?_⟩
      · intro he
        have := hTd
        rw [he, sub_self, eq_comm] at this
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero (hB o).1.ne')
          (by split_ifs <;> norm_num)) (div_ne_zero (sub_ne_zero.2 ha.symm) hM.ne') this
      · rw [hTd, abs_mul, abs_mul, abs_of_pos (mul_pos Real.pi_pos (hB o).1)]
        calc _ < π * B o * |(if (o && fl) then (-1 : ℝ) else 1)| * 1 :=
              mul_lt_mul_of_pos_left hq (mul_pos (mul_pos Real.pi_pos (hB o).1)
                (by split_ifs <;> simp))
          _ ≤ _ := by rw [mul_one]; exact hs
      · have ht : a + n * (2 * π) + (t : ℝ) * (a' + n * (2 * π) - (a + n * (2 * π))) ∈
            uIcc (a + n * (2 * π)) (a' + n * (2 * π)) := by
          rw [← segment_eq_uIcc, segment_eq_image']
          exact ⟨t, t.2, by simp [mul_comm]⟩
        obtain ⟨h1, h2⟩ := hn ht
        rw [← rimArc_add_int a a' n, hmap]
        show anglePoint _ = K (half o (anglePoint _))
        have hy : (a + n * (2 * π) + (t : ℝ) * (a' + n * (2 * π) - (a + n * (2 * π))) -
            max (f o) (l o)) / (min (f o) (l o) + 2 * π - max (f o) (l o)) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) hM.le, (div_le_one hM).2 (by linarith)⟩
        rw [show half o (anglePoint (a + n * (2 * π) +
            (t : ℝ) * (a' + n * (2 * π) - (a + n * (2 * π))))) =
          anglePoint ((if o then π else 0) + π * sideShare fl o _) from ?_,
          hKA o _ (sideShare_mem fl o hy)]
        · congr 1
          simp only [T, sideShare]
          split_ifs <;> field_simp <;> ring
        · apply Subtype.ext
          change post o (u o _) = Circle.exp _
          rw [hc o _ ⟨h1.le, h2.le⟩, mul_div_assoc]
          exact placeSide_exp fl o _
      · rw [← sub_pos, hTd, ← sub_pos (a := a')]
        have hp : 0 < π * B o := mul_pos Real.pi_pos (hB o).1
        cases o <;> cases fl <;> simp [turn, hne, hp, hM, hM.not_gt,
          mul_neg_iff, div_neg_iff, hp.not_gt, ha.symm.le_iff_lt]
    · have h' : ∀ o, r ≠ side o := fun o ho => h ⟨o, ho⟩
      refine ⟨a, a', ha, ha2, fun t => by rw [hmap' r h']; rfl, ?_⟩
      simp [turn, h' true]
  · refine range_diameter (decide (f false < l false)) fun t => ?_
    rw [hmap, K.symm_apply_apply]
    simp only [decide_eq_true_eq]
    exact hx false t
  · intro o θ hθ
    have hM : 0 < min (f o) (l o) + 2 * π - max (f o) (l o) := sub_pos.2 (hlt o)
    have hy : (θ - max (f o) (l o)) / (min (f o) (l o) + 2 * π - max (f o) (l o)) ∈
        Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hθ.1]) hM.le, (div_le_one hM).2 (by linarith [hθ.2])⟩
    show map (side o) _ = _
    rw [hmap, show half o (anglePoint θ) =
      anglePoint ((if o then π else 0) + π * sideShare fl o _) from ?_,
      hKA o _ (sideShare_mem fl o hy)]
    apply Subtype.ext
    change post o (u o _) = Circle.exp _
    rw [hc o _ hθ, mul_div_assoc]
    exact placeSide_exp fl o _

end SkeinStructure.Guts

end
