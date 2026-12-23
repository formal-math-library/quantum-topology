/-
The boxes round the window at a node.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowArcs
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowPlace

/-!
# The cores in the boxes round a window

The outer box is compact, lies in the chart of the node and stays off the far parts of the slots.
In the band the oblique abscissa separates the arcs of the window from the rest of the cores: an
arc keeps within `107/100` of the axis, the rest beyond `11/10`.

## Main results

* `SkeinStructure.NullType.isCompact_outerBox`, `mem_nodeDomain_of_mem_outerBox`,
  `re_slot_lt_of_mem_outerBox`: the outer box.
* `SkeinStructure.NullType.abs_windowSide_le_of_le`, `abs_windowSide_le_iff_inWindow`: the cores
  in the boxes.
* `SkeinStructure.NullType.abs_windowLift_nodeCore_le`: the depth of the lifted cores.
* `SkeinStructure.NullType.norm_windowPlace_le`: the place of the inner box.
-/

open Set Real

noncomputable section

namespace SkeinStructure.NullType

open Clasper

/-- Bounds on the sheared frame over the outer box, for the abscissa `x` and the height `u`
measured from the middle. -/
theorem sheared_bounds {x u : ℝ} (hs : |x + 3 / 10 * u| ≤ 11 / 10) (hu : |u| ≤ 46 / 25) :
    |x| ≤ 1652 / 1000 ∧ |u + x / 10 + x ^ 3 / 2| ≤ 198 / 100 ∧
      1 / 4 + (u + x / 10 + x ^ 3 / 2) / 2 + 8661 / 10000 * |x| < 11 / 5 := by
  rw [abs_le] at hs hu
  have hx : |x| ≤ 1652 / 1000 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨hx0, hx1⟩ := abs_le.1 hx
  refine ⟨hx, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · rcases le_total 0 x with h | h
    · nlinarith [pow_nonneg h 3]
    rcases le_total (-548 / 1000) x with h' | h'
    · nlinarith [pow_le_pow_left₀ (neg_nonneg.2 h) (show -x ≤ 548 / 1000 by linarith) 3]
    · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h') (show 0 ≤ x + 1652 / 1000 by linarith))
        (show 0 ≤ -x + 548 / 1000 + 1652 / 1000 by linarith)]
  · rcases le_total x 0 with h | h
    · nlinarith [pow_nonneg (neg_nonneg.2 h) 3]
    rcases le_total x (548 / 1000) with h' | h'
    · nlinarith [pow_le_pow_left₀ h h' 3]
    · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h') (show 0 ≤ 1652 / 1000 - x by linarith))
        (show 0 ≤ x + 548 / 1000 + 1652 / 1000 by linarith)]
  · rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      rcases le_total x (548 / 1000) with h' | h'
      · nlinarith [pow_le_pow_left₀ h h' 3]
      · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h') (show 0 ≤ 1652 / 1000 - x by linarith))
          (show 0 ≤ x + 548 / 1000 + 1652 / 1000 by linarith)]
    · rw [abs_of_nonpos h]
      nlinarith [mul_nonneg (sq_nonneg (x + 1044 / 1000)) (show 0 ≤ 2088 / 1000 - x by linarith)]

/-- The norm and the slot coordinates of a point of the outer box. -/
theorem bounds_of_mem_outerBox {p : ℝ × ℂ} (hp : p ∈ outerBox) :
    ‖p.2‖ < 3 ∧ ∀ k, ((starRingEnd ℂ) (slotDir k) * p.2).re < 11 / 5 := by
  obtain ⟨-, hs, hH⟩ := hp
  have hu : |windowHeight p.2 - 1 / 2| ≤ 46 / 25 :=
    abs_le.2 ⟨by linarith [hH.1], by linarith [hH.2]⟩
  obtain ⟨⟨hs0, hs1⟩, hsq⟩ := sqrt_three_half_mem
  obtain ⟨hx, hre, hslot⟩ := sheared_bounds hs hu
  have hslot' := (sheared_bounds (x := (windowTurn p.2).im) (u := -(windowHeight p.2 - 1 / 2))
    (by rw [← abs_neg]; convert hs using 2; simp only [windowSide]; ring)
    (by rwa [abs_neg])).2.2
  set w := windowTurn p.2 with hw
  have e : windowHeight p.2 - 1 / 2 + -w.im / 10 + (-w.im) ^ 3 / 2 = w.re - 1 / 2 := by
    simp only [windowHeight, windowShear, ← hw]; ring
  rw [e] at hre hslot
  rw [show -(windowHeight p.2 - 1 / 2) + w.im / 10 + w.im ^ 3 / 2 = -(w.re - 1 / 2) by
    linear_combination -e] at hslot'
  rw [abs_neg] at hx
  refine ⟨?_, fun k => ?_⟩
  · have h1 : ‖p.2‖ = ‖w‖ := by
      rw [hw, windowTurn, norm_mul, norm_neg, Complex.norm_conj, norm_slotDir, one_mul]
    rw [h1, ← pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero, Complex.sq_norm,
      Complex.normSq_apply]
    obtain ⟨a0, a1⟩ := abs_le.1 hx
    obtain ⟨b0, b1⟩ := abs_le.1 hre
    nlinarith
  · obtain ⟨h1, h2⟩ := windowTurn_coords p.2
    rw [← hw] at h1 h2
    have hm : |√3 / 2 * w.im| ≤ 8661 / 10000 * |w.im| := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ √3 / 2)]; gcongr
    rw [abs_neg] at hslot
    obtain ⟨hm0, hm1⟩ := abs_le.1 hm
    obtain ⟨b0, b1⟩ := abs_le.1 hre
    rw [slotDir_eq_cases k]
    fin_cases k <;> simp [Complex.mul_re]
    · have : p.2.re = w.re / 2 + √3 / 2 * w.im := by
        linear_combination -(1 / 2) * h1 - √3 / 2 * h2 - p.2.re * hsq
      linarith
    · linarith
    · have : -1 / 2 * p.2.re - √3 / 2 * p.2.im = w.re / 2 - √3 / 2 * w.im := by
        linear_combination -(1 / 2) * h1 + √3 / 2 * h2 + p.2.re * hsq
      linarith

/-- The outer box is compact. -/
theorem isCompact_outerBox : IsCompact outerBox := by
  refine (isCompact_closedBall (0 : ℝ × ℂ) 3).of_isClosed_subset ?_ fun p hp => ?_
  · have hH := contDiff_windowHeight.continuous.comp (continuous_snd (X := ℝ) (Y := ℂ))
    have hS : Continuous fun p : ℝ × ℂ => windowSide p.2 := by
      have := (Complex.continuous_im.comp contDiff_windowTurn.continuous).comp
        (continuous_snd (X := ℝ) (Y := ℂ))
      exact this.neg.add (continuous_const.mul (hH.sub continuous_const))
    exact (isClosed_le continuous_fst.abs continuous_const).inter
      ((isClosed_le hS.abs continuous_const).inter (isClosed_Icc.preimage hH))
  · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs]
    exact ⟨hp.1.trans (by norm_num), (bounds_of_mem_outerBox hp).1.le⟩

/-- The outer box lies in the chart of the node. -/
theorem mem_nodeDomain_of_mem_outerBox {p : ℝ × ℂ} (hp : p ∈ outerBox) : p ∈ nodeDomain :=
  Or.inl ⟨hp.1.trans_lt (by norm_num), (bounds_of_mem_outerBox hp).1⟩

/-- The outer box is off the far parts of the slots. -/
theorem re_slot_lt_of_mem_outerBox {p : ℝ × ℂ} (hp : p ∈ outerBox) (k : Fin 3) :
    ((starRingEnd ℂ) (slotDir k) * p.2).re < 11 / 5 :=
  (bounds_of_mem_outerBox hp).2 k

/-- An arc of an outer core is near the axis. -/
theorem outerArc_near {c S : ℝ} (h1 : c ^ 2 + S ^ 2 = 1) (hc : 27 / 100 ≤ c) :
    |2 * c - √3 / 2 + 3 / 10 * (2 * S - (2 * c - √3 / 2) / 10 - (2 * c - √3 / 2) ^ 3 / 2)| ≤
      107 / 100 := by
  obtain ⟨⟨hs0, hs1⟩, -⟩ := sqrt_three_half_mem
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg S]
  set x := 2 * c - √3 / 2 with hx
  have hx0 : -(3262 / 10000) ≤ x := by linarith
  have hx1 : x ≤ 1134 / 1000 := by linarith
  rw [abs_le]
  constructor
  · have hS : -(964 / 1000) ≤ S := by nlinarith
    rcases le_total x 0 with h | h
    · nlinarith [pow_nonneg (neg_nonneg.2 h) 3]
    · nlinarith [pow_le_pow_left₀ h hx1 3]
  · rcases le_total x 0 with h | h
    · have hS : S ≤ 1 := by nlinarith
      nlinarith [pow_le_pow_left₀ (neg_nonneg.2 h) (show -x ≤ 3262 / 10000 by linarith) 3]
    · have hS : 8918 / 10000 * c + 4525 / 10000 * S ≤ 10001 / 10000 := by
        nlinarith [sq_nonneg (c - 8918 / 10000), sq_nonneg (S - 4525 / 10000)]
      nlinarith [mul_nonneg (sq_nonneg (x - 9176 / 10000)) (show 0 ≤ x + 18352 / 10000 by linarith)]

/-- Beyond the edge an outer core in the band is far from the axis. -/
theorem outerArc_far {c S : ℝ} (h1 : c ^ 2 + S ^ 2 = 1) (hc : c ≤ 385 / 1000)
    (hu : |2 * S - (2 * c - √3 / 2) / 10 - (2 * c - √3 / 2) ^ 3 / 2| ≤ 183 / 100) :
    11 / 10 <
      |2 * c - √3 / 2 + 3 / 10 * (2 * S - (2 * c - √3 / 2) / 10 - (2 * c - √3 / 2) ^ 3 / 2)| := by
  obtain ⟨⟨hs0, hs1⟩, -⟩ := sqrt_three_half_mem
  obtain ⟨hu0, hu1⟩ := abs_le.1 hu
  rw [lt_abs]
  refine Or.inr ?_
  have hx : 2 * c - √3 / 2 < 0 := by linarith
  rcases lt_or_ge (2 * c - √3 / 2) (-(165 / 100)) with h | h
  · linarith
  have hc0 : -(393 / 1000) ≤ c := by linarith
  have hc2 : c ^ 2 ≤ 1545 / 10000 := by nlinarith
  have hg : 0 ≤ -(2 * c - √3 / 2) ^ 3 := by nlinarith [pow_nonneg (neg_nonneg.2 hx.le) 3]
  rcases le_total 0 S with hS | hS
  · nlinarith
  have hS' : S ≤ -(1 - 523 / 1000 * c ^ 2) := by
    have : (1 - 523 / 1000 * c ^ 2) ^ 2 ≤ S ^ 2 := by nlinarith
    nlinarith [sq_nonneg c]
  rcases le_total c (155 / 1000) with h' | h'
  · have hx1 : 2 * c - √3 / 2 ≤ -(556 / 1000) := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h') (show 0 ≤ c + 393 / 1000 by linarith),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hx1))
        (show 0 ≤ 165 / 100 + 556 / 1000 - (2 * c - √3 / 2) by linarith)]
  · have e : (-(2 * c - √3 / 2)) ^ 3 ≤ (8661 / 10000 - 2 * c) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 hc)]

/-- An arc of the middle core is near the axis. -/
theorem middleArc_near {c S : ℝ} (h1 : c ^ 2 + S ^ 2 = 1) (hc : 2 / 5 ≤ c) :
    |-2 * S + 3 / 10 * (2 * c - 3 / 2 + S / 5 + 4 * S ^ 3)| ≤ 107 / 100 := by
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg S]
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (c - 2 / 5), sq_nonneg (S - 9165 / 10000)]
  · nlinarith [sq_nonneg (c - 773 / 1000), sq_nonneg (S + 634 / 1000)]

/-- Beyond the edge the middle core in the band is far from the axis. -/
theorem middleArc_far {c S : ℝ} (h1 : c ^ 2 + S ^ 2 = 1) (hc : c ≤ 472 / 1000)
    (hu : |2 * c - 3 / 2 + S / 5 + 4 * S ^ 3| ≤ 183 / 100) :
    11 / 10 < |-2 * S + 3 / 10 * (2 * c - 3 / 2 + S / 5 + 4 * S ^ 3)| := by
  obtain ⟨hu0, hu1⟩ := abs_le.1 hu
  have hS1 : |S| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg c]) zero_le_one
  obtain ⟨hS0, hS1⟩ := abs_le.1 hS1
  have hc0 : -1 ≤ c := by nlinarith [sq_nonneg S]
  rw [lt_abs]
  refine Or.inr ?_
  rcases le_total c 0 with h | h
  · rcases le_total S (1 / 2) with h' | h'
    · exfalso
      rcases le_total 0 S with h'' | h''
      · have : c ≤ -(866 / 1000) := by nlinarith
        nlinarith [pow_le_pow_left₀ h'' h' 3]
      · have hS3 : 0 ≤ (-S) ^ 3 := pow_nonneg (by linarith) 3
        rcases le_total c (-(17 / 100)) with h3 | h3
        · nlinarith
        · have : S ≤ -(98 / 100) := by nlinarith
          nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 hS1)]
  · exfalso
    rcases le_total 0 S with h' | h'
    · rcases le_total c (21 / 100) with h3 | h3
      · have h4 : 977 / 1000 ≤ S := by nlinarith
        nlinarith [pow_le_pow_left₀ (by norm_num) h4 3]
      · have h4 : 881 / 1000 ≤ S := by nlinarith
        nlinarith [pow_le_pow_left₀ (by norm_num) h4 3]
    · have h4 : 881 / 1000 ≤ -S := by nlinarith
      nlinarith [pow_le_pow_left₀ (by norm_num) h4 3]

/-- The oblique abscissa of a core by its angle. -/
theorem windowSide_nodeCore (k : Fin 3) (t : ℝ) : windowSide (nodeCore k t).2 =
    -(arcTurn k (coreAngle k t)).im + 3 / 10 * (arcHeight k (coreAngle k t) - 1 / 2) := by
  rw [windowSide, windowTurn_nodeCore, windowHeight_nodeCore]

/-- Near the lens an arc is near the axis. -/
theorem abs_arcSide_le {k : Fin 3} {a : ℝ} (h : discCos k ≤ cos a) :
    |-(arcTurn k a).im + 3 / 10 * (arcHeight k a - 1 / 2)| ≤ 107 / 100 := by
  have h1 : cos a ^ 2 + sin a ^ 2 = 1 := by linarith [sin_sq_add_cos_sq a]
  fin_cases k <;> simp [arcHeight, windowShear, arcTurn, discCos] at h ⊢
  · exact le_of_eq_of_le (congrArg _ (by ring)) (outerArc_near h1 h)
  · exact le_of_eq_of_le (congrArg _ (by ring)) (middleArc_near h1 h)
  · exact le_of_eq_of_le (by rw [← abs_neg]; exact congrArg _ (by ring))
      (outerArc_near (S := -sin a) (by rw [neg_sq]; exact h1) h)

/-- In the band a core within `11/10` of the axis is near the lens. -/
theorem edgeCos_lt_cos {k : Fin 3} {a : ℝ}
    (hH : arcHeight k a ∈ Icc (-(133 / 100) : ℝ) (233 / 100))
    (h : |-(arcTurn k a).im + 3 / 10 * (arcHeight k a - 1 / 2)| ≤ 11 / 10) :
    edgeCos k < cos a := by
  by_contra hc
  rw [not_lt] at hc
  have h1 : cos a ^ 2 + sin a ^ 2 = 1 := by linarith [sin_sq_add_cos_sq a]
  refine h.not_gt ?_
  obtain ⟨hH0, hH1⟩ := hH
  fin_cases k <;> simp [arcHeight, windowShear, arcTurn, edgeCos] at hc hH0 hH1 ⊢
  · exact lt_of_lt_of_eq (outerArc_far h1 hc (abs_le.2 ⟨by linarith, by linarith⟩))
      (congrArg _ (by ring))
  · exact lt_of_lt_of_eq (middleArc_far h1 hc (abs_le.2 ⟨by linarith, by linarith⟩))
      (congrArg _ (by ring))
  · exact lt_of_lt_of_eq (outerArc_far (S := -sin a) (by rw [neg_sq]; exact h1) hc
      (abs_le.2 ⟨by linarith, by linarith⟩)) (by rw [← abs_neg]; exact congrArg _ (by ring))

/-- **In the band a core in the outer box is deep inside the inner one.** -/
theorem abs_windowSide_le_of_le {k : Fin 3} {t : ℝ}
    (hH : windowHeight (nodeCore k t).2 ∈ Icc (-(133 / 100) : ℝ) (233 / 100))
    (h : |windowSide (nodeCore k t).2| ≤ 11 / 10) :
    |windowSide (nodeCore k t).2| ≤ 107 / 100 := by
  rw [windowSide_nodeCore] at h ⊢
  rw [windowHeight_nodeCore] at hH
  exact abs_arcSide_le ((discCos_lt_edgeCos k).2.1.trans (edgeCos_lt_cos hH h)).le

/-- **In the band the window is where a core is within the boxes.** -/
theorem abs_windowSide_le_iff_inWindow {k : Fin 3} {t : ℝ}
    (hH : windowHeight (nodeCore k t).2 ∈ Icc (-(33 / 25) : ℝ) (58 / 25)) :
    |windowSide (nodeCore k t).2| ≤ 11 / 10 ↔ InWindow (nodeCore k t).2 := by
  rw [windowHeight_nodeCore] at hH
  rw [windowSide_nodeCore, inWindow_nodeCore_iff]
  refine ⟨fun h => ⟨?_, hH⟩, fun h => (abs_arcSide_le (discCos_le_cos h.1)).trans (by norm_num)⟩
  refine (norm_le_of_edgeCos_le (edgeCos_lt_cos ⟨?_, ?_⟩ h).le).trans_lt (by norm_num)
  · linarith [hH.1]
  · linarith [hH.2]

/-- The lifted cores are within the depth `9/10`. -/
theorem abs_windowLift_nodeCore_le (k : Fin 3) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    |(windowLift k v (nodeCore k t)).1| ≤ 9 / 10 := by
  have h0 : |(nodeCore k t).1| ≤ 1 / 4 := by
    have h : (nodeCore k t).1 = -(sin (3 * t) / 4) := by
      simpa [nodeCore, slotRot] using (stdTube_coords t 0).1
    rw [h, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [abs_sin_le_one (3 * t)]
  have hb : ∀ u : ℝ, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hB : v * bandBump (windowHeight (nodeCore k t).2) * discBump (nodeCore k t).2 ∈
      Icc (0 : ℝ) 1 := unitInterval.mul_mem (unitInterval.mul_mem hv
    (unitInterval.mul_mem (hb _) (hb _))) (hb _)
  set b := v * bandBump (windowHeight (nodeCore k t).2) * discBump (nodeCore k t).2
  have hl : |layer k * b| ≤ 5 / 8 := by
    rw [abs_mul, abs_of_nonneg hB.1]
    nlinarith [abs_layer_le k, abs_nonneg (layer k), hB.1, hB.2]
  have e : (windowLift k v (nodeCore k t)).1 = (nodeCore k t).1 + layer k * b := by
    simp only [windowLift, b]; ring
  rw [e]
  linarith [abs_add_le (nodeCore k t).1 (layer k * b)]

/-- The place of a point of the inner box near the middle of the band. -/
theorem norm_windowPlace_le {σ : ℝ → ℝ} {p : ℝ × ℂ} (hp : p ∈ innerBox)
    (hσ : |σ (windowHeight p.2)| ≤ 2) :
    |(windowCoord p).1| ≤ 2 ∧ ‖windowPlace σ p‖ ≤ 3 := by
  obtain ⟨hd, hs, hH⟩ := hp
  have hx : |(windowCoord p).1| ≤ 1619 / 1000 := by
    obtain ⟨hs0, hs1⟩ := abs_le.1 hs
    rw [windowCoord, abs_le]
    simp only [windowSide] at hs0 hs1
    exact ⟨by linarith [hH.2], by linarith [hH.1]⟩
  refine ⟨hx.trans (by norm_num), ?_⟩
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [windowPlace, windowCoord, Real.norm_eq_abs, sq_abs] at hx hd hσ ⊢
  simp
  nlinarith [abs_le.1 hx, abs_le.1 hd, abs_le.1 hσ, sq_abs p.1]

end SkeinStructure.NullType

end
