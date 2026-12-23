/-
A curve added to a closed tangle; closed tangles near a given one with a word.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.LinkBox
import Canon.Lemmas.Tangle.MorseBridge
import Canon.Lemmas.Tangle.MorseFamily
import Canon.Lemmas.Tangle.MorseTimes
import Canon.Lemmas.Tangle.CollaredFamily

/-!
# A closed curve beside a tangle, and tangles in general position nearby

## Main results

* `SkeinStructure.LoopExpansion.exists_cons_circle`: a closed curve in the box that misses a tangle
  without arcs is the first closed component of a tangle whose further components are those of the
  tangle.
* `SkeinStructure.LoopExpansion.exists_isSmoothFamily_isMorseWord`: a tangle without arcs starts a
  smooth family that has a word at times as small as wished.
* `SkeinStructure.LoopExpansion.exists_family_isMorseWord_near`: a tangle without arcs moves
  through tangles as near to it as wished to one that has a word.
-/

open Set Filter Topology Autonomous.WordCat
open scoped ContDiff

namespace SkeinStructure.LoopExpansion

open TangleB

variable {m : ℕ}

/-- A closed curve that misses a tangle without arcs is added to it as first component. -/
theorem exists_cons_circle (C : TangleB 0 m) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ 1) (hd : ∀ t, deriv γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ n : ℤ, t - t' = n) (hbox : ∀ t, γ t ∈ openBox C.width C.height)
    (hdisj : ∀ t c σ, γ t ≠ C.circle c σ) :
    ∃ S : TangleB 0 (m + 1), S.width = C.width ∧ S.height = C.height ∧ S.circle 0 = γ ∧
      ∀ c : Fin m, S.circle c.succ = C.circle c := by
  refine ⟨{
    width := C.width
    height := C.height
    width_pos := C.width_pos
    height_pos := C.height_pos
    arc := fun i => i.elim0
    circle := Fin.cons γ C.circle
    arc_contDiff := fun i => i.elim0
    circle_contDiff := Fin.cases hγ C.circle_contDiff
    circle_periodic := Fin.cases hper C.circle_periodic
    arc_deriv_ne_zero := fun i => i.elim0
    circle_deriv_ne_zero := Fin.cases hd C.circle_deriv_ne_zero
    arc_injective := fun i => i.elim0
    circle_injective := ?_
    arc_ne_circle := fun i => i.elim0
    arc_mem_openBox := fun i => i.elim0
    circle_mem_openBox := Fin.cases hbox C.circle_mem_openBox
    arc_zero_mem := fun i => i.elim0
    arc_one_mem := fun i => i.elim0 }, rfl, rfl, rfl, fun c => rfl⟩
  intro i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      intro t ht t' ht' h
      obtain ⟨n, hn⟩ := hinj t t' h
      have h1 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [ht.1, ht'.2]
      have h2 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2, ht'.1]
      obtain rfl : n = 0 := by have := Int.cast_lt.1 h1; have := Int.cast_lt.1 h2; omega
      exact ⟨rfl, by simpa [sub_eq_zero] using hn⟩
    | succ j => exact fun t _ t' _ h => absurd h (hdisj t j t')
  | succ i =>
    induction j using Fin.cases with
    | zero => exact fun t _ t' _ h => absurd h.symm (hdisj t' i t)
    | succ j =>
      intro t ht t' ht' h
      exact (C.circle_injective i j t ht t' ht' h).imp (congrArg Fin.succ) id

/-- **General position at small times.** A tangle without arcs starts a smooth family that has
a word at times as small as wished. -/
theorem exists_isSmoothFamily_isMorseWord (C : TangleB 0 m) :
    ∃ G : ℝ → TangleB 0 m, IsSmoothFamily G ∧ G 0 = C ∧
      ∀ e > 0, ∃ u ∈ Ioo 0 e, ∃ w, (G u).IsMorseWord w := by
  have hv : C.HasVerticalEnds := fun i => i.elim0
  obtain ⟨F, hF, hE, hF0, hF1, η, ζ, hcol⟩ :=
    exists_isCollared_family (isSmoothFamily_const C) (hasFixedEnds_const C) hv hv
  obtain ⟨G, hG, -, hG0, -, -, hgen⟩ := exists_generic_heights_family hF hE hcol
    (fun u hu => (hF0 u hu).trans (hF0 0 le_rfl).symm)
    (fun u hu => (hF1 u hu).trans (hF1 1 le_rfl).symm)
  refine ⟨G, hG, hG0.trans (hF0 0 le_rfl), fun e he => ?_⟩
  obtain ⟨u, hu, hM⟩ := exists_isMorseAt_mem_Ioo hG (lt_min he one_pos)
    fun v hv => hgen v ⟨hv.1, hv.2.trans_le (min_le_right _ _)⟩
  exact ⟨u, ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩,
    IsMorseAt.exists_isMorseWord (G := G) hM fun i => i.elim0⟩

/-- **General position nearby.** A tangle without arcs is joined to one with a word by a family
of tangles that stay as near to it as wished. -/
theorem exists_family_isMorseWord_near (C : TangleB 0 m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : ℝ → TangleB 0 m, IsSmoothFamily G ∧ G 0 = C ∧
      (∀ s c t, dist ((G s).circle c t) (C.circle c t) < δ) ∧ ∃ w, (G 1).IsMorseWord w := by
  obtain ⟨G, hG, hG0', hmorse⟩ := exists_isSmoothFamily_isMorseWord C
  have hnear : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ c : Fin m, ∀ t ∈ Icc (0 : ℝ) 1,
      dist ((G v).circle c t) (C.circle c t) < δ := by
    refine eventually_all.2 fun c => ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun p : ℝ × ℝ => dist ((G p.1).circle c p.2) (C.circle c p.2) :=
      (hG.2.2.2 c).continuous.dist ((C.circle_contDiff c).continuous.comp continuous_snd)
    refine hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds ?_)
    simp [hG0', hδ]
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨u, hu, w, hw⟩ := hmorse e he
  refine ⟨fun s => G (u * Real.smoothTransition s),
    hG.comp (contDiff_const.mul Real.smoothTransition.contDiff), ?_, fun s c t => ?_, w, ?_⟩
  · simp [Real.smoothTransition.zero, hG0']
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, t - n ∈ Icc (0 : ℝ) 1 :=
      ⟨⌊t⌋, by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
    have hp : ∀ T : TangleB 0 m, T.circle c t = T.circle c (t - n) := fun T => by
      simpa using ((T.circle_periodic c).sub_int_mul_eq n (x := t)).symm
    rw [hp, hp]
    refine hball ?_ c _ hn
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hu.1.le h0)]
    nlinarith [hu.1, hu.2]
  · simpa [Real.smoothTransition.one] using hw

end SkeinStructure.LoopExpansion
