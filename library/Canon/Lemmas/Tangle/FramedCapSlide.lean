import Canon.Lemmas.Tangle.CapSlide
import Canon.Lemmas.Tangle.FramedFlip
import Canon.Lemmas.Tangle.FramedRelations

/-!
# A cap and a cup slide past a crossing, for framed tangles

The isotopy that slides a cap past a crossing (`Canon.Lemmas.Tangle.CapSlide`) runs through
tangles whose arcs have velocities nowhere parallel to the `y`-axis: the same family is an
isotopy with free ends of framed tangles with the blackboard framing. The relation is then
transferred to all directions of the two strands, and, by the half turn about the `y`-axis, to
the slide of a cup.

## Main results

* `FramedTangleB.capSlide`: the tangles of the slide of a cap past a crossing, with the
  blackboard framing.
* `FramedTangleB.freeEndIsotopic_of_isProduct_capSlide`: the relation
  `(X ⊗ id) · (id ⊗ max) = (id ⊗ X') · (max ⊗ id)` for framed tangles with the blackboard
  framing, for both crossings and all directions of the two strands.
* `FramedTangleB.freeEndIsotopic_of_isProduct_cupSlide`: the relation
  `(id ⊗ min) · (X ⊗ id) = (min ⊗ id) · (id ⊗ X')` for framed tangles with the blackboard
  framing, for both crossings and all directions of the two strands.
-/

open Set
open scoped ContDiff

namespace TangleB

namespace Curve

/-- The velocity of the arc with a maximum is nowhere parallel to the `y`-axis. -/
theorem slideCapArc_deriv_fst_ne_zero_or (e : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    (deriv (fun t : ℝ => slideCapArc e s (3 * t)) t).1 ≠ 0 ∨
      (deriv (fun t : ℝ => slideCapArc e s (3 * t)) t).2.2 ≠ 0 := by
  have hγ : DifferentiableAt ℝ (fun t : ℝ => slideCapArc e s (3 * t)) t :=
    (slideCapArc_contDiff_right e s).differentiable (by simp) t
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  have hx : deriv (fun t : ℝ => (slideCapArc e s (3 * t)).1) t = 0 := by
    rw [← deriv_fst hγ]
    exact hcon.1
  have hz : deriv (fun t : ℝ => (slideCapArc e s (3 * t)).2.2) t = 0 := by
    rw [← deriv_snd_snd hγ]
    exact hcon.2
  have d0 : HasDerivAt (fun t : ℝ => smoothStep (3 * t)) (deriv smoothStep (3 * t) * 3) t := by
    have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
    exact (smoothStep_differentiableAt _).hasDerivAt.comp t h1
  have dσ : ∀ c : ℝ, HasDerivAt (fun t : ℝ => smoothStep (3 * t - c))
      (deriv smoothStep (3 * t - c) * 3) t := fun c => by
    have h1 : HasDerivAt (fun t : ℝ => 3 * t - c) 3 t := by
      simpa using ((hasDerivAt_id t).const_mul 3).sub_const c
    exact (smoothStep_differentiableAt _).hasDerivAt.comp t h1
  have dh : HasDerivAt (fun t : ℝ => smoothHump (3 * t - 1))
      (deriv smoothHump (3 * t - 1) * 3) t := by
    have h1 : HasDerivAt (fun t : ℝ => 3 * t - 1) 3 t := by
      simpa using ((hasDerivAt_id t).const_mul 3).sub_const 1
    exact (smoothHump_hasDerivAt _).differentiableAt.hasDerivAt.comp t h1
  have hX : HasDerivAt (fun t : ℝ => (slideCapArc e s (3 * t)).1)
      (deriv smoothStep (3 * t - 1) * 3 +
        ((1 - s) * (deriv smoothStep (3 * t) * 3) + s * (deriv smoothStep (3 * t - 2) * 3))) t :=
    ((dσ 1).const_add (1 / 2)).add ((d0.const_mul (1 - s)).add ((dσ 2).const_mul s))
  have hZ : HasDerivAt (fun t : ℝ => (slideCapArc e s (3 * t)).2.2)
      (deriv smoothHump (3 * t - 1) * 3) t := dh.const_add 1
  rw [hX.deriv] at hx
  rw [hZ.deriv] at hz
  have a1 := deriv_smoothStep_nonneg (3 * t - 1)
  have a2 := mul_nonneg (sub_nonneg.2 hs.2) (deriv_smoothStep_nonneg (3 * t))
  have a3 := mul_nonneg hs.1 (deriv_smoothStep_nonneg (3 * t - 2))
  rcases deriv_smoothStep_or_smoothHump_ne_zero (3 * t - 1) with h1 | h1
  · have : 0 < deriv smoothStep (3 * t - 1) := lt_of_le_of_ne a1 (Ne.symm h1)
    nlinarith
  · exact h1 (by linarith)

/-- The strand of the slide rises at the speed `2`. -/
theorem slideThruArc_deriv_snd_snd (e s t : ℝ) :
    (deriv (fun t : ℝ => slideThruArc e s (2 * t)) t).2.2 = 2 := by
  have hγ : DifferentiableAt ℝ (fun t : ℝ => slideThruArc e s (2 * t)) t :=
    (slideThruArc_contDiff_right e s).differentiable (by simp) t
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  have hZ : HasDerivAt (fun t : ℝ => (slideThruArc e s (2 * t)).2.2) 2 t := h2
  rw [deriv_snd_snd hγ, hZ.deriv]

end Curve

/-- The velocities of the arcs of the tangles of the slide are nowhere parallel to the
`y`-axis. -/
theorem capSlide_deriv_arc (pos : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin 2) (t : ℝ) :
    (deriv ((capSlide pos s hs).arc i) t).1 ≠ 0 ∨
      (deriv ((capSlide pos s hs).arc i) t).2.2 ≠ 0 := by
  fin_cases i
  · exact Curve.slideCapArc_deriv_fst_ne_zero_or (crossSign pos) hs t
  · refine Or.inr ?_
    show (deriv (fun t : ℝ => Curve.slideThruArc (crossSign pos) s (2 * t)) t).2.2 ≠ 0
    rw [Curve.slideThruArc_deriv_snd_snd]
    norm_num

end TangleB

namespace FramedTangleB

/-- The tangle of the slide of a cap past a crossing at the time `s`, with the blackboard
framing. -/
noncomputable def capSlide (pos : Bool) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : FramedTangleB 2 0 :=
  blackboard (TangleB.capSlide pos s hs) (fun i t _ => TangleB.capSlide_deriv_arc pos hs i t)
    (fun j => j.elim0)

/-- The framed tangles of the slide carry the blackboard framing. -/
theorem capSlide_isBlackboard (pos : Bool) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    (capSlide pos s hs).IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

/-- The framed tangle of the slide depends on the time only. -/
theorem capSlide_congr (pos : Bool) {s s' : ℝ} {hs : s ∈ Icc (0 : ℝ) 1}
    {hs' : s' ∈ Icc (0 : ℝ) 1} (h : s = s') : capSlide pos s hs = capSlide pos s' hs' := by
  subst h
  rfl

/-- The slide of a cap past a crossing is an isotopy with free ends of framed tangles with the
blackboard framing: the first framed tangle of the family is isotopic with free ends to the
last. -/
theorem capSlide_freeEndIsotopic (pos : Bool) :
    (capSlide pos 0 (left_mem_Icc.2 zero_le_one)).FreeEndIsotopic
      (capSlide pos 1 (right_mem_Icc.2 zero_le_one)) := by
  have hc : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine ⟨_, IsRescaling.refl _, fun s => capSlide pos (Real.smoothTransition s) (hc s),
    ⟨TangleB.IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl)
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩) (fun j => j.elim0), fun _ => contDiff_const,
      fun j => j.elim0⟩, ?_, ?_⟩
  · exact (TangleB.Curve.slideCapArc_contDiff _).comp
      (((Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_fst).prodMk contDiff_snd)
  · exact (TangleB.Curve.slideThruArc_contDiff _).comp
      (((Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_fst).prodMk contDiff_snd)
  · have h : capSlide pos (Real.smoothTransition 0) (hc 0) =
        capSlide pos 0 (left_mem_Icc.2 zero_le_one) :=
      capSlide_congr pos Real.smoothTransition.zero
    show (capSlide pos 0 (left_mem_Icc.2 zero_le_one)).IsReparam
      (capSlide pos (Real.smoothTransition 0) (hc 0))
    rw [h]
    exact IsReparam.refl _
  · have h : capSlide pos (Real.smoothTransition 1) (hc 1) =
        capSlide pos 1 (right_mem_Icc.2 zero_le_one) :=
      capSlide_congr pos Real.smoothTransition.one
    show (capSlide pos (Real.smoothTransition 1) (hc 1)).IsReparam
      (capSlide pos 1 (right_mem_Icc.2 zero_le_one))
    rw [h]
    exact IsReparam.refl _

/-- **A cap slides past a crossing, for framed tangles and all directions of the strands.** Let
the cap have the letters `!s`, `s` and the strand that passes it the letter `t`. A strand with a
cap beside it on top of a crossing with a strand beside it, and a cap with a strand beside it
on top of a strand with the opposite crossing beside it, both with the blackboard framing, are
isotopic with free ends: the relation
`(X ⊗ id) · (id ⊗ max) = (id ⊗ X') · (max ⊗ id)`, read from the bottom, where the strand that
passes in front of (or behind) the left leg of the cap in `X` passes in front of (or behind)
its right leg in `X'`. -/
theorem freeEndIsotopic_of_isProduct_capSlide (p s t : Bool) {a₁ c₁ a₂ c₂ a₃ c₃ a₄ c₄ : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} {A' : TangleB a₃ c₃} {B' : TangleB a₄ c₄}
    {U V : FramedTangleB 2 0} (hU : U.IsBlackboard) (hV : V.IsBlackboard)
    (hA : (TangleB.strands [t]).IsTensor (TangleB.cap s) A)
    (hB : (TangleB.crossing p s (!t)).IsTensor (TangleB.strands [s]) B)
    (hA' : (TangleB.cap s).IsTensor (TangleB.strands [t]) A')
    (hB' : (TangleB.strands [!s]).IsTensor (TangleB.crossing (!p) (!t) (!s)) B')
    (hQ : A.IsProduct B U.toTangleB) (hQ' : A'.IsProduct B' V.toTangleB) :
    U.FreeEndIsotopic V := by
  obtain ⟨A₀, hA₀⟩ := TangleB.exists_isTensor (TangleB.strands [false]) (TangleB.cap true) rfl
  obtain ⟨B₀, hB₀⟩ := TangleB.exists_isTensor (TangleB.crossing p true true)
    (TangleB.strands [true]) rfl
  obtain ⟨A₀', hA₀'⟩ := TangleB.exists_isTensor (TangleB.cap true) (TangleB.strands [false]) rfl
  obtain ⟨B₀', hB₀'⟩ := TangleB.exists_isTensor (TangleB.strands [false])
    (TangleB.crossing (!p) true false) rfl
  have hQ₀ := TangleB.isProduct_capSlide_zero p hA₀ hB₀
  have hQ₀' := TangleB.isProduct_capSlide_one p hA₀' hB₀'
  have cs : ∀ x y : Bool, (TangleB.strands [x]).carrier = (TangleB.strands [y]).carrier :=
    fun x y => (TangleB.carrier_strands_singleton x).trans
      (TangleB.carrier_strands_singleton y).symm
  have ws : ∀ x y : Bool, (TangleB.strands [x]).width = (TangleB.strands [y]).width :=
    fun x y => (TangleB.strands_singleton_width x).trans (TangleB.strands_singleton_width y).symm
  have hcU : (capSlide p 0 (left_mem_Icc.2 zero_le_one)).carrier = U.carrier :=
    (hQ.carrier_congr hQ₀ (hA.carrier_congr hA₀ (cs _ _) (ws _ _) (TangleB.carrier_cap s))
      (hB.carrier_congr hB₀ (TangleB.crossing_carrier p s (!t)) rfl (cs _ _))
      (hB.height_left.trans hB₀.height_left.symm)).symm
  have hcV : (capSlide p 1 (right_mem_Icc.2 zero_le_one)).carrier = V.carrier :=
    (hQ'.carrier_congr hQ₀' (hA'.carrier_congr hA₀' (TangleB.carrier_cap s) rfl (cs _ _))
      (hB'.carrier_congr hB₀' (cs _ _) (ws _ _)
        ((TangleB.crossing_carrier (!p) (!t) (!s)).trans
          (TangleB.crossing_carrier (!p) true false).symm))
      (hB'.height_left.trans hB₀'.height_left.symm)).symm
  have hUw : U.width = 3 := by
    rw [hQ.width_right, hB.width_eq, TangleB.strands_singleton_width]
    show (2 : ℝ) + 1 = 3
    norm_num
  have hUh : U.height = 2 := by
    rw [hQ.height_eq, hA.height_left, hB.height_left]
    show (1 : ℝ) + 1 = 2
    norm_num
  have hVw : V.width = 3 := by
    rw [hQ'.width_right, hB'.width_eq, TangleB.strands_singleton_width]
    show (1 : ℝ) + 2 = 3
    norm_num
  have hVh : V.height = 2 := by
    rw [hQ'.height_eq, hA'.height_left, hB'.height_left]
    show (1 : ℝ) + 1 = 2
    norm_num
  refine (capSlide_freeEndIsotopic p).transfer hUw.symm hUh.symm
    (pairs_eq_of_isBlackboard_of_carrier_eq (capSlide_isBlackboard _ _ _) hU hcU)
    hVw.symm hVh.symm
    (pairs_eq_of_isBlackboard_of_carrier_eq (capSlide_isBlackboard _ _ _) hV hcV) ?_ ?_
  · show U.toTangleB.botWord = V.toTangleB.botWord
    rw [hQ.botWord_eq, hB.botWord_eq, TangleB.crossing_botWord, TangleB.strands_botWord,
      hQ'.botWord_eq, hB'.botWord_eq, TangleB.crossing_botWord, TangleB.strands_botWord]
    simp
  · show U.toTangleB.topWord = V.toTangleB.topWord
    rw [hQ.topWord_eq, hA.topWord_eq, TangleB.cap_topWord, TangleB.strands_topWord,
      hQ'.topWord_eq, hA'.topWord_eq, TangleB.cap_topWord, TangleB.strands_topWord]
    simp

/-- **A cup slides past a crossing, for framed tangles and all directions of the strands.** Let
the cup have the letters `s`, `!s` and the strand that passes it the letter `t`. A crossing
with a strand beside it on top of a strand with a cup beside it, and a strand with the opposite
crossing beside it on top of a cup with a strand beside it, both with the blackboard framing,
are isotopic with free ends: the relation
`(id ⊗ min) · (X ⊗ id) = (min ⊗ id) · (id ⊗ X')`, read from the bottom, where the strand that
passes in front of (or behind) the left leg of the cup in `X` passes in front of (or behind)
its right leg in `X'`. -/
theorem freeEndIsotopic_of_isProduct_cupSlide (q s t : Bool) {a₁ c₁ a₂ c₂ a₃ c₃ a₄ c₄ : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} {A' : TangleB a₃ c₃} {B' : TangleB a₄ c₄}
    {U V : FramedTangleB 2 0} (hU : U.IsBlackboard) (hV : V.IsBlackboard)
    (hA : (TangleB.strands [t]).IsTensor (TangleB.cup s) A)
    (hB : (TangleB.crossing q (!t) (!s)).IsTensor (TangleB.strands [!s]) B)
    (hA' : (TangleB.cup s).IsTensor (TangleB.strands [t]) A')
    (hB' : (TangleB.strands [s]).IsTensor (TangleB.crossing (!q) s (!t)) B')
    (hQ : B.IsProduct A U.toTangleB) (hQ' : B'.IsProduct A' V.toTangleB) :
    U.FreeEndIsotopic V := by
  have hA₁ := hA.flip_false true
  have hB₁ := (hB.flip_false true).of_isReparam
    (TangleB.flip_false_true_crossing_isReparam q (!t) (!s)) (TangleB.IsReparam.refl _)
    (TangleB.IsReparam.refl _)
  have hA₁' := hA'.flip_false true
  have hB₁' := (hB'.flip_false true).of_isReparam (TangleB.IsReparam.refl _)
    (TangleB.flip_false_true_crossing_isReparam (!q) s (!t)) (TangleB.IsReparam.refl _)
  rw [TangleB.flip_true_strands_singleton, TangleB.flip_true_cup] at hA₁
  rw [TangleB.flip_true_strands_singleton] at hB₁
  rw [TangleB.flip_true_cup, TangleB.flip_true_strands_singleton] at hA₁'
  rw [TangleB.flip_true_strands_singleton] at hB₁'
  have h2 : (U.flip false true).FreeEndIsotopic (V.flip false true) := by
    cases q <;> cases s <;> cases t <;>
      exact freeEndIsotopic_of_isProduct_capSlide _ _ _ (hU.flip false true)
        (hV.flip false true) hA₁ hB₁ hA₁' hB₁' (hQ.flip_true false) (hQ'.flip_true false)
  have h3 := h2.flip false true
  rwa [flip_flip, flip_flip] at h3

end FramedTangleB
