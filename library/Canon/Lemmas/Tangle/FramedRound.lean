/-
Framed tangles with the blackboard framing, used as examples of classes of framed tangles and of
their products: a lower half circle, an upper half circle and the round circle that the second
makes on top of the first, with their words; the set of pairs of a point and its framing vector
for a tangle with the blackboard framing; fixed-end isotopies of blackboard framings from paths
of curves whose velocity is nowhere parallel to the `y`-axis; the second Reidemeister move
for blackboard framings, a crossing on top of the opposite crossing; and the first Reidemeister
move for framed tangles, in which a curl with the blackboard framing is undone at the price of
one full right-handed turn of the framing along the straight strand, with the curl as a product
of a cup, a crossing and a cap that have vertical strands beside them; the strand with `m`
full turns on top of the strand with `n` full turns, which is the strand with `m + n` turns; and
the zigzag relations between the cap, the cup and a vertical strand for blackboard framings.
-/
import Canon.Tangle.Framed
import Canon.Tangle.EndWord
import Canon.Lemmas.Tangle.FramedExamples
import Canon.Lemmas.Tangle.WordExamples
import Canon.Lemmas.Tangle.Product
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.FramingPairs
import Canon.Lemmas.Tangle.BlackboardFrame
import Canon.Lemmas.Tangle.Zigzag
import Canon.Lemmas.Tangle.EvenExamples

open Set
open scoped ContDiff

namespace TangleB

/-- A non-zero vector whose `y`-coordinate vanishes is not parallel to the `y`-axis. -/
theorem fst_ne_zero_or_snd_snd_ne_zero {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) (h : v.2.1 = 0) :
    v.1 ≠ 0 ∨ v.2.2 ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  exact hv (Prod.ext hcon.1 (Prod.ext h hcon.2))

/-- The upper half circle of radius `1/2` about `(1, 0, 0)`, run from right to left, on top of
the lower half circle of radius `1/2` about `(1, 0, 1)`, run from left to right, both in boxes
of width `2` and height `1`, is the round circle of radius `1/2` about `(1, 0, 1)` in the box of
width and height `2`. -/
theorem isProduct_halfCircles :
    IsProduct
      (halfCircleCap 2 1 1 (1 / 2) false (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (halfCircleCup 2 1 1 (1 / 2) true (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (roundCircle 2 (1 + 1) 1 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)) := by
  refine ⟨rfl, rfl, rfl, fun x' v => ?_, ?_⟩
  · rw [mem_orientedCarrier_face_iff_of_one_arc _ (Or.inl rfl),
      mem_orientedCarrier_face_iff_of_one_arc _ (Or.inr rfl)]
    simp only [halfCircleCap, halfCircleCup, signedRadius, Curve.arch_zero, Curve.arch_one,
      Curve.deriv_arch_zero, Curve.deriv_arch_one, Bool.false_eq_true, if_false, if_true,
      Prod.mk.injEq, and_true, sub_neg_eq_add, mul_neg, neg_neg]
    rw [or_comm]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨by linarith, h2⟩
      · exact Or.inr ⟨by linarith, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨by linarith, h2⟩
      · exact Or.inr ⟨by linarith, h2⟩
  · rw [orientedCarrier_roundCircle, orientedCarrier_halfCircleCap, orientedCarrier_halfCircleCup,
      curveRays_circle]
    rfl

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-- The lower half circle of radius `1/2` about the point `(1, 0, 1)` of the top line, in the
box of width `2` and height `1`, run from left to right, with the blackboard framing. -/
noncomputable def halfCup : FramedTangleB 1 0 :=
  blackboard
    (TangleB.halfCircleCup 2 1 1 (1 / 2) true (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (fun i t ht => TangleB.fst_ne_zero_or_snd_snd_ne_zero
      ((TangleB.halfCircleCup 2 1 1 (1 / 2) true (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).arc_deriv_ne_zero i t ht)
      (by
        change (deriv (TangleB.Curve.arch 1 1 (TangleB.signedRadius true (1 / 2)) (-(1 / 2))) t).2.1
          = 0
        rw [TangleB.Curve.deriv_arch]))
    (fun j => j.elim0)

/-- The upper half circle of radius `1/2` about the point `(1, 0, 0)` of the bottom line, in the
box of width `2` and height `1`, run from right to left, with the blackboard framing. -/
noncomputable def halfCap : FramedTangleB 1 0 :=
  blackboard
    (TangleB.halfCircleCap 2 1 1 (1 / 2) false (by norm_num) (by norm_num) (by norm_num)
      (by norm_num))
    (fun i t ht => TangleB.fst_ne_zero_or_snd_snd_ne_zero
      ((TangleB.halfCircleCap 2 1 1 (1 / 2) false (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).arc_deriv_ne_zero i t ht)
      (by
        change (deriv (TangleB.Curve.arch 1 0 (TangleB.signedRadius false (1 / 2)) (1 / 2)) t).2.1
          = 0
        rw [TangleB.Curve.deriv_arch]))
    (fun j => j.elim0)

/-- The round circle of radius `1/2` about the point `(1, 0, 1)`, in the box of width and
height `2`, with the blackboard framing. -/
noncomputable def ring : FramedTangleB 0 1 :=
  blackboard
    (TangleB.roundCircle 2 (1 + 1) 1 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (fun i => i.elim0)
    (fun j t => TangleB.fst_ne_zero_or_snd_snd_ne_zero
      ((TangleB.roundCircle 2 (1 + 1) 1 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).circle_deriv_ne_zero j t)
      (by
        change (deriv (TangleB.Curve.circle 1 1 (1 / 2)) t).2.1 = 0
        rw [TangleB.Curve.deriv_circle]))

/-- The lower half circle carries the blackboard framing. -/
theorem halfCup_isBlackboard : halfCup.IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The upper half circle carries the blackboard framing. -/
theorem halfCap_isBlackboard : halfCap.IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The round circle carries the blackboard framing. -/
theorem ring_isBlackboard : ring.IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The lower half circle has no end point on the bottom line. -/
theorem halfCup_botWord : halfCup.botWord = [] :=
  TangleB.botWord_halfCircleCup (hr := by norm_num) (hx := by norm_num) (hxw := by norm_num)
    (hrh := by norm_num)

/-- The word of the lower half circle on the top line. -/
theorem halfCup_topWord : halfCup.topWord = [true, false] :=
  TangleB.topWord_halfCircleCup (hr := by norm_num) (hx := by norm_num) (hxw := by norm_num)
    (hrh := by norm_num)

/-- The word of the upper half circle on the bottom line. -/
theorem halfCap_botWord : halfCap.botWord = [true, false] :=
  TangleB.botWord_halfCircleCap (hr := by norm_num) (hx := by norm_num) (hxw := by norm_num)
    (hrh := by norm_num)

/-- The upper half circle has no end point on the top line. -/
theorem halfCap_topWord : halfCap.topWord = [] :=
  TangleB.topWord_halfCircleCap (hr := by norm_num) (hx := by norm_num) (hxw := by norm_num)
    (hrh := by norm_num)

/-- The round circle has no end point on the bottom line. -/
theorem ring_botWord : ring.botWord = [] :=
  TangleB.faceWord_of_no_arcs _ false

/-- The round circle has no end point on the top line. -/
theorem ring_topWord : ring.topWord = [] :=
  TangleB.faceWord_of_no_arcs _ true

/-- The tangle under the round circle is a product of the tangles under the two half circles,
the upper one on top. -/
theorem isProduct_toTangle_halfCap_halfCup :
    halfCap.toTangleB.IsProduct halfCup.toTangleB ring.toTangleB :=
  TangleB.isProduct_halfCircles

end FramedTangleB

/-! ### Isotopies of blackboard framings and the second Reidemeister move -/

namespace TangleB.Curve

/-- The arc `turnArc a d e` rises at the constant rate `2`. -/
theorem deriv_turnArc_snd_snd_eq_two (a d e t : ℝ) : (deriv (turnArc a d e) t).2.2 = 2 := by
  rw [deriv_snd_snd ((turnArc_contDiff a d e).differentiable (by simp) t)]
  have h : (fun u => (turnArc a d e u).2.2) = fun u => 2 * u := funext (turnArc_height a d e)
  rw [h]
  simp

end TangleB.Curve

namespace FramedTangleB

/-- A smooth path of systems of arcs, each of which is a tangle in the box of `T` with the end
points of `T` and with velocity nowhere parallel to the `y`-axis, that starts at the arcs of `T`
and ends at the arcs of `T'`, shows that the framed tangles `T` and `T'` without closed
components, both with the blackboard framing, are fixed-end isotopic. -/
theorem fixedEndIsotopic_of_path {a : ℕ} {T T' : FramedTangleB a 0} (hT : T.IsBlackboard)
    (hT' : T'.IsBlackboard) (G : ℝ → Fin a → ℝ → ℝ × ℝ × ℝ)
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv (G s i) t).1 ≠ 0 ∨ (deriv (G s i) t).2.2 ≠ 0)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      G s i t = G s i' t' → i = i' ∧ t = t')
    (hbox : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
      G s i t ∈ TangleB.openBox T.width T.height)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, G s i 0 = T.arc i 0)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, G s i 1 = T.arc i 1)
    (hG0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G 0 i t = T.arc i t)
    (hG1 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, G 1 i t = T'.arc i t) : T.FixedEndIsotopic T' := by
  have hc : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hGs : ∀ s i, ContDiff ℝ ∞ (G s i) := fun s i =>
    (hG i).comp (contDiff_const.prodMk contDiff_id)
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (G s i) t ≠ 0 := by
    intro s hs i t ht h
    rcases hd s hs i t ht with h' | h' <;> exact h' (by rw [h]; rfl)
  let F : ℝ → TangleB a 0 := fun s =>
    { width := T.width
      height := T.height
      width_pos := T.width_pos
      height_pos := T.height_pos
      arc := G (Real.smoothTransition s)
      circle := fun j => j.elim0
      arc_contDiff := hGs _
      circle_contDiff := fun j => j.elim0
      circle_periodic := fun j => j.elim0
      arc_deriv_ne_zero := hne _ (hc s)
      circle_deriv_ne_zero := fun j => j.elim0
      arc_injective := hinj _ (hc s)
      circle_injective := fun j => j.elim0
      arc_ne_circle := fun _ j => j.elim0
      arc_mem_openBox := hbox _ (hc s)
      circle_mem_openBox := fun j => j.elim0
      arc_zero_mem := fun i => by rw [h0 _ (hc s)]; exact T.arc_zero_mem i
      arc_one_mem := fun i => by rw [h1 _ (hc s)]; exact T.arc_one_mem i }
  refine ⟨fun s => blackboard (F s) (hd _ (hc s)) (fun j => j.elim0),
    ⟨TangleB.IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl) (fun i => ?_)
      (fun j => j.elim0), fun _ => contDiff_const, fun j => j.elim0⟩,
    TangleB.HasFixedEnds.of_forall (fun s i => ?_) (fun s i => ?_), ?_, ?_⟩
  · exact (hG i).comp
      (((Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_fst).prodMk contDiff_snd)
  · exact (h0 _ (hc s) i).trans (h0 _ (hc 0) i).symm
  · exact (h1 _ (hc s) i).trans (h1 _ (hc 0) i).symm
  · refine isReparam_of_eqOn rfl rfl (fun i t ht => ?_) (fun j => j.elim0) (fun i t ht => ?_)
      (fun j => j.elim0)
    · change G (Real.smoothTransition 0) i t = T.arc i t
      rw [Real.smoothTransition.zero]
      exact hG0 i t ht
    · exact (hT.1 i t ht).symm
  · refine isReparam_of_eqOn hw hh (fun i t ht => ?_) (fun j => j.elim0) (fun i t ht => ?_)
      (fun j => j.elim0)
    · change T'.arc i t = G (Real.smoothTransition 1) i t
      rw [Real.smoothTransition.one]
      exact (hG1 i t ht).symm
    · exact hT'.1 i t ht


/-- Two framed tangles of two arcs parametrised by the height, with the same end points and both
with the blackboard framing, are fixed-end isotopic when in both of them arc `0` is nowhere on
the far side of arc `1` (the case `e = -1`), or in both nowhere on the near side (the case
`e = 1`). -/
theorem fixedEndIsotopic_of_sides {e : ℝ} (he : e * e = 1) {T T' : FramedTangleB 2 0}
    (hT : T.IsBlackboard) (hT' : T'.IsBlackboard)
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (h0 : ∀ i, T.arc i 0 = T'.arc i 0) (h1 : ∀ i, T.arc i 1 = T'.arc i 1)
    (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = t)
    (hz' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T'.arc i t).2.2 = t)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ e * ((T.arc 0 t).2.1 - (T.arc 1 t).2.1))
    (hy' : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ e * ((T'.arc 0 t).2.1 - (T'.arc 1 t).2.1)) :
    T.FixedEndIsotopic T' := by
  have habs : |e| ≤ 1 :=
    abs_le.2 ⟨by nlinarith [sq_nonneg (e + 1)], by nlinarith [sq_nonneg (e - 1)]⟩
  have habs' : |-e| ≤ 1 := by rw [abs_neg]; exact habs
  have hrate : ∀ (e' : ℝ) (i : Fin 2) (s : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv (TangleB.Curve.pushPath e' (T.arc i) (T'.arc i) s) t).2.2 ≠ 0 := by
    intro e' i s t ht
    rw [TangleB.Curve.deriv_pushPath_height e' (T.arc_contDiff i) (T'.arc_contDiff i) s t,
      TangleB.Curve.deriv_eq_one_of_eqOn ht
        (((T.arc_contDiff i).snd.snd.differentiable (by simp)) t) (hz i),
      TangleB.Curve.deriv_eq_one_of_eqOn ht
        (((T'.arc_contDiff i).snd.snd.differentiable (by simp)) t) (hz' i),
      show (1 - s) * 1 + s * 1 = (1 : ℝ) by ring]
    exact one_ne_zero
  refine fixedEndIsotopic_of_path hT hT'
    (fun s => ![TangleB.Curve.pushPath e (T.arc 0) (T'.arc 0) s,
      TangleB.Curve.pushPath (-e) (T.arc 1) (T'.arc 1) s])
    hw hh ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Fin.forall_fin_two.2
      ⟨TangleB.Curve.pushPath_contDiff _ (T.arc_contDiff 0) (T'.arc_contDiff 0),
        TangleB.Curve.pushPath_contDiff _ (T.arc_contDiff 1) (T'.arc_contDiff 1)⟩
  · intro s _
    exact Fin.forall_fin_two.2
      ⟨fun t ht => Or.inr (hrate e 0 s t ht), fun t ht => Or.inr (hrate (-e) 1 s t ht)⟩
  · intro s hs
    have hne : ∀ t ∈ Icc (0 : ℝ) 1, TangleB.Curve.pushPath e (T.arc 0) (T'.arc 0) s t ≠
        TangleB.Curve.pushPath (-e) (T.arc 1) (T'.arc 1) s t := fun t ht =>
      TangleB.Curve.pushPath_ne he hs ht (h0 0) (h1 0) (h0 1) (h1 1)
        (fun h => absurd (T.arc_injective 0 1 t ht t ht h).1 (by decide))
        (fun h => absurd (T'.arc_injective 0 1 t ht t ht h).1 (by decide)) (hy t ht) (hy' t ht)
    have hpar : ∀ (e₁ e₂ : ℝ) (i i' : Fin 2), ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        TangleB.Curve.pushPath e₁ (T.arc i) (T'.arc i) s t =
          TangleB.Curve.pushPath e₂ (T.arc i') (T'.arc i') s t' → t = t' := by
      intro e₁ e₂ i i' t ht t' ht' h
      have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      rwa [TangleB.Curve.pushPath_height e₁ (hz i t ht) (hz' i t ht),
        TangleB.Curve.pushPath_height e₂ (hz i' t' ht') (hz' i' t' ht')] at h2
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact fun t ht t' ht' h => ⟨rfl, hpar _ _ 0 0 t ht t' ht' h⟩
    · intro t ht t' ht' h
      have htt := hpar _ _ 0 1 t ht t' ht' h
      subst htt
      exact absurd h (hne t ht)
    · intro t ht t' ht' h
      have htt := hpar _ _ 1 0 t ht t' ht' h
      subst htt
      exact absurd h.symm (hne t ht)
    · exact fun t ht t' ht' h => ⟨rfl, hpar _ _ 1 1 t ht t' ht' h⟩
  · intro s hs
    refine Fin.forall_fin_two.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have hb' := T'.arc_mem_openBox 0 t ht
      rw [← hw, ← hh] at hb'
      exact TangleB.Curve.pushPath_mem_box habs hs ⟨ht.1.le, ht.2.le⟩ (T.arc_mem_openBox 0 t ht) hb'
    · have hb' := T'.arc_mem_openBox 1 t ht
      rw [← hw, ← hh] at hb'
      exact TangleB.Curve.pushPath_mem_box habs' hs ⟨ht.1.le, ht.2.le⟩ (T.arc_mem_openBox 1 t ht)
        hb'
  · intro s _
    exact Fin.forall_fin_two.2
      ⟨TangleB.Curve.pushPath_apply_zero _ (h0 0) s, TangleB.Curve.pushPath_apply_zero _ (h0 1) s⟩
  · intro s _
    exact Fin.forall_fin_two.2
      ⟨TangleB.Curve.pushPath_apply_one _ (h1 0) s, TangleB.Curve.pushPath_apply_one _ (h1 1) s⟩
  · exact Fin.forall_fin_two.2 ⟨fun t _ => congrFun (TangleB.Curve.pushPath_zero _ _ _) t,
      fun t _ => congrFun (TangleB.Curve.pushPath_zero _ _ _) t⟩
  · exact Fin.forall_fin_two.2 ⟨fun t _ => congrFun (TangleB.Curve.pushPath_one _ _ _) t,
      fun t _ => congrFun (TangleB.Curve.pushPath_one _ _ _) t⟩

/-- A crossing of two upward strands put on top of the opposite crossing, the tangle
`TangleB.doubleCrossing pos`, with the blackboard framing. -/
noncomputable def doubleCrossing (pos : Bool) : FramedTangleB 2 0 :=
  blackboard (TangleB.doubleCrossing pos)
    (Fin.forall_fin_two.2
      ⟨fun t _ => Or.inr (by
          change (deriv (TangleB.Curve.turnArc (1 / 2) 1 (-TangleB.crossSign pos)) t).2.2 ≠ 0
          rw [TangleB.Curve.deriv_turnArc_snd_snd_eq_two]
          exact two_ne_zero),
        fun t _ => Or.inr (by
          change (deriv (TangleB.Curve.turnArc (3 / 2) (-1) (TangleB.crossSign pos)) t).2.2 ≠ 0
          rw [TangleB.Curve.deriv_turnArc_snd_snd_eq_two]
          exact two_ne_zero)⟩)
    (fun j => j.elim0)

/-- The double crossing carries the blackboard framing. -/
theorem doubleCrossing_isBlackboard (pos : Bool) : (doubleCrossing pos).IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

/-- The second Reidemeister move for blackboard framings: a crossing of two upward strands put
on top of the opposite crossing is isotopic, as a framed tangle, to two vertical upward strands
with the blackboard framing. -/
theorem isotopic_doubleCrossing (pos : Bool) {S : FramedTangleB 2 0} (hS : S.IsBlackboard)
    (hSt : S.toTangleB = TangleB.strands [false, false]) : (doubleCrossing pos).IsotopicB S := by
  have hg : TangleB.IsIncrDiffeo fun z : ℝ => 1 / 2 * z :=
    ⟨contDiff_const.mul contDiff_id, fun t => by simp, fun y => ⟨2 * y, by ring⟩⟩
  have hSarc : ∀ i t, S.arc i t = (TangleB.strands [false, false]).arc i t := by
    intro i t
    rw [← hSt]
  refine ⟨(doubleCrossing pos).rescale (fun x => x) (fun z => 1 / 2 * z) TangleB.isIncrDiffeo_id hg
    rfl (mul_zero _), isRescaling_rescale _ _ _ _ _, ?_⟩
  refine fixedEndIsotopic_of_sides (e := -TangleB.crossSign pos)
    (by rw [neg_mul_neg]; exact TangleB.crossSign_mul_self pos)
    ((isRescaling_rescale _ _ _ _ _).isBlackboard (doubleCrossing_isBlackboard pos)) hS
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show (2 : ℝ) = S.toTangleB.width
    rw [hSt]
    show (2 : ℝ) = max 1 ((2 : ℕ) : ℝ)
    norm_num
  · show (1 / 2 : ℝ) * 2 = S.toTangleB.height
    rw [hSt]
    show (1 / 2 : ℝ) * 2 = 1
    norm_num
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [hSarc]
      show ((TangleB.Curve.turnArc (1 / 2) 1 (-TangleB.crossSign pos) 0).1,
        (TangleB.Curve.turnArc (1 / 2) 1 (-TangleB.crossSign pos) 0).2.1,
        1 / 2 * (TangleB.Curve.turnArc (1 / 2) 1 (-TangleB.crossSign pos) 0).2.2) = _
      rw [TangleB.Curve.turnArc_zero, TangleB.strands_arc_zero]
      simp
    · rw [hSarc]
      show ((TangleB.Curve.turnArc (3 / 2) (-1) (TangleB.crossSign pos) 0).1,
        (TangleB.Curve.turnArc (3 / 2) (-1) (TangleB.crossSign pos) 0).2.1,
        1 / 2 * (TangleB.Curve.turnArc (3 / 2) (-1) (TangleB.crossSign pos) 0).2.2) = _
      rw [TangleB.Curve.turnArc_zero, TangleB.strands_arc_zero]
      norm_num
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [hSarc]
      show ((TangleB.Curve.turnArc (1 / 2) 1 (-TangleB.crossSign pos) 1).1,
        (TangleB.Curve.turnArc (1 / 2) 1 (-TangleB.crossSign pos) 1).2.1,
        1 / 2 * (TangleB.Curve.turnArc (1 / 2) 1 (-TangleB.crossSign pos) 1).2.2) = _
      rw [TangleB.Curve.turnArc_one, TangleB.strands_arc_one]
      simp
    · rw [hSarc]
      show ((TangleB.Curve.turnArc (3 / 2) (-1) (TangleB.crossSign pos) 1).1,
        (TangleB.Curve.turnArc (3 / 2) (-1) (TangleB.crossSign pos) 1).2.1,
        1 / 2 * (TangleB.Curve.turnArc (3 / 2) (-1) (TangleB.crossSign pos) 1).2.2) = _
      rw [TangleB.Curve.turnArc_one, TangleB.strands_arc_one]
      norm_num
  · refine Fin.forall_fin_two.2 ⟨fun t _ => ?_, fun t _ => ?_⟩
    · show 1 / 2 * (2 * t) = t
      ring
    · show 1 / 2 * (2 * t) = t
      ring
  · intro i t _
    rw [hSarc, TangleB.strands_arc]
    fin_cases i <;> simp
  · intro t _
    have n1 := TangleB.Curve.smoothStep_mul_one_sub_nonneg (2 * t)
    have n2 := TangleB.Curve.smoothStep_mul_one_sub_nonneg (2 * t - 1)
    have he := TangleB.crossSign_mul_self pos
    show 0 ≤ -TangleB.crossSign pos *
      (-TangleB.crossSign pos * (TangleB.Curve.smoothStep (2 * t) *
            (1 - TangleB.Curve.smoothStep (2 * t)) +
          TangleB.Curve.smoothStep (2 * t - 1) * (1 - TangleB.Curve.smoothStep (2 * t - 1))) -
        TangleB.crossSign pos * (TangleB.Curve.smoothStep (2 * t) *
            (1 - TangleB.Curve.smoothStep (2 * t)) +
          TangleB.Curve.smoothStep (2 * t - 1) * (1 - TangleB.Curve.smoothStep (2 * t - 1))))
    have : -TangleB.crossSign pos *
      (-TangleB.crossSign pos * (TangleB.Curve.smoothStep (2 * t) *
            (1 - TangleB.Curve.smoothStep (2 * t)) +
          TangleB.Curve.smoothStep (2 * t - 1) * (1 - TangleB.Curve.smoothStep (2 * t - 1))) -
        TangleB.crossSign pos * (TangleB.Curve.smoothStep (2 * t) *
            (1 - TangleB.Curve.smoothStep (2 * t)) +
          TangleB.Curve.smoothStep (2 * t - 1) * (1 - TangleB.Curve.smoothStep (2 * t - 1)))) =
      2 * (TangleB.crossSign pos * TangleB.crossSign pos) *
        (TangleB.Curve.smoothStep (2 * t) * (1 - TangleB.Curve.smoothStep (2 * t)) +
          TangleB.Curve.smoothStep (2 * t - 1) * (1 - TangleB.Curve.smoothStep (2 * t - 1))) := by
      ring
    rw [this, he]
    linarith
  · intro t _
    rw [hSarc, hSarc, TangleB.strands_arc, TangleB.strands_arc]
    simp

end FramedTangleB

/-! ### The first Reidemeister move -/

namespace TangleB

/-- The curl: one arc in the box of width and height `3` that comes down from the top line,
crosses over to the right behind the plane `y = 0`, runs through a lower arch, up again and
through an upper arch, crosses back in front of the plane, and goes down to the bottom line. -/
noncomputable def posCurl : TangleB 1 0 :=
  ofStrands 3 3 (by norm_num) (by norm_num) (fun _ t => Curve.posCurl (7 * t))
    (fun _ => Curve.posCurl_contDiff.comp (contDiff_const.mul contDiff_id))
    (fun _ t _ h => by
      rcases Curve.deriv_posCurl_comp_ne t with h' | h' <;> exact h' (by rw [h]; rfl))
    (fun _ _ t _ t' _ h => ⟨Subsingleton.elim _ _, by
      have := Curve.posCurl_injective h
      linarith⟩)
    (fun _ t ht => Curve.posCurl_mem_openBox (by linarith [ht.1]) (by linarith [ht.2]))
    (fun _ => by
      rw [mul_zero, Curve.posCurl_zero]
      exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩)
    (fun _ => by
      rw [mul_one, Curve.posCurl_seven]
      exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩)

/-- A curve of the path from the pushed curl to the vertical strand, as a tangle in the box of
width and height `1`. -/
noncomputable def posCurlSlide (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : TangleB 1 0 :=
  ofStrands 1 1 one_pos one_pos (fun _ => Curve.posCurlSlide u)
    (fun _ => Curve.posCurlSlide_contDiff_right u)
    (fun _ t _ => Curve.deriv_posCurlSlide_ne_zero u t)
    (fun _ _ t _ t' _ h => ⟨Subsingleton.elim _ _, Curve.posCurlSlide_injective u h⟩)
    (fun _ t ht => Curve.posCurlSlide_mem_openBox hu ht)
    (fun _ => by
      rw [Curve.posCurlSlide_zero]
      have h := Curve.lerp_mem_Ioo (l := 0) (h := 1) (a := 1 / 6) (b := 1 / 2)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hu
      exact ⟨h.1, h.2, rfl, Or.inr rfl⟩)
    (fun _ => by
      rw [Curve.posCurlSlide_one]
      have h := Curve.lerp_mem_Ioo (l := 0) (h := 1) (a := 1 / 6) (b := 1 / 2)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hu
      exact ⟨h.1, h.2, rfl, Or.inl rfl⟩)

/-- The last curve of the path from the pushed curl to the vertical strand is the strand. -/
theorem posCurlSlide_one : posCurlSlide 1 ⟨zero_le_one, le_rfl⟩ = strands [true] := by
  refine ext_of ?_ rfl (fun i t => ?_) (fun j => j.elim0)
  · show (1 : ℝ) = max 1 ((1 : ℕ) : ℝ)
    norm_num
  · show Curve.posCurlSlide 1 t = (strands [true]).arc i t
    rw [strands_arc, Curve.posCurlSlide_param_one, Subsingleton.elim i 0]
    simp [Curve.strand]

/-! ### The curl as a product -/

/-- A stretch of unit length of a curve that agrees, near the stretch, with a translate of
another curve has the translated oriented image of that curve. -/
theorem curveRays_Icc_of_eq_add {γ α : ℝ → ℝ × ℝ × ℝ} {k k' : ℝ} (hk : k' = k + 1)
    (v : ℝ × ℝ × ℝ) (h : ∀ t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3), γ (t + k) = α t + v) :
    curveRays γ (Icc k k') =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + v, q.2)) '' curveRays α (Icc 0 1) := by
  have hI : Icc k k' = (fun t : ℝ => 1 * t + k) '' Icc 0 1 := by
    rw [image_affine_Icc' one_pos, hk]
    norm_num [add_comm]
  rw [image_add_curveRays, hI, ← curveRays_comp_affine γ one_pos k]
  refine curveRays_congr (fun t ht => ?_) (fun t ht => ?_)
  · rw [one_mul]
    exact h t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds (show -(1 / 3) < t by linarith [ht.1])
      (show t < 4 / 3 by linarith [ht.2])] with s hs
    rw [one_mul]
    exact h s hs

/-- The first piece of the curl is the strand directed downwards, two levels up. -/
theorem posCurl_piece_zero {t : ℝ} (ht : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.posCurl (t + 0) = (strands [true]).arc 0 t + (0, 0, 2) := by
  obtain ⟨e1, e2, e3⟩ := Curve.posCurl_of_le (show t + 0 ≤ 7 / 3 by linarith [ht.2])
  have h : Curve.smoothStep (t + 0 - 1) = 0 := Curve.smoothStep_of_le (by linarith [ht.2])
  show Curve.posCurl (t + 0) = Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 true t + (0, 0, 2)
  rw [Curve.posCurl, e1, e2, e3, h]
  simp only [Curve.strand, if_true, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by norm_num, by norm_num, by ring⟩

/-- The second piece of the curl is the arc of the positive crossing that passes behind, one
level up. -/
theorem posCurl_piece_one {t : ℝ} (ht : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.posCurl (t + 1) = (crossing true false false).arc 1 t + (0, 0, 1) := by
  obtain ⟨e1, e2, e3⟩ := Curve.posCurl_of_le (show t + 1 ≤ 7 / 3 by linarith [ht.2])
  have h : t + 1 - 1 = t := by ring
  show Curve.posCurl (t + 1) =
    Curve.crossArc (3 / 2) (-1) (-crossSign true) (1 - t) + (0, 0, 1)
  rw [Curve.posCurl, e1, e2, e3, h]
  simp only [Curve.crossArc, crossSign, if_true, Curve.smoothStep_one_sub, Prod.mk_add_mk,
    Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The third piece of the curl is the cup directed to the right, moved one place to the
right. -/
theorem posCurl_piece_two {t : ℝ} (ht : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.posCurl (t + 2) = (cup true).arc 0 t + (1, 0, 0) := by
  obtain ⟨e1, e2, e3⟩ := Curve.posCurl_lower (show 5 / 3 ≤ t + 2 by linarith [ht.1])
    (show t + 2 ≤ 13 / 3 by linarith [ht.2])
  have h : t + 2 - 2 = t := by ring
  show Curve.posCurl (t + 2) = Curve.bendArc (1 / 2) 1 true t + (1, 0, 0)
  rw [Curve.posCurl, e1, e2, e3, h]
  simp only [Curve.bendArc, if_true, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The fourth piece of the curl is the strand directed upwards, moved two places to the right
and one level up. -/
theorem posCurl_piece_three {t : ℝ} (ht : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.posCurl (t + 3) = (strands [false]).arc 0 t + (2, 0, 1) := by
  obtain ⟨e1, e2, e3⟩ := Curve.posCurl_lower (show 5 / 3 ≤ t + 3 by linarith [ht.1])
    (show t + 3 ≤ 13 / 3 by linarith [ht.2])
  have h : Curve.smoothStep (t + 3 - 2) = 1 := Curve.smoothStep_of_ge (by linarith [ht.1])
  have h' : Curve.smoothHump (t + 3 - 2) = 1 - (t + 3 - 2) :=
    Curve.smoothHump_of_ge (by linarith [ht.1])
  show Curve.posCurl (t + 3) = Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 false t + (2, 0, 1)
  rw [Curve.posCurl, e1, e2, e3, h, h']
  simp only [Curve.strand, Bool.false_eq_true, if_false, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by norm_num, by norm_num, by ring⟩

/-- The fifth piece of the curl is the cap directed to the left, moved one place to the right
and two levels up. -/
theorem posCurl_piece_four {t : ℝ} (ht : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.posCurl (t + 4) = (cap false).arc 0 t + (1, 0, 2) := by
  obtain ⟨e1, e2, e3⟩ := Curve.posCurl_upper (show 8 / 3 ≤ t + 4 by linarith [ht.1])
    (show t + 4 ≤ 16 / 3 by linarith [ht.2])
  have h : t + 4 - 4 = t := by ring
  show Curve.posCurl (t + 4) = Curve.bendArc (1 / 2) 1 false (1 - t) + (1, 0, 2)
  rw [Curve.posCurl, e1, e2, e3, h]
  simp only [Curve.bendArc, Bool.false_eq_true, if_false, Curve.smoothStep_one_sub,
    Curve.smoothHump_one_sub, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The sixth piece of the curl is the arc of the positive crossing that passes in front, one
level up. -/
theorem posCurl_piece_five {t : ℝ} (ht : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.posCurl (t + 5) = (crossing true false false).arc 0 t + (0, 0, 1) := by
  obtain ⟨e1, e2, e3⟩ := Curve.posCurl_of_ge (show 14 / 3 ≤ t + 5 by linarith [ht.1])
  have h : t + 5 - 5 = t := by ring
  show Curve.posCurl (t + 5) =
    Curve.crossArc (1 / 2) 1 (crossSign true) (1 - t) + (0, 0, 1)
  rw [Curve.posCurl, e1, e2, e3, h]
  simp only [Curve.crossArc, crossSign, if_true, Curve.smoothStep_one_sub, Prod.mk_add_mk,
    Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The last piece of the curl is the strand directed downwards. -/
theorem posCurl_piece_six {t : ℝ} (ht : t ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    Curve.posCurl (t + 6) = (strands [true]).arc 0 t + 0 := by
  obtain ⟨e1, e2, e3⟩ := Curve.posCurl_of_ge (show 14 / 3 ≤ t + 6 by linarith [ht.1])
  have h : Curve.smoothStep (t + 6 - 5) = 1 := Curve.smoothStep_of_ge (by linarith [ht.1])
  show Curve.posCurl (t + 6) = Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 true t + 0
  rw [Curve.posCurl, e1, e2, e3, h, add_zero]
  simp only [Curve.strand, if_true, Prod.mk.injEq]
  refine ⟨by norm_num, by norm_num, by ring⟩

/-- The two lower levels of the curl, a tangle of two arcs in the box of width `3` and height
`2`: the arc that passes behind at the crossing, runs through the lower arch and rises again,
and the arc that passes in front at the crossing and goes down to the bottom line. -/
noncomputable def posCurlBase : TangleB 2 0 :=
  ofStrands 3 2 (by norm_num) (by norm_num)
    ![fun t => Curve.posCurl (3 * t + 1), fun t => Curve.posCurl (2 * t + 5)]
    (fun i => by
      fin_cases i <;>
        exact Curve.posCurl_contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
    (fun i t _ h => by
      fin_cases i
      · rcases Curve.deriv_posCurl_comp_affine_ne (show (3 : ℝ) ≠ 0 by norm_num) 1 t with h' | h'
        · exact h' (by rw [show deriv (fun t : ℝ => Curve.posCurl (3 * t + 1)) t = 0 from h]; rfl)
        · exact h' (by rw [show deriv (fun t : ℝ => Curve.posCurl (3 * t + 1)) t = 0 from h]; rfl)
      · rcases Curve.deriv_posCurl_comp_affine_ne (show (2 : ℝ) ≠ 0 by norm_num) 5 t with h' | h'
        · exact h' (by rw [show deriv (fun t : ℝ => Curve.posCurl (2 * t + 5)) t = 0 from h]; rfl)
        · exact h' (by rw [show deriv (fun t : ℝ => Curve.posCurl (2 * t + 5)) t = 0 from h]; rfl))
    (fun i i' t ht t' ht' h => by
      fin_cases i <;> fin_cases i'
      · have e : (3 : ℝ) * t + 1 = 3 * t' + 1 := Curve.posCurl_injective h
        exact ⟨rfl, by linarith⟩
      · have e : (3 : ℝ) * t + 1 = 2 * t' + 5 := Curve.posCurl_injective h
        linarith [ht.2, ht'.1]
      · have e : (2 : ℝ) * t + 5 = 3 * t' + 1 := Curve.posCurl_injective h
        linarith [ht.1, ht'.2]
      · have e : (2 : ℝ) * t + 5 = 2 * t' + 5 := Curve.posCurl_injective h
        exact ⟨rfl, by linarith⟩)
    (fun i t ht => by
      fin_cases i
      · have h := Curve.posCurl_mem_openBox (τ := 3 * t + 1) (by linarith [ht.1])
          (by linarith [ht.2])
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
          Curve.posCurlZ_lt_two (Or.inl ⟨by linarith [ht.1], by linarith [ht.2]⟩)⟩
      · have h := Curve.posCurl_mem_openBox (τ := 2 * t + 5) (by linarith [ht.1])
          (by linarith [ht.2])
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
          Curve.posCurlZ_lt_two (Or.inr (by linarith [ht.1]))⟩)
    (fun i => by
      fin_cases i
      · show Curve.posCurl (3 * 0 + 1) ∈ endLines 3 2
        rw [mul_zero, zero_add, Curve.posCurl_one]
        exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩
      · show Curve.posCurl (2 * 0 + 5) ∈ endLines 3 2
        rw [mul_zero, zero_add, Curve.posCurl_five]
        exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩)
    (fun i => by
      fin_cases i
      · show Curve.posCurl (3 * 1 + 1) ∈ endLines 3 2
        rw [show (3 : ℝ) * 1 + 1 = 4 by norm_num, Curve.posCurl_four]
        exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩
      · show Curve.posCurl (2 * 1 + 5) ∈ endLines 3 2
        rw [show (2 : ℝ) * 1 + 5 = 7 by norm_num, Curve.posCurl_seven]
        exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩)

/-- A point of the curl at the height `c`, with its direction, is reached at a time of the set
`I` exactly when it is reached at a time of the set `J`, if the two sets contain the same times
at which the curl passes the height `c`. -/
theorem mem_curveRays_posCurl_iff {I J : Set ℝ} {c : ℝ}
    (h : ∀ τ, Curve.posCurlZ τ = c → (τ ∈ I ↔ τ ∈ J)) (x : ℝ) (v : ℝ × ℝ × ℝ) :
    ((x, 0, c), v) ∈ curveRays Curve.posCurl I ↔ ((x, 0, c), v) ∈ curveRays Curve.posCurl J := by
  constructor
  · rintro ⟨t, ht, k, hk, e⟩
    exact ⟨t, (h t (congrArg (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.1.2.2) e).symm).1 ht,
      k, hk, e⟩
  · rintro ⟨t, ht, k, hk, e⟩
    exact ⟨t, (h t (congrArg (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.1.2.2) e).symm).2 ht,
      k, hk, e⟩

/-- The oriented image of the curl. -/
theorem orientedCarrier_posCurl :
    posCurl.orientedCarrier = curveRays Curve.posCurl (Icc 0 7) := by
  have e : posCurl.arc 0 = fun t => Curve.posCurl (7 * t + 0) := by
    funext t
    rw [add_zero]
    rfl
  rw [orientedCarrier_of_one_arc, e, curveRays_comp_affine Curve.posCurl (by norm_num) 0,
    image_affine_Icc' (by norm_num)]
  norm_num

/-- The oriented image of the two lower levels of the curl. -/
theorem orientedCarrier_posCurlBase :
    posCurlBase.orientedCarrier =
      curveRays Curve.posCurl (Icc 1 4) ∪ curveRays Curve.posCurl (Icc 5 7) := by
  have e0 : posCurlBase.arc 0 = fun t => Curve.posCurl (3 * t + 1) := rfl
  have e1 : posCurlBase.arc 1 = fun t => Curve.posCurl (2 * t + 5) := rfl
  rw [orientedCarrier_of_two_arcs, e0, e1, curveRays_comp_affine Curve.posCurl (by norm_num) 1,
    curveRays_comp_affine Curve.posCurl (by norm_num) 5, image_affine_Icc' (by norm_num),
    image_affine_Icc' (by norm_num)]
  norm_num

/-- The oriented image of a strand directed downwards with a cap directed to the left beside
it, moved up by `2`, is the part of the curl at the times in `[0, 1]` and `[4, 5]`. -/
theorem image_orientedCarrier_posCurl_top {a c : ℕ} {A : TangleB a c}
    (hA : (strands [true]).IsTensor (cap false) A) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, 2), q.2)) '' A.orientedCarrier =
      curveRays Curve.posCurl (Icc 0 1) ∪ curveRays Curve.posCurl (Icc 4 5) := by
  have p0 := curveRays_Icc_of_eq_add (k' := 1) (by norm_num) (0, 0, 2)
    fun t ht => posCurl_piece_zero ht
  have p4 := curveRays_Icc_of_eq_add (k' := 5) (by norm_num) (1, 0, 2)
    fun t ht => posCurl_piece_four ht
  have e : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (0, 0, 2) = (1, 0, 2) := by simp
  rw [hA.orientedCarrier_eq_union, image_union, image_add_image_add, strands_singleton_width, e,
    orientedCarrier_of_one_arc, orientedCarrier_of_one_arc, p0, p4]

/-- The oriented image of a positive crossing of two strands directed downwards with a strand
directed upwards beside it, moved up by `1`, is the part of the curl at the times in `[1, 2]`,
`[3, 4]` and `[5, 6]`. -/
theorem image_orientedCarrier_posCurl_mid {a c : ℕ} {B : TangleB a c}
    (hB : (crossing true false false).IsTensor (strands [false]) B) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, 1), q.2)) '' B.orientedCarrier =
      (curveRays Curve.posCurl (Icc 5 6) ∪ curveRays Curve.posCurl (Icc 1 2)) ∪
        curveRays Curve.posCurl (Icc 3 4) := by
  have p1 := curveRays_Icc_of_eq_add (k' := 2) (by norm_num) (0, 0, 1)
    fun t ht => posCurl_piece_one ht
  have p3 := curveRays_Icc_of_eq_add (k' := 4) (by norm_num) (2, 0, 1)
    fun t ht => posCurl_piece_three ht
  have p5 := curveRays_Icc_of_eq_add (k' := 6) (by norm_num) (0, 0, 1)
    fun t ht => posCurl_piece_five ht
  have e : ((2 : ℝ), (0 : ℝ), (0 : ℝ)) + (0, 0, 1) = (2, 0, 1) := by simp
  have hw : (crossing true false false).width = 2 := rfl
  rw [hB.orientedCarrier_eq_union, image_union, image_add_image_add, hw, e,
    orientedCarrier_of_two_arcs, orientedCarrier_of_one_arc, image_union, p1, p3, p5]

/-- The oriented image of a strand directed downwards with a cup directed to the right beside
it is the part of the curl at the times in `[2, 3]` and `[6, 7]`. -/
theorem orientedCarrier_posCurl_bot {a c : ℕ} {C : TangleB a c}
    (hC : (strands [true]).IsTensor (cup true) C) :
    C.orientedCarrier =
      curveRays Curve.posCurl (Icc 6 7) ∪ curveRays Curve.posCurl (Icc 2 3) := by
  have p2 := curveRays_Icc_of_eq_add (k' := 3) (by norm_num) (1, 0, 0)
    fun t ht => posCurl_piece_two ht
  have p6 := curveRays_Icc_of_eq_add (k' := 7) (by norm_num) 0
    fun t ht => posCurl_piece_six ht
  have e : (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + 0, q.2)) = id := by
    funext q
    simp
  rw [e, image_id] at p6
  rw [hC.orientedCarrier_eq_union, strands_singleton_width, orientedCarrier_of_one_arc,
    orientedCarrier_of_one_arc, p2, p6]

/-- The two lower levels of the curl are a product: a positive crossing of two strands directed
downwards with a strand directed upwards beside it, on top of a strand directed downwards with
a cup directed to the right beside it. -/
theorem isProduct_posCurlBase {a₁ c₁ a₂ c₂ : ℕ} {B : TangleB a₁ c₁} {C : TangleB a₂ c₂}
    (hB : (crossing true false false).IsTensor (strands [false]) B)
    (hC : (strands [true]).IsTensor (cup true) C) : B.IsProduct C posCurlBase := by
  have hBw : B.width = 3 := by
    rw [hB.width_eq, strands_singleton_width]
    show (2 : ℝ) + 1 = 3
    norm_num
  have hCw : C.width = 3 := by
    rw [hC.width_eq, strands_singleton_width]
    show (1 : ℝ) + 2 = 3
    norm_num
  have hBh : B.height = 1 := hB.height_left
  have hCh : C.height = 1 := hC.height_left
  have hBo := image_orientedCarrier_posCurl_mid hB
  have hCo := orientedCarrier_posCurl_bot hC
  refine ⟨hBw.trans hCw.symm, hCw.symm, ?_, fun x v => ?_, ?_⟩
  · show (2 : ℝ) = B.height + C.height
    rw [hBh, hCh]
    norm_num
  · have e : ((x, 0, 0), v) ∈ B.orientedCarrier ↔ ((x, 0, 1), v) ∈
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, 1), q.2)) '' B.orientedCarrier := by
      rw [mem_image_add_iff, show ((x, 0, 1) : ℝ × ℝ × ℝ) - (0, 0, 1) = (x, 0, 0) by ext <;> simp]
    rw [hCh, hCo, e, hBo, ← curveRays_union, ← curveRays_union, ← curveRays_union]
    refine mem_curveRays_posCurl_iff (fun τ hτ => ?_) x v
    rcases Curve.posCurlZ_eq_one_iff.1 hτ with rfl | rfl | rfl <;> norm_num
  · have s1 : Icc (1 : ℝ) 4 = Icc 1 2 ∪ (Icc 2 3 ∪ Icc 3 4) := by
      rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    have s2 : Icc (5 : ℝ) 7 = Icc 5 6 ∪ Icc 6 7 := by
      rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [hCh, hBo, hCo, orientedCarrier_posCurlBase, s1, s2, curveRays_union, curveRays_union,
      curveRays_union]
    ac_rfl

/-- The curl is a product: a strand directed downwards with a cap directed to the left beside
it, on top of the two lower levels of the curl. -/
theorem isProduct_posCurl {a c : ℕ} {A : TangleB a c}
    (hA : (strands [true]).IsTensor (cap false) A) : A.IsProduct posCurlBase posCurl := by
  have hAw : A.width = 3 := by
    rw [hA.width_eq, strands_singleton_width]
    show (1 : ℝ) + 2 = 3
    norm_num
  have hAh : A.height = 1 := hA.height_left
  have hAo := image_orientedCarrier_posCurl_top hA
  have hP : posCurlBase.height = 2 := rfl
  refine ⟨hAw, rfl, ?_, fun x v => ?_, ?_⟩
  · show (3 : ℝ) = A.height + 2
    rw [hAh]
    norm_num
  · have e : ((x, 0, 0), v) ∈ A.orientedCarrier ↔ ((x, 0, 2), v) ∈
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, 2), q.2)) '' A.orientedCarrier := by
      rw [mem_image_add_iff, show ((x, 0, 2) : ℝ × ℝ × ℝ) - (0, 0, 2) = (x, 0, 0) by ext <;> simp]
    rw [hP, e, hAo, orientedCarrier_posCurlBase, ← curveRays_union, ← curveRays_union]
    refine mem_curveRays_posCurl_iff (fun τ hτ => ?_) x v
    rcases Curve.posCurlZ_eq_two_iff.1 hτ with rfl | rfl | rfl <;> norm_num
  · have s : Icc (0 : ℝ) 7 = (Icc 1 4 ∪ Icc 5 7) ∪ (Icc 0 1 ∪ Icc 4 5) := by
      rw [union_comm (Icc (1 : ℝ) 4 ∪ Icc 5 7), union_assoc (Icc (0 : ℝ) 1),
        ← union_assoc (Icc (4 : ℝ) 5), union_comm (Icc (4 : ℝ) 5),
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num), ← union_assoc,
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [hP, hAo, orientedCarrier_posCurl, orientedCarrier_posCurlBase, s, curveRays_union,
      curveRays_union, curveRays_union]

end TangleB

namespace FramedTangleB

/-- The curl with the blackboard framing. -/
noncomputable def posCurl : FramedTangleB 1 0 :=
  blackboard TangleB.posCurl (fun _ t _ => TangleB.Curve.deriv_posCurl_comp_ne t) (fun j => j.elim0)

/-- The curl carries the blackboard framing. -/
theorem posCurl_isBlackboard : posCurl.IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

/-- A curve of the path from the pushed curl to the vertical strand, with the frame that is
carried along the path. -/
noncomputable def posCurlSlide (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : FramedTangleB 1 0 :=
  { TangleB.posCurlSlide u hu with
    arcFrame := fun _ => TangleB.Curve.posCurlFrame
    circleFrame := fun _ _ => (0, -1, 0)
    arcFrame_not_tangent := fun _ t _ r => TangleB.Curve.posCurlFrame_ne_smul hu t r
    arcFrame_zero := fun _ => TangleB.Curve.posCurlFrame_zero
    arcFrame_one := fun _ => TangleB.Curve.posCurlFrame_one
    arcFrame_contDiff := fun _ => TangleB.Curve.posCurlFrame_contDiff
    circleFrame_not_tangent := fun j => j.elim0
    circleFrame_periodic := fun j => j.elim0
    circleFrame_contDiff := fun j => j.elim0 }

/-- The curl with the blackboard framing is isotopic with free ends to the vertical strand with
the frame that the straightening of the curl leaves on it. -/
theorem posCurl_freeEndIsotopic_posCurlSlide :
    posCurl.FreeEndIsotopic (posCurlSlide 1 ⟨zero_le_one, le_rfl⟩) := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hg : TangleB.IsIncrDiffeo fun z : ℝ => 1 / 3 * z := isIncrDiffeo_const_mul (by norm_num)
  -- the curl in the box of width and height `1`
  have hK : ∀ i t, (posCurl.rescale (fun x => 1 / 3 * x) (fun z => 1 / 3 * z) hg hg (mul_zero _)
      (mul_zero _)).arc i t = TangleB.Curve.posCurlPush 0 t := by
    intro i t
    show (1 / 3 * TangleB.Curve.posCurlX (7 * t), TangleB.Curve.posCurlY (7 * t),
      1 / 3 * TangleB.Curve.posCurlZ (7 * t)) =
      (1 / 3 * TangleB.Curve.posCurlX (7 * t), (1 - 0) * TangleB.Curve.posCurlY (7 * t) +
        0 * (1 - t - 1 / 3 * TangleB.Curve.posCurlZ (7 * t)), 1 / 3 * TangleB.Curve.posCurlZ (7 * t))
    rw [sub_zero, one_mul, zero_mul, add_zero]
  have e13 : (1 / 3 : ℝ) * 3 = 1 := by norm_num
  -- step 1: push the curl away from the plane `y = 0`
  have h1 : (posCurl.rescale (fun x => 1 / 3 * x) (fun z => 1 / 3 * z) hg hg (mul_zero _)
      (mul_zero _)).FixedEndIsotopic
      (blackboard (TangleB.posCurlSlide 0 z0)
        (fun _ t _ => by
          show (deriv (TangleB.Curve.posCurlSlide 0) t).1 ≠ 0 ∨
            (deriv (TangleB.Curve.posCurlSlide 0) t).2.2 ≠ 0
          rw [funext TangleB.Curve.posCurlSlide_param_zero]
          exact TangleB.Curve.deriv_posCurlPush_ne 1 t)
        (fun j => j.elim0)) := by
    refine fixedEndIsotopic_of_path
      ((isRescaling_rescale _ _ _ _ _).isBlackboard posCurl_isBlackboard)
      ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ (fun r _ => TangleB.Curve.posCurlPush r) e13 e13
      (fun _ => TangleB.Curve.posCurlPush_contDiff)
      (fun s _ _ t _ => TangleB.Curve.deriv_posCurlPush_ne s t)
      (fun s hs _ _ t _ t' _ h =>
        ⟨Subsingleton.elim _ _, TangleB.Curve.posCurlPush_injective hs h⟩)
      (fun s hs _ t ht => ?_) (fun s _ i => ?_) (fun s _ i => ?_) (fun i t _ => (hK i t).symm)
      (fun i t _ => (TangleB.Curve.posCurlSlide_param_zero t).symm)
    · show TangleB.Curve.posCurlPush s t ∈ TangleB.openBox (1 / 3 * 3) (1 / 3 * 3)
      rw [e13]
      exact TangleB.Curve.posCurlPush_mem_openBox hs ht
    · rw [hK, TangleB.Curve.posCurlPush_zero, TangleB.Curve.posCurlPush_zero]
    · rw [hK, TangleB.Curve.posCurlPush_one, TangleB.Curve.posCurlPush_one]
  -- step 2: change the blackboard frame into the frame that is carried along the path
  have h2 : (blackboard (TangleB.posCurlSlide 0 z0)
        (fun _ t _ => by
          show (deriv (TangleB.Curve.posCurlSlide 0) t).1 ≠ 0 ∨
            (deriv (TangleB.Curve.posCurlSlide 0) t).2.2 ≠ 0
          rw [funext TangleB.Curve.posCurlSlide_param_zero]
          exact TangleB.Curve.deriv_posCurlPush_ne 1 t)
        (fun j => j.elim0)).FixedEndIsotopic (posCurlSlide 0 z0) :=
    fixedEndIsotopic_of_eq_smul_add rfl
      (fun _ t _ => ⟨1, -TangleB.Curve.posCurlCut t, one_pos, TangleB.Curve.posCurlFrame_eq t⟩)
      (fun j => j.elim0)
  -- step 3: move the pushed curl to the vertical strand
  have h3 : (posCurlSlide 0 z0).FreeEndIsotopic (posCurlSlide 1 z1) := by
    refine ⟨posCurlSlide 0 z0, IsRescaling.refl _,
      fun s => posCurlSlide (Real.smoothTransition s) (hc s),
      ⟨TangleB.IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl) (fun _ => ?_)
        (fun j => j.elim0), fun _ => ?_, fun j => j.elim0⟩, ?_, ?_⟩
    · exact TangleB.Curve.posCurlSlide_contDiff.comp
        (((Real.smoothTransition.contDiff (n := ⊤)).comp contDiff_fst).prodMk contDiff_snd)
    · exact TangleB.Curve.posCurlFrame_contDiff.comp contDiff_snd
    · refine isReparam_of_eqOn rfl rfl (fun _ t _ => ?_) (fun j => j.elim0) (fun _ _ _ => rfl)
        (fun j => j.elim0)
      show TangleB.Curve.posCurlSlide (Real.smoothTransition 0) t = TangleB.Curve.posCurlSlide 0 t
      rw [Real.smoothTransition.zero]
    · refine isReparam_of_eqOn rfl rfl (fun _ t _ => ?_) (fun j => j.elim0) (fun _ _ _ => rfl)
        (fun j => j.elim0)
      show TangleB.Curve.posCurlSlide 1 t = TangleB.Curve.posCurlSlide (Real.smoothTransition 1) t
      rw [Real.smoothTransition.one]
  exact (((isRescaling_rescale posCurl hg hg (mul_zero _) (mul_zero _)).isotopic.trans
    h1.isotopic).trans h2.isotopic).freeEndIsotopic.trans h3

/-- The first Reidemeister move for framed tangles: the curl with the blackboard framing is
isotopic with free ends to the vertical strand, directed downwards, whose framing makes one full
right-handed turn. -/
theorem freeEndIsotopic_posCurl {T : FramedTangleB 1 0} (hT : T.toTangleB = TangleB.strands [true])
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, T.arcFrame 0 t = TangleB.Curve.turningFrame 1 t) :
    posCurl.FreeEndIsotopic T := by
  have hS : (posCurlSlide 1 ⟨zero_le_one, le_rfl⟩).toTangleB = T.toTangleB :=
    TangleB.posCurlSlide_one.trans hT.symm
  have h4 : (posCurlSlide 1 ⟨zero_le_one, le_rfl⟩).FixedEndIsotopic T := by
    refine fixedEndIsotopic_of_segment hS (fun i t ht s hs r => ?_) (fun j => j.elim0)
    rw [Subsingleton.elim i 0, hF t ht]
    exact TangleB.Curve.posCurlFrame_segment_ne t hs r
  exact posCurl_freeEndIsotopic_posCurlSlide.trans h4.isotopic.freeEndIsotopic

/-- The two lower levels of the curl with the blackboard framing. -/
noncomputable def posCurlBase : FramedTangleB 2 0 :=
  blackboard TangleB.posCurlBase
    (fun i t _ => by
      fin_cases i
      · exact TangleB.Curve.deriv_posCurl_comp_affine_ne (by norm_num) 1 t
      · exact TangleB.Curve.deriv_posCurl_comp_affine_ne (by norm_num) 5 t)
    (fun j => j.elim0)

/-- The two lower levels of the curl carry the blackboard framing. -/
theorem posCurlBase_isBlackboard : posCurlBase.IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

/-- The framed tangle `T₁` with the framed tangle `T₂` of the same height placed to its right,
every component with its own framing. -/
noncomputable def tensor {a₁ c₁ a₂ c₂ : ℕ} (T₁ : FramedTangleB a₁ c₁) (T₂ : FramedTangleB a₂ c₂)
    (h : T₁.height = T₂.height) : FramedTangleB (a₁ + a₂) (c₁ + c₂) :=
  { TangleB.tensor T₁.toTangleB T₂.toTangleB h with
    arcFrame := Fin.append T₁.arcFrame T₂.arcFrame
    circleFrame := Fin.append T₁.circleFrame T₂.circleFrame
    arcFrame_not_tangent := fun i t ht r => by
      induction i using Fin.addCases with
      | left i => simpa [TangleB.tensor] using T₁.arcFrame_not_tangent i t ht r
      | right i =>
        simp only [TangleB.tensor, Fin.append_right]
        rw [deriv_add_const]
        exact T₂.arcFrame_not_tangent i t ht r
    arcFrame_zero := fun i => by
      induction i using Fin.addCases with
      | left i => simpa using T₁.arcFrame_zero i
      | right i => simpa using T₂.arcFrame_zero i
    arcFrame_one := fun i => by
      induction i using Fin.addCases with
      | left i => simpa using T₁.arcFrame_one i
      | right i => simpa using T₂.arcFrame_one i
    arcFrame_contDiff := fun i => by
      induction i using Fin.addCases with
      | left i => simpa using T₁.arcFrame_contDiff i
      | right i => simpa using T₂.arcFrame_contDiff i
    circleFrame_not_tangent := fun j t r => by
      induction j using Fin.addCases with
      | left j => simpa [TangleB.tensor] using T₁.circleFrame_not_tangent j t r
      | right j =>
        simp only [TangleB.tensor, Fin.append_right]
        rw [deriv_add_const]
        exact T₂.circleFrame_not_tangent j t r
    circleFrame_periodic := fun j => by
      induction j using Fin.addCases with
      | left j => simpa using T₁.circleFrame_periodic j
      | right j => simpa using T₂.circleFrame_periodic j
    circleFrame_contDiff := fun j => by
      induction j using Fin.addCases with
      | left j => simpa using T₁.circleFrame_contDiff j
      | right j => simpa using T₂.circleFrame_contDiff j }

/-- Two framed tangles with the blackboard framing, side by side, carry the blackboard
framing. -/
theorem tensor_isBlackboard {a₁ c₁ a₂ c₂ : ℕ} {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    (h₁ : T₁.IsBlackboard) (h₂ : T₂.IsBlackboard) (h : T₁.height = T₂.height) :
    (tensor T₁ T₂ h).IsBlackboard := by
  refine ⟨fun i t ht => ?_, fun j t => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa [tensor] using h₁.1 i t ht
    | right i => simpa [tensor] using h₂.1 i t ht
  · induction j using Fin.addCases with
    | left j => simpa [tensor] using h₁.2 j t
    | right j => simpa [tensor] using h₂.2 j t

end FramedTangleB

namespace TangleB

/-- The first Reidemeister move: the curl is isotopic with free ends to the vertical strand. -/
theorem posCurl_freeEndIsotopic_strands : posCurl.FreeEndIsotopic (strands [true]) := by
  have h := FramedTangleB.posCurl_freeEndIsotopic_posCurlSlide.toTangleB
  rwa [show (FramedTangleB.posCurlSlide 1 ⟨zero_le_one, le_rfl⟩).toTangleB = strands [true] from
    posCurlSlide_one] at h

/-- The first Reidemeister move for products: a strand with a cap beside it, on top of a
positive crossing with a strand beside it, on top of a strand with a cup beside it, with the
directions that make these three levels one arc, is isotopic with free ends to one vertical
strand, whatever tangles are taken for the tensor products and the products. -/
theorem freeEndIsotopic_strands_of_isProduct_curl {a₁ c₁ a₂ c₂ a₃ c₃ a c : ℕ} {A : TangleB a₁ c₁}
    {B : TangleB a₂ c₂} {C : TangleB a₃ c₃} {P : TangleB a c} {Q : TangleB 1 0}
    (hA : (strands [true]).IsTensor (cap false) A)
    (hB : (crossing true false false).IsTensor (strands [false]) B)
    (hC : (strands [true]).IsTensor (cup true) C) (hP : B.IsProduct C P)
    (hQ : A.IsProduct P Q) : Q.FreeEndIsotopic (strands [true]) := by
  obtain ⟨hw, hh, ho⟩ := hP.unique (isProduct_posCurlBase hB hC)
  have hQ' : A.IsProduct posCurlBase Q :=
    (isProduct_iff_of_eq rfl rfl rfl hw hh ho rfl rfl rfl).1 hQ
  exact (isReparam_iff_orientedCarrier_eq.2
    (hQ'.unique (isProduct_posCurl hA))).fixedEndIsotopic.isotopic.freeEndIsotopic.trans
    posCurl_freeEndIsotopic_strands

end TangleB

/-! ### Turns of the framing add up -/

namespace FramedTangleB

/-- Two framings of one vertical arc by horizontal unit vectors, at angles `φ` and `ψ` from the
blackboard vector that agree at both ends of the arc, give fixed-end isotopic framed tangles:
the angle is moved from `φ` to `ψ` along a segment. -/
theorem fixedEndIsotopic_of_angle {T T' : FramedTangleB 1 0} (h : T.toTangleB = T'.toTangleB)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc 0) t).1 = 0 ∧ (deriv (T.arc 0) t).2.1 = 0)
    {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (h0 : φ 0 = ψ 0) (h1 : φ 1 = ψ 1)
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, T.arcFrame 0 t = (-Real.sin (φ t), -Real.cos (φ t), 0))
    (hT' : ∀ t ∈ Icc (0 : ℝ) 1, T'.arcFrame 0 t = (-Real.sin (ψ t), -Real.cos (ψ t), 0)) :
    T.FixedEndIsotopic T' := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hρ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  let θ : ℝ → ℝ → ℝ := fun s t => φ t + Real.smoothTransition s * (ψ t - φ t)
  have hθ : ∀ s, ContDiff ℝ ∞ (θ s) := fun s => hφ.add (contDiff_const.mul (hψ.sub hφ))
  let F : ℝ → FramedTangleB 1 0 := fun s =>
    { T.toTangleB with
      arcFrame := fun _ t => (-Real.sin (θ s t), -Real.cos (θ s t), 0)
      circleFrame := fun j => j.elim0
      arcFrame_not_tangent := fun i t ht r he => by
        rw [Subsingleton.elim i 0] at he
        have e1 : -Real.sin (θ s t) = r * (deriv (T.arc 0) t).1 := congrArg Prod.fst he
        have e2 : -Real.cos (θ s t) = r * (deriv (T.arc 0) t).2.1 :=
          congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) he
        rw [(hv t ht).1, mul_zero] at e1
        rw [(hv t ht).2, mul_zero] at e2
        nlinarith [Real.sin_sq_add_cos_sq (θ s t)]
      arcFrame_zero := fun _ => by
        show (-Real.sin (φ 0 + Real.smoothTransition s * (ψ 0 - φ 0)),
          -Real.cos (φ 0 + Real.smoothTransition s * (ψ 0 - φ 0)), (0 : ℝ)) = _
        rw [h0, sub_self, mul_zero, add_zero, ← h0, ← hT 0 z0, T.arcFrame_zero]
      arcFrame_one := fun _ => by
        show (-Real.sin (φ 1 + Real.smoothTransition s * (ψ 1 - φ 1)),
          -Real.cos (φ 1 + Real.smoothTransition s * (ψ 1 - φ 1)), (0 : ℝ)) = _
        rw [h1, sub_self, mul_zero, add_zero, ← h1, ← hT 1 z1, T.arcFrame_one]
      arcFrame_contDiff := fun _ => ((Real.contDiff_sin.comp (hθ s)).neg).prodMk
        (((Real.contDiff_cos.comp (hθ s)).neg).prodMk contDiff_const)
      circleFrame_not_tangent := fun j => j.elim0
      circleFrame_periodic := fun j => j.elim0
      circleFrame_contDiff := fun j => j.elim0 }
  have hFA : ∀ s i t, (F s).arcFrame i t = (-Real.sin (θ s t), -Real.cos (θ s t), 0) :=
    fun _ _ _ => rfl
  refine ⟨F, ⟨TangleB.isSmoothFamily_const T.toTangleB, fun i => ?_, fun j => j.elim0⟩,
    TangleB.hasFixedEnds_const T.toTangleB, ?_, ?_⟩
  · have hΘ : ContDiff ℝ ∞ fun p : ℝ × ℝ => θ p.1 p.2 :=
      (hφ.comp contDiff_snd).add ((hρ.comp contDiff_fst).mul
        ((hψ.comp contDiff_snd).sub (hφ.comp contDiff_snd)))
    exact ((Real.contDiff_sin.comp hΘ).neg).prodMk
      (((Real.contDiff_cos.comp hΘ).neg).prodMk contDiff_const)
  · refine isReparam_of_eqOn rfl rfl (fun _ _ _ => rfl) (fun j => j.elim0) (fun i t ht => ?_)
      (fun j => j.elim0)
    rw [hFA, Subsingleton.elim i 0, hT t ht]
    show (-Real.sin (φ t + Real.smoothTransition 0 * (ψ t - φ t)),
      -Real.cos (φ t + Real.smoothTransition 0 * (ψ t - φ t)), (0 : ℝ)) = _
    rw [Real.smoothTransition.zero, zero_mul, add_zero]
  · refine isReparam_of_eqOn (congrArg TangleB.width h) (congrArg TangleB.height h)
      (fun i t _ => congrArg (fun S : TangleB 1 0 => S.arc i t) h.symm) (fun j => j.elim0)
      (fun i t ht => ?_) (fun j => j.elim0)
    rw [hFA, Subsingleton.elim i 0, hT' t ht]
    show _ = (-Real.sin (φ t + Real.smoothTransition 1 * (ψ t - φ t)),
      -Real.cos (φ t + Real.smoothTransition 1 * (ψ t - φ t)), (0 : ℝ))
    rw [Real.smoothTransition.one, one_mul, add_sub_cancel]

/-- The vertical strand directed downwards in the box of width `1` and height `2` whose framing
makes `m` full turns along the upper half and `n` full turns along the lower half: the strand
with `m` turns on top of the strand with `n` turns. -/
noncomputable def twistTwist (m n : ℤ) : FramedTangleB 1 0 :=
  { TangleB.segment 1 2 (1 / 2) true two_pos (by norm_num) (by norm_num) with
    arcFrame := fun _ => TangleB.Curve.twoTurnFrame m n
    circleFrame := fun j => j.elim0
    arcFrame_not_tangent := fun _ t _ r he => by
      have he' : TangleB.Curve.twoTurnFrame m n t =
          r • deriv (TangleB.Curve.strand (1 / 2) 2 true) t := he
      rw [TangleB.Curve.deriv_strand] at he'
      have e1 : -Real.sin (2 * Real.pi * m * TangleB.Curve.smoothStep (2 * t) +
          2 * Real.pi * n * TangleB.Curve.smoothStep (2 * t - 1)) = r * 0 :=
        congrArg Prod.fst he'
      have e2 : -Real.cos (2 * Real.pi * m * TangleB.Curve.smoothStep (2 * t) +
          2 * Real.pi * n * TangleB.Curve.smoothStep (2 * t - 1)) = r * 0 :=
        congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) he'
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * m * TangleB.Curve.smoothStep (2 * t) +
        2 * Real.pi * n * TangleB.Curve.smoothStep (2 * t - 1))]
    arcFrame_zero := fun _ => by
      rw [TangleB.Curve.twoTurnFrame_of_le m n (by norm_num), mul_zero,
        TangleB.Curve.turningFrame_zero]
    arcFrame_one := fun _ => by
      rw [TangleB.Curve.twoTurnFrame_of_ge m n (by norm_num),
        show (2 : ℝ) * 1 - 1 = 1 by norm_num, TangleB.Curve.turningFrame_one]
    arcFrame_contDiff := fun _ => TangleB.Curve.twoTurnFrame_contDiff m n
    circleFrame_not_tangent := fun j => j.elim0
    circleFrame_periodic := fun j => j.elim0
    circleFrame_contDiff := fun j => j.elim0 }

/-- The tangle under the strand with two series of turns is the vertical strand on top of
itself. -/
theorem isProduct_toTangle_twistTwist (m n : ℤ) :
    (TangleB.strands [true]).IsProduct (TangleB.strands [true]) (twistTwist m n).toTangleB :=
  (TangleB.isProduct_strands_self (k := 1) (T₀ := TangleB.strands [true])
    (T := (twistTwist m n).toTangleB) (p := fun _ => 1 / 2)
    (fun i t => by
      rw [Subsingleton.elim i 0]
      show TangleB.Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 true t = _
      simp [TangleB.Curve.strand])
    (fun i t => by
      show TangleB.Curve.strand (1 / 2) 2 true t = _
      simp [TangleB.Curve.strand])
    rfl rfl
    (by
      show (1 : ℝ) = max 1 ((1 : ℕ) : ℝ)
      norm_num)).1

/-- The framing of the strand with two series of turns: the pairs of a point and its framing
vector are those of a strand with `n` turns and those of a strand with `m` turns moved up by
the height of the first. -/
theorem pairs_twistTwist (m n : ℤ) {X₁ X₂ : FramedTangleB 1 0}
    (h₁ : X₁.toTangleB = TangleB.strands [true])
    (hF₁ : ∀ t ∈ Icc (0 : ℝ) 1, X₁.arcFrame 0 t = TangleB.Curve.turningFrame m t)
    (h₂ : X₂.toTangleB = TangleB.strands [true])
    (hF₂ : ∀ t ∈ Icc (0 : ℝ) 1, X₂.arcFrame 0 t = TangleB.Curve.turningFrame n t) :
    ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = ((twistTwist m n).arc i t,
          (twistTwist m n).arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = ((twistTwist m n).circle j t, (twistTwist m n).circleFrame j t)} :
      Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
      ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (X₂.arc i t, X₂.arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = (X₂.circle j t, X₂.circleFrame j t)}) ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, X₂.height), q.2)) ''
        ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (X₁.arc i t, X₁.arcFrame i t)} ∪
          {q | ∃ j, ∃ t : ℝ, q = (X₁.circle j t, X₁.circleFrame j t)}) := by
  have a₁ : ∀ t, X₁.arc 0 t = (1 / 2, 0, 1 - t) := fun t => by
    have e := congrArg (fun S : TangleB 1 0 => S.arc 0 t) h₁
    refine e.trans ?_
    show TangleB.Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 true t = _
    simp [TangleB.Curve.strand]
  have a₂ : ∀ t, X₂.arc 0 t = (1 / 2, 0, 1 - t) := fun t => by
    have e := congrArg (fun S : TangleB 1 0 => S.arc 0 t) h₂
    refine e.trans ?_
    show TangleB.Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 true t = _
    simp [TangleB.Curve.strand]
  have hh : X₂.height = 1 := congrArg TangleB.height h₂
  have aU : ∀ i t, (twistTwist m n).arc i t = (1 / 2, 0, 2 * (1 - t)) := fun i t => by
    show TangleB.Curve.strand (1 / 2) 2 true t = _
    simp [TangleB.Curve.strand]
  have fU : ∀ i t, (twistTwist m n).arcFrame i t = TangleB.Curve.twoTurnFrame m n t :=
    fun _ _ => rfl
  rw [hh]
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, -⟩)
    · rcases le_total t (1 / 2) with k | k
      · refine Or.inr ⟨(X₁.arc 0 (2 * t), X₁.arcFrame 0 (2 * t)),
          Or.inl ⟨0, 2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩, ?_⟩
        rw [aU, fU, TangleB.Curve.twoTurnFrame_of_le m n k,
          hF₁ (2 * t) ⟨by linarith [ht.1], by linarith⟩, a₁]
        simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true, true_and]
        ring
      · refine Or.inl (Or.inl ⟨0, 2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩)
        rw [aU, fU, TangleB.Curve.twoTurnFrame_of_ge m n k,
          hF₂ (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩, a₂]
        simp only [Prod.mk.injEq, and_true, true_and]
        ring
    · exact j.elim0
  · rintro ((⟨i, t, ht, rfl⟩ | ⟨j, -⟩) | ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, -⟩, rfl⟩)
    · refine Or.inl ⟨0, (t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [Subsingleton.elim i 0, aU, fU,
        TangleB.Curve.twoTurnFrame_of_ge m n (by linarith [ht.1]),
        show 2 * ((t + 1) / 2) - 1 = t by ring, hF₂ t ht, a₂]
      simp only [Prod.mk.injEq, and_true, true_and]
      ring
    · exact j.elim0
    · refine Or.inl ⟨0, t / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [Subsingleton.elim i 0, aU, fU,
        TangleB.Curve.twoTurnFrame_of_le m n (by linarith [ht.2]),
        show 2 * (t / 2) = t by ring, hF₁ t ht, a₁]
      simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true, true_and]
      ring
    · exact j.elim0

/-- The strand whose framing makes `m` full turns and then `n` full turns is isotopic with
free ends to the strand of height `1` whose framing makes `m + n` full turns. -/
theorem twistTwist_freeEndIsotopic (m n : ℤ) {T : FramedTangleB 1 0}
    (hT : T.toTangleB = TangleB.strands [true])
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, T.arcFrame 0 t = TangleB.Curve.turningFrame (m + n) t) :
    (twistTwist m n).FreeEndIsotopic T := by
  have hg : TangleB.IsIncrDiffeo fun z : ℝ => 1 / 2 * z := isIncrDiffeo_const_mul (by norm_num)
  have hS : ((twistTwist m n).rescale (fun x => x) (fun z => 1 / 2 * z) TangleB.isIncrDiffeo_id
      hg rfl (mul_zero _)).toTangleB = T.toTangleB := by
    rw [hT]
    refine TangleB.ext_of ?_ ?_ (fun i t => ?_) (fun j => j.elim0)
    · show (1 : ℝ) = max 1 ((1 : ℕ) : ℝ)
      norm_num
    · show (1 / 2 : ℝ) * 2 = 1
      norm_num
    · rw [Subsingleton.elim i 0]
      show ((1 / 2 : ℝ), (0 : ℝ), 1 / 2 * (2 * (1 - t))) =
        TangleB.Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 true t
      simp [TangleB.Curve.strand]
  have hv : ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv (((twistTwist m n).rescale (fun x => x) (fun z => 1 / 2 * z) TangleB.isIncrDiffeo_id
        hg rfl (mul_zero _)).arc 0) t).1 = 0 ∧
      (deriv (((twistTwist m n).rescale (fun x => x) (fun z => 1 / 2 * z) TangleB.isIncrDiffeo_id
        hg rfl (mul_zero _)).arc 0) t).2.1 = 0 := by
    intro t _
    have e : ((twistTwist m n).rescale (fun x => x) (fun z => 1 / 2 * z) TangleB.isIncrDiffeo_id
        hg rfl (mul_zero _)).arc 0 = TangleB.Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 true :=
      congrArg (fun S : TangleB 1 0 => S.arc 0) (hS.trans hT)
    rw [e, TangleB.Curve.deriv_strand]
    exact ⟨rfl, rfl⟩
  have h1 : TangleB.Curve.smoothStep 1 = 1 := TangleB.Curve.smoothStep_of_ge (by norm_num)
  have h2 : TangleB.Curve.smoothStep (2 * 1) = 1 := TangleB.Curve.smoothStep_of_ge (by norm_num)
  have h3 : TangleB.Curve.smoothStep (2 * 1 - 1) = 1 := TangleB.Curve.smoothStep_of_ge (by norm_num)
  have h4 : TangleB.Curve.smoothStep 0 = 0 := TangleB.Curve.smoothStep_of_le (by norm_num)
  have h5 : TangleB.Curve.smoothStep (2 * 0) = 0 := TangleB.Curve.smoothStep_of_le (by norm_num)
  have h6 : TangleB.Curve.smoothStep (2 * 0 - 1) = 0 := TangleB.Curve.smoothStep_of_le (by norm_num)
  have hfe := fixedEndIsotopic_of_angle hS hv (TangleB.Curve.twoTurnAngle_contDiff m n)
    (ψ := fun t => 2 * Real.pi * ((m + n : ℤ) : ℝ) * TangleB.Curve.smoothStep t)
    (contDiff_const.mul TangleB.Curve.smoothStep_contDiff)
    (by
      show 2 * Real.pi * m * TangleB.Curve.smoothStep (2 * 0) +
        2 * Real.pi * n * TangleB.Curve.smoothStep (2 * 0 - 1) =
        2 * Real.pi * ((m + n : ℤ) : ℝ) * TangleB.Curve.smoothStep 0
      rw [h4, h5, h6]
      ring)
    (by
      show 2 * Real.pi * m * TangleB.Curve.smoothStep (2 * 1) +
        2 * Real.pi * n * TangleB.Curve.smoothStep (2 * 1 - 1) =
        2 * Real.pi * ((m + n : ℤ) : ℝ) * TangleB.Curve.smoothStep 1
      rw [h1, h2, h3]
      push_cast
      ring)
    (fun t _ => by
      show (deriv (fun x : ℝ => x) _ * (-Real.sin _), -Real.cos _,
        deriv (fun z : ℝ => 1 / 2 * z) _ * (0 : ℝ)) = (-Real.sin _, -Real.cos _, (0 : ℝ))
      rw [mul_zero, deriv_id'', one_mul])
    (fun t ht => hF t ht)
  exact (isRescaling_rescale _ TangleB.isIncrDiffeo_id hg rfl
    (mul_zero _)).isotopic.freeEndIsotopic.trans hfe.isotopic.freeEndIsotopic

end FramedTangleB

/-! ### The zigzag relations for blackboard framings -/

namespace TangleB.Curve

/-- The velocity of a straight strand, run in either direction, is nowhere parallel to the
`y`-axis. -/
theorem deriv_directed_slant_ne (up : Bool) (p q : ℝ) {h : ℝ} (hh : h ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (deriv (directed up (slant p q h)) t).1 ≠ 0 ∨ (deriv (directed up (slant p q h)) t).2.2 ≠ 0 :=
  TangleB.fst_ne_zero_or_snd_snd_ne_zero
    (directed_deriv_ne_zero up (fun t _ => slant_deriv_ne_zero p q hh t) t ht)
    (deriv_snd_fst_eq_zero
      (((directed_contDiff up (slant_contDiff p q h)).differentiable (by simp)) t) fun _ => rfl)

/-- The velocity of a stage of the straight-line path from a straight strand to the zigzag
between its end points, run in either direction, is nowhere parallel to the `y`-axis. -/
theorem deriv_directed_pushPath_slant_zigzag_ne (up : Bool) (a : ℝ) {d : ℝ} (hd : d ≠ 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (deriv (directed up (pushPath 0 (slant a (a + 2 * d) 2) (zigzag a d) s)) t).1 ≠ 0 ∨
      (deriv (directed up (pushPath 0 (slant a (a + 2 * d) 2) (zigzag a d) s)) t).2.2 ≠ 0 :=
  TangleB.fst_ne_zero_or_snd_snd_ne_zero
    (directed_deriv_ne_zero up (fun t _ => pushPath_slant_zigzag_deriv_ne_zero a hd hs t) t ht)
    (deriv_snd_fst_eq_zero
      (((directed_contDiff up (pushPath_contDiff_right 0 (slant_contDiff a (a + 2 * d) 2)
        (zigzag_contDiff a d) s)).differentiable (by simp)) t)
      fun u => by simp [directed, pushPath, slant, zigzag])

end TangleB.Curve

namespace FramedTangleB

/-- One straight strand in a box, with the blackboard framing. -/
noncomputable def slantStrand (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p q : ℝ) (hp : p ∈ Ioo 0 w)
    (hq : q ∈ Ioo 0 w) (up : Bool) : FramedTangleB 1 0 :=
  blackboard (TangleB.slantStrand w h hw hh p q hp hq up)
    (fun _ _ ht => TangleB.Curve.deriv_directed_slant_ne up p q hh.ne' ht) (fun j => j.elim0)

/-- One zigzag in a box of height `2`, with the blackboard framing. -/
noncomputable def zigzagStrand (w a d : ℝ) (ha : a ∈ Ioo 0 w) (hb : a + 2 * d ∈ Ioo 0 w)
    (hd : d ≠ 0) (up : Bool) : FramedTangleB 1 0 :=
  blackboard (TangleB.zigzagStrand w a d ha hb hd up)
    (fun _ _ ht => by
      have h := TangleB.Curve.deriv_directed_pushPath_slant_zigzag_ne up a hd
        (s := 1) ⟨zero_le_one, le_rfl⟩ ht
      rwa [TangleB.Curve.pushPath_one] at h)
    (fun j => j.elim0)

/-- A zigzag with the blackboard framing is fixed-end isotopic, as a framed tangle, to the
straight strand between its end points with the blackboard framing. -/
theorem slantStrand_fixedEndIsotopic_zigzagStrand (w a d : ℝ) (ha : a ∈ Ioo 0 w)
    (hb : a + 2 * d ∈ Ioo 0 w) (hd : d ≠ 0) (up : Bool) :
    (slantStrand w 2 (ha.1.trans ha.2) two_pos a (a + 2 * d) ha hb up).FixedEndIsotopic
      (zigzagStrand w a d ha hb hd up) := by
  have e0 : TangleB.Curve.slant a (a + 2 * d) 2 0 = TangleB.Curve.zigzag a d 0 := by
    rw [TangleB.Curve.zigzag_zero]; simp [TangleB.Curve.slant]
  have e1 : TangleB.Curve.slant a (a + 2 * d) 2 1 = TangleB.Curve.zigzag a d 1 := by
    rw [TangleB.Curve.zigzag_one]; simp [TangleB.Curve.slant]
  refine fixedEndIsotopic_of_path ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
    ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
    (fun s _ => TangleB.Curve.directed up
      (TangleB.Curve.pushPath 0 (TangleB.Curve.slant a (a + 2 * d) 2) (TangleB.Curve.zigzag a d) s))
    rfl rfl (fun _ => ?_)
    (fun s hs _ t ht => TangleB.Curve.deriv_directed_pushPath_slant_zigzag_ne up a hd hs ht)
    (fun s hs _ _ t ht t' ht' e => ?_)
    (fun s hs _ t ht => ?_) (fun s hs _ => ?_) (fun s hs _ => ?_) (fun _ t ht => ?_)
    (fun _ t ht => ?_)
  · have hP := TangleB.Curve.pushPath_contDiff 0 (TangleB.Curve.slant_contDiff a (a + 2 * d) 2)
      (TangleB.Curve.zigzag_contDiff a d)
    cases up
    · exact hP.comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd))
    · exact hP
  · exact ⟨Subsingleton.elim _ _, TangleB.Curve.directed_injective up
      (TangleB.Curve.pushPath_slant_zigzag_injective a hd hs) e⟩
  · have hm := TangleB.Curve.directed_param_mem_Ioo up ht
    exact TangleB.Curve.pushPath_mem_box (by norm_num) hs ⟨hm.1.le, hm.2.le⟩
      (TangleB.Curve.slant_mem_box two_pos ha hb hm) (TangleB.Curve.zigzag_mem_box ha hb hm)
  · cases up
    · show TangleB.Curve.pushPath 0 _ _ s (1 - 0) = TangleB.Curve.slant a (a + 2 * d) 2 (1 - 0)
      rw [sub_zero]
      exact TangleB.Curve.pushPath_apply_one 0 e1 s
    · exact TangleB.Curve.pushPath_apply_zero 0 e0 s
  · cases up
    · show TangleB.Curve.pushPath 0 _ _ s (1 - 1) = TangleB.Curve.slant a (a + 2 * d) 2 (1 - 1)
      rw [sub_self]
      exact TangleB.Curve.pushPath_apply_zero 0 e0 s
    · exact TangleB.Curve.pushPath_apply_one 0 e1 s
  · rw [TangleB.Curve.pushPath_zero]
    rfl
  · rw [TangleB.Curve.pushPath_one]
    rfl


/-- Two straight strands with the same direction and the blackboard framing, in any two boxes,
are isotopic with free ends as framed tangles: after a rescaling of the box the two feet slide
along the bottom and top lines. -/
theorem slantStrand_freeEndIsotopic (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p q : ℝ)
    (hp : p ∈ Ioo 0 w) (hq : q ∈ Ioo 0 w) (w' h' : ℝ) (hw' : 0 < w') (hh' : 0 < h') (p' q' : ℝ)
    (hp' : p' ∈ Ioo 0 w') (hq' : q' ∈ Ioo 0 w') (up : Bool) :
    (slantStrand w h hw hh p q hp hq up).FreeEndIsotopic
      (slantStrand w' h' hw' hh' p' q' hp' hq' up) := by
  have hcw : 0 < w' / w := div_pos hw' hw
  have hch : 0 < h' / h := div_pos hh' hh
  have hf := TangleB.isIncrDiffeo_mul_left hcw
  have hg := TangleB.isIncrDiffeo_mul_left hch
  have hww : w' / w * w = w' := div_mul_cancel₀ w' hw.ne'
  have hhh : h' / h * h = h' := div_mul_cancel₀ h' hh.ne'
  have hmem : ∀ {x : ℝ}, x ∈ Ioo 0 w → w' / w * x ∈ Ioo 0 w' := fun {x} hx =>
    ⟨mul_pos hcw hx.1, by
      have := mul_lt_mul_of_pos_left hx.2 hcw
      rwa [hww] at this⟩
  have hρ0 : ∀ s, 0 ≤ Real.smoothTransition s := Real.smoothTransition.nonneg
  have hρ1 : ∀ s, Real.smoothTransition s ≤ 1 := Real.smoothTransition.le_one
  have hρ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hlerp : ∀ x y : ℝ, ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      (1 - Real.smoothTransition z.1) * x + Real.smoothTransition z.1 * y := fun x y => by
    have : ContDiff ℝ ∞ fun z : ℝ × ℝ => Real.smoothTransition z.1 := hρ.comp contDiff_fst
    fun_prop
  have hB := (isRescaling_rescale (slantStrand w h hw hh p q hp hq up) hf hg (mul_zero _)
    (mul_zero _)).isBlackboard ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
  refine ⟨(slantStrand w h hw hh p q hp hq up).rescale (fun x => w' / w * x) (fun z => h' / h * z)
    hf hg (mul_zero _) (mul_zero _), isRescaling_rescale _ _ _ _ _,
    fun s => slantStrand w' h' hw' hh'
      ((1 - Real.smoothTransition s) * (w' / w * p) + Real.smoothTransition s * p')
      ((1 - Real.smoothTransition s) * (w' / w * q) + Real.smoothTransition s * q')
      (TangleB.lerp_mem_Ioo (hmem hp) hp' (hρ0 s) (hρ1 s))
      (TangleB.lerp_mem_Ioo (hmem hq) hq' (hρ0 s) (hρ1 s)) up,
    ⟨TangleB.IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl) (fun _ => ?_)
      (fun j => j.elim0), fun _ => contDiff_const, fun j => j.elim0⟩,
    isReparam_of_eqOn hww hhh (fun _ t _ => ?_) (fun j => j.elim0)
      (fun i t ht => (hB.1 i t ht).symm) (fun j => j.elim0),
    isReparam_of_eqOn rfl rfl (fun _ t _ => ?_) (fun j => j.elim0) (fun _ _ _ => rfl)
      (fun j => j.elim0)⟩
  · cases up
    · exact TangleB.Curve.slant_contDiff_of (hlerp _ _) (hlerp _ _)
        (contDiff_const.sub contDiff_snd) h'
    · exact TangleB.Curve.slant_contDiff_of (hlerp _ _) (hlerp _ _) contDiff_snd h'
  · show TangleB.Curve.directed up (TangleB.Curve.slant _ _ h') t =
      (w' / w * (TangleB.Curve.directed up (TangleB.Curve.slant p q h) t).1,
        (TangleB.Curve.directed up (TangleB.Curve.slant p q h) t).2.1,
        h' / h * (TangleB.Curve.directed up (TangleB.Curve.slant p q h) t).2.2)
    simp only [TangleB.Curve.directed, TangleB.Curve.slant, Real.smoothTransition.zero, sub_zero,
      one_mul, zero_mul, add_zero, Prod.mk.injEq]
    refine ⟨by ring, trivial, ?_⟩
    rw [← mul_assoc, hhh]
  · show TangleB.Curve.directed up (TangleB.Curve.slant p' q' h') t =
      TangleB.Curve.directed up (TangleB.Curve.slant _ _ h') t
    simp only [Real.smoothTransition.one, sub_self, zero_mul, one_mul, zero_add]

/-- The vertical straight strand over the point `1/2` in the box of width `1` and height `1`,
with the blackboard framing, is the framed tangle of one parallel strand, up to a change of
parametrisation. -/
theorem slantStrand_isReparam_strands (up : Bool) {S : FramedTangleB 1 0} (hS : S.IsBlackboard)
    (hSt : S.toTangleB = TangleB.strands [!up]) :
    (slantStrand 1 1 one_pos one_pos (1 / 2) (1 / 2) TangleB.half_mem_Ioo_one
      TangleB.half_mem_Ioo_one up).IsReparam S := by
  refine isReparam_of_eqOn ?_ ?_ (fun i t _ => ?_) (fun j => j.elim0)
    (fun i t ht => hS.1 i t ht) (fun j => j.elim0)
  · show (1 : ℝ) = S.toTangleB.width
    rw [hSt]
    show (1 : ℝ) = max 1 ((1 : ℕ) : ℝ)
    norm_num
  · show (1 : ℝ) = S.toTangleB.height
    rw [hSt]
    rfl
  · have e : S.arc i t = (TangleB.strands [!up]).arc i t := by rw [← hSt]
    rw [e, Subsingleton.elim i 0]
    show TangleB.Curve.strand (1 / 2 + ((0 : ℕ) : ℝ)) 1 (!up) t =
      TangleB.Curve.directed up (TangleB.Curve.slant (1 / 2) (1 / 2) 1) t
    cases up <;> simp [TangleB.Curve.directed, TangleB.Curve.slant, TangleB.Curve.strand]

/-- The zigzag relations for framed tangles: a zigzag with the blackboard framing is isotopic
with free ends to one vertical strand with the same direction and the blackboard framing. -/
theorem zigzagStrand_freeEndIsotopic (w a d : ℝ) (ha : a ∈ Ioo 0 w) (hb : a + 2 * d ∈ Ioo 0 w)
    (hd : d ≠ 0) (up : Bool) {S : FramedTangleB 1 0} (hS : S.IsBlackboard)
    (hSt : S.toTangleB = TangleB.strands [!up]) :
    (zigzagStrand w a d ha hb hd up).FreeEndIsotopic S :=
  (slantStrand_fixedEndIsotopic_zigzagStrand w a d ha hb hd
    up).symm.isotopic.freeEndIsotopic.trans
    ((slantStrand_freeEndIsotopic w 2 (ha.1.trans ha.2) two_pos a (a + 2 * d) ha hb 1 1 one_pos
      one_pos (1 / 2) (1 / 2) TangleB.half_mem_Ioo_one TangleB.half_mem_Ioo_one up).trans
      (slantStrand_isReparam_strands up hS hSt).fixedEndIsotopic.isotopic.freeEndIsotopic)


/-- Framed tangles with the blackboard framing whose underlying tangles differ by a change of
parametrisation differ by the same change of parametrisation as framed tangles. -/
theorem isReparam_of_isBlackboard {a c : ℕ} {T T' : FramedTangleB a c} (hT : T.IsBlackboard)
    (hT' : T'.IsBlackboard) (h : T.toTangleB.IsReparam T'.toTangleB) : T.IsReparam T' := by
  obtain ⟨σ, τ, φ, ψ, hv⟩ := h
  refine ⟨σ, τ, φ, ψ, hv, fun i t ht => ?_, fun j t => ?_⟩
  · rw [hT'.1 (σ i) t ht,
      hT.1 i (φ i t) ((hv.arc_diffeo i).mem_Icc (hv.arc_zero i) (hv.arc_one i) ht)]
  · rw [hT'.2, hT.2]

/-- The zigzag relation `(max ⊗ id) · (id ⊗ min) = id` for framed tangles: a framed tangle with
the blackboard framing whose underlying tangle is a product of a cap with a vertical strand to
its right, on top of a vertical strand with a cup to its right, is isotopic with free ends to
one vertical strand with the blackboard framing. -/
theorem freeEndIsotopic_strands_of_isProduct_cap_cup (up : Bool) {a₁ c₁ a₂ c₂ : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} {U S : FramedTangleB 1 0} (hU : U.IsBlackboard)
    (hA : (TangleB.cap up).IsTensor (TangleB.strands [!up]) A)
    (hB : (TangleB.strands [!up]).IsTensor (TangleB.cup up) B) (hZ : A.IsProduct B U.toTangleB)
    (hS : S.IsBlackboard) (hSt : S.toTangleB = TangleB.strands [!up]) : U.FreeEndIsotopic S :=
  (isReparam_of_isBlackboard hU ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
    (TangleB.isReparam_iff_orientedCarrier_eq.2 (hZ.unique
      (TangleB.isProduct_zigzagRight up hA hB)))).fixedEndIsotopic.isotopic.freeEndIsotopic.trans
    (zigzagStrand_freeEndIsotopic 3 (1 / 2) 1 (mem_Ioo.2 ⟨by norm_num, by norm_num⟩)
      (mem_Ioo.2 ⟨by norm_num, by norm_num⟩) one_ne_zero up hS hSt)

/-- The zigzag relation `(id ⊗ max) · (min ⊗ id) = id` for framed tangles: a framed tangle with
the blackboard framing whose underlying tangle is a product of a vertical strand with a cap to
its right, on top of a cup with a vertical strand to its right, is isotopic with free ends to
one vertical strand with the blackboard framing. -/
theorem freeEndIsotopic_strands_of_isProduct_cup_cap (up : Bool) {a₁ c₁ a₂ c₂ : ℕ}
    {A : TangleB a₁ c₁} {B : TangleB a₂ c₂} {U S : FramedTangleB 1 0} (hU : U.IsBlackboard)
    (hA : (TangleB.strands [!up]).IsTensor (TangleB.cap (!up)) A)
    (hB : (TangleB.cup (!up)).IsTensor (TangleB.strands [!up]) B) (hZ : A.IsProduct B U.toTangleB)
    (hS : S.IsBlackboard) (hSt : S.toTangleB = TangleB.strands [!up]) : U.FreeEndIsotopic S :=
  (isReparam_of_isBlackboard hU ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
    (TangleB.isReparam_iff_orientedCarrier_eq.2 (hZ.unique
      (TangleB.isProduct_zigzagLeft up hA hB)))).fixedEndIsotopic.isotopic.freeEndIsotopic.trans
    (zigzagStrand_freeEndIsotopic 3 (5 / 2) (-1) (mem_Ioo.2 ⟨by norm_num, by norm_num⟩)
      (mem_Ioo.2 ⟨by norm_num, by norm_num⟩) (by norm_num) up hS hSt)

end FramedTangleB
