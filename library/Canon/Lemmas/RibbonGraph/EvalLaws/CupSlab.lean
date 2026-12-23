/-
The normal form of a cup with vertical legs in the bottom collar of a framed tangle, and the word
it reads as.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CupCurve
import Canon.Lemmas.RibbonGraph.TailIndep.LowWord

/-!
# A cup in the bottom collar

`FramedTangleB.IsLowCup T Lc Rc x₁ x₂ z₀ d H e` says how the framed tangle `T` looks below the
height `H`: it consists of vertical strands of the plane `y = 0`, over the positions of the two
lists `Lc` and `Rc`, and of the cup `FramedTangleB.cupCurve x₁ x₂ z₀ d` between them, whose legs
are the vertical lines over `x₁` and `x₂` and whose lowest point has the height `z₀`; the framing
is `(0, -1, 0)`.

The window below the height `H` of such a tangle reads as one slab, the cup between the strands
of `Lc` and the strands of `Rc` (`FramedTangleB.IsLowCup.isWordIn`): the levels below `z₀` meet
the vertical strands only, the level `z₀` carries the lowest point of the cup, and a level above
it meets the vertical strands and one point of each leg of the cup.
-/

open Set Autonomous.WordCat
open scoped ContDiff

namespace RibbonGraphB

variable {d w : ℝ}

/-- The cup reaches every height at finitely many times. -/
theorem finite_setOf_cupRise_eq (hd : 0 < d) (y : ℝ) : {θ : ℝ | cupRise d θ = y}.Finite := by
  have h1 : ({θ : ℝ | cupRise d θ = y} ∩ Iic 0).Subsingleton := by
    intro θ hθ θ' hθ'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := cupRise_lt_of_nonpos hd hlt hθ'.2
      rw [hθ.1, hθ'.1] at this
      exact lt_irrefl _ this
    · have := cupRise_lt_of_nonpos hd hlt hθ.2
      rw [hθ.1, hθ'.1] at this
      exact lt_irrefl _ this
  have h2 : ({θ : ℝ | cupRise d θ = y} ∩ Ici 0).Subsingleton := by
    intro θ hθ θ' hθ'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := cupRise_lt_of_nonneg hd hθ.2 hlt
      rw [hθ.1, hθ'.1] at this
      exact lt_irrefl _ this
    · have := cupRise_lt_of_nonneg hd hθ'.2 hlt
      rw [hθ.1, hθ'.1] at this
      exact lt_irrefl _ this
  refine (h1.finite.union h2.finite).subset fun θ hθ => ?_
  rcases le_total θ 0 with h | h
  · exact Or.inl ⟨hθ, h⟩
  · exact Or.inr ⟨hθ, h⟩

/-- The cup does not meet itself: a position and a height are reached at one time only. -/
theorem eq_of_cupShift_eq_of_cupRise_eq (hd : 0 < d) (hw : d ≤ w) {θ θ' : ℝ}
    (hx : cupShift d w θ = cupShift d w θ') (hz : cupRise d θ = cupRise d θ') : θ = θ' := by
  by_contra hne
  have key : ∀ t t' : ℝ, t < t' → cupShift d w t = cupShift d w t' →
      cupRise d t = cupRise d t' → False := by
    intro t t' hlt hx hz
    rcases le_or_gt t' 0 with h0 | h0
    · exact absurd (cupRise_lt_of_nonpos hd hlt h0) (by rw [hz]; exact lt_irrefl _)
    · rcases lt_or_ge t 0 with h1 | h1
      · linarith [cupShift_neg hd hw h1, cupShift_pos hd hw h0]
      · exact absurd (cupRise_lt_of_nonneg hd h1 hlt) (by rw [hz]; exact lt_irrefl _)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key θ θ' hlt hx hz
  · exact key θ' θ hlt hx.symm hz.symm

end RibbonGraphB

namespace FramedTangleB

open TangleB RibbonGraphB

variable {a c : ℕ}

/-- The cup between the vertical lines over `x₁` and `x₂` of the plane `y = 0`, with its lowest
point at the height `z₀`. -/
noncomputable def cupCurve (x₁ x₂ z₀ d θ : ℝ) : ℝ × ℝ × ℝ :=
  ((x₁ + x₂) / 2 + cupShift d ((x₂ - x₁) / 2) θ, 0, z₀ + cupRise d θ)

section Curve

variable {x₁ x₂ z₀ d : ℝ}

/-- The first coordinate of the cup between the lines over `x₁` and `x₂`: the middle of the two
lines, moved by `cupShift d ((x₂ - x₁) / 2) θ`. -/
@[simp] theorem cupCurve_fst (θ : ℝ) :
    (cupCurve x₁ x₂ z₀ d θ).1 = (x₁ + x₂) / 2 + cupShift d ((x₂ - x₁) / 2) θ := rfl

/-- The velocity of the cup. -/
theorem deriv_cupCurve (θ : ℝ) :
    deriv (cupCurve x₁ x₂ z₀ d) θ =
      (deriv (cupShift d ((x₂ - x₁) / 2)) θ, 0, deriv (cupRise d) θ) := by
  have h1 : HasDerivAt (cupShift d ((x₂ - x₁) / 2)) (deriv (cupShift d ((x₂ - x₁) / 2)) θ) θ :=
    ((contDiff_cupShift d _).differentiable (by simp) θ).hasDerivAt
  have h2 : HasDerivAt (cupRise d) (deriv (cupRise d) θ) θ :=
    ((contDiff_cupRise d).differentiable (by simp) θ).hasDerivAt
  exact ((h1.const_add ((x₁ + x₂) / 2)).prodMk
    ((hasDerivAt_const θ (0 : ℝ)).prodMk (h2.const_add z₀))).deriv

/-- The lowest point of the cup. -/
theorem cupCurve_zero : cupCurve x₁ x₂ z₀ d 0 = ((x₁ + x₂) / 2, 0, z₀) := by
  simp [cupCurve]

/-- At its lowest point the cup is horizontal, with unit speed. -/
theorem deriv_cupCurve_zero (hd : 0 < d) : deriv (cupCurve x₁ x₂ z₀ d) 0 = (1, 0, 0) := by
  rw [deriv_cupCurve, (hasDerivAt_cupShift hd _ (by simpa using half_pos hd)).deriv,
    deriv_cupRise_zero hd]

end Curve

/-- `T.IsLowCup Lc Rc x₁ x₂ z₀ d H e`: the framed tangle `T` has a cup with vertical legs in its
bottom collar. Below the height `H` the oriented image of `T` consists of

* the vertical strands of the plane `y = 0` over the positions of the lists `Lc` and `Rc`, each
  directed downwards exactly when its entry has the second component `true`;
* the cup `cupCurve x₁ x₂ z₀ d` at the times `|θ| ≤ H - z₀`, run in the direction of the sign
  `e` of the `x`-axis;

and the framing of `T` is `(0, -1, 0)` there. The positions increase along the two lists; those
of `Lc` lie on the left of `x₁` and those of `Rc` on the right of `x₂`. The cup turns within the
distance `d` of its lowest point, which has the height `z₀`. -/
structure IsLowCup (T : FramedTangleB a c) (Lc Rc : List (ℝ × Bool)) (x₁ x₂ z₀ d H e : ℝ) :
    Prop where
  d_pos : 0 < d
  d_le : d ≤ (x₂ - x₁) / 2
  z₀_pos : 0 < z₀
  lt_top : z₀ + d < H
  top_lt : H < T.height
  dir : e = 1 ∨ e = -1
  sorted : (Lc ++ Rc).Pairwise fun q q' => q.1 < q'.1
  left_lt : ∀ q ∈ Lc, q.1 < x₁
  right_gt : ∀ q ∈ Rc, x₂ < q.1
  mem_iff : ∀ p v : ℝ × ℝ × ℝ, p.2.2 ≤ H →
    ((p, v) ∈ T.toTangleB.orientedCarrier ↔
      (∃ q ∈ Lc ++ Rc, p.1 = q.1 ∧ p.2.1 = 0 ∧ 0 ≤ p.2.2 ∧ v.1 = 0 ∧ v.2.1 = 0 ∧
        if q.2 then v.2.2 < 0 else 0 < v.2.2) ∨
      ∃ θ : ℝ, |θ| ≤ H - z₀ ∧ ∃ k : ℝ, 0 < k ∧
        p = cupCurve x₁ x₂ z₀ d θ ∧ v = k • e • deriv (cupCurve x₁ x₂ z₀ d) θ)
  flat : ∀ q ∈ T.framing, q.1.2.2 ≤ H → q.2 = (0, -1, 0)

variable {T : FramedTangleB a c} {Lc Rc : List (ℝ × Bool)} {x₁ x₂ z₀ d H e : ℝ}

namespace IsLowCup

/-- The points of the cup lie below the height `H`. -/
theorem cup_le (h : T.IsLowCup Lc Rc x₁ x₂ z₀ d H e) {θ : ℝ} (hθ : |θ| ≤ H - z₀) :
    z₀ + cupRise d θ ≤ H := by
  linarith [cupRise_le_abs h.d_pos θ]

/-- The vertical strands of the collar belong to the tangle. -/
theorem collar_mem (h : T.IsLowCup Lc Rc x₁ x₂ z₀ d H e) {q : ℝ × Bool} (hq : q ∈ Lc ++ Rc)
    {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ H) :
    ((q.1, (0 : ℝ), z), ((0 : ℝ), (0 : ℝ), if q.2 then (-1 : ℝ) else 1)) ∈
      T.toTangleB.orientedCarrier := by
  refine (h.mem_iff _ _ hz).2 (Or.inl ⟨q, hq, rfl, rfl, hz0, rfl, rfl, ?_⟩)
  cases q.2 <;> simp

/-- The cup belongs to the tangle. -/
theorem cup_mem (h : T.IsLowCup Lc Rc x₁ x₂ z₀ d H e) {θ : ℝ} (hθ : |θ| ≤ H - z₀) :
    (cupCurve x₁ x₂ z₀ d θ, e • deriv (cupCurve x₁ x₂ z₀ d) θ) ∈ T.toTangleB.orientedCarrier :=
  (h.mem_iff _ _ (h.cup_le hθ)).2 (Or.inr ⟨θ, hθ, 1, one_pos, rfl, (one_smul _ _).symm⟩)

/-- The strands of the collar lie on the left of the left leg of the cup or on the right of its
right leg. -/
theorem collar_pos (h : T.IsLowCup Lc Rc x₁ x₂ z₀ d H e) {q : ℝ × Bool} (hq : q ∈ Lc ++ Rc) :
    (q ∈ Lc ∧ q.1 < x₁) ∨ (q ∈ Rc ∧ x₂ < q.1) := by
  rcases List.mem_append.1 hq with hq | hq
  · exact Or.inl ⟨hq, h.left_lt q hq⟩
  · exact Or.inr ⟨hq, h.right_gt q hq⟩

/-- The cup lies between its two legs. -/
theorem cup_fst_mem (h : T.IsLowCup Lc Rc x₁ x₂ z₀ d H e) (θ : ℝ) :
    (cupCurve x₁ x₂ z₀ d θ).1 ∈ Icc x₁ x₂ := by
  have h1 := le_cupShift h.d_pos h.d_le θ
  have h2 := cupShift_le h.d_pos h.d_le θ
  rw [cupCurve_fst]
  exact ⟨by linarith, by linarith⟩

/-- The strands of the collar have pairwise different positions. -/
theorem collar_inj (h : T.IsLowCup Lc Rc x₁ x₂ z₀ d H e) {q q' : ℝ × Bool}
    (hq : q ∈ Lc ++ Rc) (hq' : q' ∈ Lc ++ Rc) (hx : q.1 = q'.1) : q = q' := by
  by_contra hne
  have : Std.Symm fun a b : ℝ × Bool => a.1 ≠ b.1 := ⟨fun _ _ h => h.symm⟩
  have h2 : (Lc ++ Rc).Pairwise fun a b : ℝ × Bool => a.1 ≠ b.1 := h.sorted.imp fun h => h.ne
  exact h2.forall hq hq' hne hx

/-- The points of the strands of the collar, with their velocities: vertical, and directed
downwards exactly for the strands of the sign `true`. -/
theorem lineJet_spec (h : T.IsLowCup Lc Rc x₁ x₂ z₀ d H e) {q : ℝ × Bool} (hq : q ∈ Lc ++ Rc)
    {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ H) :
    T.lineJet z q ∈ T.toTangleB.jets ∧ (T.lineJet z q).2.2.2 ≠ 0 ∧
      (q.2 = true ↔ (T.lineJet z q).2.2.2 < 0) := by
  obtain ⟨h1, k, hk, h2⟩ := T.toTangleB.jetAt_of_mem_orientedCarrier (h.collar_mem hq hz0 hz)
  refine ⟨h1, ?_, ?_⟩
  · rw [lineJet, h2]
    cases q.2 <;> simp [hk.ne']
  · rw [lineJet, h2]
    cases q.2 <;> simp [hk, hk.le]

/-- The points of the cup, with their velocities. -/
theorem cupJet_spec (h : T.IsLowCup Lc Rc x₁ x₂ z₀ d H e) {θ : ℝ} (hθ : |θ| ≤ H - z₀) :
    T.toTangleB.jetAt (cupCurve x₁ x₂ z₀ d θ) ∈ T.toTangleB.jets ∧
      ∃ k : ℝ, 0 < k ∧ (T.toTangleB.jetAt (cupCurve x₁ x₂ z₀ d θ)).2.2.2 =
        k * e * deriv (cupRise d) θ := by
  obtain ⟨h1, k, hk, h2⟩ := T.toTangleB.jetAt_of_mem_orientedCarrier (h.cup_mem hθ)
  refine ⟨h1, k, hk, ?_⟩
  rw [h2, deriv_cupCurve]
  simp [mul_assoc]

/-- Below the height `H` every point of the tangle lies on a strand of the collar or on the
cup. -/
theorem jets_cases (h : T.IsLowCup Lc Rc x₁ x₂ z₀ d H e)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.toTangleB.jets) (hz : j.1.2.2 ≤ H) :
    (∃ q ∈ Lc ++ Rc, j = T.lineJet j.1.2.2 q) ∨
      ∃ θ : ℝ, |θ| ≤ H - z₀ ∧ j = T.toTangleB.jetAt (cupCurve x₁ x₂ z₀ d θ) := by
  have hoc : (j.1, j.2) ∈ T.toTangleB.orientedCarrier := T.toTangleB.jets_subset_orientedCarrier hj
  have e1 := T.toTangleB.eq_jetAt hj
  rcases (h.mem_iff j.1 j.2 hz).1 hoc with ⟨q, hq, hx, hy, -, -⟩ | ⟨θ, hθ, k, hk, hp, -⟩
  · refine Or.inl ⟨q, hq, ?_⟩
    have e2 : j.1 = (q.1, 0, j.1.2.2) := Prod.ext hx (Prod.ext hy rfl)
    rw [lineJet, ← e2]
    exact e1
  · refine Or.inr ⟨θ, hθ, ?_⟩
    rw [← hp]
    exact e1

/-- The points of the strands of the collar are points of their levels. -/
theorem lineJet_mem_levelJets (h : T.IsLowCup Lc Rc x₁ x₂ z₀ d H e) {q : ℝ × Bool}
    (hq : q ∈ Lc ++ Rc) {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ H) :
    T.lineJet z q ∈ T.toTangleB.levelJets 0 T.width z := by
  have h1 := (h.lineJet_spec hq hz0 hz).1
  exact ⟨h1, rfl, (T.toTangleB.fst_mem_Ioo_of_mem_jets h1).1,
    (T.toTangleB.fst_mem_Ioo_of_mem_jets h1).2⟩

/-- The directions of the points of strands of the collar are the signs of the strands. -/
theorem jetSigns_lineJet (h : T.IsLowCup Lc Rc x₁ x₂ z₀ d H e) {z : ℝ} (hz0 : 0 ≤ z)
    (hz : z ≤ H) {l : List (ℝ × Bool)} (hl : ∀ q ∈ l, q ∈ Lc ++ Rc) :
    jetSigns (l.map (T.lineJet z)) = l.map Prod.snd := by
  unfold jetSigns
  rw [List.map_map]
  refine List.map_congr_left fun q hq => ?_
  have h1 := (h.lineJet_spec (hl q hq) hz0 hz).2.2
  simp only [Function.comp]
  cases hq2 : q.2 <;> simp_all

/-- The levels below the lowest point of the cup are regular. -/
theorem exists_isLevelWord_of_lt (h : T.IsLowCup Lc Rc x₁ x₂ z₀ d H e) {z : ℝ} (hz0 : 0 ≤ z)
    (hz : z < z₀) : ∃ l, T.toTangleB.IsLevelWord 0 T.width z l := by
  have hd := h.d_pos
  have hz' : z ≤ H := by linarith [h.lt_top]
  have key : ∀ j ∈ T.toTangleB.levelJets 0 T.width z, ∃ q ∈ Lc ++ Rc, j = T.lineJet z q := by
    rintro j ⟨hj, hjz, -, -⟩
    rcases h.jets_cases hj (hjz ▸ hz') with ⟨q, hq, e1⟩ | ⟨θ, -, e1⟩
    · exact ⟨q, hq, hjz ▸ e1⟩
    · have e2 : z₀ + cupRise d θ = z := by
        rw [← hjz, e1]
        rfl
      linarith [cupRise_nonneg hd θ]
  refine exists_isLevelWord_of_finite (T.toTangleB.isClearLevel_zero_width _) ?_ ?_ ?_
  · refine (List.finite_toSet ((Lc ++ Rc).map (T.lineJet z))).subset fun j hj => ?_
    obtain ⟨q, hq, rfl⟩ := key j hj
    exact List.mem_map.2 ⟨q, hq, rfl⟩
  · intro j hj
    obtain ⟨q, hq, rfl⟩ := key j hj
    exact (h.lineJet_spec hq hz0 hz').2.1
  · intro j hj j' hj' hx
    obtain ⟨q, hq, rfl⟩ := key j hj
    obtain ⟨q', hq', rfl⟩ := key j' hj'
    rw [h.collar_inj hq hq' hx]

/-- The levels above the lowest point of the cup are regular: they meet the strands of the collar
and the two legs of the cup. -/
theorem exists_isLevelWord_of_gt (h : T.IsLowCup Lc Rc x₁ x₂ z₀ d H e) {z : ℝ} (hz : z₀ < z)
    (hzH : z ≤ H) : ∃ l, T.toTangleB.IsLevelWord 0 T.width z l := by
  have hd := h.d_pos
  have hz0 : 0 ≤ z := by linarith [h.z₀_pos]
  have key : ∀ j ∈ T.toTangleB.levelJets 0 T.width z,
      (∃ q ∈ Lc ++ Rc, j = T.lineJet z q) ∨
        ∃ θ : ℝ, |θ| ≤ H - z₀ ∧ cupRise d θ = z - z₀ ∧ θ ≠ 0 ∧
          j = T.toTangleB.jetAt (cupCurve x₁ x₂ z₀ d θ) := by
    rintro j ⟨hj, hjz, -, -⟩
    rcases h.jets_cases hj (hjz ▸ hzH) with ⟨q, hq, e1⟩ | ⟨θ, hθ, e1⟩
    · exact Or.inl ⟨q, hq, hjz ▸ e1⟩
    · have e2 : z₀ + cupRise d θ = z := by
        rw [← hjz, e1]
        rfl
      refine Or.inr ⟨θ, hθ, by linarith, ?_, e1⟩
      rintro rfl
      rw [cupRise_zero] at e2
      linarith
  refine exists_isLevelWord_of_finite (T.toTangleB.isClearLevel_zero_width _) ?_ ?_ ?_
  · refine ((List.finite_toSet ((Lc ++ Rc).map (T.lineJet z))).union
      ((finite_setOf_cupRise_eq hd (z - z₀)).image
        fun θ => T.toTangleB.jetAt (cupCurve x₁ x₂ z₀ d θ))).subset fun j hj => ?_
    rcases key j hj with ⟨q, hq, rfl⟩ | ⟨θ, -, hθ, -, rfl⟩
    · exact Or.inl (List.mem_map.2 ⟨q, hq, rfl⟩)
    · exact Or.inr ⟨θ, hθ, rfl⟩
  · intro j hj
    rcases key j hj with ⟨q, hq, rfl⟩ | ⟨θ, hθ, -, hθ0, rfl⟩
    · exact (h.lineJet_spec hq hz0 hzH).2.1
    · obtain ⟨-, k, hk, e1⟩ := h.cupJet_spec hθ
      rw [e1]
      have hke : k * e ≠ 0 := by
        rcases h.dir with rfl | rfl <;> simp [hk.ne']
      refine mul_ne_zero hke ?_
      rcases lt_or_gt_of_ne hθ0 with h0 | h0
      · exact (deriv_cupRise_neg hd h0).ne
      · exact (deriv_cupRise_pos hd h0).ne'
  · intro j hj j' hj' hx
    rcases key j hj with ⟨q, hq, rfl⟩ | ⟨θ, -, hθ, -, rfl⟩ <;>
      rcases key j' hj' with ⟨q', hq', rfl⟩ | ⟨θ', -, hθ', -, rfl⟩
    · rw [h.collar_inj hq hq' hx]
    · have hx' : q.1 = (cupCurve x₁ x₂ z₀ d θ').1 := hx
      have h1 := h.cup_fst_mem θ'
      rcases h.collar_pos hq with ⟨-, h2⟩ | ⟨-, h2⟩
      · linarith [h1.1]
      · linarith [h1.2]
    · have hx' : (cupCurve x₁ x₂ z₀ d θ).1 = q'.1 := hx
      have h1 := h.cup_fst_mem θ
      rcases h.collar_pos hq' with ⟨-, h2⟩ | ⟨-, h2⟩
      · linarith [h1.1]
      · linarith [h1.2]
    · have hx' : (cupCurve x₁ x₂ z₀ d θ).1 = (cupCurve x₁ x₂ z₀ d θ').1 := hx
      rw [cupCurve_fst, cupCurve_fst, add_right_inj] at hx'
      rw [eq_of_cupShift_eq_of_cupRise_eq hd h.d_le hx' (hθ.trans hθ'.symm)]

/-- The points of the level of the lowest point of the cup. -/
theorem level_cases_cup (h : T.IsLowCup Lc Rc x₁ x₂ z₀ d H e)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.toTangleB.jets) (hz : j.1.2.2 = z₀) :
    (∃ q ∈ Lc ++ Rc, j = T.lineJet z₀ q) ∨
      j = T.toTangleB.jetAt (cupCurve x₁ x₂ z₀ d 0) := by
  have hd := h.d_pos
  rcases h.jets_cases hj (by linarith [h.lt_top]) with ⟨q, hq, e1⟩ | ⟨θ, -, e1⟩
  · exact Or.inl ⟨q, hq, hz ▸ e1⟩
  · right
    have e2 : j.1.2.2 = z₀ + cupRise d θ := by
      rw [e1]
      rfl
    have e3 : θ = 0 := by
      by_contra hne
      linarith [cupRise_pos hd hne]
    rw [e1, e3]

/-- The level of the lowest point of the cup reads as a cup between the strands on its left and
the strands on its right. -/
theorem isLayerAt_cup (h : T.IsLowCup Lc Rc x₁ x₂ z₀ d H e) :
    T.toTangleB.IsLayerAt 0 T.width z₀
      ⟨Lc.map Prod.snd, Gen.cup (S := RibbonCat.sig) (decide (0 < e)), Rc.map Prod.snd⟩ := by
  have hd := h.d_pos
  have hdw := h.d_le
  have hz0 : (0 : ℝ) ≤ z₀ := h.z₀_pos.le
  have hz : z₀ ≤ H := by linarith [h.lt_top]
  have h0 : |(0 : ℝ)| ≤ H - z₀ := by
    rw [abs_zero]
    linarith
  obtain ⟨hm1, -⟩ := h.cupJet_spec h0
  have hbox := T.toTangleB.fst_mem_Ioo_of_mem_jets hm1
  rw [jetAt_fst, cupCurve_zero] at hbox
  have hs := h.sorted
  rw [List.pairwise_append] at hs
  obtain ⟨hLc, hRc, -⟩ := hs
  have hmemL : ∀ q ∈ Lc, q ∈ Lc ++ Rc := fun q hq => List.mem_append_left _ hq
  have hmemR : ∀ q ∈ Rc, q ∈ Lc ++ Rc := fun q hq => List.mem_append_right _ hq
  refine ⟨T.toTangleB.isClearLevel_zero_width _, (x₁ + x₂) / 2, hbox.1, hbox.2, ?_, ?_, ?_⟩
  · -- the cup
    show T.toTangleB.IsTurn ((x₁ + x₂) / 2, z₀) false (decide (0 < e))
    have hV : ContDiff ℝ ∞ fun x : ℝ => z₀ + cupRise d (x - (x₁ + x₂) / 2) :=
      contDiff_const.add ((contDiff_cupRise d).comp (contDiff_id.sub contDiff_const))
    have e0 : z₀ + cupRise d ((x₁ + x₂) / 2 - (x₁ + x₂) / 2) = z₀ := by
      rw [sub_self, cupRise_zero, add_zero]
    have hε : 0 < min (d / 2) (H - z₀) := lt_min (by positivity) (by linarith [h.lt_top])
    have hcrit : deriv (fun x : ℝ => z₀ + cupRise d (x - (x₁ + x₂) / 2)) ((x₁ + x₂) / 2) = 0 := by
      rw [deriv_const_add, deriv_comp_sub_const, sub_self, deriv_cupRise_zero hd]
    have hmem : (((x₁ + x₂) / 2, (fun _ : ℝ => (0 : ℝ)) ((x₁ + x₂) / 2),
        z₀ + cupRise d ((x₁ + x₂) / 2 - (x₁ + x₂) / 2)),
        e • ((1 : ℝ), deriv (fun _ : ℝ => (0 : ℝ)) ((x₁ + x₂) / 2),
          deriv (fun x : ℝ => z₀ + cupRise d (x - (x₁ + x₂) / 2)) ((x₁ + x₂) / 2))) ∈
        T.toTangleB.orientedCarrier := by
      have h1 := h.cup_mem h0
      rw [cupCurve_zero, deriv_cupCurve_zero hd] at h1
      rw [e0, hcrit, deriv_const]
      exact h1
    have hgraph : ∀ p ∈ T.toTangleB.carrier,
        |p.1 - (x₁ + x₂) / 2| < min (d / 2) (H - z₀) →
        |p.2.2 - (z₀ + cupRise d ((x₁ + x₂) / 2 - (x₁ + x₂) / 2))| < min (d / 2) (H - z₀) →
        p = (p.1, (fun _ : ℝ => (0 : ℝ)) p.1, z₀ + cupRise d (p.1 - (x₁ + x₂) / 2)) := by
      intro p hp h1 h2
      rw [← T.toTangleB.image_fst_orientedCarrier] at hp
      obtain ⟨⟨p', v⟩, hpv, rfl⟩ := hp
      have h3 := abs_lt.1 (lt_of_lt_of_le h1 (min_le_left _ _))
      have hz' : p'.2.2 ≤ H := by
        rw [e0] at h2
        have h4 := (abs_lt.1 h2).2
        have h5 := min_le_right (d / 2) (H - z₀)
        linarith
      rcases (h.mem_iff p' v hz').1 hpv with ⟨q, hq, hx, -⟩ | ⟨θ, -, -, -, rfl, -⟩
      · exfalso
        have hx' : p'.1 = q.1 := hx
        rw [hx'] at h3
        rcases h.collar_pos hq with ⟨-, h4⟩ | ⟨-, h4⟩ <;> linarith [h3.1, h3.2]
      · have h4 : |θ| ≤ d / 2 := by
          have hmono := monotone_cupShift hd hdw
          have e1 : cupShift d ((x₂ - x₁) / 2) (d / 2) = d / 2 :=
            cupShift_of_abs_le hd (by rw [abs_of_pos (half_pos hd)])
          have e2 : cupShift d ((x₂ - x₁) / 2) (-(d / 2)) = -(d / 2) :=
            cupShift_of_abs_le hd (by rw [abs_neg, abs_of_pos (half_pos hd)])
          simp only [cupCurve_fst, add_sub_cancel_left] at h3
          rw [abs_le]
          constructor
          · by_contra hlt
            have := hmono (not_le.1 hlt).le
            linarith [h3.1]
          · by_contra hlt
            have := hmono (not_le.1 hlt).le
            linarith [h3.2]
        have e3 : cupShift d ((x₂ - x₁) / 2) θ = θ := cupShift_of_abs_le hd h4
        simp only [cupCurve, e3, add_sub_cancel_left]
    have hmin : 0 < iteratedDeriv 2 (fun x : ℝ => z₀ + cupRise d (x - (x₁ + x₂) / 2))
        ((x₁ + x₂) / 2) := by
      rw [iteratedDeriv_const_add (by norm_num)]
      have h1 := congrFun (iteratedDeriv_comp_sub_const 2 (cupRise d) ((x₁ + x₂) / 2))
        ((x₁ + x₂) / 2)
      rw [h1, sub_self]
      exact iteratedDeriv_two_cupRise_zero_pos hd
    have key := isTurn_of_graph (S := T.toTangleB) (Y := fun _ : ℝ => (0 : ℝ))
      (V := fun x : ℝ => z₀ + cupRise d (x - (x₁ + x₂) / 2)) hV (x₁ := (x₁ + x₂) / 2) (e := e) hε
      hmem hgraph hcrit hmin
      (by
        show 0 < z₀ + cupRise d ((x₁ + x₂) / 2 - (x₁ + x₂) / 2)
        rw [e0]
        exact h.z₀_pos)
      (by
        show z₀ + cupRise d ((x₁ + x₂) / 2 - (x₁ + x₂) / 2) < T.height
        rw [e0]
        linarith [h.lt_top, h.top_lt])
    rw [e0] at key
    exact key
  · -- the strands on the left
    refine ⟨Lc.map (T.lineJet z₀), fun j => ⟨fun hj => ?_, fun hj => ?_⟩, ?_, ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
      obtain ⟨h1, h2, h3, -⟩ := h.lineJet_mem_levelJets (hmemL q hq) hz0 hz
      exact ⟨h1, h2, h3, by
        show q.1 < (x₁ + x₂) / 2
        linarith [h.left_lt q hq]⟩
    · obtain ⟨hj, hjz, -, hx1⟩ := hj
      rcases h.level_cases_cup hj hjz with ⟨q, hq, rfl⟩ | rfl
      · have hx1' : q.1 < (x₁ + x₂) / 2 := hx1
        rcases h.collar_pos hq with ⟨hq1, -⟩ | ⟨-, h1⟩
        · exact List.mem_map.2 ⟨q, hq1, rfl⟩
        · linarith
      · rw [jetAt_fst, cupCurve_zero] at hx1
        exact absurd hx1 (lt_irrefl _)
    · exact List.pairwise_map.2 hLc
    · intro j hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
      exact (h.lineJet_spec (hmemL q hq) hz0 hz).2.1
    · exact (h.jetSigns_lineJet hz0 hz hmemL).symm
  · -- the strands on the right
    refine ⟨Rc.map (T.lineJet z₀), fun j => ⟨fun hj => ?_, fun hj => ?_⟩, ?_, ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
      obtain ⟨h1, h2, -, h4⟩ := h.lineJet_mem_levelJets (hmemR q hq) hz0 hz
      refine ⟨h1, h2, ?_, h4⟩
      show (x₁ + x₂) / 2 < q.1
      linarith [h.right_gt q hq]
    · obtain ⟨hj, hjz, hx0, -⟩ := hj
      rcases h.level_cases_cup hj hjz with ⟨q, hq, rfl⟩ | rfl
      · have hx0' : (x₁ + x₂) / 2 < q.1 := hx0
        rcases h.collar_pos hq with ⟨-, h1⟩ | ⟨hq1, -⟩
        · linarith
        · exact List.mem_map.2 ⟨q, hq1, rfl⟩
      · rw [jetAt_fst, cupCurve_zero] at hx0
        exact absurd hx0 (lt_irrefl _)
    · exact List.pairwise_map.2 hRc
    · intro j hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
      exact (h.lineJet_spec (hmemR q hq) hz0 hz).2.1
    · exact (h.jetSigns_lineJet hz0 hz hmemR).symm

/-- **The word of a cup in the bottom collar.** Below the height `H` a framed tangle with a cup
with vertical legs in its bottom collar reads as one slab: the cup between the strands on its
left and the strands on its right. -/
theorem isWordIn (h : T.IsLowCup Lc Rc x₁ x₂ z₀ d H e) :
    T.toTangleB.IsWordIn 0 T.width 0 H []
      [⟨Lc.map Prod.snd, Gen.cup (S := RibbonCat.sig) (decide (0 < e)), Rc.map Prod.snd⟩] := by
  refine isWordIn_of_forall₂_isLayerAt (zs := [z₀]) (List.pairwise_singleton _ _) ?_ ?_ ?_
  · intro z hz
    rw [List.mem_singleton] at hz
    rw [hz]
    exact ⟨h.z₀_pos, by linarith [h.lt_top, h.d_pos]⟩
  · exact List.Forall₂.cons h.isLayerAt_cup List.Forall₂.nil
  · intro z hz hnot
    rcases lt_trichotomy z z₀ with hlt | rfl | hgt
    · exact h.exists_isLevelWord_of_lt hz.1 hlt
    · exact absurd (List.mem_singleton_self _) hnot
    · exact h.exists_isLevelWord_of_gt hgt hz.2

end IsLowCup

end FramedTangleB
