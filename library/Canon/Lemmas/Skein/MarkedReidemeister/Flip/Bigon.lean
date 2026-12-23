/-
Second moves between grafts into a vertex frame.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Basic
import Canon.Lemmas.Skein.MarkedReidemeister.Flip.Graft

/-!
# Second moves between grafts

Two grafts into the same vertex frame of a marked diagram differ by a second move when the two
profiles agree outside an interval, the graph of one of them does not meet the diagonal over
this interval, the graph of the other meets it there in exactly two points, and a round disc of
radius `5 / 2` inside the window meets both graphs exactly over the interval.  The disc chart of
the move is the chart of the frame followed by an affine map, which may reverse the orientation,
so that the grafted branch is the upper one at both new vertices.

## Main definitions and results

* `Diagram.discScale`, `Diagram.MarkedDiagram.frameDiscChart`: the disc chart of a round disc of
  radius `5 / 2` in the coordinates of a chart.
* `Diagram.IsDiscFor`: a round disc in the window which meets the graph of a function and the
  diagonal over given intervals.
* `Diagram.MarkedDiagram.IsVertexFrame.exists_addsBigon_graft`: the second move between two
  grafts.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Diagram

/-- The linear automorphism `(x, y) ↦ (2 / 5 * x, 2 / 5 * (η * y))` of the plane, for `η = ± 1`:
the homothety of ratio `2 / 5`, followed by the reflection in the first axis if `η = -1`. -/
def discScale (η : ℝ) (hη : η * η = 1) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => !₂[2 / 5 * y 0, 2 / 5 * (η * y 1)]
      invFun := fun z => !₂[5 / 2 * z 0, 5 / 2 * (η * z 1)]
      map_add' := fun x y => by
        ext k
        fin_cases k
        · simp
          ring
        · simp
          ring
      map_smul' := fun c x => by
        ext k
        fin_cases k
        · simp
          ring
        · simp
          ring
      left_inv := fun y => by
        ext k
        fin_cases k
        · simp
          ring
        · simp
          linear_combination (y 1) * hη
      right_inv := fun z => by
        ext k
        fin_cases k
        · simp
          ring
        · simp
          linear_combination (z 1) * hη }

/-- The formula for `Diagram.discScale`. -/
theorem discScale_apply (η : ℝ) (hη : η * η = 1) (y : EuclideanSpace ℝ (Fin 2)) :
    discScale η hη y = !₂[2 / 5 * y 0, 2 / 5 * (η * y 1)] := rfl

/-- The formula for the inverse of `Diagram.discScale`. -/
theorem discScale_symm_apply (η : ℝ) (hη : η * η = 1) (z : EuclideanSpace ℝ (Fin 2)) :
    (discScale η hη).symm z = !₂[5 / 2 * z 0, 5 / 2 * (η * z 1)] := rfl

/-- The affine homeomorphism `y ↦ L (y - c)` of the plane. -/
def discMap (c : EuclideanSpace ℝ (Fin 2))
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun y := L (y - c)
  invFun z := L.symm z + c
  left_inv y := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A point of the plane lies in the closed unit disc exactly if the sum of the squares of its
coordinates is at most one. -/
theorem mem_closedBall_zero_one_iff (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ z 0 ^ 2 + z 1 ^ 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg z), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]

/-- The closed disc of radius `5 / 2` around the point `(c₀, c₁)` lies in the window, meets the
graph of the function `G` exactly over the interval `[α₁, α₂]` and meets the diagonal exactly
over the interval `[β₁, β₂]`. -/
structure IsDiscFor (G : ℝ → ℝ) (c₀ c₁ α₁ α₂ β₁ β₂ : ℝ) : Prop where
  /-- The disc lies in the window. -/
  subset : ∀ x y : ℝ, (x - c₀) ^ 2 + (y - c₁) ^ 2 ≤ 25 / 4 → |x| < 6 ∧ |y| < 6
  /-- The first interval lies in the window. -/
  lt_fst : -6 < α₁
  /-- The first interval lies in the window. -/
  fst_lt : α₂ < 6
  /-- The second interval lies in the window. -/
  lt_snd : -6 < β₁
  /-- The second interval lies in the window. -/
  snd_lt : β₂ < 6
  /-- The disc meets the graph over the first interval. -/
  graph : ∀ X : ℝ, |X| < 6 → ((X - c₀) ^ 2 + (G X - c₁) ^ 2 ≤ 25 / 4 ↔ X ∈ Icc α₁ α₂)
  /-- The disc meets the diagonal over the second interval. -/
  diagonal : ∀ T : ℝ, |T| < 6 → ((T - c₀) ^ 2 + (T - c₁) ^ 2 ≤ 25 / 4 ↔ T ∈ Icc β₁ β₂)

/-- A point of the circles lies on the closed arc from `s₀ + ρ * α₁` to `s₀ + ρ * α₂` exactly
if its local coordinate around `s₀` lies between `α₁` and `α₂`. -/
theorem onArc_iff_circleCoord {n : ℕ} {s₀ ρ α₁ α₂ R : ℝ} (hρ : 0 < ρ) (hR : R * ρ < Real.pi)
    (h1 : -R ≤ α₁) (h2 : α₂ ≤ R) (i k : Fin n) (u : ℝ) :
    PlaneDiagram.OnArc i (s₀ + ρ * α₁) (s₀ + ρ * α₂) k u ↔
      k = i ∧ circleCoord s₀ ρ u ∈ Icc α₁ α₂ := by
  constructor
  · rintro ⟨hk, m, hm⟩
    refine ⟨hk, ?_⟩
    have h3 := mul_le_mul_of_nonneg_left h1 hρ.le
    have h4 := mul_le_mul_of_nonneg_left h2 hρ.le
    have h5 : |u - s₀ - ((-m : ℤ) : ℝ) * (2 * Real.pi)| < Real.pi := by
      push_cast
      rw [abs_lt]
      constructor <;> linarith [hm.1, hm.2]
    rw [circleCoord_of_abs_lt h5]
    push_cast
    constructor
    · rw [le_div_iff₀ hρ]
      linarith [hm.1]
    · rw [div_le_iff₀ hρ]
      linarith [hm.2]
  · rintro ⟨hk, hX⟩
    obtain ⟨m, hm⟩ := exists_int_eq_add_circleCoord s₀ hρ.ne' u
    refine ⟨hk, -m, ?_⟩
    have h3 : u + ((-m : ℤ) : ℝ) * (2 * Real.pi) = s₀ + ρ * circleCoord s₀ ρ u := by
      push_cast
      linarith
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left hX.1 hρ.le
    have h5 := mul_le_mul_of_nonneg_left hX.2 hρ.le
    exact ⟨by linarith, by linarith⟩

/-- A point of the circles lies on the open arc from `s₀ + ρ * α₁` to `s₀ + ρ * α₂` exactly if
its local coordinate around `s₀` lies strictly between `α₁` and `α₂`. -/
theorem inArc_iff_circleCoord {n : ℕ} {s₀ ρ α₁ α₂ R : ℝ} (hρ : 0 < ρ) (hR : R * ρ < Real.pi)
    (h1 : -R ≤ α₁) (h2 : α₂ ≤ R) (i k : Fin n) (u : ℝ) :
    PlaneDiagram.InArc i (s₀ + ρ * α₁) (s₀ + ρ * α₂) k u ↔
      k = i ∧ circleCoord s₀ ρ u ∈ Ioo α₁ α₂ := by
  constructor
  · rintro ⟨hk, m, hm⟩
    refine ⟨hk, ?_⟩
    have h3 := mul_le_mul_of_nonneg_left h1 hρ.le
    have h4 := mul_le_mul_of_nonneg_left h2 hρ.le
    have h5 : |u - s₀ - ((-m : ℤ) : ℝ) * (2 * Real.pi)| < Real.pi := by
      push_cast
      rw [abs_lt]
      constructor <;> linarith [hm.1, hm.2]
    rw [circleCoord_of_abs_lt h5]
    push_cast
    constructor
    · rw [lt_div_iff₀ hρ]
      linarith [hm.1]
    · rw [div_lt_iff₀ hρ]
      linarith [hm.2]
  · rintro ⟨hk, hX⟩
    obtain ⟨m, hm⟩ := exists_int_eq_add_circleCoord s₀ hρ.ne' u
    refine ⟨hk, -m, ?_⟩
    have h3 : u + ((-m : ℤ) : ℝ) * (2 * Real.pi) = s₀ + ρ * circleCoord s₀ ρ u := by
      push_cast
      linarith
    rw [h3]
    have h4 := mul_lt_mul_of_pos_left hX.1 hρ
    have h5 := mul_lt_mul_of_pos_left hX.2 hρ
    exact ⟨by linarith, by linarith⟩

/-- The local coordinate of a parameter between `s₀ + ρ * α₁` and `s₀ + ρ * α₂`. -/
theorem circleCoord_of_mem_Icc {s₀ ρ α₁ α₂ R : ℝ} (hρ : 0 < ρ) (hR : R * ρ < Real.pi)
    (h1 : -R ≤ α₁) (h2 : α₂ ≤ R) {u : ℝ} (hu : u ∈ Icc (s₀ + ρ * α₁) (s₀ + ρ * α₂)) :
    circleCoord s₀ ρ u = (u - s₀) / ρ ∧ (u - s₀) / ρ ∈ Icc α₁ α₂ := by
  have h3 := mul_le_mul_of_nonneg_left h1 hρ.le
  have h4 := mul_le_mul_of_nonneg_left h2 hρ.le
  have h5 : |u - s₀ - ((0 : ℤ) : ℝ) * (2 * Real.pi)| < Real.pi := by
    push_cast
    rw [abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [circleCoord_of_abs_lt h5]
    push_cast
    ring
  · rw [le_div_iff₀ hρ]
    linarith [hu.1]
  · rw [div_le_iff₀ hρ]
    linarith [hu.2]

namespace MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}
  {D : MarkedDiagram J F n} {i j : Fin n} {s₀ t₀ : ℝ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ρ : ℝ} {G : ℝ → ℝ}
  {c₀ c₁ η : ℝ}

/-- The chart `e` followed by the affine map which carries the closed disc of radius `5 / 2`
around `(c₀, c₁)` onto the closed unit disc, reversing the orientation if `η = -1`. -/
def frameDiscChart (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (c₀ c₁ η : ℝ)
    (hη : η * η = 1) : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) :=
  e.transHomeomorph (discMap !₂[c₀, c₁] (discScale η hη))

/-- The formula for `Diagram.MarkedDiagram.frameDiscChart`. -/
theorem frameDiscChart_apply (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (c₀ c₁ η : ℝ) (hη : η * η = 1) (x : F) :
    frameDiscChart e c₀ c₁ η hη x = discScale η hη (e x - !₂[c₀, c₁]) := rfl

/-- In terms of a sign: a branch passes over another one, read in a chart, exactly if the
determinant of their velocities in the chart is positive and the marked corner is bounded by
two half-branches ahead or two half-branches behind, or the determinant is negative and the
marked corner is bounded by one half-branch ahead and one behind. -/
theorem overIn_iff_of_planeDet {D : MarkedDiagram J F n}
    {ε : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i j : Fin n} {s t κ : ℝ}
    (hκ : planeDet (deriv (fun u => ε (D i u)) s) (deriv (fun u => ε (D j u)) t) = κ)
    (hκ0 : κ ≠ 0) : D.OverIn ε i s j t ↔ ((D.IsAhead i s ↔ D.IsAhead j t) ↔ 0 < κ) := by
  have h1 : ∀ a b : ℝ, planeDet (a • deriv (fun u => ε (D i u)) s)
      (b • deriv (fun u => ε (D j u)) t) = a * b * κ := by
    intro a b
    rw [← hκ]
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  unfold OverIn markedDir aheadSign
  rw [h1]
  rcases lt_or_gt_of_ne hκ0 with h | h
  · have h' : ¬ 0 < κ := not_lt.2 h.le
    by_cases ha : D.IsAhead i s <;> by_cases hb : D.IsAhead j t <;> simp [ha, hb, h, h']
  · have h' : ¬ κ < 0 := not_lt.2 h.le
    by_cases ha : D.IsAhead i s <;> by_cases hb : D.IsAhead j t <;> simp [ha, hb, h, h']

namespace IsVertexFrame

/-- The chart of a vertex frame followed by the affine map of a round disc in the window is a
disc chart. -/
theorem isDiscChart_frameDiscChart (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hη : η * η = 1)
    (hdisc : ∀ x y : ℝ, (x - c₀) ^ 2 + (y - c₁) ^ 2 ≤ 25 / 4 → |x| < 6 ∧ |y| < 6) :
    IsDiscChart J (frameDiscChart e c₀ c₁ η hη) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) =>
        discScale η hη (y - !₂[c₀, c₁]) :=
      (discScale η hη).contDiff.comp (contDiff_id.sub contDiff_const)
    exact h1.contMDiff.comp_contMDiffOn hf.contMDiffOn
  · have h1 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) =>
        (discScale η hη).symm z + !₂[c₀, c₁] :=
      (discScale η hη).symm.contDiff.add contDiff_const
    exact hf.contMDiffOn_symm.comp h1.contMDiff.contMDiffOn fun z hz => hz
  · intro z hz
    rw [mem_closedBall_zero_one_iff] at hz
    show (discScale η hη).symm z + !₂[c₀, c₁] ∈ e.target
    have h1 : (discScale η hη).symm z + !₂[c₀, c₁] =
        !₂[5 / 2 * z 0 + c₀, 5 / 2 * (η * z 1) + c₁] := by
      rw [discScale_symm_apply]
      ext k
      fin_cases k <;> simp
    rw [h1]
    have h2 : (η * z 1) ^ 2 = z 1 ^ 2 := by rw [mul_pow, sq η, hη, one_mul]
    obtain ⟨h3, h4⟩ := hdisc (5 / 2 * z 0 + c₀) (5 / 2 * (η * z 1) + c₁) (by nlinarith)
    exact hf.mem_target h3 h4

/-- A point of the surface lies in the closed disc of the disc chart of a round disc in the
window exactly if its coordinates lie in the round disc. -/
theorem mem_disc_frameDiscChart_iff (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hη : η * η = 1)
    (hdisc : ∀ x y : ℝ, (x - c₀) ^ 2 + (y - c₁) ^ 2 ≤ 25 / 4 → |x| < 6 ∧ |y| < 6) (x : F) :
    x ∈ disc (frameDiscChart e c₀ c₁ η hη) ↔
      x ∈ e.source ∧ (e x 0 - c₀) ^ 2 + (e x 1 - c₁) ^ 2 ≤ 25 / 4 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_one_iff] at hz
    have h1 : (discScale η hη).symm z + !₂[c₀, c₁] =
        !₂[5 / 2 * z 0 + c₀, 5 / 2 * (η * z 1) + c₁] := by
      rw [discScale_symm_apply]
      ext k
      fin_cases k <;> simp
    have h2 : (η * z 1) ^ 2 = z 1 ^ 2 := by rw [mul_pow, sq η, hη, one_mul]
    have h3 : (5 / 2 * z 0 + c₀ - c₀) ^ 2 + (5 / 2 * (η * z 1) + c₁ - c₁) ^ 2 ≤ 25 / 4 := by
      nlinarith
    obtain ⟨h4, h5⟩ := hdisc _ _ h3
    have h6 := hf.mem_target h4 h5
    show e.symm ((discScale η hη).symm z + !₂[c₀, c₁]) ∈ e.source ∧
      (e (e.symm ((discScale η hη).symm z + !₂[c₀, c₁])) 0 - c₀) ^ 2 +
        (e (e.symm ((discScale η hη).symm z + !₂[c₀, c₁])) 1 - c₁) ^ 2 ≤ 25 / 4
    rw [h1, e.right_inv h6]
    exact ⟨e.map_target h6, by simpa using h3⟩
  · rintro ⟨hx, h⟩
    refine ⟨frameDiscChart e c₀ c₁ η hη x, ?_, (frameDiscChart e c₀ c₁ η hη).left_inv hx⟩
    rw [mem_closedBall_zero_one_iff, frameDiscChart_apply, discScale_apply]
    have h2 : (η * (e x 1 - c₁)) ^ 2 = (e x 1 - c₁) ^ 2 := by rw [mul_pow, sq η, hη, one_mul]
    have h3 : (2 / 5 * (e x 0 - c₀)) ^ 2 + (2 / 5 * (η * (e x 1 - c₁))) ^ 2 ≤ 1 := by nlinarith
    simpa using h3

variable {α₁ α₂ β₁ β₂ : ℝ}

/-- The closed disc of a round disc adapted to the profile meets the graft in the arc of the
first branch over the first interval and the arc of the second branch over the second
interval. -/
theorem graft_mem_disc_iff (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    (mA mB : ℝ → Prop) (hη : η * η = 1) (hd : IsDiscFor G c₀ c₁ α₁ α₂ β₁ β₂) (k : Fin n)
    (u : ℝ) :
    hf.graft hG mA mB k u ∈ disc (frameDiscChart e c₀ c₁ η hη) ↔
      PlaneDiagram.OnArc i (s₀ + ρ * α₁) (s₀ + ρ * α₂) k u ∨
        PlaneDiagram.OnArc j (t₀ + ρ * β₁) (t₀ + ρ * β₂) k u := by
  rw [hf.mem_disc_frameDiscChart_iff hη hd.subset,
    onArc_iff_circleCoord hf.pos hf.lt_pi hd.lt_fst.le hd.fst_lt.le,
    onArc_iff_circleCoord hf.pos hf.lt_pi hd.lt_snd.le hd.snd_lt.le]
  by_cases hw : InWindow i s₀ ρ k u
  · obtain ⟨hki, hw⟩ := hw
    subst hki
    obtain ⟨h1, h2⟩ := hf.graft_apply_fst hG mA mB hw
    rw [h2]
    constructor
    · rintro ⟨-, h3⟩
      exact Or.inl ⟨rfl, (hd.graph _ hw).1 (by simpa using h3)⟩
    · rintro (⟨-, h3⟩ | ⟨hkj, h3⟩)
      · exact ⟨h1, by simpa using (hd.graph _ hw).2 h3⟩
      · exact (hf.not_inWindow_both ⟨rfl, hw⟩ ⟨hkj, abs_lt.2
          ⟨by linarith [hd.lt_snd, h3.1], by linarith [hd.snd_lt, h3.2]⟩⟩).elim
  · rw [hf.graft_apply_of_not_inWindow hG mA mB hw]
    constructor
    · rintro ⟨h1, h3⟩
      obtain ⟨h4, h5⟩ := hd.subset _ _ h3
      rcases hf.isolated k u h1 h4 h5 with h6 | ⟨hkj, h6⟩
      · exact (hw h6).elim
      · subst hkj
        rw [(hf.apply_eq_snd h6).2] at h3
        exact Or.inr ⟨rfl, (hd.diagonal _ h6).1 (by simpa using h3)⟩
    · rintro (⟨hki, h3⟩ | ⟨hkj, h3⟩)
      · exact (hw ⟨hki, abs_lt.2
          ⟨by linarith [hd.lt_fst, h3.1], by linarith [hd.fst_lt, h3.2]⟩⟩).elim
      · subst hkj
        have h6 : |circleCoord t₀ ρ u| < 6 :=
          abs_lt.2 ⟨by linarith [hd.lt_snd, h3.1], by linarith [hd.snd_lt, h3.2]⟩
        obtain ⟨h1, h2⟩ := hf.apply_eq_snd h6
        refine ⟨h1, ?_⟩
        rw [h2]
        simpa using (hd.diagonal _ h6).2 h3

/-- An arc of the first branch of the graft inside the window has no double point. -/
theorem graft_arcSelfMeet_fst (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    (mA mB : ℝ → Prop) (h1 : -6 < α₁) (h2 : α₂ < 6) :
    (hf.graft hG mA mB).arcSelfMeet i (s₀ + ρ * α₁) (s₀ + ρ * α₂) = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨hp1, hp2, hne, heq⟩ := hp
  obtain ⟨h3, h4⟩ := circleCoord_of_mem_Icc hf.pos hf.lt_pi h1.le h2.le hp1
  obtain ⟨h5, h6⟩ := circleCoord_of_mem_Icc hf.pos hf.lt_pi h1.le h2.le hp2
  have hw1 : |circleCoord s₀ ρ p.1| < 6 := by
    rw [h3]
    exact abs_lt.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have hw2 : |circleCoord s₀ ρ p.2| < 6 := by
    rw [h5]
    exact abs_lt.2 ⟨by linarith [h6.1], by linarith [h6.2]⟩
  have h7 := (hf.graft_apply_fst hG mA mB hw1).2
  rw [heq, (hf.graft_apply_fst hG mA mB hw2).2, vec2_eq_iff, h3, h5] at h7
  have h8 := (div_left_inj' hf.pos.ne').1 h7.1
  exact hne (by linarith)

/-- An arc of the second branch of the graft inside the window has no double point. -/
theorem graft_arcSelfMeet_snd (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    (mA mB : ℝ → Prop) (h1 : -6 < β₁) (h2 : β₂ < 6) :
    (hf.graft hG mA mB).arcSelfMeet j (t₀ + ρ * β₁) (t₀ + ρ * β₂) = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨hp1, hp2, hne, heq⟩ := hp
  obtain ⟨h3, h4⟩ := circleCoord_of_mem_Icc hf.pos hf.lt_pi h1.le h2.le hp1
  obtain ⟨h5, h6⟩ := circleCoord_of_mem_Icc hf.pos hf.lt_pi h1.le h2.le hp2
  have hw1 : |circleCoord t₀ ρ p.1| < 6 := by
    rw [h3]
    exact abs_lt.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩
  have hw2 : |circleCoord t₀ ρ p.2| < 6 := by
    rw [h5]
    exact abs_lt.2 ⟨by linarith [h6.1], by linarith [h6.2]⟩
  have h7 := (hf.graft_apply_snd hG mA mB hw1).2
  rw [heq, (hf.graft_apply_snd hG mA mB hw2).2, vec2_eq_iff, h3, h5] at h7
  have h8 := (div_left_inj' hf.pos.ne').1 h7.1
  exact hne (by linarith)

/-- An arc of the first branch and an arc of the second branch of the graft inside the window
meet over the points of the two intervals at which the graph of the profile meets the
diagonal. -/
theorem graft_arcMeet (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    (mA mB : ℝ → Prop) (h1 : -6 < α₁) (h2 : α₂ < 6) (h3 : -6 < β₁) (h4 : β₂ < 6) :
    (hf.graft hG mA mB).arcMeet i (s₀ + ρ * α₁) (s₀ + ρ * α₂) j (t₀ + ρ * β₁) (t₀ + ρ * β₂) =
      (fun X : ℝ => (s₀ + ρ * X, t₀ + ρ * X)) ''
        {X | X ∈ Icc α₁ α₂ ∧ X ∈ Icc β₁ β₂ ∧ G X = X} := by
  ext p
  constructor
  · rintro ⟨hp1, hp2, heq⟩
    obtain ⟨h5, h6⟩ := circleCoord_of_mem_Icc hf.pos hf.lt_pi h1.le h2.le hp1
    obtain ⟨h7, h8⟩ := circleCoord_of_mem_Icc hf.pos hf.lt_pi h3.le h4.le hp2
    have hw1 : |circleCoord s₀ ρ p.1| < 6 := by
      rw [h5]
      exact abs_lt.2 ⟨by linarith [h6.1], by linarith [h6.2]⟩
    have hw2 : |circleCoord t₀ ρ p.2| < 6 := by
      rw [h7]
      exact abs_lt.2 ⟨by linarith [h8.1], by linarith [h8.2]⟩
    have h9 := (hf.graft_apply_fst hG mA mB hw1).2
    rw [heq, (hf.graft_apply_snd hG mA mB hw2).2, vec2_eq_iff, h5, h7] at h9
    refine ⟨(p.1 - s₀) / ρ, ⟨h6, h9.1 ▸ h8, h9.2.symm.trans h9.1⟩, ?_⟩
    have h10 : ρ * ((p.1 - s₀) / ρ) = p.1 - s₀ := mul_div_cancel₀ _ hf.pos.ne'
    have h11 : ρ * ((p.2 - t₀) / ρ) = p.2 - t₀ := mul_div_cancel₀ _ hf.pos.ne'
    refine Prod.ext ?_ ?_
    · show s₀ + ρ * ((p.1 - s₀) / ρ) = p.1
      rw [h10]
      ring
    · show t₀ + ρ * ((p.1 - s₀) / ρ) = p.2
      rw [← h9.1, h11]
      ring
  · rintro ⟨X, ⟨hX1, hX2, hGX⟩, rfl⟩
    have hX6 : |X| < 6 := abs_lt.2 ⟨by linarith [hX1.1], by linarith [hX1.2]⟩
    have hπ : |ρ * X| < Real.pi := by
      rw [abs_mul, abs_of_pos hf.pos]
      nlinarith [hf.pos, hf.lt_pi]
    have hc1 : circleCoord s₀ ρ (s₀ + ρ * X) = X := circleCoord_base_add hf.pos.ne' hπ
    have hc2 : circleCoord t₀ ρ (t₀ + ρ * X) = X := circleCoord_base_add hf.pos.ne' hπ
    have h5 := mul_le_mul_of_nonneg_left hX1.1 hf.pos.le
    have h6 := mul_le_mul_of_nonneg_left hX1.2 hf.pos.le
    have h7 := mul_le_mul_of_nonneg_left hX2.1 hf.pos.le
    have h8 := mul_le_mul_of_nonneg_left hX2.2 hf.pos.le
    refine ⟨⟨by show s₀ + ρ * α₁ ≤ s₀ + ρ * X; linarith,
      by show s₀ + ρ * X ≤ s₀ + ρ * α₂; linarith⟩,
      ⟨by show t₀ + ρ * β₁ ≤ t₀ + ρ * X; linarith,
        by show t₀ + ρ * X ≤ t₀ + ρ * β₂; linarith⟩, ?_⟩
    exact hf.graftFun_fst_eq_snd (by rw [hc1]; exact hX6) (by rw [hc1, hc2])
      (by rw [hc1]; exact hGX)

/-- The mark of the graft at the parameter of the first branch of a vertex in the window. -/
theorem graft_isAhead_base_fst (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    (mA mB : ℝ → Prop) {X : ℝ} (hX : |X| < 6) (hGX : G X = X) :
    (hf.graft hG mA mB).IsAhead i (s₀ + ρ * X) ↔ mA X := by
  have hπ : |ρ * X| < Real.pi := by
    rw [abs_mul, abs_of_pos hf.pos]
    nlinarith [hf.pos, hf.lt_pi, abs_nonneg X]
  have hc1 : circleCoord s₀ ρ (s₀ + ρ * X) = X := circleCoord_base_add hf.pos.ne' hπ
  rw [hf.graft_isAhead_fst hG mA mB (by rw [hc1]; exact hX), hc1]
  exact and_iff_right hGX

/-- The mark of the graft at the parameter of the second branch of a vertex in the window. -/
theorem graft_isAhead_base_snd (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    (mA mB : ℝ → Prop) {X : ℝ} (hX : |X| < 6) (hGX : G X = X) :
    (hf.graft hG mA mB).IsAhead j (t₀ + ρ * X) ↔ mB X := by
  have hπ : |ρ * X| < Real.pi := by
    rw [abs_mul, abs_of_pos hf.pos]
    nlinarith [hf.pos, hf.lt_pi, abs_nonneg X]
  have hc2 : circleCoord t₀ ρ (t₀ + ρ * X) = X := circleCoord_base_add hf.pos.ne' hπ
  rw [hf.graft_isAhead_snd hG mA mB (by rw [hc2]; exact hX), hc2]
  exact and_iff_right hGX

/-- At a vertex of the graft in the window, the grafted branch passes over the second branch,
read in the disc chart of a round disc, exactly if the two marks agree and the graph crosses the
diagonal downwards in the orientation of the chart, or the marks differ and it crosses upwards. -/
theorem graft_overIn_iff (hf : D.IsVertexFrame i j s₀ t₀ e ρ) (hG : IsProfile G)
    (mA mB : ℝ → Prop) (hη : η * η = 1) {X : ℝ} (hX : |X| < 6) (hGX : G X = X) :
    (hf.graft hG mA mB).OverIn (frameDiscChart e c₀ c₁ η hη) i (s₀ + ρ * X) j (t₀ + ρ * X) ↔
      ((mA X ↔ mB X) ↔ 0 < η * (1 - deriv G X)) := by
  have hπ : |ρ * X| < Real.pi := by
    rw [abs_mul, abs_of_pos hf.pos]
    nlinarith [hf.pos, hf.lt_pi, abs_nonneg X]
  have hc1 : circleCoord s₀ ρ (s₀ + ρ * X) = X := circleCoord_base_add hf.pos.ne' hπ
  have hc2 : circleCoord t₀ ρ (t₀ + ρ * X) = X := circleCoord_base_add hf.pos.ne' hπ
  have hd1 := hf.hasDerivAt_chart_graft_fst hG mA mB (u := s₀ + ρ * X) (by rw [hc1]; exact hX)
  have hd2 := hf.hasDerivAt_chart_graft_snd hG mA mB (u := t₀ + ρ * X) (by rw [hc2]; exact hX)
  rw [hc1] at hd1
  have hL : ∀ (γ : ℝ → F) (v : EuclideanSpace ℝ (Fin 2)) (u : ℝ),
      HasDerivAt (fun w => e (γ w)) v u →
      deriv (fun w => frameDiscChart e c₀ c₁ η hη (γ w)) u = discScale η hη v := fun γ v u h =>
    ((discScale η hη : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp_hasDerivAt u (h.sub_const !₂[c₀, c₁])).deriv
  have hκ : planeDet
      (deriv (fun w => frameDiscChart e c₀ c₁ η hη (hf.graft hG mA mB i w)) (s₀ + ρ * X))
      (deriv (fun w => frameDiscChart e c₀ c₁ η hη (hf.graft hG mA mB j w)) (t₀ + ρ * X)) =
      4 / 25 / ρ ^ 2 * (η * (1 - deriv G X)) := by
    rw [hL _ _ _ hd1, hL _ _ _ hd2]
    simp only [planeDet, discScale_apply]
    have hρ := hf.pos.ne'
    simp
    field_simp
    ring
  have hne : 1 - deriv G X ≠ 0 := fun h0 => hG.deriv_ne_one X hGX (by linarith)
  have hη0 : η ≠ 0 := fun h0 => by
    rw [h0] at hη
    simp at hη
  have hpos : (0 : ℝ) < 4 / 25 / ρ ^ 2 := by
    have := hf.pos
    positivity
  have hκ0 : 4 / 25 / ρ ^ 2 * (η * (1 - deriv G X)) ≠ 0 :=
    mul_ne_zero hpos.ne' (mul_ne_zero hη0 hne)
  rw [overIn_iff_of_planeDet hκ hκ0, hf.graft_isAhead_base_fst hG mA mB hX hGX,
    hf.graft_isAhead_base_snd hG mA mB hX hGX, mul_pos_iff_of_pos_left hpos]

/-- **The second move between two grafts.**  Let `G` and `G'` be two profiles which agree
outside the open interval from `α₁` to `α₂`, and let a round disc of radius `5 / 2` in the
window meet both graphs exactly over the closed interval and the diagonal exactly over the
closed interval from `β₁` to `β₂`.  If the graph of `G` does not meet the diagonal over the
first interval and the graph of `G'` meets it exactly over the two points `Xp` and `Xq`, which
lie in the second interval, if the marks of the two grafts agree at the vertices outside the
disc, and if the marks of the graft of `G'` at the two new vertices make the grafted branch the
upper one at both, read in the disc chart of orientation `η`, then the graft of `G'` is the
graft of `G` with a bigon added.  The two new vertices have opposite signs if the marks say so. -/
theorem exists_addsBigon_graft (hf : D.IsVertexFrame i j s₀ t₀ e ρ) {G' : ℝ → ℝ}
    (hG : IsProfile G) (hG' : IsProfile G') {mA mB mA' mB' : ℝ → Prop} {Xp Xq : ℝ}
    (hη : η * η = 1) (hd : IsDiscFor G c₀ c₁ α₁ α₂ β₁ β₂) (hd' : IsDiscFor G' c₀ c₁ α₁ α₂ β₁ β₂)
    (hGG' : ∀ X, X ∉ Ioo α₁ α₂ → G' X = G X)
    (hmA : ∀ X, X ∉ Ioo α₁ α₂ → G X = X → (mA' X ↔ mA X))
    (hmB : ∀ T, T ∉ Ioo β₁ β₂ → ((G' T = T ∧ mB' T) ↔ (G T = T ∧ mB T)))
    (hno : ∀ X ∈ Icc α₁ α₂, G X ≠ X)
    (hcr : ∀ X ∈ Icc α₁ α₂, G' X = X ↔ X = Xp ∨ X = Xq)
    (hp : Xp ∈ Icc α₁ α₂ ∧ Xp ∈ Icc β₁ β₂) (hq : Xq ∈ Icc α₁ α₂ ∧ Xq ∈ Icc β₁ β₂)
    (hpq : Xp ≠ Xq)
    (hover : ∀ X, X = Xp ∨ X = Xq → ((mA' X ↔ mB' X) ↔ 0 < η * (1 - deriv G' X)))
    (hopp : (mA' Xp ↔ mB' Xp) ↔ ¬ (mA' Xq ↔ mB' Xq)) :
    ∃ ε a b a' b' p q,
      AddsBigon (hf.graft hG mA mB) (hf.graft hG' mA' mB') ε i j a b a' b' p q ∧
        (hf.graft hG' mA' mB').OppositeSigns i j p q := by
  have hGp : G' Xp = Xp := (hcr Xp hp.1).2 (Or.inl rfl)
  have hGq : G' Xq = Xq := (hcr Xq hq.1).2 (Or.inr rfl)
  have hXp : |Xp| < 6 := abs_lt.2 ⟨by linarith [hd.lt_fst, hp.1.1], by linarith [hd.fst_lt, hp.1.2]⟩
  have hXq : |Xq| < 6 := abs_lt.2 ⟨by linarith [hd.lt_fst, hq.1.1], by linarith [hd.fst_lt, hq.1.2]⟩
  refine ⟨frameDiscChart e c₀ c₁ η hη, s₀ + ρ * α₁, s₀ + ρ * α₂, t₀ + ρ * β₁, t₀ + ρ * β₂,
    (s₀ + ρ * Xp, t₀ + ρ * Xp), (s₀ + ρ * Xq, t₀ + ρ * Xq),
    ⟨hf.isDiscChart_frameDiscChart hη hd.subset, ?_, hf.graft_mem_disc_iff hG mA mB hη hd,
      hf.graft_mem_disc_iff hG' mA' mB' hη hd',
      hf.graft_arcSelfMeet_fst hG mA mB hd.lt_fst hd.fst_lt,
      hf.graft_arcSelfMeet_snd hG mA mB hd.lt_snd hd.snd_lt, ?_,
      hf.graft_arcSelfMeet_fst hG' mA' mB' hd.lt_fst hd.fst_lt,
      hf.graft_arcSelfMeet_snd hG' mA' mB' hd.lt_snd hd.snd_lt, ?_, ?_,
      (hf.graft_overIn_iff hG' mA' mB' hη hXp hGp).2 (hover Xp (Or.inl rfl)),
      (hf.graft_overIn_iff hG' mA' mB' hη hXq hGq).2 (hover Xq (Or.inr rfl))⟩, ?_⟩
  · -- outside the two open arcs nothing changes
    intro k u h1 h2
    rw [inArc_iff_circleCoord hf.pos hf.lt_pi hd.lt_fst.le hd.fst_lt.le] at h1
    rw [inArc_iff_circleCoord hf.pos hf.lt_pi hd.lt_snd.le hd.snd_lt.le] at h2
    by_cases hw : InWindow i s₀ ρ k u
    · obtain ⟨hki, hw⟩ := hw
      subst hki
      have hX : circleCoord s₀ ρ u ∉ Ioo α₁ α₂ := fun h => h1 ⟨rfl, h⟩
      have hGX := hGG' _ hX
      constructor
      · rw [graft_apply, graft_apply, graftFun_of_abs_lt _ hw, graftFun_of_abs_lt _ hw, hGX]
      · rw [hf.graft_isAhead_fst hG' mA' mB' hw, hf.graft_isAhead_fst hG mA mB hw, hGX]
        exact and_congr_right fun h => hmA _ hX h
    · have h3 : hf.graft hG' mA' mB' k u = hf.graft hG mA mB k u := by
        rw [hf.graft_apply_of_not_inWindow hG' mA' mB' hw,
          hf.graft_apply_of_not_inWindow hG mA mB hw]
      refine ⟨h3, ?_⟩
      by_cases hw' : InWindow j t₀ ρ k u
      · obtain ⟨hkj, hw'⟩ := hw'
        subst hkj
        rw [hf.graft_isAhead_snd hG' mA' mB' hw', hf.graft_isAhead_snd hG mA mB hw']
        exact hmB _ fun h => h2 ⟨rfl, h⟩
      · exact (hf.graft_isAhead_of_not_inWindow hG' mA' mB' hw hw').trans
          (hf.graft_isAhead_of_not_inWindow hG mA mB hw hw').symm
  · -- the two arcs of the first graft are disjoint
    rw [hf.graft_arcMeet hG mA mB hd.lt_fst hd.fst_lt hd.lt_snd hd.snd_lt]
    exact image_eq_empty.2 (eq_empty_of_forall_notMem fun X hX => hno X hX.1 hX.2.2)
  · -- the two arcs of the second graft meet in two points
    rw [hf.graft_arcMeet hG' mA' mB' hd.lt_fst hd.fst_lt hd.lt_snd hd.snd_lt]
    have h1 : {X | X ∈ Icc α₁ α₂ ∧ X ∈ Icc β₁ β₂ ∧ G' X = X} = {Xp, Xq} := by
      ext X
      constructor
      · rintro ⟨h2, -, h3⟩
        exact (hcr X h2).1 h3
      · rintro (rfl | rfl)
        · exact ⟨hp.1, hp.2, hGp⟩
        · exact ⟨hq.1, hq.2, hGq⟩
    rw [h1, image_pair]
  · -- the two points are different
    intro h
    have h1 : s₀ + ρ * Xp = s₀ + ρ * Xq := congrArg Prod.fst h
    exact hpq (mul_left_cancel₀ hf.pos.ne' (add_left_cancel h1))
  · -- the signs of the two vertices
    show ((hf.graft hG' mA' mB').IsAhead i (s₀ + ρ * Xp) ↔
        (hf.graft hG' mA' mB').IsAhead j (t₀ + ρ * Xp)) ↔
      ¬ ((hf.graft hG' mA' mB').IsAhead i (s₀ + ρ * Xq) ↔
        (hf.graft hG' mA' mB').IsAhead j (t₀ + ρ * Xq))
    rw [hf.graft_isAhead_base_fst hG' mA' mB' hXp hGp,
      hf.graft_isAhead_base_snd hG' mA' mB' hXp hGp,
      hf.graft_isAhead_base_fst hG' mA' mB' hXq hGq,
      hf.graft_isAhead_base_snd hG' mA' mB' hXq hGq]
    exact hopp

end IsVertexFrame

end MarkedDiagram

end Diagram
