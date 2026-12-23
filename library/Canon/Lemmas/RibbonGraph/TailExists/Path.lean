/-
The path of positions of the core of a tail past a family of squares.
-/
import Canon.Lemmas.RibbonGraph.TailExists.DescentSquares
import Canon.Lemmas.RibbonGraph.TailExists.Setup

/-!
# The path of the core of a tail

Let `κ j` be a family of squares in the cube (`RibbonGraphB.TailExists.IsSquares`), `x₀` a column
of one of them and `f` a point of the open square. This file constructs, for every small scale
`m`, a path of positions `Q` for the core of a tail that hangs from the bottom base of the square
`κ j` at the column `x₀` (`RibbonGraphB.TailExists.core`), such that the core misses all squares,
also when it is pushed a little, stays in the cube and ends over `f`:
`RibbonGraphB.TailExists.IsSquares.exists_corePath`.

The path follows the column of the square down to `-(5 / 2) m`, steps off the sheet of the square
along the horizontal normal vector (`stepPos`) between `-(5 / 2) m` and `-3m`, and passes between
`-5m` and `-6m` to a descent off the squares (`corePath`), which ends over `f` below all squares.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB.TailExists

/-- The position of the column `x₀` of the surface `κ`, stepped off the surface by `σ` along the
horizontal normal vector below `-3m`; above `-(5 / 2) m` it is the position of the column. -/
def stepPos (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (x₀ m σ t : ℝ) : ℝ × ℝ :=
  colPos κ x₀ t + (σ * stepDown (-(3 * m)) (-(5 / 2 * m)) t) •
    ((horNormal κ (x₀, t)).1, (horNormal κ (x₀, t)).2.1)

/-- The path of positions of a core: the stepped column above `-5m`, and the path `α` of
positions over the height below `-6m`. -/
def corePath (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (x₀ m σ : ℝ) (α : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  stepPos κ x₀ m σ t +
    stepDown (-(6 * m)) (-(5 * m)) t • (α (t + coreDepth κ x₀ m) - stepPos κ x₀ m σ t)

section

variable {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {x₀ m σ : ℝ}

/-- The stepped column is a curve in the tube of the surface. -/
theorem stepPos_eq_sheetTube (t : ℝ) :
    ((stepPos κ x₀ m σ t).1, (stepPos κ x₀ m σ t).2, colHeight κ x₀ t) =
      sheetTube κ ((x₀, t), σ * stepDown (-(3 * m)) (-(5 / 2 * m)) t) := by
  ext <;> simp [stepPos, sheetTube, colPos, colHeight, horNormal]

theorem contDiff_stepPos (hκ : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ (stepPos κ x₀ m σ) := by
  have hν : ContDiff ℝ ∞ fun t : ℝ => horNormal κ (x₀, t) :=
    (contDiff_horNormal hκ).comp (contDiff_const.prodMk contDiff_id)
  exact (contDiff_colPos hκ).add ((contDiff_const.mul (contDiff_stepDown _ _)).smul
    ((contDiff_fst.comp hν).prodMk (contDiff_fst.comp (contDiff_snd.comp hν))))

theorem stepPos_of_ge (hm : 0 < m) {t : ℝ} (ht : -(5 / 2 * m) ≤ t) :
    stepPos κ x₀ m σ t = colPos κ x₀ t := by
  rw [stepPos, stepDown_of_ge (by linarith) ht, mul_zero, zero_smul, add_zero]

theorem contDiff_corePath (hκ : ContDiff ℝ ∞ κ) {α : ℝ → ℝ × ℝ} (hα : ContDiff ℝ ∞ α) :
    ContDiff ℝ ∞ (corePath κ x₀ m σ α) :=
  (contDiff_stepPos hκ).add ((contDiff_stepDown _ _).smul
    ((hα.comp (contDiff_id.add contDiff_const)).sub (contDiff_stepPos hκ)))

theorem corePath_of_ge (hm : 0 < m) {α : ℝ → ℝ × ℝ} {t : ℝ} (ht : -(5 * m) ≤ t) :
    corePath κ x₀ m σ α t = stepPos κ x₀ m σ t := by
  rw [corePath, stepDown_of_ge (by linarith) ht, zero_smul, add_zero]

theorem corePath_of_le (hm : 0 < m) {α : ℝ → ℝ × ℝ} {t : ℝ} (ht : t ≤ -(6 * m)) :
    corePath κ x₀ m σ α t = α (t + coreDepth κ x₀ m) := by
  rw [corePath, stepDown_of_le (by linarith) ht, one_smul, add_sub_cancel]

end

variable {ι : Type*} [Finite ι] {κ : ι → ℝ × ℝ → ℝ × ℝ × ℝ} {δ₀ : ℝ}

/-- **The path of a core past the squares.** Let `x₀` be a column of the square `κ j` and `f` a
point of the open square. For every small scale `m` that is admissible for the column and small
against the height `δ₀` under the squares, there is a path of positions `Q` which is the position
of the column above `-(5 / 2) m` and stays at `f` below `m - Λ`, such that the core along `Q`
stays within `ρ₀` of its starting point above `-4m`, and misses the squares and stays in the open
cube also when it is pushed by a small vector. -/
theorem IsSquares.exists_corePath (h : IsSquares κ δ₀) (j : ι) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) {f : ℝ × ℝ} (hf : f ∈ openSquare) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ m₀ > 0, ∀ m, 0 < m → m ≤ m₀ → IsZone (κ j) x₀ m → m ≤ δ₀ / 2 →
      δ₀ ≤ coreDepth (κ j) x₀ m - 6 * m →
      ∃ Q : ℝ → ℝ × ℝ, ∃ ε > 0, ContDiff ℝ ∞ Q ∧
        (∀ t, -(5 / 2 * m) ≤ t → Q t = colPos (κ j) x₀ t) ∧
        (∀ t, t ≤ m - coreDepth (κ j) x₀ m → Q t = f) ∧
        (∀ t ∈ Icc (-(4 * m)) 0, dist (core (κ j) x₀ m Q 0 t) (κ j (x₀, 0)) < ρ₀) ∧
        ∀ v : ℝ × ℝ, ‖v‖ < ε → ∀ t ∈ Ioo (-(coreDepth (κ j) x₀ m)) 0,
          core (κ j) x₀ m Q v t ∉ squaresObstacle κ := by
  obtain ⟨r, hrp, htube⟩ := h.exists_tubeBox
  have hκ := h.contDiff j
  have hT := contDiff_sheetTube hκ
  have hδ1 : δ₀ < 1 := lt_trans (h.lt_height j (x₀, 0) ⟨hx₀, le_rfl, zero_le_one⟩)
    (h.mem_openCube j (x₀, 0) ⟨hx₀, le_rfl, zero_le_one⟩).2.2
  -- the tube map near the base
  obtain ⟨ε₀, hε₀, hε₀T⟩ := Metric.continuous_iff.1 hT.continuous ((x₀, 0), 0) (ρ₀ / 2)
    (half_pos hρ₀)
  rw [sheetTube_zero] at hε₀T
  set σ₁ := min ε₀ r / 2 with hσ₁
  have hσ₁pos : 0 < σ₁ := half_pos (lt_min hε₀ hrp)
  have hσ₁ε : σ₁ < ε₀ := by
    have := min_le_left ε₀ r
    have := lt_min hε₀ hrp
    linarith
  have hσ₁r : σ₁ < r := by
    have := min_le_right ε₀ r
    have := lt_min hε₀ hrp
    linarith
  -- the point off the square from which the core descends
  have hzσ : (((x₀, 0), σ₁) : (ℝ × ℝ) × ℝ) ∈ tubeBox r :=
    ⟨⟨⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨by linarith, hσ₁r.le⟩⟩
  set bσ := sheetTube (κ j) ((x₀, 0), σ₁) with hbσ
  have hbσF : bσ ∉ squaresObstacle κ := fun hmem =>
    hσ₁pos.ne' ((htube j).1 _ hzσ hmem).2
  obtain ⟨ρ₁, hρ₁, hρ₁F⟩ := Metric.isOpen_iff.1 h.isClosed_squaresObstacle.isOpen_compl bσ hbσF
  have hbσh : bσ.2.2 = colHeight (κ j) x₀ 0 := by
    rw [hbσ, sheetTube_height]
    rfl
  have hball : ∀ (a : ℝ × ℝ) (s : ℝ), dist a (bσ.1, bσ.2.1) < ρ₁ →
      |s - colHeight (κ j) x₀ 0| < ρ₁ → ((a.1, a.2, s) : ℝ × ℝ × ℝ) ∉ squaresObstacle κ := by
    intro a s ha hs
    have hmem : ((a.1, a.2, s) : ℝ × ℝ × ℝ) ∈ Metric.ball bσ ρ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      rw [Prod.dist_eq, max_lt_iff] at ha
      exact ⟨ha.1, ha.2, by rw [Real.dist_eq, hbσh]; exact hs⟩
    exact hρ₁F hmem
  -- the stepped column near the base
  have hcol : Continuous fun t : ℝ => sheetTube (κ j) ((x₀, t), σ₁) :=
    hT.continuous.comp (by fun_prop)
  obtain ⟨ε₃, hε₃, hε₃T⟩ := Metric.continuous_iff.1 hcol 0 (ρ₁ / 2) (half_pos hρ₁)
  refine ⟨min (min (ε₀ / 7) (ε₃ / 7)) (min (r / 7) (min (ρ₁ / 6) (ρ₀ / 2))),
    lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
    fun m hm hmle hZ hmδ hΛδ => ?_⟩
  simp only [le_min_iff] at hmle
  obtain ⟨⟨hm1, hm2⟩, hm3, hm4, hm5⟩ := hmle
  set Λ := coreDepth (κ j) x₀ m with hΛ
  have hdepth : 7 * m ≤ Λ := hZ.depth
  have hΛ4 : Λ = colHeight (κ j) x₀ (-(4 * m)) + 3 * m := rfl
  set P := stepPos (κ j) x₀ m σ₁ with hP
  have hPlow : ∀ t, t ≤ -(3 * m) →
      ((P t).1, (P t).2, colHeight (κ j) x₀ t) = sheetTube (κ j) ((x₀, t), σ₁) := by
    intro t ht
    rw [hP, stepPos_eq_sheetTube, stepDown_of_le (by linarith) ht, mul_one]
  have hnear : ∀ t ∈ Icc (-(6 * m)) 0, dist (sheetTube (κ j) ((x₀, t), σ₁)) bσ < ρ₁ / 2 := by
    intro t ht
    refine hε₃T t ?_
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hPpos : ∀ t ∈ Icc (-(6 * m)) (-(3 * m)), dist (P t) (bσ.1, bσ.2.1) < ρ₁ / 2 := by
    intro t ht
    have h1 := hnear t ⟨ht.1, by linarith [ht.2]⟩
    rw [← hPlow t ht.2, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at h1
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨h1.1, h1.2.1⟩
  have hcolh : ∀ t ∈ Icc (-(6 * m)) 0,
      |colHeight (κ j) x₀ t - colHeight (κ j) x₀ 0| < ρ₁ / 2 := by
    intro t ht
    have h1 := hnear t ht
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at h1
    have h2 := h1.2.2
    rw [Real.dist_eq, sheetTube_height, hbσh] at h2
    exact h2
  -- the points of the tube over the column stay near the base
  have htop : ∀ t ∈ Icc (-(6 * m)) 0,
      dist (sheetTube (κ j) ((x₀, t), σ₁ * stepDown (-(3 * m)) (-(5 / 2 * m)) t))
        (κ j (x₀, 0)) < ρ₀ / 2 := by
    intro t ht
    have hs0 := stepDown_nonneg (-(3 * m)) (-(5 / 2 * m)) t
    have hs1 := stepDown_le_one (-(3 * m)) (-(5 / 2 * m)) t
    refine hε₀T _ ?_
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    simp only [dist_self, Real.dist_eq, sub_zero]
    refine ⟨⟨hε₀, abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, ?_⟩
    rw [abs_of_nonneg (mul_nonneg hσ₁pos.le hs0)]
    nlinarith
  -- the start of the descent
  set p₁ : ℝ × ℝ × ℝ := ((P (-(6 * m))).1, (P (-(6 * m))).2, Λ - 6 * m) with hp₁
  have hp₁F : p₁ ∉ squaresObstacle κ := by
    refine hball _ _ (lt_of_lt_of_le (hPpos _ ⟨le_rfl, by linarith⟩) (by linarith)) ?_
    have e := hcolh (-(4 * m)) ⟨by linarith, by linarith⟩
    rw [abs_lt] at e ⊢
    constructor <;> linarith
  obtain ⟨a, ha, hD1⟩ := h.exists_descends hp₁F (show δ₀ ≤ p₁.2.2 from hΛδ)
  -- the way to the foot under the squares
  have hD2 : Descends (squaresObstacle κ) (a.1, a.2, δ₀) (f.1, f.2, δ₀ / 2) := by
    refine Descends.of_convex (U := openSquare) ((convex_Ioo 0 1).prod (convex_Ioo 0 1)) ha hf
      (by simp only; linarith [h.pos]) (fun a' ha' s hs => ?_)
    simp only at hs
    rintro (hmem | hmem)
    · obtain ⟨j', q, hq, hqe⟩ := mem_iUnion.1 hmem
      have hlt := h.lt_height j' q hq
      rw [hqe] at hlt
      simp only at hlt
      linarith [hs.2]
    · exact hmem ⟨ha', by linarith [hs.1, h.pos], lt_of_le_of_lt hs.2 hδ1⟩
  obtain ⟨-, α, hα, hα1, hα2, hαF⟩ := hD1.trans hD2
  simp only at hα1 hα2 hαF
  set Q := corePath (κ j) x₀ m σ₁ α with hQ
  have hQc : ContDiff ℝ ∞ Q := contDiff_corePath hκ hα
  -- a neighbourhood of the descent that misses the squares
  have hgraph : Continuous fun s : ℝ => (((α s).1, (α s).2, s) : ℝ × ℝ × ℝ) :=
    (continuous_fst.comp hα.continuous).prodMk
      ((continuous_snd.comp hα.continuous).prodMk continuous_id)
  obtain ⟨ε₄, hε₄, hε₄F⟩ := (isCompact_Icc.image hgraph
    (s := Icc (δ₀ / 2) (Λ - 6 * m))).exists_thickening_subset_open
      h.isClosed_squaresObstacle.isOpen_compl (by
        rintro _ ⟨s, hs, rfl⟩
        exact hαF s hs)
  obtain ⟨ε₅, hε₅, hε₅f⟩ := Metric.isOpen_iff.1
    (isOpen_Ioo.prod isOpen_Ioo : IsOpen openSquare) f hf
  refine ⟨Q, min (ρ₁ / 2) (min ε₄ ε₅), lt_min (half_pos hρ₁) (lt_min hε₄ hε₅), hQc,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun v hv t ht => ?_⟩
  · rw [hQ, corePath_of_ge hm (by linarith), stepPos_of_ge hm ht]
  · rw [hQ, corePath_of_le hm (by linarith)]
    exact hα2 _ (by linarith)
  · -- the top of the core is near the base
    have hQt : Q t = P t := corePath_of_ge hm (by linarith [ht.1])
    have h1 := htop t ⟨by linarith [ht.1], ht.2⟩
    have h4 := htop (-(4 * m)) ⟨by linarith, by linarith⟩
    rw [← stepPos_eq_sheetTube] at h1 h4
    rw [core_of_ge hm Q 0 ht.1, hQt]
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at h1 h4 ⊢
    refine ⟨lt_of_lt_of_le h1.1 (by linarith), lt_of_lt_of_le h1.2.1 (by linarith), ?_⟩
    have hmem := coreHeight_mem hm hκ hZ.up ht.1 ht.2
    have e1 := h1.2.2
    have e4 := h4.2.2
    rw [Real.dist_eq, abs_lt] at e1 e4 ⊢
    simp only [colHeight] at hmem e1 e4 ⊢
    constructor <;> linarith [hmem.1, hmem.2]
  · -- the pushed core misses the squares
    have hv1 : ‖v‖ < ρ₁ / 2 := lt_of_lt_of_le hv (min_le_left _ _)
    have hv4 : ‖v‖ < ε₄ := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_left _ _))
    have hv5 : ‖v‖ < ε₅ := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_right _ _))
    have hpush := dist_core_le (κ := κ j) (x₀ := x₀) (m := m) Q v t
    rcases le_or_gt (-(3 * m)) t with h3 | h3
    · -- in the tube of the square
      have hQt : Q t = P t := corePath_of_ge hm (by linarith)
      rw [core_of_ge hm Q v (by linarith), hQt, coreHeight_of_ge hm h3, hP,
        stepPos_eq_sheetTube]
      have hs0 := stepDown_nonneg (-(3 * m)) (-(5 / 2 * m)) t
      have hs1 := stepDown_le_one (-(3 * m)) (-(5 / 2 * m)) t
      have hzt : (((x₀, t), σ₁ * stepDown (-(3 * m)) (-(5 / 2 * m)) t) : (ℝ × ℝ) × ℝ) ∈
          tubeBox r := by
        refine ⟨⟨⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩, ⟨by linarith, by linarith [ht.2]⟩⟩,
          ⟨?_, ?_⟩⟩
        · have := mul_nonneg hσ₁pos.le hs0
          linarith
        · nlinarith
      intro hmem
      have h0 := ((htube j).1 _ hzt hmem).1.2.1
      simp only at h0
      linarith [ht.2]
    rcases le_or_gt (-(6 * m)) t with h6 | h6
    · -- in the ball around the point off the square
      have hα' : α (t + Λ) = P (-(6 * m)) := hα1 _ (by linarith)
      have hQt : dist (Q t) (bσ.1, bσ.2.1) < ρ₁ / 2 := by
        have hmem : Q t ∈ Metric.ball ((bσ.1, bσ.2.1) : ℝ × ℝ) (ρ₁ / 2) := by
          rw [hQ, corePath, hα']
          exact (convex_ball _ _).add_smul_sub_mem (Metric.mem_ball.2 (hPpos t ⟨h6, h3.le⟩))
            (Metric.mem_ball.2 (hPpos _ ⟨le_rfl, by linarith⟩))
            ⟨stepDown_nonneg _ _ _, stepDown_le_one _ _ _⟩
        exact Metric.mem_ball.1 hmem
      have hht : |coreHeight (κ j) x₀ m t - colHeight (κ j) x₀ 0| < ρ₁ := by
        have e4 := hcolh (-(4 * m)) ⟨by linarith, by linarith⟩
        rcases le_or_gt (-(4 * m)) t with h4 | h4
        · have hmem := coreHeight_mem hm hκ hZ.up h4 (by linarith)
          have e1 := hcolh t ⟨by linarith, by linarith⟩
          rw [abs_lt] at e1 e4 ⊢
          constructor <;> linarith [hmem.1, hmem.2]
        · rw [coreHeight_of_le hm h4.le]
          rw [abs_lt] at e4 ⊢
          constructor <;> linarith
      exact hball ((core (κ j) x₀ m Q v t).1, (core (κ j) x₀ m Q v t).2.1) _
        (lt_of_le_of_lt (dist_triangle _ (Q t) _) (by linarith)) hht
    · -- over the descent
      have hQt : Q t = α (t + Λ) := corePath_of_le hm h6.le
      have hh : coreHeight (κ j) x₀ m t = t + Λ := coreHeight_of_le hm (by linarith)
      rcases le_or_gt (δ₀ / 2) (t + Λ) with hδ | hδ
      · have hmem : core (κ j) x₀ m Q v t ∈ Metric.thickening ε₄
            ((fun s : ℝ => (((α s).1, (α s).2, s) : ℝ × ℝ × ℝ)) ''
              Icc (δ₀ / 2) (Λ - 6 * m)) := by
          rw [Metric.mem_thickening_iff]
          refine ⟨_, mem_image_of_mem _ ⟨hδ, by linarith⟩, ?_⟩
          rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
          rw [hQt, Prod.dist_eq] at hpush
          refine ⟨lt_of_le_of_lt ((le_max_left _ _).trans hpush) hv4,
            lt_of_le_of_lt ((le_max_right _ _).trans hpush) hv4, ?_⟩
          rw [core_height, hh, dist_self]
          exact hε₄
        exact hε₄F hmem
      · have hαf : α (t + Λ) = f := hα2 _ hδ.le
        rintro (hmem | hmem)
        · obtain ⟨j', q, hq, hqe⟩ := mem_iUnion.1 hmem
          have hlt := h.lt_height j' q hq
          rw [hqe, core_height, hh] at hlt
          linarith [h.pos]
        · refine hmem ⟨hε₅f (Metric.mem_ball.2 ?_), ?_, ?_⟩
          · rw [hQt, hαf] at hpush
            exact lt_of_le_of_lt hpush hv5
          · rw [core_height, hh]
            linarith [ht.1]
          · rw [core_height, hh]
            linarith [h.pos]

end RibbonGraphB.TailExists

end
