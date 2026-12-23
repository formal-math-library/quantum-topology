/-
The band of a sum at balls on two components as a solid torus less a circle around its core.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Band.TubeMap

/-!
# The band of two components

When the two balls are on two components, the two solid tori less the balls, glued along the
spheres, are one solid torus less the circle over the angle `0` at some radius: in toroidal
coordinates, made linear on the balls, the inversion between the balls is the inversion composed
with a homothety.  Its core is the joined component.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.discPoint`: the point of the disc under a point off the core.

## Main results

* `SeibergWitten.TorsionSide.BallCut.BallSum.exists_distinctChart`: the coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter Knot

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

attribute [local instance] finrank_real_complex_fact'

/-- The point of the disc under a point of the solid torus: the angle along the core, and a radius
which falls from `1` at the core to `0` far from it. -/
def discPoint (q : Circle × ℂ) : ℂ :=
  ((coreRadius q.2 - ‖q.2‖ : ℝ) : ℂ) * q.1

/-- A half turn along the core. -/
def halfTurn : (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) :=
  coreTurn (-1)

theorem halfTurn_apply (q : Circle × ℂ) : halfTurn q = (-1 * q.1, q.2) :=
  rfl

theorem halfTurn_halfTurn (q : Circle × ℂ) : halfTurn (halfTurn q) = q := by
  rw [halfTurn_apply, halfTurn_apply]
  refine Prod.ext ?_ rfl
  exact Subtype.ext (by simp)

/-- The chart whose ends are at opposite points. -/
def evenChart : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ) (Circle × ℂ) (ℝ × ℂ) ∞ :=
  torusChart (c := 0) one_pos (by norm_num)

theorem mem_evenChart_source {q : Circle × ℂ} :
    q ∈ evenChart.source ↔ 0 < torusChartDen 0 1 q :=
  Iff.rfl

theorem mem_evenChart_source_of_ne_zero {q : Circle × ℂ} (hq : q.2 ≠ 0) : q ∈ evenChart.source := by
  have h := torusChartDen_eq_zero_iff (c := 0) (s := 1) (by norm_num) q
  exact mem_evenChart_source.2 (h.1.lt_of_ne' fun e => hq (h.2.1 e).1)

theorem mem_evenChart_target {X : ℝ × ℂ} (h : ¬ (X.1 = 0 ∧ ‖X.2‖ = 1)) : X ∈ evenChart.target := by
  have h' := torusChartDisc_eq_zero_iff (c := 0) (s := 1) one_pos (by norm_num) X
  exact h'.2.1.lt_of_ne' fun e => h (by simpa using h'.2.2.1 e)

theorem notMem_of_mem_evenChart_target {X : ℝ × ℂ} (h : X ∈ evenChart.target) :
    ¬ (X.1 = 0 ∧ ‖X.2‖ = 1) := fun h' =>
  (ne_of_gt (show 0 < torusChartDisc 0 1 X from h))
    ((torusChartDisc_eq_zero_iff (c := 0) (s := 1) one_pos (by norm_num) X).2.2.2
      (by simpa using h'))

theorem evenChart_snd (q : Circle × ℂ) :
    (evenChart q).2 = (1 / torusChartDen 0 1 q) • q.2 :=
  rfl

theorem evenChart_halfTurn {q : Circle × ℂ} (hq : q ∈ evenChart.source)
    (hq' : halfTurn q ∈ evenChart.source) :
    evenChart (halfTurn q) = invertBall (evenChart q) := by
  have h := invertBall_torusChartMap (c := 0) (s := 1) one_pos (by norm_num) (q := q) hq
    (a := (halfTurn q).1) (by
      rw [halfTurn_apply]
      show (((-1 * q.1 : Circle)) : ℂ) * _ = _
      refine Complex.ext ?_ ?_ <;> simp)
    (by rw [neg_zero]; exact hq')
  rw [neg_zero] at h
  exact h.symm

/-- The circle of the missing points: over the angle `0` at the radius at which the chart has
size `r`. -/
theorem evenChart_eq_iff {r : ℝ} {q : Circle × ℂ} (hq : q ∈ evenChart.source) :
    (evenChart q).1 = 0 ∧ ‖(evenChart q).2‖ = r ↔
      (q.1 : ℂ).im = 0 ∧ ‖q.2‖ = r * torusChartDen 0 1 q := by
  have hd : 0 < torusChartDen 0 1 q := hq
  rw [evenChart_snd, norm_smul, Real.norm_of_nonneg (by positivity),
    show (evenChart q).1 = (q.1 : ℂ).im / torusChartDen 0 1 q by
      show _ / _ = _
      simp, div_eq_zero_iff, or_iff_left hd.ne', one_div_mul_eq_div, div_eq_iff hd.ne']

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L₀ : Link (𝓡 3) M n} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {m : ℕ}
  {T : Tube L₀} {o : Manifold.Orientation (𝓡 3) M} {L' : Link (𝓡 3) Y m}
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- The two Moebius coordinates of the disc differ by the composition with a homothety of the
half plane. -/
private theorem moebius_of_scaled {κ : ℝ} {ξ u w : ℂ} (h1 : ξ * (Complex.I + Complex.I * u) = u - 1)
    (h2 : ((κ : ℂ) * ξ) * (Complex.I + Complex.I * w) = w - 1) :
    w * ((1 + u) - κ * (u - 1)) = (1 + u) + κ * (u - 1) := by
  linear_combination (κ : ℂ) * (1 + w) * h1 - (1 + u) * h2

/-- **The band of two components is a solid torus less a circle around its core.** -/
theorem BallSum.exists_distinctChart (S : BallSum T o L' oY) (hne : S.comp 0 ≠ S.comp 1) :
    ∃ (J : Circle × ℂ → Y) (Ω : Set (Circle × ℂ)) (κ : ℝ), 0 < κ ∧ κ < 1 ∧ IsOpen Ω ∧
      (∀ q : Circle × ℂ, q ∈ Ω ↔ ¬ ((q.1 : ℂ).im = 0 ∧ ‖q.2‖ = κ ^ 2 * torusChartDen 0 1 q ∧
        q.2 ≠ 0)) ∧
      (∀ q ∈ Ω, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ J q) ∧ InjOn J Ω ∧
      J '' {q | q ∈ Ω ∧ q.2 ≠ 0} = S.toFun '' S.band ∧
      (∀ a : Circle, (a, (0 : ℂ)) ∈ Ω ∧ J (a, 0) ∈ L'.carrier ∧
        J (a, 0) ∈ S.toFun '' ((⋃ k, range (T (S.comp k))) \ S.openBalls)) ∧
      S.toFun '' (((⋃ k, range (T (S.comp k))) ∩ L₀.carrier) \ S.openBalls) ⊆
        range (fun a : Circle => J (a, 0)) ∧
      (∀ (a : Circle) (w : ℂ), 1 ≤ ‖w‖ →
        (a, w) ∈ Ω ∧ J (a, w) = S.toFun (tubeMap T (S.comp 1) (S.base 1) (a, w))) ∧
      ∀ (a : Circle) (w : ℂ), 1 ≤ ‖w‖ → ∃ q ∈ Ω,
        J q = S.toFun (tubeMap T (S.comp 0) (S.base 0) (a, w)) ∧
        (∃ k : ℝ, 0 < k ∧ q.2 = k • w) ∧
        discPoint q * (1 + κ ^ 2 - (1 - κ ^ 2) * discPoint (a, w)) =
          (1 - κ ^ 2 : ℂ) - (1 + κ ^ 2) * discPoint (a, w) := by
  classical
  obtain ⟨Q, κ, hκ, hQax, hQout, hQlin⟩ :=
    exists_sideDiffeo (c := 0) (s := 1) one_pos (by norm_num) S.size_pos S.size_le
  replace hQlin : ∀ X, sizeSq X ≤ 9 / 4 → Q (chartBall S.size X) ∈ evenChart.source ∧
      evenChart (Q (chartBall S.size X)) = κ • X := hQlin
  -- elementary facts
  set δ := S.size with hδdef
  have hδ := S.size_pos
  have hQfar : ∀ q : Circle × ℂ, 1 ≤ ‖q.2‖ → Q q = q := fun q hq => hQout q fun ⟨X, hX, e⟩ => by
    have h := norm_snd_lt_of_mem_chartBall hδ hX
    rw [e] at h
    linarith [S.size_le]
  have hQv : ∀ q : Circle × ℂ, ∃ k : ℝ, 0 < k ∧ (Q q).2 = k • q.2 := fun q =>
    hQax.exists_pos_smul Q.injective Q.continuous one_pos hQfar q.1 q.2
  have hQ0 : ∀ q : Circle × ℂ, (Q q).2 = 0 ↔ q.2 = 0 := fun q => by
    obtain ⟨k, hk, e⟩ := hQv q
    simp [e, hk.ne']
  have hQs0 : ∀ q : Circle × ℂ, (Q.symm q).2 = 0 ↔ q.2 = 0 := fun q => by
    conv_rhs => rw [← Q.apply_symm_apply q]
    rw [hQ0]
  have hκ1 : κ < 1 := by
    by_contra h
    have h1 : sizeSq ((0, (κ⁻¹ : ℝ)) : ℝ × ℂ) ≤ 9 / 4 := by
      have h2 : κ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (not_lt.1 h)
      simp only [sizeSq, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hκ.le)]
      nlinarith [inv_nonneg.2 hκ.le]
    obtain ⟨hs, he⟩ := hQlin _ h1
    refine notMem_of_mem_evenChart_target (evenChart.map_source hs) ?_
    erw [he]
    simp [abs_of_pos hκ, mul_inv_cancel₀ hκ.ne']
  set t : Fin 2 → Circle × ℂ → M := fun k => tubeMap T (S.comp k) (S.base k) with ht
  have hball : ∀ k X, ballChart T (S.comp k) (S.base k) δ X = t k (chartBall δ X) := fun k X =>
    ballChart_eq_tubeMap T _ _ _ _
  have hcomp : ∀ k k', S.comp k = S.comp k' → k = k' := fun k k' h => by
    fin_cases k <;> fin_cases k' <;> first | rfl | exact absurd h hne | exact absurd h.symm hne
  have hteq : ∀ k k' p p', t k p = t k' p' → k = k' ∧ p = p' := fun k k' p p' h => by
    obtain rfl := hcomp k k' (comp_eq_of_tubeMap_eq T h)
    exact ⟨rfl, ((tubeMap_eq_iff T).1 h).2⟩
  have hmem : ∀ (k : Fin 2) (p : Circle × ℂ) (A : Set (ℝ × ℂ)) (j : Fin 2),
      t k p ∈ ballChart T (S.comp j) (S.base j) δ '' A → k = j ∧ p ∈ chartBall δ '' A := by
    rintro k p A j ⟨X, hX, e⟩
    rw [hball] at e
    obtain ⟨rfl, rfl⟩ := hteq _ _ _ _ e
    exact ⟨rfl, X, hX, rfl⟩
  have hhalf : ∀ k p, p ∉ chartBall δ '' {X | sizeSq X ≤ 1 / 4} →
      t k p ∉ ⋃ j, ballChart T (S.comp j) (S.base j) δ '' {X | sizeSq X ≤ 1 / 4} :=
    fun k p hp h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hp (hmem k p _ j hj).2
  have hgd : ∀ k p, p ∉ chartBall δ '' {X | sizeSq X ≤ 1 / 4} →
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (S.toFun ∘ t k) p := fun k p hp =>
    IsLocalDiffeomorphAt.comp (𝓡 3) Y (isLocalDiffeomorph_tubeMap T _ _ p)
      (S.isLocalDiffeomorphAt _ (hhalf k p hp))
  have hchartInj : ∀ {X Z : ℝ × ℂ}, sizeSq X ≤ 4 → sizeSq Z ≤ 4 →
      chartBall δ X = chartBall δ Z → X = Z := by
    intro X Z hX hZ h
    have hb : ∀ W : ℝ × ℂ, sizeSq W ≤ 4 → |W.1| < Real.pi / δ := fun W hW => by
      have h1 : W.1 ^ 2 + ‖W.2‖ ^ 2 ≤ 4 := hW
      have h2 : |W.1| ≤ 2 := abs_le.2 ⟨by nlinarith [sq_nonneg ‖W.2‖],
        by nlinarith [sq_nonneg ‖W.2‖]⟩
      refine h2.trans_lt ((lt_div_iff₀ hδ).2 ?_)
      nlinarith [Real.pi_gt_three, S.size_le]
    exact injOn_chartBall hδ (hb X hX) (hb Z hZ) h
  -- the two formulas
  let Λ : Circle × ℂ → Circle × ℂ := fun q =>
    Q.symm (halfTurn (evenChart.symm ((κ ^ 2)⁻¹ • evenChart q)))
  let B : Set (Circle × ℂ) := chartBall δ '' {X | sizeSq X < 1}
  let J : Circle × ℂ → Y := fun q =>
    if Q.symm q ∈ B then S.toFun (t 0 (Λ q)) else S.toFun (t 1 (Q.symm q))
  let Ω : Set (Circle × ℂ) := {q | ¬ ((q.1 : ℂ).im = 0 ∧ ‖q.2‖ = κ ^ 2 * torusChartDen 0 1 q ∧
    q.2 ≠ 0)}
  have hκ2 : 0 < κ ^ 2 := by positivity
  have htarget : ∀ q ∈ evenChart.source,
      (q ∈ Ω ↔ (κ ^ 2)⁻¹ • evenChart q ∈ evenChart.target) := by
    intro q hq
    have hd : 0 < torusChartDen 0 1 q := hq
    constructor
    · intro hΩ
      refine mem_evenChart_target fun ⟨h1, h2⟩ => hΩ ?_
      rw [Prod.smul_fst, smul_eq_mul, mul_eq_zero, or_iff_right (inv_ne_zero hκ2.ne')] at h1
      rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_eq_iff_eq_mul₀ hκ2.ne', mul_one] at h2
      obtain ⟨h3, h4⟩ := (evenChart_eq_iff hq).1 ⟨h1, h2⟩
      exact ⟨h3, h4, norm_ne_zero_iff.1 (h4 ▸ (mul_pos hκ2 hd).ne')⟩
    · rintro h ⟨h3, h4, -⟩
      obtain ⟨h1, h2⟩ := (evenChart_eq_iff hq).2 ⟨h3, h4⟩
      refine notMem_of_mem_evenChart_target h ⟨by simp [h1], ?_⟩
      rw [Prod.smul_snd, norm_smul, h2, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hκ2.ne']
  have hΛval : ∀ X, sizeSq X ≤ 9 / 4 →
      evenChart.symm ((κ ^ 2)⁻¹ • evenChart (Q (chartBall δ X))) =
        evenChart.symm (κ⁻¹ • X) := fun X hX => by
    erw [(hQlin X hX).2, smul_smul]
    rw [show (κ ^ 2)⁻¹ * κ = κ⁻¹ by field_simp]
  -- in the shell the formulas agree
  have hK : ∀ X, 4 / 9 ≤ sizeSq X → sizeSq X ≤ 9 / 4 → X.1 ^ 2 + ‖X.2‖ ^ 2 ≠ 0 →
      Λ (Q (chartBall δ (invertBall X))) = chartBall δ X := by
    intro X h1 h2 _
    have h3 : sizeSq (invertBall X) ≤ 9 / 4 := by
      rw [sizeSq_invertBall, inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      exact h1
    obtain ⟨hs, he⟩ := hQlin X h2
    have hne0 : evenChart (Q (chartBall δ X)) ≠ 0 := fun h => by
      erw [he] at h
      rw [smul_eq_zero_iff_right hκ.ne', ← sizeSq_eq_zero_iff] at h
      linarith
    have hs' : halfTurn (Q (chartBall δ X)) ∈ evenChart.source := by
      have h := torusChartDen_eq_zero_iff (c := 0) (s := 1) (by norm_num)
        (halfTurn (Q (chartBall δ X)))
      refine h.1.lt_of_ne' fun e => hne0 ?_
      obtain ⟨e1, e2⟩ := h.2.1 e
      have e3 : Q (chartBall δ X) = (1, 0) := by
        refine Prod.ext (Subtype.ext ?_) e1
        rw [halfTurn_apply] at e2
        have e4 := congrArg Neg.neg e2
        simp at e4
        simpa using e4.trans (Complex.ext (by simp) (by simp))
      rw [e3]
      show torusChartMap 0 1 (1, 0) = 0
      simp [torusChartMap]
    show Q.symm (halfTurn (evenChart.symm _)) = _
    rw [hΛval _ h3, ← invertBall_smul hκ.ne']
    erw [← he, ← evenChart_halfTurn hs hs', evenChart.left_inv hs']
    rw [halfTurn_halfTurn, Q.symm_apply_apply]
  -- a point of the inner ball
  have hin : ∀ q ∈ Ω, ∀ Z, sizeSq Z < 9 / 4 → Q.symm q = chartBall δ Z →
      q ∈ evenChart.source ∧ evenChart q = κ • Z ∧
        (κ ^ 2)⁻¹ • evenChart q ∈ evenChart.target ∧
        halfTurn (Q (Λ q)) = evenChart.symm (κ⁻¹ • Z) ∧
        halfTurn (Q (Λ q)) ∈ evenChart.source ∧ evenChart (halfTurn (Q (Λ q))) = κ⁻¹ • Z ∧
        ∀ X, sizeSq X ≤ 9 / 4 → Λ q = chartBall δ X → X ≠ 0 ∧ Z = invertBall X := by
    intro q hq Z hZ e
    have hq' : Q (chartBall δ Z) = q := by rw [← e, Q.apply_symm_apply]
    obtain ⟨hs, he⟩ := hQlin Z hZ.le
    rw [hq'] at hs he
    have htg := (htarget q hs).1 hq
    have htg' : κ⁻¹ • Z ∈ evenChart.target := by
      erw [he, smul_smul] at htg
      rwa [show (κ ^ 2)⁻¹ * κ = κ⁻¹ by field_simp] at htg
    have h4 : halfTurn (Q (Λ q)) = evenChart.symm (κ⁻¹ • Z) := by
      show halfTurn (Q (Q.symm (halfTurn _))) = _
      rw [Q.apply_symm_apply, halfTurn_halfTurn, ← hq', hΛval _ hZ.le]
    have h5 : halfTurn (Q (Λ q)) ∈ evenChart.source := h4 ▸ evenChart.map_target htg'
    have h6 : evenChart (halfTurn (Q (Λ q))) = κ⁻¹ • Z := by
      rw [h4]
      exact evenChart.right_inv htg'
    refine ⟨hs, he, htg, h4, h5, h6, fun X hX hXe => ?_⟩
    rw [hXe] at h5 h6
    obtain ⟨hs', he'⟩ := hQlin X hX
    have hX0 : X ≠ 0 := by
      rintro rfl
      rw [smul_zero] at he'
      have e1 : Q (chartBall δ 0) = (1, 0) := by
        refine evenChart.injOn hs' ?_ ?_
        · rw [mem_evenChart_source, torusChartDen, coreRadius]
          simp
        · erw [he']
          show (0 : ℝ × ℂ) = torusChartMap 0 1 (1, 0)
          exact Prod.ext (by simp [torusChartMap]) (by simp [torusChartMap])
      rw [e1, mem_evenChart_source, torusChartDen, halfTurn_apply, coreRadius] at h5
      simp at h5
    refine ⟨hX0, ?_⟩
    have h7 := evenChart_halfTurn hs' h5
    erw [he'] at h7
    rw [invertBall_smul hκ.ne'] at h7
    exact smul_right_injective _ (inv_ne_zero hκ.ne') (h6.symm.trans h7)
  -- the lift
  let R : Circle × ℂ → M := fun q => if Q.symm q ∈ B then t 0 (Λ q) else t 1 (Q.symm q)
  have hJR : ∀ q, J q = S.toFun (R q) := fun q => by
    simp only [J, R]
    split_ifs <;> rfl
  have hΛout : ∀ q ∈ Ω, Q.symm q ∈ B → Λ q ∉ chartBall δ '' {X | sizeSq X ≤ 1} := by
    rintro q hq ⟨Z, hZ, e⟩ ⟨X, hX, eX⟩
    have hX' : sizeSq X ≤ 1 := hX
    have hZ' : sizeSq Z < 1 := hZ
    obtain ⟨-, -, -, -, -, -, hz⟩ := hin q hq Z (by linarith) e.symm
    obtain ⟨hX0, rfl⟩ := hz X (by linarith) eX.symm
    rw [sizeSq_invertBall] at hZ'
    have := (inv_lt_one₀ ((sizeSq_nonneg X).lt_of_ne' fun h => hX0 (sizeSq_eq_zero_iff.1 h))).1 hZ'
    linarith
  have hRdom : ∀ q ∈ Ω, R q ∈ (ballChart T (S.comp 0) (S.base 0) δ '' {X | sizeSq X ≤ 1} ∪
      ballChart T (S.comp 1) (S.base 1) δ '' {X | sizeSq X < 1})ᶜ := by
    intro q hq
    simp only [R]
    split_ifs with h
    · rintro (h' | h')
      · exact hΛout q hq h (hmem 0 _ _ 0 h').2
      · exact absurd (hmem 0 _ _ 1 h').1 (by decide)
    · rintro (h' | h')
      · exact absurd (hmem 1 _ _ 0 h').1 (by decide)
      · exact h (hmem 1 _ _ 1 h').2
  have hinj : InjOn J Ω := fun q hq q' hq' e => by
    rw [hJR, hJR] at e
    have e' := S.injOn (hRdom q hq) (hRdom q' hq') e
    simp only [R] at e'
    split_ifs at e' with h h'
    · obtain ⟨Z, hZ, eZ⟩ := h
      obtain ⟨Z', hZ', eZ'⟩ := h'
      have hZ1 : sizeSq Z < 1 := hZ
      have hZ1' : sizeSq Z' < 1 := hZ'
      obtain ⟨hs, he, -, -, -, h6, -⟩ := hin q hq Z (by linarith) eZ.symm
      obtain ⟨hs', he', -, -, -, h6', -⟩ := hin q' hq' Z' (by linarith) eZ'.symm
      rw [(hteq _ _ _ _ e').2] at h6
      rw [smul_right_injective _ (inv_ne_zero hκ.ne') (h6.symm.trans h6')] at he
      exact evenChart.injOn hs hs' (he.trans he'.symm)
    · exact absurd (hteq _ _ _ _ e').1 (by decide)
    · exact absurd (hteq _ _ _ _ e').1 (by decide)
    · exact Q.symm.injective (hteq _ _ _ _ e').2
  have hΩopen : IsOpen Ω := by
    have hP : IsClosed {q : Circle × ℂ | (q.1 : ℂ).im = 0 ∧
        ‖q.2‖ = κ ^ 2 * torusChartDen 0 1 q} :=
      (isClosed_eq (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst))
        continuous_const).inter (isClosed_eq continuous_snd.norm
          (continuous_const.mul (continuous_torusChartDen 0 1)))
    -- at the core the radius vanishes only at one point, away from the circle
    rw [isOpen_iff_mem_nhds]
    intro q hq
    by_cases hv : q.2 = 0
    · have hQq : ∀ᶠ p in 𝓝 q, ¬ ((p.1 : ℂ).im = 0 ∧ ‖p.2‖ = κ ^ 2 * torusChartDen 0 1 p ∧
          p.2 ≠ 0) := by
        by_cases hd : torusChartDen 0 1 q = 0
        · -- the point of angle half a turn: there the denominator is of second order
          obtain ⟨-, e⟩ := (torusChartDen_eq_zero_iff (c := 0) (s := 1) (by norm_num) q).2.1 hd
          have hre : ∀ᶠ p in 𝓝 q, (p.1 : ℂ).re < 0 :=
            (show Continuous fun p : Circle × ℂ => (p.1 : ℂ).re from
              Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)).continuousAt
              |>.eventually_lt continuousAt_const (show (q.1 : ℂ).re < 0 by simp [e])
          have hv1 : ∀ᶠ p in 𝓝 q, ‖p.2‖ < 1 :=
            (continuous_snd.norm).continuousAt.eventually_lt continuousAt_const (by simp [hv])
          filter_upwards [hre, hv1] with p hp hp1
          rintro ⟨h1, h2, h3⟩
          have ha := re_sq_add_im_sq p.1
          rw [h1] at ha
          have hx : (p.1 : ℂ).re = -1 := by nlinarith
          have hR := coreRadius_sq p.2
          have hR1 := one_le_coreRadius p.2
          have hn : 0 < ‖p.2‖ := norm_pos_iff.2 h3
          simp only [torusChartDen, hx, h1] at h2
          nlinarith [mul_lt_mul_of_pos_right hκ1 hκ,
            mul_nonneg hn.le (sub_nonneg.2 hp1.le)]
        · have hd' : 0 < κ ^ 2 * torusChartDen 0 1 q := mul_pos hκ2
            ((torusChartDen_eq_zero_iff (c := 0) (s := 1) (by norm_num) q).1.lt_of_ne' hd)
          have h := (continuous_snd.norm (f := fun p : Circle × ℂ => p.2)).continuousAt (x := q)
            |>.eventually_lt (continuous_const.mul (continuous_torusChartDen 0 1)).continuousAt
              (show ‖q.2‖ < κ ^ 2 * torusChartDen 0 1 q by rwa [hv, norm_zero])
          exact h.mono fun p hp h' => hp.ne h'.2.1
      exact hQq
    · refine Filter.mem_of_superset (hP.isOpen_compl.mem_nhds fun h => hq ⟨h.1, h.2, hv⟩) ?_
      exact fun p hp h => hp ⟨h.1, h.2.1⟩
  have hopen : IsOpen (chartBall δ '' {X | sizeSq X < 9 / 4}) := by
    have hc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (chartBall δ) := fun X => by
      have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞
          (fun X : ℝ × ℂ => δ • X) X := by
        simp only [← modelWithCornersSelf_prod]
        erw [chartedSpaceSelf_prod]
        exact (ContinuousLinearEquiv.smulLeft
          (Units.mk0 δ hδ.ne') : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ).toDiffeomorph.isLocalDiffeomorph X
      exact IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) h1
        ((Manifold.isLocalDiffeomorph_circleExp.prodMap
          (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) _)
    exact hc.isOpenMap _ (isOpen_lt continuous_sizeSq continuous_const)
  have hlocal : ∀ q ∈ Ω, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ J q := by
    intro q hq
    by_cases hq' : Q.symm q ∈ chartBall δ '' {X | sizeSq X < 9 / 4}
    · have hev : (fun p => S.toFun (t 0 (Λ p))) =ᶠ[𝓝 q] J := by
        filter_upwards [(hopen.preimage Q.symm.continuous).mem_nhds hq'] with p hp
        obtain ⟨Z, hZ, eZ⟩ := hp
        have hZ9 : sizeSq Z < 9 / 4 := hZ
        simp only [J]
        split_ifs with hpB
        · rfl
        have hZ1 : 1 ≤ sizeSq Z := not_lt.1 fun h => hpB ⟨Z, h, eZ⟩
        have hi : 4 / 9 ≤ sizeSq (invertBall Z) ∧ sizeSq (invertBall Z) ≤ 1 := by
          rw [sizeSq_invertBall]
          refine ⟨?_, inv_le_one_of_one_le₀ hZ1⟩
          rw [le_inv_comm₀ (by norm_num) (by linarith)]
          norm_num
          linarith
        have hk := hK (invertBall Z) hi.1 (by linarith) (ne_of_gt (by
          show 0 < sizeSq (invertBall Z)
          linarith))
        rw [invertBall_invertBall, eZ, Q.apply_symm_apply] at hk
        rw [hk, ← hball, S.apply_invert _ (by linarith) (by linarith), invertBall_invertBall,
          hball, eZ]
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ hev
      obtain ⟨Z, hZ, eZ⟩ := hq'
      obtain ⟨hs, he, htg, -, h5, -, hz⟩ := hin q hq Z hZ eZ.symm
      have hΛ : Λ q ∉ chartBall δ '' {X | sizeSq X ≤ 1 / 4} := by
        rintro ⟨X, hX, eX⟩
        have hX' : sizeSq X ≤ 1 / 4 := hX
        have hZ9 : sizeSq Z < 9 / 4 := hZ
        obtain ⟨hX0, rfl⟩ := hz X (by linarith) eX.symm
        rw [sizeSq_invertBall] at hZ9
        have hpos : 0 < sizeSq X :=
          (sizeSq_nonneg X).lt_of_ne' fun h => hX0 (sizeSq_eq_zero_iff.1 h)
        rw [inv_lt_comm₀ hpos (by norm_num)] at hZ9
        norm_num at hZ9
        linarith
      have h1 := PartialDiffeomorph.isLocalDiffeomorphAt _ _ ∞ evenChart hs
      have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞
          (fun X : ℝ × ℂ => (κ ^ 2)⁻¹ • X) (evenChart q) :=
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (κ ^ 2)⁻¹
          (inv_ne_zero hκ2.ne')) : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ).toDiffeomorph.isLocalDiffeomorph _
      have h3 := PartialDiffeomorph.isLocalDiffeomorphAt _ _ ∞ evenChart.symm htg
      exact IsLocalDiffeomorphAt.comp (𝓡 3) Y
        (IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)
          (IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)
            (IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)
              (IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) h1 h2) h3)
            (halfTurn.isLocalDiffeomorph _)) (Q.symm.isLocalDiffeomorph _))
        (hgd 0 _ hΛ)
    · have hcl : IsClosed (chartBall δ '' {X | sizeSq X ≤ 1}) := by
        refine (IsCompact.image ?_ ?_).isClosed
        · refine Metric.isCompact_of_isClosed_isBounded
            (isClosed_le continuous_sizeSq continuous_const)
            ((Metric.isBounded_closedBall (x := (0 : ℝ × ℂ)) (r := 1)).subset fun X hX => ?_)
          rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
          exact max_le (abs_fst_le_of_sizeSq_le hX) (norm_snd_le_of_sizeSq_le hX)
        · exact (Circle.exp.continuous.comp (continuous_const.mul continuous_fst)).prodMk
            (continuous_snd.const_smul δ)
      have hnot : Q.symm q ∉ chartBall δ '' {X | sizeSq X ≤ 1} := fun h =>
        hq' (image_mono (fun X (hX : sizeSq X ≤ 1) => hX.trans_lt (by norm_num)) h)
      have hev : (fun p => S.toFun (t 1 (Q.symm p))) =ᶠ[𝓝 q] J := by
        filter_upwards [(hcl.preimage Q.symm.continuous).isOpen_compl.mem_nhds hnot] with p hp
        simp only [J]
        rw [if_neg]
        exact fun h => hp (image_mono (fun X (hX : sizeSq X < 1) => hX.le) h)
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (𝓡 3) Y (Q.symm.isLocalDiffeomorph q) (hgd 1 _ ?_)) hev
      exact fun h => hnot (image_mono
        (fun X (hX : sizeSq X ≤ 1 / 4) => hX.trans (by norm_num)) h)
  have hR : ∀ q ∈ Ω, (R q ∈ ⋃ k, range (T (S.comp k))) ∧ R q ∉ S.openBalls ∧
      ((q.2 = 0 → R q ∈ L₀.carrier) ∧ (q.2 ≠ 0 → R q ∈ S.band)) := by
    intro q hq
    have hcore : ∀ (k : Fin 2) (a : Circle), t k (a, 0) ∈ L₀.carrier := fun k a =>
      mem_iUnion.2 ⟨S.comp k, _, (T.core _ _).symm⟩
    have hrange : ∀ k p, t k p ∈ ⋃ j, range (T (S.comp j)) := fun k p =>
      mem_iUnion.2 ⟨k, (range_tubeMap T _ _).le ⟨p, rfl⟩⟩
    have hband : ∀ k p, p.2 ≠ 0 → t k p ∉ S.openBalls → t k p ∈ S.band := fun k p hp h =>
      ⟨mem_iUnion.2 ⟨k, _, hp, rfl⟩, h⟩
    simp only [R]
    split_ifs with h
    · have hnb : t 0 (Λ q) ∉ S.openBalls := fun h' => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 h'
        exact hΛout q hq h (image_mono (fun X (hX : sizeSq X < 1) => hX.le) (hmem 0 _ _ j hj).2)
      obtain ⟨Z, hZ, eZ⟩ := h
      have hZ1 : sizeSq Z < 1 := hZ
      obtain ⟨hs, he, -, -, h5, h6, -⟩ := hin q hq Z (by linarith) eZ.symm
      have hz : (Λ q).2 = 0 ↔ q.2 = 0 := by
        have e1 : (halfTurn (Q (Λ q))).2 = 0 ↔ (Λ q).2 = 0 := hQ0 _
        have hd1 : torusChartDen 0 1 (halfTurn (Q (Λ q))) ≠ 0 := ne_of_gt h5
        have hd2 : torusChartDen 0 1 q ≠ 0 := ne_of_gt hs
        have e2 := congrArg Prod.snd h6
        have e3 := congrArg Prod.snd he
        erw [evenChart_snd] at e2 e3
        rw [← e1, ← smul_eq_zero_iff_right (one_div_ne_zero hd1), e2,
          ← smul_eq_zero_iff_right (one_div_ne_zero hd2) (m := q.2), e3,
          Prod.smul_snd, Prod.smul_snd, smul_eq_zero_iff_right (inv_ne_zero hκ.ne'),
          smul_eq_zero_iff_right hκ.ne']
      refine ⟨hrange 0 _, hnb, fun h0 => ?_, fun h0 => hband 0 _ (mt hz.1 h0) hnb⟩
      rw [show Λ q = ((Λ q).1, 0) from Prod.ext rfl (hz.2 h0)]
      exact hcore 0 _
    · have hnb : t 1 (Q.symm q) ∉ S.openBalls := fun h' => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 h'
        exact h (hmem 1 _ _ j hj).2
      refine ⟨hrange 1 _, hnb, fun h0 => ?_,
        fun h0 => hband 1 _ (mt (hQs0 q).1 h0) hnb⟩
      rw [show Q.symm q = ((Q.symm q).1, 0) from Prod.ext rfl ((hQs0 q).2 h0)]
      exact hcore 1 _
  -- the points of the first side off the closed ball
  have hside0 : ∀ p : Circle × ℂ, p ∉ chartBall δ '' {X | sizeSq X ≤ 1} →
      ∃ q ∈ Ω, (q.2 = 0 ↔ p.2 = 0) ∧ Q.symm q ∈ B ∧ Λ q = p ∧ q ∈ evenChart.source ∧
        (κ ^ 2)⁻¹ • evenChart q = evenChart (halfTurn (Q p)) := by
    intro p hpB
    have hpole : ∀ z : Circle × ℂ, z ∉ evenChart.source → z.2 = 0 ∧ (z.1 : ℂ) = -1 :=
        fun z hz => by
      have h := torusChartDen_eq_zero_iff (c := 0) (s := 1) (by norm_num) z
      obtain ⟨e1, e2⟩ := h.2.1 (le_antisymm (not_lt.1 hz) h.1)
      exact ⟨e1, e2.trans (Complex.ext (by simp) (by simp))⟩
    have hzero : torusChartMap 0 1 ((1 : Circle), (0 : ℂ)) = 0 := by simp [torusChartMap]
    have hs' : halfTurn (Q p) ∈ evenChart.source := by
      by_contra h
      obtain ⟨e1, e2⟩ := hpole _ h
      have e3 : Q p = ((1 : Circle), (0 : ℂ)) := Prod.ext (Subtype.ext (by
        have e4 := congrArg Neg.neg e2
        simpa [halfTurn_apply] using e4)) e1
      obtain ⟨hs0, he0⟩ := hQlin 0 (by rw [sizeSq_eq_zero_iff.2 rfl]; norm_num)
      refine hpB ⟨0, show sizeSq 0 ≤ 1 by rw [sizeSq_eq_zero_iff.2 rfl]; norm_num,
        Q.injective (evenChart.injOn hs0 (e3 ▸ ?_) ?_)⟩
      · show ((1 : Circle), (0 : ℂ)) ∈ evenChart.source
        rw [mem_evenChart_source, torusChartDen, coreRadius]
        simp
      · erw [he0, e3]
        rw [smul_zero]
        exact hzero.symm
    set W := evenChart (halfTurn (Q p)) with hW
    have hW2 : W.2 = 0 ↔ p.2 = 0 := by
      rw [hW, evenChart_snd, smul_eq_zero_iff_right (one_div_ne_zero (ne_of_gt hs'))]
      exact hQ0 p
    have hlt : sizeSq (κ • W) < 1 := by
      by_contra h
      have hsQ : Q p ∈ evenChart.source := by
        by_contra hQ
        obtain ⟨e1, e2⟩ := hpole _ hQ
        have e3 : halfTurn (Q p) = ((1 : Circle), (0 : ℂ)) :=
          Prod.ext (Subtype.ext (by simp [halfTurn_apply, e2])) (by rw [halfTurn_apply]; exact e1)
        have hW' : W = 0 := by
          rw [hW, e3]
          exact hzero
        rw [hW', smul_zero, sizeSq_eq_zero_iff.2 rfl] at h
        exact h one_pos
      have hinv : evenChart (Q p) = invertBall W := by
        rw [hW, evenChart_halfTurn hsQ hs', invertBall_invertBall]
      have hX1 : sizeSq (κ⁻¹ • invertBall W) ≤ 1 := by
        rw [← invertBall_smul hκ.ne', sizeSq_invertBall]
        exact inv_le_one_of_one_le₀ (not_lt.1 h)
      obtain ⟨hs2, he2⟩ := hQlin _ (hX1.trans (by norm_num))
      refine hpB ⟨_, hX1, Q.injective (evenChart.injOn hs2 hsQ ?_)⟩
      erw [he2]
      rw [smul_inv_smul₀ hκ.ne']
      exact hinv.symm
    obtain ⟨hs2, he2⟩ := hQlin (κ • W) (hlt.le.trans (by norm_num))
    set q := Q (chartBall δ (κ • W))
    have he3 : (κ ^ 2)⁻¹ • evenChart q = W := by
      erw [he2]
      rw [smul_smul, smul_smul, show (κ ^ 2)⁻¹ * κ * κ = 1 by field_simp, one_smul]
    have hqΩ : q ∈ Ω := (htarget q hs2).2 (by rw [he3]; exact evenChart.map_source hs')
    refine ⟨q, hqΩ, ?_, ⟨κ • W, hlt, (Q.symm_apply_apply _).symm⟩, ?_, hs2, he3⟩
    · rw [← hW2, ← he3, Prod.smul_snd, evenChart_snd,
        smul_eq_zero_iff_right (inv_ne_zero hκ2.ne'),
        smul_eq_zero_iff_right (one_div_ne_zero (ne_of_gt hs2))]
    · show Q.symm (halfTurn (evenChart.symm ((κ ^ 2)⁻¹ • evenChart q))) = p
      rw [he3, hW]
      erw [evenChart.left_inv hs']
      rw [halfTurn_halfTurn, Q.symm_apply_apply]
  have hside1 : ∀ p : Circle × ℂ, p ∉ B → Q p ∈ Ω ∧ J (Q p) = S.toFun (t 1 p) := by
    intro p hpB
    refine ⟨fun h => hpB ?_, ?_⟩
    · have hs : Q p ∈ evenChart.source := mem_evenChart_source_of_ne_zero h.2.2
      obtain ⟨h1, h2⟩ := (evenChart_eq_iff hs).2 ⟨h.1, h.2.1⟩
      set X := κ⁻¹ • evenChart (Q p)
      have hX : sizeSq X < 1 := by
        rw [sizeSq_smul, sizeSq, h1, h2,
          show κ⁻¹ ^ 2 * (0 ^ 2 + (κ ^ 2) ^ 2) = κ * κ by field_simp; ring]
        nlinarith [mul_lt_mul_of_pos_left hκ1 hκ]
      obtain ⟨hs2, he2⟩ := hQlin X (hX.le.trans (by norm_num))
      refine ⟨X, hX, Q.injective (evenChart.injOn hs2 hs ?_)⟩
      erw [he2]
      exact smul_inv_smul₀ hκ.ne' _
    · simp only [J]
      rw [Q.symm_apply_apply, if_neg hpB]
  have hend1 : ∀ (a : Circle) (w : ℂ), 1 ≤ ‖w‖ →
      (a, w) ∈ Ω ∧ J (a, w) = S.toFun (t 1 (a, w)) := fun a w hw => by
    have hB' : ((a, w) : Circle × ℂ) ∉ B := fun ⟨X, hX, e⟩ => by
      have hX' : sizeSq X < 1 := hX
      have h := norm_snd_lt_of_mem_chartBall hδ (X := X) (hX'.le.trans (by norm_num))
      rw [e] at h
      simp only at h
      linarith [S.size_le]
    have := hside1 (a, w) hB'
    rwa [hQfar _ hw] at this
  refine ⟨J, Ω, κ, hκ, hκ1, hΩopen, fun q => Iff.rfl, hlocal, hinj, ?_, fun a => ?_, ?_, hend1,
    fun a w hw => ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, ⟨hq, hv⟩, rfl⟩
      exact ⟨R q, (hR q hq).2.2.2 hv, (hJR q).symm⟩
    · rintro _ ⟨x, ⟨hx, hxB⟩, rfl⟩
      obtain ⟨k, ⟨θ, w⟩, hw, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨p, hp⟩ := (range_tubeMap T (S.comp k) (S.base k)).ge ⟨(θ, w), rfl⟩
      have hp2 : p.2 ≠ 0 := by
        have := (T.injective (show T (S.comp k) (_, p.2) = T (S.comp k) (θ, w) from hp)).2.1
        rw [this]
        exact hw
      rw [← hp] at hxB ⊢
      show S.toFun (t k p) ∈ _
      have hnot : p ∉ B := fun ⟨X, hX, e⟩ => hxB (mem_iUnion.2 ⟨k, X, hX, by
        rw [hball, e]⟩)
      fin_cases k
      · by_cases hcl : p ∈ chartBall δ '' {X | sizeSq X ≤ 1}
        · obtain ⟨X, hX, rfl⟩ := hcl
          have hX1 : sizeSq X = 1 := le_antisymm hX (not_lt.1 fun h => hnot ⟨X, h, rfl⟩)
          have hp1 : (chartBall δ (invertBall X)).2 ≠ 0 := by
            show δ • ((sizeSq X)⁻¹ • X.2) ≠ 0
            rw [hX1, inv_one, one_smul]
            exact hp2
          have hB1 : chartBall δ (invertBall X) ∉ B := fun ⟨Z, hZ, e⟩ => by
            have hi : sizeSq (invertBall X) = 1 := by rw [sizeSq_invertBall, hX1, inv_one]
            rw [hchartInj ((show sizeSq Z < 1 from hZ).le.trans (by norm_num))
              (by rw [hi]; norm_num) e] at hZ
            exact absurd hi (ne_of_lt hZ)
          obtain ⟨h1, h2⟩ := hside1 _ hB1
          refine ⟨_, ⟨h1, mt (hQ0 _).1 hp1⟩, h2.trans ?_⟩
          show _ = S.toFun (t 0 (chartBall δ X))
          rw [← hball, ← hball, S.apply_invert X (by rw [hX1]; norm_num) (by rw [hX1]; norm_num)]
        · obtain ⟨q, hq, hv, hqB, hΛq, -, -⟩ := hside0 p hcl
          refine ⟨q, ⟨hq, mt hv.1 hp2⟩, ?_⟩
          simp only [J]
          rw [if_pos hqB, hΛq]
          rfl
      · obtain ⟨h1, h2⟩ := hside1 p hnot
        exact ⟨Q p, ⟨h1, mt (hQ0 _).1 hp2⟩, h2⟩
  · have hΩ0 : ((a, (0 : ℂ)) : Circle × ℂ) ∈ Ω := fun h => h.2.2 rfl
    obtain ⟨hr, hnb, hcore, -⟩ := hR _ hΩ0
    refine ⟨hΩ0, ?_, ?_⟩
    · rw [hJR]
      exact (S.mem_carrier_iff _ (S.notMem_halfBalls hnb)).2 (hcore rfl)
    · rw [hJR]
      exact ⟨_, ⟨hr, hnb⟩, rfl⟩
  · rintro _ ⟨x, ⟨⟨hx, hxL⟩, hxB⟩, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨⟨a, w⟩, rfl⟩ := (range_tubeMap T (S.comp k) (S.base k)).ge hk
    obtain rfl : w = 0 := by
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 hxL
      rw [← T.core i s] at hs
      exact (T.injective hs).2.1.symm
    have hnot : ((a, 0) : Circle × ℂ) ∉ B := fun ⟨X, hX, e⟩ => hxB (mem_iUnion.2 ⟨k, X, hX, by
      rw [hball, e]⟩)
    have hfin : ∀ p : Circle × ℂ, p.2 = 0 → p ∉ B → S.toFun (t 1 p) ∈ range fun b => J (b, 0) :=
      fun p hp hpB => by
        refine ⟨(Q p).1, ?_⟩
        show J ((Q p).1, 0) = _
        rw [show ((Q p).1, (0 : ℂ)) = Q p from Prod.ext rfl ((hQ0 p).2 hp).symm]
        exact (hside1 p hpB).2
    fin_cases k
    · by_cases hcl : ((a, 0) : Circle × ℂ) ∈ chartBall δ '' {X | sizeSq X ≤ 1}
      · obtain ⟨X, hX, e⟩ := hcl
        have hX1 : sizeSq X = 1 := le_antisymm hX (not_lt.1 fun h => hnot ⟨X, h, e⟩)
        have h := hfin (chartBall δ (invertBall X)) ?_ ?_
        · rw [← hball, ← S.apply_invert X (by rw [hX1]; norm_num) (by rw [hX1]; norm_num),
            hball, e] at h
          exact h
        · show δ • ((sizeSq X)⁻¹ • X.2) = 0
          have e2 : δ • X.2 = 0 := congrArg Prod.snd e
          rw [hX1, inv_one, one_smul]
          exact e2
        · rintro ⟨Z, hZ, e'⟩
          have hi : sizeSq (invertBall X) = 1 := by rw [sizeSq_invertBall, hX1, inv_one]
          rw [hchartInj ((show sizeSq Z < 1 from hZ).le.trans (by norm_num))
            (by rw [hi]; norm_num) e'] at hZ
          exact absurd hi (ne_of_lt hZ)
      · obtain ⟨q, hq, hv, hqB, hΛq, -, -⟩ := hside0 _ hcl
        refine ⟨q.1, ?_⟩
        show J (q.1, 0) = _
        rw [show (q.1, (0 : ℂ)) = q from Prod.ext rfl (hv.2 rfl).symm]
        simp only [J]
        rw [if_pos hqB, hΛq]
        rfl
    · exact hfin _ rfl hnot
  · have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    have hcl : ((a, w) : Circle × ℂ) ∉ chartBall δ '' {X | sizeSq X ≤ 1} := fun ⟨X, hX, e⟩ => by
      have h := norm_snd_lt_of_mem_chartBall hδ
        (X := X) ((show sizeSq X ≤ 1 from hX).trans (by norm_num))
      rw [e] at h
      simp only at h
      linarith [S.size_le]
    obtain ⟨q, hq, hv, hqB, hΛq, hqs, hrel⟩ := hside0 (a, w) hcl
    refine ⟨q, hq, ?_, ?_, ?_⟩
    · simp only [J]
      rw [if_pos hqB, hΛq]
    all_goals rw [hQfar _ hw] at hrel
    all_goals
      have hs' : halfTurn (a, w) ∈ evenChart.source := mem_evenChart_source_of_ne_zero hw0
    · have h := congrArg Prod.snd hrel
      rw [Prod.smul_snd, evenChart_snd, evenChart_snd, smul_smul] at h
      have hk : 0 < (κ ^ 2)⁻¹ * (1 / torusChartDen 0 1 q) := by
        have : 0 < torusChartDen 0 1 q := hqs
        positivity
      refine ⟨((κ ^ 2)⁻¹ * (1 / torusChartDen 0 1 q))⁻¹ *
        (1 / torusChartDen 0 1 (halfTurn (a, w))), by
          have : 0 < torusChartDen 0 1 (halfTurn (a, w)) := hs'
          positivity, ?_⟩
      rw [mul_smul, eq_inv_smul_iff₀ hk.ne']
      exact h
    · have h1 := complex_torusChartMap (c := 0) (s := 1) one_pos (by norm_num) hs'
      have h2 := complex_torusChartMap (c := 0) (s := 1) one_pos (by norm_num) (q := q) hqs
      have hrel' : torusChartMap 0 1 q = (κ ^ 2) • torusChartMap 0 1 (halfTurn (a, w)) := by
        show evenChart q = (κ ^ 2) • evenChart (halfTurn (a, w))
        rw [← hrel, smul_inv_smul₀ hκ2.ne']
      have hI : ((⟨0, 1⟩ : ℂ)) = Complex.I := rfl
      have hI' : ((⟨0, -1⟩ : ℂ)) = -Complex.I := Complex.ext (by simp) (by simp)
      have hu : ((coreRadius (halfTurn (a, w)).2 - ‖(halfTurn (a, w)).2‖ : ℝ) : ℂ) *
          ((halfTurn (a, w)).1 : ℂ) = -discPoint (a, w) := by
        rw [halfTurn_apply, discPoint]
        simp
      rw [hI, hI', hu, neg_mul, sub_neg_eq_add] at h1
      rw [hrel', Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hκ2.le,
        show (⟨κ ^ 2 • (torusChartMap 0 1 (halfTurn (a, w))).1,
            κ ^ 2 * ‖(torusChartMap 0 1 (halfTurn (a, w))).2‖⟩ : ℂ) =
          ((κ ^ 2 : ℝ) : ℂ) * ⟨(torusChartMap 0 1 (halfTurn (a, w))).1,
            ‖(torusChartMap 0 1 (halfTurn (a, w))).2‖⟩ from
          Complex.ext (by simp [pow_two]) (by simp [pow_two]),
        hI, hI', show ((coreRadius q.2 - ‖q.2‖ : ℝ) : ℂ) * (q.1 : ℂ) = discPoint q from rfl,
        neg_mul, sub_neg_eq_add] at h2
      have h := moebius_of_scaled h1 h2
      push_cast at h
      linear_combination h

end SeibergWitten.TorsionSide.BallCut

end
