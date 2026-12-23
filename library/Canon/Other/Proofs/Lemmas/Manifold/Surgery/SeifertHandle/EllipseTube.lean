import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertHandle.EllipseChart

/-!
# Drawing in one ellipse

Round the first ellipse quarter the tube of diamonds `|N - 1| + v ≤ 1/20`, `N` the size of the
ellipse through the point, goes onto a tent over a band in the half-space, its levels shrinking to
a horizontal segment: the new coordinate along the segment is the angle round the ellipse. Outside
the tube the domain is pushed onto its side, moved by the chart and raised over the tent.

## Main definitions

* `Canon.SeifertHandle.tentRoot`: the level of a point of the tent;
* `Canon.SeifertHandle.firstMap`, `Canon.SeifertHandle.firstInv`: the map and its inverse.
-/

noncomputable section

open Set Filter Topology

namespace Canon.SeifertHandle

/-- Continuity on a part of the union of two closed sets is checked on each. -/
theorem continuousOn_of_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    {D A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hD : D ⊆ A ∪ B)
    (hfA : ContinuousOn f (D ∩ A)) (hfB : ContinuousOn f (D ∩ B)) : ContinuousOn f D := by
  classical
  intro x hx
  have key : ∀ C : Set X, IsClosed C → ContinuousOn f (D ∩ C) → ContinuousWithinAt f (D ∩ C) x :=
    fun C hC hf => if h : x ∈ C then hf x ⟨hx, h⟩ else
      continuousWithinAt_of_notMem_closure fun hcl =>
        h (hC.closure_subset (closure_mono inter_subset_right hcl))
  exact ((key A hA hfA).union (key B hB hfB)).mono fun y hy =>
    (hD hy).imp (fun h => ⟨hy, h⟩) fun h => ⟨hy, h⟩

/-- Raising a depth by `g`, fading out at depth `1 / 10`. -/
def pushUp (g v : ℝ) : ℝ := v + g * max 0 (1 - 10 * v)

/-- Lowering a depth by `g`, fading out at depth `1 / 10`. -/
def pushDown (g v : ℝ) : ℝ := v - g * max 0 ((1 / 10 - v) / (1 / 10 - g))

theorem pushUp_spec {g v : ℝ} (hg : g ∈ Icc (0 : ℝ) (1 / 20)) (hv : 0 ≤ v) :
    g ≤ pushUp g v ∧ pushDown g (pushUp g v) = v ∧ (pushUp g v = g ↔ v = 0) := by
  obtain ⟨g0, g1⟩ := hg
  rcases le_total v (1 / 10) with h | h
  · have e : pushUp g v = g + v * (1 - 10 * g) := by
      rw [pushUp, max_eq_right (by linarith)]; ring
    have hle : pushUp g v ≤ 1 / 10 := by rw [e]; nlinarith
    refine ⟨by rw [e]; nlinarith, ?_, ?_⟩
    · rw [pushDown, max_eq_right (div_nonneg (by linarith) (by linarith)), e,
        show (1 : ℝ) / 10 - g = (1 - 10 * g) / 10 by ring]
      have hd : 1 - g * 10 ≠ 0 := by linarith
      field_simp
      ring
    · rw [e]
      exact ⟨fun h' => by nlinarith, fun h' => by rw [h']; ring⟩
  · have e : pushUp g v = v := by rw [pushUp, max_eq_left (by linarith)]; ring
    rw [e]
    refine ⟨by linarith, ?_, fun h' => by linarith, fun h' => by linarith⟩
    rw [pushDown, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    ring

theorem pushDown_spec {g v : ℝ} (hg : g ∈ Icc (0 : ℝ) (1 / 20)) (hv : g ≤ v) :
    0 ≤ pushDown g v ∧ pushUp g (pushDown g v) = v ∧ (pushDown g v = 0 ↔ v = g) := by
  obtain ⟨g0, g1⟩ := hg
  have hd : 0 < 1 / 10 - g := by linarith
  rcases le_total v (1 / 10) with h | h
  · have e : pushDown g v = (v - g) / (1 - 10 * g) := by
      rw [pushDown, max_eq_right (div_nonneg (by linarith) hd.le),
        show (1 : ℝ) / 10 - g = (1 - 10 * g) / 10 by ring]
      have : 1 - g * 10 ≠ 0 := by linarith
      field_simp
      ring
    have h10 : 0 < 1 - 10 * g := by linarith
    have hle : pushDown g v ≤ 1 / 10 := by rw [e, div_le_iff₀ h10]; nlinarith
    refine ⟨by rw [e]; exact div_nonneg (by linarith) h10.le, ?_, ?_⟩
    · rw [pushUp, max_eq_right (by linarith), e]
      have : 1 - g * 10 ≠ 0 := by linarith
      field_simp
      ring
    · rw [e, div_eq_zero_iff, or_iff_left h10.ne', sub_eq_zero]
  · have e : pushDown g v = v := by
      rw [pushDown, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)]; ring
    rw [e]
    refine ⟨by linarith, ?_, fun h' => by linarith, fun h' => by linarith⟩
    rw [pushUp, max_eq_left (by linarith)]; ring

theorem pushDown_zero (v : ℝ) : pushDown 0 v = v := by simp [pushDown]

theorem pushUp_zero (v : ℝ) : pushUp 0 v = v := by simp [pushUp]

/-- The height over the side of the tube about the ellipse. -/
def tubeProfile (u φ : ℝ) : ℝ := max 0 (1 / 20 - |ellipseSize u φ - 1|)

theorem tubeProfile_mem (u φ : ℝ) : tubeProfile u φ ∈ Icc (0 : ℝ) (1 / 20) :=
  ⟨le_max_left _ _, max_le (by norm_num) (by linarith [abs_nonneg (ellipseSize u φ - 1)])⟩

/-- The place across the band, from `-1` to `1`. -/
def bandAcross (ρ : ℝ) : ℝ := 20 * (ρ - 1 / 3)

/-- The height of the band. -/
def bandHeight (ρ : ℝ) : ℝ := max (1 / 2 + 3 * ρ / 4) (1 / 2)

theorem bandHeight_pos (ρ : ℝ) : 0 < bandHeight ρ := lt_max_of_lt_right (by norm_num)

theorem bandHeight_of_abs_le {ρ : ℝ} (h : |bandAcross ρ| ≤ 1) :
    bandHeight ρ = 1 / 2 + 3 * ρ / 4 := by
  rw [bandHeight, max_eq_left]
  obtain ⟨h1, -⟩ := abs_le.1 h
  rw [bandAcross] at h1
  linarith

/-- The height of the tent over a point of the boundary. -/
def tentProfile (ρ s : ℝ) : ℝ :=
  1 / 10 * (max 0 (1 - |bandAcross ρ|) * max 0 (1 / 2 - |s / bandHeight ρ - 1 / 2|))

theorem tentProfile_mem (ρ s : ℝ) : tentProfile ρ s ∈ Icc (0 : ℝ) (1 / 20) := by
  have a0 := le_max_left (0 : ℝ) (1 - |bandAcross ρ|)
  have a1 : max 0 (1 - |bandAcross ρ|) ≤ 1 :=
    max_le zero_le_one (by linarith [abs_nonneg (bandAcross ρ)])
  have b0 := le_max_left (0 : ℝ) (1 / 2 - |s / bandHeight ρ - 1 / 2|)
  have b1 : max 0 (1 / 2 - |s / bandHeight ρ - 1 / 2|) ≤ 1 / 2 :=
    max_le (by norm_num) (by linarith [abs_nonneg (s / bandHeight ρ - 1 / 2)])
  exact ⟨mul_nonneg (by norm_num) (mul_nonneg a0 b0), by unfold tentProfile; nlinarith⟩

/-- The level of the point of the tent at `Y` across, `D` from the middle and `τ` deep. -/
def tentRoot (Y D τ : ℝ) : ℝ :=
  -((1 - 2 * Y) / 2 - D - τ) +
    √(((1 - 2 * Y) / 2 - D - τ) ^ 2 + 2 * (D * (1 - 2 * Y) + τ))

theorem tentRoot_eq {Y D τ r : ℝ} (hY : 2 * Y ≤ 1 + r) (hD : 2 * D ≤ r) (hr : 0 ≤ r)
    (h : τ * (1 + r) = (1 + r - 2 * Y) * (r / 2 - D)) (hY0 : 0 ≤ Y) :
    tentRoot Y D τ = r := by
  have hτ : τ ≤ r / 2 - D := by nlinarith
  have hrb : 0 ≤ r + ((1 - 2 * Y) / 2 - D - τ) := by linarith
  have e : ((1 - 2 * Y) / 2 - D - τ) ^ 2 + 2 * (D * (1 - 2 * Y) + τ) =
      (r + ((1 - 2 * Y) / 2 - D - τ)) ^ 2 := by nlinarith
  rw [tentRoot, e, Real.sqrt_sq hrb]
  ring

theorem tentRoot_spec {Y D τ : ℝ} (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) (hD0 : 0 ≤ D) (hD1 : D ≤ 1 / 2)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ (1 - Y) * (1 / 2 - D))
    (hne : ¬(τ = 0 ∧ D = 0 ∧ Y ≤ 1 / 2)) :
    0 < tentRoot Y D τ ∧ tentRoot Y D τ ≤ 1 ∧ 2 * Y ≤ 1 + tentRoot Y D τ ∧
      2 * D ≤ tentRoot Y D τ ∧
        τ * (1 + tentRoot Y D τ) = (1 + tentRoot Y D τ - 2 * Y) * (tentRoot Y D τ / 2 - D) := by
  set q := 1 - 2 * Y with hq
  set b := q / 2 - D - τ with hb
  set c := b ^ 2 + 2 * (D * q + τ) with hc
  have hr : tentRoot Y D τ = -b + √c := rfl
  have h2D : (2 * D + b) ^ 2 ≤ c := by nlinarith
  have hq2 : (-q + b) ^ 2 ≤ c := by nlinarith
  have hc0 : 0 ≤ c := (sq_nonneg _).trans h2D
  have h1 : c ≤ (1 + b) ^ 2 := by nlinarith
  have hb1 : 0 ≤ 1 + b := by nlinarith
  have hs := Real.sq_sqrt hc0
  have l₁ := Real.abs_le_sqrt h2D
  have l₂ := Real.abs_le_sqrt hq2
  rw [abs_le] at l₁ l₂
  rw [hr]
  refine ⟨?_, ?_, by linarith, by linarith, by nlinarith⟩
  · rcases hD0.eq_or_lt with hD | hD
    · rcases lt_or_ge q 0 with hq0 | hq0
      · linarith
      · have hτ : 0 < τ := lt_of_le_of_ne hτ0 fun e => hne ⟨e.symm, hD.symm, by linarith⟩
        have : |b| < √c := by
          rw [← Real.sqrt_sq (abs_nonneg b), sq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg b) (by rw [hc, ← hD]; linarith)
        linarith [le_abs_self b]
    · linarith
  · linarith [(Real.sqrt_le_iff (y := 1 + b)).2 ⟨hb1, h1⟩]

/-- The first ellipse quarter in the quadrant domain. -/
def firstArc : Set (ℝ × ℝ × ℝ) := {p | p.2.1 = 0 ∧ ellipseSize p.1 p.2.2 = 1}

/-- The segment to which the first ellipse quarter is drawn in. -/
def firstSegment : Set (ℝ × ℝ × ℝ) :=
  {q | q.2.2 = 0 ∧ |bandAcross q.1| ≤ 1 / 2 ∧ q.2.1 / bandHeight q.1 = 1 / 2}

/-- The tube of diamonds about the first ellipse quarter. -/
def diamondTube : Set (ℝ × ℝ × ℝ) := {p | |ellipseSize p.1 p.2.2 - 1| + p.2.1 ≤ 1 / 20}

/-- The tent over the band. -/
def tent : Set (ℝ × ℝ × ℝ) :=
  {q | q.2.2 ≤ tentProfile q.1 q.2.1 ∧ |bandAcross q.1| ≤ 1 ∧
    |q.2.1 / bandHeight q.1 - 1 / 2| ≤ 1 / 2}

/-- The collapse of the tube onto the tent, from the radius `r`, the angle `ω` across and the
place `t` along the ellipse. -/
def tentPoint (r ω t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 3 + ω * (1 + r) / 40, bandHeight (1 / 3 + ω * (1 + r) / 40) * (1 / 2 + r * (t - 1 / 2)),
    1 / 10 * (r * (1 - |ω|) * (1 / 2 - |t - 1 / 2|)))

/-- The map of the tube onto the tent. -/
def collapse (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  tentPoint (20 * (|ellipseSize p.1 p.2.2 - 1| + p.2.1))
    ((ellipseSize p.1 p.2.2 - 1) / (|ellipseSize p.1 p.2.2 - 1| + p.2.1))
    (p.2.2 / (3 / 4 * ellipseSize p.1 p.2.2))

/-- The inverse of the collapse. -/
def collapseInv (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let r := tentRoot |bandAcross q.1| |q.2.1 / bandHeight q.1 - 1 / 2| (10 * q.2.2)
  let ω := 2 * bandAcross q.1 / (1 + r)
  let t := 1 / 2 + (q.2.1 / bandHeight q.1 - 1 / 2) / r
  ((1 + r * ω / 20) * √(1 - t ^ 2), r * (1 - |ω|) / 20, 3 / 4 * (1 + r * ω / 20) * t)

theorem tube_coords {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (ht : p ∈ diamondTube) (hA : p ∉ firstArc) :
    (20 * (|ellipseSize p.1 p.2.2 - 1| + p.2.1)) ∈ Ioc (0 : ℝ) 1 ∧
      |(ellipseSize p.1 p.2.2 - 1) / (|ellipseSize p.1 p.2.2 - 1| + p.2.1)| ≤ 1 ∧
        p.2.2 / (3 / 4 * ellipseSize p.1 p.2.2) ∈ Icc (0 : ℝ) 1 ∧
          19 / 20 ≤ ellipseSize p.1 p.2.2 ∧ ellipseSize p.1 p.2.2 ≤ 21 / 20 := by
  obtain ⟨hu, hv, hφ0, -⟩ := hp
  have hsum : 0 < |ellipseSize p.1 p.2.2 - 1| + p.2.1 := by
    rcases (add_nonneg (abs_nonneg (ellipseSize p.1 p.2.2 - 1)) hv).eq_or_lt with h | h
    · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) hv).1 h.symm
      exact absurd ⟨h2, sub_eq_zero.1 (abs_eq_zero.1 h1)⟩ hA
    · exact h
  have hN := abs_le.1 (show |ellipseSize p.1 p.2.2 - 1| ≤ 1 / 20 by
    linarith [show |ellipseSize p.1 p.2.2 - 1| + p.2.1 ≤ 1 / 20 from ht])
  refine ⟨⟨by linarith, by linarith [show |ellipseSize p.1 p.2.2 - 1| + p.2.1 ≤ 1 / 20 from ht]⟩,
    ?_, ⟨div_nonneg hφ0 (by linarith), ?_⟩, by linarith, by linarith⟩
  · rw [abs_div, abs_of_pos hsum, div_le_one hsum]; linarith
  · rw [div_le_one (by linarith)]
    have := (le_ellipseSize (u := p.1) (φ := p.2.2)).2
    rw [abs_of_nonneg (by linarith)] at this
    linarith

theorem tentPoint_coords {r ω t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    bandAcross (tentPoint r ω t).1 = ω * (1 + r) / 2 ∧
      (tentPoint r ω t).2.1 / bandHeight (tentPoint r ω t).1 = 1 / 2 + r * (t - 1 / 2) ∧
        |bandAcross (tentPoint r ω t).1| = |ω| * (1 + r) / 2 ∧
          |bandAcross (tentPoint r ω t).1| ≤ |ω| := by
  have e : bandAcross (tentPoint r ω t).1 = ω * (1 + r) / 2 := by
    simp only [tentPoint, bandAcross]; ring
  have e' : |bandAcross (tentPoint r ω t).1| = |ω| * (1 + r) / 2 := by
    rw [e, abs_div, abs_mul, abs_of_nonneg (by linarith [hr.1] : 0 ≤ 1 + r), abs_two]
  refine ⟨e, ?_, e', ?_⟩
  · simp only [tentPoint]
    rw [mul_div_cancel_left₀ _ (bandHeight_pos _).ne']
  · rw [e']; nlinarith [abs_nonneg ω, hr.2]

theorem tentPoint_mem {r ω t : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hω : |ω| ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : tentPoint r ω t ∈ tent ∧ tentPoint r ω t ∈ halfSpace ∧
      tentPoint r ω t ∉ firstSegment := by
  obtain ⟨e, eT, eY, hY⟩ := tentPoint_coords (ω := ω) (t := t) (Ioc_subset_Icc_self hr)
  have hD : |t - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hD' : |r * (t - 1 / 2)| ≤ |t - 1 / 2| := by
    rw [abs_mul, abs_of_pos hr.1]; exact mul_le_of_le_one_left (abs_nonneg _) hr.2
  have hω0 := abs_nonneg ω
  refine ⟨⟨?_, hY.trans hω, ?_⟩, ?_, fun h => ?_⟩
  · rw [tentProfile, eT, add_sub_cancel_left, max_eq_right (by linarith),
      max_eq_right (by linarith)]
    show 1 / 10 * (r * (1 - |ω|) * (1 / 2 - |t - 1 / 2|)) ≤ _
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (by linarith) (by linarith) (by linarith))
      (by norm_num)
    nlinarith [hr.2]
  · rw [eT, add_sub_cancel_left]; linarith
  · exact mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg hr.1.le (by linarith)) (by linarith))
  · obtain ⟨h0, hX, hT⟩ := h
    rw [eT, add_eq_left] at hT
    have ht2 : t = 1 / 2 := by
      rcases mul_eq_zero.1 hT with h | h <;> linarith [hr.1]
    rw [eY] at hX
    have : (1 / 10 : ℝ) * (r * (1 - |ω|) * (1 / 2 - |t - 1 / 2|)) = 0 := h0
    rw [ht2, sub_self, abs_zero] at this
    have h1 : |ω| = 1 := by
      by_contra hc
      have : (0 : ℝ) < 1 / 10 * (r * (1 - |ω|) * (1 / 2 - 0)) :=
        mul_pos (by norm_num) (mul_pos (mul_pos hr.1 (by
          rcases hω.lt_or_eq with h | h
          · linarith
          · exact absurd h hc)) (by norm_num))
      linarith
    rw [h1] at hX
    linarith [hr.1]

theorem tentRoot_tentPoint {r ω t : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hω : |ω| ≤ 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    tentRoot |bandAcross (tentPoint r ω t).1|
      |(tentPoint r ω t).2.1 / bandHeight (tentPoint r ω t).1 - 1 / 2|
        (10 * (tentPoint r ω t).2.2) = r := by
  obtain ⟨-, eT, eY, -⟩ := tentPoint_coords (ω := ω) (t := t) (Ioc_subset_Icc_self hr)
  rw [eT, add_sub_cancel_left, eY, abs_mul, abs_of_pos hr.1]
  have hD : |t - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine tentRoot_eq (by nlinarith [abs_nonneg ω, hr.1]) (by nlinarith [hr.1]) hr.1.le ?_
    (by have := abs_nonneg ω; nlinarith [hr.1])
  simp only [tentPoint]
  ring

theorem tent_root_spec {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) (ht : q ∈ tent)
    (hS : q ∉ firstSegment) :
    0 < tentRoot |bandAcross q.1| |q.2.1 / bandHeight q.1 - 1 / 2| (10 * q.2.2) ∧
      tentRoot |bandAcross q.1| |q.2.1 / bandHeight q.1 - 1 / 2| (10 * q.2.2) ≤ 1 ∧
      2 * |bandAcross q.1| ≤
        1 + tentRoot |bandAcross q.1| |q.2.1 / bandHeight q.1 - 1 / 2| (10 * q.2.2) ∧
      2 * |q.2.1 / bandHeight q.1 - 1 / 2| ≤
        tentRoot |bandAcross q.1| |q.2.1 / bandHeight q.1 - 1 / 2| (10 * q.2.2) ∧
      10 * q.2.2 * (1 + tentRoot |bandAcross q.1| |q.2.1 / bandHeight q.1 - 1 / 2| (10 * q.2.2)) =
        (1 + tentRoot |bandAcross q.1| |q.2.1 / bandHeight q.1 - 1 / 2| (10 * q.2.2) -
          2 * |bandAcross q.1|) *
          (tentRoot |bandAcross q.1| |q.2.1 / bandHeight q.1 - 1 / 2| (10 * q.2.2) / 2 -
            |q.2.1 / bandHeight q.1 - 1 / 2|) := by
  obtain ⟨hτG, hX, hT⟩ := ht
  have hτ0 : (0 : ℝ) ≤ q.2.2 := hq
  rw [tentProfile, max_eq_right (by linarith), max_eq_right (by linarith)] at hτG
  exact tentRoot_spec (abs_nonneg _) hX (abs_nonneg _) hT (by linarith) (by linarith)
    fun ⟨e1, e2, e3⟩ => hS ⟨by linarith, e3, sub_eq_zero.1 (abs_eq_zero.1 e2)⟩

theorem collapseInv_collapse {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (ht : p ∈ diamondTube)
    (hA : p ∉ firstArc) : collapseInv (collapse p) = p := by
  obtain ⟨hr, hω, htm, hN, -⟩ := tube_coords hp ht hA
  obtain ⟨u, v, φ⟩ := p
  obtain ⟨hu, hv, -, -⟩ := hp
  simp only at hr hω htm hN hu hv
  simp only [collapse]
  set N := ellipseSize u φ with hNdef
  set r := 20 * (|N - 1| + v) with hrdef
  set ω := (N - 1) / (|N - 1| + v) with hωdef
  set t := φ / (3 / 4 * N) with htdef
  obtain ⟨e, eT, eY, -⟩ := tentPoint_coords (ω := ω) (t := t) (Ioc_subset_Icc_self hr)
  have hroot := tentRoot_tentPoint hr hω htm
  have hsum : 0 < |N - 1| + v := by linarith [hr.1]
  have hrω : r * ω / 20 = N - 1 := by rw [hrdef, hωdef]; field_simp
  simp only [collapseInv]
  rw [hroot]
  simp only [e, eT, add_sub_cancel_left]
  have hr1 : (1 + r) ≠ 0 := by linarith [hr.1]
  have eω : 2 * (ω * (1 + r) / 2) / (1 + r) = ω := by field_simp
  have et : 1 / 2 + r * (t - 1 / 2) / r = t := by
    rw [mul_div_cancel_left₀ _ hr.1.ne']; ring
  rw [eω, et, hrω, add_sub_cancel]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show N * √(1 - t ^ 2) = u
    have hsq := ellipseSize_sq u φ
    rw [← hNdef] at hsq
    have : 1 - t ^ 2 = (u / N) ^ 2 := by
      rw [htdef]; field_simp; linarith
    rw [this, Real.sqrt_sq (div_nonneg hu (by linarith))]
    field_simp
  · show r * (1 - |ω|) / 20 = v
    rw [hωdef, abs_div, abs_of_pos hsum, hrdef]
    field_simp
    ring
  · show 3 / 4 * N * t = φ
    rw [htdef]; field_simp

theorem collapse_collapseInv {q : ℝ × ℝ × ℝ} (hq : q ∈ halfSpace) (ht : q ∈ tent)
    (hS : q ∉ firstSegment) : collapseInv q ∈ box ∧ collapseInv q ∈ diamondTube ∧
      collapseInv q ∉ firstArc ∧ collapse (collapseInv q) = q := by
  obtain ⟨ρ, s, τ⟩ := q
  obtain ⟨r0, r1, rY, rD, re⟩ := tent_root_spec hq ht hS
  simp only at r0 r1 rY rD re
  set X := bandAcross ρ with hXdef
  set T := s / bandHeight ρ with hTdef
  simp only [collapseInv]
  set r := tentRoot |X| |T - 1 / 2| (10 * τ) with hrdef
  set ω := 2 * X / (1 + r) with hωdef
  set t := 1 / 2 + (T - 1 / 2) / r with htdef
  have hω : |ω| = 2 * |X| / (1 + r) := by
    rw [hωdef, abs_div, abs_mul, abs_two, abs_of_pos (by linarith : 0 < 1 + r)]
  have hω1 : |ω| ≤ 1 := by rw [hω, div_le_one (by linarith)]; linarith
  have htd : |t - 1 / 2| = |T - 1 / 2| / r := by
    rw [htdef, add_sub_cancel_left, abs_div, abs_of_pos r0]
  have ht1 : |t - 1 / 2| ≤ 1 / 2 := by rw [htd, div_le_iff₀ r0]; linarith
  have ht' := abs_le.1 ht1
  obtain ⟨hω', hω''⟩ := abs_le.1 hω1
  set N := 1 + r * ω / 20 with hNdef
  have hN : 19 / 20 ≤ N := by nlinarith
  have hN' : N ≤ 21 / 20 := by nlinarith
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hsize : ellipseSize (N * √(1 - t ^ 2)) (3 / 4 * N * t) = N := by
    rw [ellipseSize, mul_pow, Real.sq_sqrt ht2, show N ^ 2 * (1 - t ^ 2) +
      (4 * (3 / 4 * N * t) / 3) ^ 2 = N ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hsum : |N - 1| + r * (1 - |ω|) / 20 = r / 20 := by
    rw [hNdef, add_sub_cancel_left, abs_div, abs_mul, abs_of_pos r0,
      abs_of_pos (by norm_num : (0 : ℝ) < 20)]
    ring
  refine ⟨⟨mul_nonneg (by linarith) (Real.sqrt_nonneg _),
    div_nonneg (mul_nonneg r0.le (by linarith)) (by norm_num),
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith), ?_⟩, ?_, ?_, ?_⟩
  · show 3 / 4 * N * t ≤ 1
    nlinarith
  · show |ellipseSize _ _ - 1| + _ ≤ _
    rw [hsize]; linarith
  · rintro ⟨h1, h2⟩
    simp only at h1 h2
    rw [hsize] at h2
    rw [h2, sub_self, abs_zero] at hsum
    linarith
  · simp only [collapse, hsize, hsum]
    have e1 : 20 * (r / 20) = r := by ring
    have e2 : (N - 1) / (r / 20) = ω := by rw [hNdef]; field_simp; ring
    have e3 : 3 / 4 * N * t / (3 / 4 * N) = t := mul_div_cancel_left₀ _ (by linarith)
    rw [e1, e2, e3]
    have eρ : 1 / 3 + ω * (1 + r) / 40 = ρ := by
      rw [hωdef, hXdef, bandAcross]; field_simp; ring
    simp only [tentPoint, eρ]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show bandHeight ρ * (1 / 2 + r * (t - 1 / 2)) = s
      rw [htdef, add_sub_cancel_left, mul_div_cancel₀ _ r0.ne', add_sub_cancel, hTdef,
        mul_div_cancel₀ _ (bandHeight_pos ρ).ne']
    · show 1 / 10 * (r * (1 - |ω|) * (1 / 2 - |t - 1 / 2|)) = τ
      rw [hω, htd, show r * (1 - 2 * |X| / (1 + r)) * (1 / 2 - |T - 1 / 2| / r) =
        (1 + r - 2 * |X|) * (r / 2 - |T - 1 / 2|) / (1 + r) by field_simp,
        ← re, mul_div_cancel_right₀ _ (by linarith : (1 + r) ≠ 0)]
      ring

end Canon.SeifertHandle

end
