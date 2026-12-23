/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.EndNormal.Window
import Canon.Lemmas.Skein.Wall.IsotopicTrans

/-!
# An end window of a boundary tangle is made straight

Let the rectangle `j` of a parametrisation of a boundary tangle leave its end `e` along a
vertical ribbon over a plane curve `τ ↦ (X₀ τ, Y₀ τ)` of a chart `ψ` at the boundary, with the
middle heights `Z₀ τ` read through a change of heights `f`.  The tangle is isotopic to one whose
rectangle `j` leaves the end along the ribbon of constant height over the segment orthogonal to
the boundary: `τ ↦ ((X₁ τ, Y₀ 0), Z₀ 0)` with `X₁` increasing.  The end may be tangent to the
boundary; it is first made transverse.

## Main results

* `Skein.KRel.exists_isotopicB_endWindow_transverse`: where the plane curve is a graph over the
  boundary coordinate, the end is made transverse to the boundary.
* `Skein.KRel.exists_isotopicB_endWindow_straight`: a transverse end is made straight.
* `Skein.KRel.exists_isotopicB_straightEnd`: an immersed end is made straight.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **An end is made transverse to the boundary.**  Let the rectangle `j` leave its end `e`
along the ribbon `(X₀, Y₀, Z₀)` of the chart `ψ × f` as far as the distance `w`, and let the
boundary coordinate `Y₀` have nonzero derivative at the end.  Then the tangle is isotopic to one
whose rectangle `j` leaves the end along a ribbon `(X₁, Y₀, Z₀)`, as far as a distance `w₁`,
with `X₁` of positive derivative at the end; the new parametrisation is the old one at the
parameters of the rectangle `j` at a distance more than `v₀` from the end, and on the other
rectangles. -/
theorem exists_isotopicB_endWindow_transverse [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) (hp : IsTangleParam I (I.boundary S) c a) {j : Fin m} {e : Bool}
    {w : ℝ} {X₀ Y₀ Z₀ : ℝ → ℝ} (hw : 0 < w) (hw1 : w < 1)
    (hwin : ∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (fromEnd e τ, s) = halfChart ψ f (curveRibbon X₀ Y₀ Z₀ (τ, s)))
    (hX : ContDiff ℝ ∞ X₀) (hY : ContDiff ℝ ∞ Y₀) (hZ : ContDiff ℝ ∞ Z₀) (hX0 : X₀ 0 = 0)
    (hXpos : ∀ τ ∈ Ioc (0 : ℝ) w, 0 < X₀ τ)
    (hbox : ∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1, curveRibbon X₀ Y₀ Z₀ (τ, s) ∈ halfBox)
    (hY' : deriv Y₀ 0 ≠ 0) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ∃ (a₁ : Fin m → ℝ × ℝ → S × ℝ) (h₁ : IsTangleParam I (I.boundary S) c a₁) (w₁ : ℝ)
      (X₁ : ℝ → ℝ),
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h₁ σ)) ∧
      0 < w₁ ∧ w₁ ≤ w ∧ ContDiff ℝ ∞ X₁ ∧ X₁ 0 = 0 ∧ (∀ τ ∈ Ioc (0 : ℝ) w₁, 0 < X₁ τ) ∧
      0 < deriv X₁ 0 ∧
      (∀ τ ∈ Icc (0 : ℝ) w₁, ∀ s ∈ Icc (-1 : ℝ) 1,
        a₁ j (fromEnd e τ, s) = halfChart ψ f (curveRibbon X₁ Y₀ Z₀ (τ, s))) ∧
      (∀ τ ∈ Icc (0 : ℝ) w₁, ∀ s ∈ Icc (-1 : ℝ) 1, curveRibbon X₁ Y₀ Z₀ (τ, s) ∈ halfBox) ∧
      (∀ j' p, (j' = j → v₀ < fromEnd e p.1) → a₁ j' p = a j' p) ∧
      ∀ j', ∀ p ∈ bandRect, a₁ j' p = a j' p ∨ (a₁ j' p).1 ∈ ψ '' standardHalfDisc := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- a window along which the boundary coordinate has nonzero derivative
  obtain ⟨r₁, hr₁, hder⟩ := exists_pos_forall_Icc_of_eventually
    ((hY.continuous_deriv (by simp)).continuousAt.eventually_ne hY')
  set w' : ℝ := min w r₁ with hw'
  have hw'pos : 0 < w' := lt_min hw hr₁
  have hw'w : w' ≤ w := min_le_left _ _
  have hsubw : Icc (0 : ℝ) w' ⊆ Icc (0 : ℝ) w := Icc_subset_Icc le_rfl hw'w
  have hYinj : InjOn Y₀ (Icc (0 : ℝ) w') :=
    injOn_Icc_of_deriv_ne_zero hY fun τ hτ => hder τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
  -- the box about the end
  have hend : ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (fromEnd e 0, s) = halfChart ψ f ((0, Y₀ 0), Z₀ 0 + s / 4) := by
    intro s hs
    rw [hwin 0 ⟨le_rfl, hw.le⟩ s hs, curveRibbon, hX0]
  obtain ⟨η, hη, hηbox⟩ := exists_pos_forall_eq_endWindow hψ.1.continuous hf.1.continuous hp j e
    hw'pos hend
  set K : ℝ := |deriv X₀ 0| + 1 with hK
  have hKpos : 0 < K := by positivity
  -- the moving part of the window
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), |X₀ τ| ≤ η / 2 ∧ |X₀ τ| ≤ 1 ∧ |Y₀ τ - Y₀ 0| ≤ η ∧
      |Z₀ τ - Z₀ 0| ≤ η := by
    have hc : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ {ε : ℝ}, 0 < ε →
        ∀ᶠ τ in 𝓝 (0 : ℝ), |g τ - g 0| ≤ ε := by
      intro g hg ε hε
      have h1 : ContinuousAt (fun τ => |g τ - g 0|) 0 := by
        have := hg.continuous
        fun_prop
      have h2 : |g 0 - g 0| < ε := by simpa using hε
      exact (h1.eventually_lt continuousAt_const h2).mono fun τ hτ => hτ.le
    have h1 := hc hX (half_pos hη)
    have h2 := hc hX one_pos
    filter_upwards [h1, h2, hc hY hη, hc hZ hη] with τ e1 e2 e3 e4
    rw [hX0, sub_zero] at e1 e2
    exact ⟨e1, e2, e3, e4⟩
  obtain ⟨r₂, hr₂, hnear₀⟩ := exists_pos_forall_Icc_of_eventually hev
  set v : ℝ := min (min (w' / 2) v₀) (min r₂ (min (η / (2 * K)) (1 / K))) with hv
  have hvpos : 0 < v := by
    refine lt_min (lt_min (by positivity) hv₀) (lt_min hr₂ (lt_min (by positivity) (by positivity)))
  have hvw' : v < w' := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hvv₀ : v ≤ v₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hvr₂ : v ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hKv1 : K * v ≤ η / 2 := by
    have h1 : v ≤ η / (2 * K) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    calc K * v ≤ K * (η / (2 * K)) := mul_le_mul_of_nonneg_left h1 hKpos.le
      _ = η / 2 := by field_simp
  have hKv2 : K * v ≤ 1 := by
    have h1 : v ≤ 1 / K := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc K * v ≤ K * (1 / K) := mul_le_mul_of_nonneg_left h1 hKpos.le
      _ = 1 := by field_simp
  obtain ⟨β, hβ, hβ01, hβ1, hβ0⟩ := exists_contDiff_cutoff hvpos
  -- the family
  set X : ℝ → ℝ → ℝ := fun u τ => X₀ τ + u * (K * (β τ * τ)) with hXdef
  have hX00 : X 0 = X₀ := by
    funext τ
    simp [hXdef]
  have hbump : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) w', 0 ≤ u * (K * (β τ * τ)) ∧
      u * (K * (β τ * τ)) ≤ K * τ := by
    intro u hu τ hτ
    have hb := hβ01 τ
    have h1 : 0 ≤ K * (β τ * τ) := mul_nonneg hKpos.le (mul_nonneg hb.1 hτ.1)
    have h2 : K * (β τ * τ) ≤ K * τ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hτ.1 hb.2) hKpos.le
    exact ⟨mul_nonneg hu.1 h1, (mul_le_of_le_one_left h1 hu.2).trans h2⟩
  obtain ⟨a₁, h₁, hiso, hwin₁, hoff, hloc⟩ := exists_isotopicB_endWindow hψ hf hp (j := j) (e := e)
    (w := w') (v := v) (η := η) (X := X) (Y := fun _ => Y₀) (Z := fun _ => Z₀)
    ⟨hvpos.le, hvw', lt_of_le_of_lt hw'w hw1⟩ hηbox
    (fun τ hτ s hs => by rw [hX00]; exact hwin τ (hsubw hτ) s hs)
    ((hX.comp contDiff_snd).add (contDiff_fst.mul (contDiff_const.mul
      ((hβ.comp contDiff_snd).mul contDiff_snd))))
    (hY.comp contDiff_snd) (hZ.comp contDiff_snd)
    (fun u _ τ hτ => ⟨by simp [hXdef, hβ0 τ hτ.1], rfl, rfl⟩)
    (fun u _ => by simp [hXdef, hX0])
    (fun u hu τ hτ => by
      have h1 := hXpos τ ⟨hτ.1, hτ.2.trans hw'w⟩
      have h2 := (hbump u hu τ ⟨hτ.1.le, hτ.2⟩).1
      show 0 < X₀ τ + u * (K * (β τ * τ))
      linarith)
    (fun u _ => rfl)
    (fun u _ τ hτ => Or.inr (hder τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩))
    (fun u hu τ hτ s hs => by
      obtain ⟨b1, b2, b3, b4⟩ := hbox τ (hsubw hτ) s hs
      obtain ⟨c1, c2⟩ := hbump u hu τ hτ
      refine ⟨?_, ?_, b3, b4⟩
      · show 0 ≤ X₀ τ + u * (K * (β τ * τ))
        have : 0 ≤ X₀ τ := b1
        linarith
      · show X₀ τ + u * (K * (β τ * τ)) ≤ 3
        rcases le_total τ v with hτv | hτv
        · have e1 := (hnear₀ τ ⟨hτ.1, hτv.trans hvr₂⟩).2.1
          have e2 : K * τ ≤ K * v := mul_le_mul_of_nonneg_left hτv hKpos.le
          have e3 := (abs_le.1 e1).2
          linarith
        · have e1 : X₀ τ ≤ 3 := b2
          rw [hβ0 τ hτv]
          simp only [zero_mul, mul_zero, add_zero]
          exact e1)
    (fun u _ τ hτ τ' hτ' _ h2 => hYinj hτ hτ' h2)
    (fun u hu τ hτ => by
      have hτw' : τ ∈ Icc (0 : ℝ) w' := ⟨hτ.1, hτ.2.trans hvw'.le⟩
      obtain ⟨e1, -, e3, e4⟩ := hnear₀ τ ⟨hτ.1, hτ.2.trans hvr₂⟩
      obtain ⟨c1, c2⟩ := hbump u hu τ hτw'
      have e2 : K * τ ≤ K * v := mul_le_mul_of_nonneg_left hτ.2 hKpos.le
      refine ⟨?_, e3, e4⟩
      show |X₀ τ + u * (K * (β τ * τ))| ≤ η
      have e5 := abs_le.1 e1
      rw [abs_le]
      constructor <;> linarith)
  -- the new window
  set X₁ : ℝ → ℝ := fun τ => X₀ τ + K * (β τ * τ) with hX₁def
  have hX1 : X 1 = X₁ := by
    funext τ
    simp [hXdef, hX₁def]
  have hX₁ : ContDiff ℝ ∞ X₁ := hX.add (contDiff_const.mul (hβ.mul contDiff_id))
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hderiv : deriv X₁ 0 = deriv X₀ 0 + K := by
    have hev1 : X₁ =ᶠ[𝓝 (0 : ℝ)] fun τ => X₀ τ + K * τ := by
      have hlt : ∀ᶠ τ in 𝓝 (0 : ℝ), τ < v / 2 :=
        continuousAt_id.eventually_lt continuousAt_const (by simpa using half_pos hvpos)
      filter_upwards [hlt] with τ hτ
      have hτ' : τ < v / 2 := hτ
      simp only [hX₁def, hβ1 τ hτ'.le, one_mul]
    rw [hev1.deriv_eq]
    have hd1 : HasDerivAt X₀ (deriv X₀ 0) 0 := (hX.differentiable (by simp) 0).hasDerivAt
    have hd2 : HasDerivAt (fun τ : ℝ => K * τ) K 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul K
    exact (hd1.add hd2).deriv
  refine ⟨a₁, h₁, w', X₁, hiso, hw'pos, hw'w, hX₁, by simp [hX₁def, hX0], fun τ hτ => ?_, ?_,
    fun τ hτ s hs => ?_, fun τ hτ s hs => ?_, fun j' p h => hoff j' p fun hj hmem => ?_, hloc⟩
  · have h1 := hXpos τ ⟨hτ.1, hτ.2.trans hw'w⟩
    have h2 := (hbump 1 h11 τ ⟨hτ.1.le, hτ.2⟩).1
    show 0 < X₀ τ + K * (β τ * τ)
    rw [one_mul] at h2
    linarith
  · rw [hderiv, hK]
    have := neg_abs_le (deriv X₀ 0)
    linarith
  · rw [← hX1]
    exact hwin₁ τ hτ s hs
  · obtain ⟨b1, b2, b3, b4⟩ := hbox τ (hsubw hτ) s hs
    obtain ⟨c1, c2⟩ := hbump 1 h11 τ hτ
    rw [one_mul] at c1 c2
    refine ⟨?_, ?_, b3, b4⟩
    · show 0 ≤ X₀ τ + K * (β τ * τ)
      have : 0 ≤ X₀ τ := b1
      linarith
    · show X₀ τ + K * (β τ * τ) ≤ 3
      rcases le_total τ v with hτv | hτv
      · have e1 := (hnear₀ τ ⟨hτ.1, hτv.trans hvr₂⟩).2.1
        have e2 : K * τ ≤ K * v := mul_le_mul_of_nonneg_left hτv hKpos.le
        have e3 := (abs_le.1 e1).2
        linarith
      · have e1 : X₀ τ ≤ 3 := b2
        rw [hβ0 τ hτv]
        simp only [zero_mul, mul_zero, add_zero]
        exact e1
  · have := h hj
    exact absurd hmem.2 (not_le.2 (lt_of_le_of_lt hvv₀ this))

/-- A convex combination of two numbers of absolute value at most `b` has absolute value at most
`b`. -/
theorem abs_convex_le {x y b lam : ℝ} (hx : |x| ≤ b) (hy : |y| ≤ b) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) : |x + lam * (y - x)| ≤ b := by
  have e : x + lam * (y - x) = (1 - lam) * x + lam * y := by ring
  rw [e]
  calc |(1 - lam) * x + lam * y| ≤ |(1 - lam) * x| + |lam * y| := abs_add_le _ _
    _ = (1 - lam) * |x| + lam * |y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
    _ ≤ (1 - lam) * b + lam * b :=
      add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.2 h1))
        (mul_le_mul_of_nonneg_left hy h0)
    _ = b := by ring

/-- **A transverse end is made straight.**  Let the rectangle `j` leave its end `e` along the
ribbon `(X₀, Y₀, Z₀)` of the chart `ψ × f` as far as the distance `w`, and let the coordinate
`X₀` across the boundary have positive derivative at the end.  Then the tangle is isotopic to
one whose rectangle `j` leaves the end along the ribbon `(X₀, Y₀ 0, Z₀ 0)` of constant height
over a segment orthogonal to the boundary, as far as a distance `w₁` up to which `X₀` has
positive derivative; the new parametrisation is the old one at the parameters of the rectangle
`j` at a distance more than `v₀` from the end, and on the other rectangles. -/
theorem exists_isotopicB_endWindow_straight [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) (hp : IsTangleParam I (I.boundary S) c a) {j : Fin m} {e : Bool}
    {w : ℝ} {X₀ Y₀ Z₀ : ℝ → ℝ} (hw : 0 < w) (hw1 : w < 1)
    (hwin : ∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (fromEnd e τ, s) = halfChart ψ f (curveRibbon X₀ Y₀ Z₀ (τ, s)))
    (hX : ContDiff ℝ ∞ X₀) (hY : ContDiff ℝ ∞ Y₀) (hZ : ContDiff ℝ ∞ Z₀) (hX0 : X₀ 0 = 0)
    (hXpos : ∀ τ ∈ Ioc (0 : ℝ) w, 0 < X₀ τ)
    (hbox : ∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1, curveRibbon X₀ Y₀ Z₀ (τ, s) ∈ halfBox)
    (hX' : 0 < deriv X₀ 0) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ∃ (a₁ : Fin m → ℝ × ℝ → S × ℝ) (h₁ : IsTangleParam I (I.boundary S) c a₁) (w₁ : ℝ),
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h₁ σ)) ∧
      0 < w₁ ∧ w₁ ≤ w ∧ (∀ τ ∈ Icc (0 : ℝ) w₁, 0 < deriv X₀ τ) ∧
      (∀ τ ∈ Icc (0 : ℝ) w₁, ∀ s ∈ Icc (-1 : ℝ) 1,
        a₁ j (fromEnd e τ, s) = halfChart ψ f ((X₀ τ, Y₀ 0), Z₀ 0 + s / 4)) ∧
      (∀ j' p, (j' = j → v₀ < fromEnd e p.1) → a₁ j' p = a j' p) ∧
      ∀ j', ∀ p ∈ bandRect, a₁ j' p = a j' p ∨ (a₁ j' p).1 ∈ ψ '' standardHalfDisc := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) w := ⟨le_rfl, hw.le⟩
  have hs0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  -- a window along which the coordinate across the boundary increases
  obtain ⟨r₁, hr₁, hder⟩ := exists_pos_forall_Icc_of_eventually
    (continuousAt_const.eventually_lt (hX.continuous_deriv (by simp)).continuousAt hX')
  set w' : ℝ := min w r₁ with hw'
  have hw'pos : 0 < w' := lt_min hw hr₁
  have hw'w : w' ≤ w := min_le_left _ _
  have hsubw : Icc (0 : ℝ) w' ⊆ Icc (0 : ℝ) w := Icc_subset_Icc le_rfl hw'w
  have hderw' : ∀ τ ∈ Icc (0 : ℝ) w', 0 < deriv X₀ τ := fun τ hτ =>
    hder τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
  have hXinj : InjOn X₀ (Icc (0 : ℝ) w') :=
    injOn_Icc_of_deriv_ne_zero hX fun τ hτ => (hderw' τ hτ).ne'
  -- the box about the end
  have hend : ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (fromEnd e 0, s) = halfChart ψ f ((0, Y₀ 0), Z₀ 0 + s / 4) := by
    intro s hs
    rw [hwin 0 h00 s hs, curveRibbon, hX0]
  obtain ⟨η, hη, hηbox⟩ := exists_pos_forall_eq_endWindow hψ.1.continuous hf.1.continuous hp j e
    hw'pos hend
  -- the moving part of the window
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), |X₀ τ| ≤ η ∧ |Y₀ τ - Y₀ 0| ≤ η ∧ |Z₀ τ - Z₀ 0| ≤ η := by
    have hc : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ᶠ τ in 𝓝 (0 : ℝ), |g τ - g 0| ≤ η := by
      intro g hg
      have h1 : ContinuousAt (fun τ => |g τ - g 0|) 0 := by
        have := hg.continuous
        fun_prop
      have h2 : |g 0 - g 0| < η := by simpa using hη
      exact (h1.eventually_lt continuousAt_const h2).mono fun τ hτ => hτ.le
    filter_upwards [hc hX, hc hY, hc hZ] with τ e1 e2 e3
    rw [hX0, sub_zero] at e1
    exact ⟨e1, e2, e3⟩
  obtain ⟨r₂, hr₂, hnear₀⟩ := exists_pos_forall_Icc_of_eventually hev
  set v : ℝ := min (min (w' / 2) v₀) r₂ with hv
  have hvpos : 0 < v := lt_min (lt_min (by positivity) hv₀) hr₂
  have hvw' : v < w' := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hvv₀ : v ≤ v₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hvr₂ : v ≤ r₂ := min_le_right _ _
  obtain ⟨β, hβ, hβ01, hβ1, hβ0⟩ := exists_contDiff_cutoff hvpos
  -- the family
  set Y : ℝ → ℝ → ℝ := fun u τ => Y₀ τ + u * β τ * (Y₀ 0 - Y₀ τ) with hYdef
  set Z : ℝ → ℝ → ℝ := fun u τ => Z₀ τ + u * β τ * (Z₀ 0 - Z₀ τ) with hZdef
  have hY00 : Y 0 = Y₀ := by
    funext τ
    simp [hYdef]
  have hZ00 : Z 0 = Z₀ := by
    funext τ
    simp [hZdef]
  have hlam : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ, 0 ≤ u * β τ ∧ u * β τ ≤ 1 := fun u hu τ =>
    ⟨mul_nonneg hu.1 (hβ01 τ).1, mul_le_one₀ hu.2 (hβ01 τ).1 (hβ01 τ).2⟩
  have hfam : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.2 + q.1 * β q.2 * (g 0 - g q.2) := fun hg =>
    (hg.comp contDiff_snd).add ((contDiff_fst.mul (hβ.comp contDiff_snd)).mul
      (contDiff_const.sub (hg.comp contDiff_snd)))
  obtain ⟨a₁, h₁, hiso, hwin₁, hoff, hloc⟩ := exists_isotopicB_endWindow hψ hf hp (j := j) (e := e)
    (w := w') (v := v) (η := η) (X := fun _ => X₀) (Y := Y) (Z := Z)
    ⟨hvpos.le, hvw', lt_of_le_of_lt hw'w hw1⟩
    (by rw [hY00, hZ00]; exact hηbox)
    (fun τ hτ s hs => by rw [hY00, hZ00]; exact hwin τ (hsubw hτ) s hs)
    (hX.comp contDiff_snd) (hfam hY) (hfam hZ)
    (fun u _ τ hτ => ⟨rfl, by simp [hYdef, hβ0 τ hτ.1], by simp [hZdef, hβ0 τ hτ.1]⟩)
    (fun u _ => hX0)
    (fun u _ τ hτ => hXpos τ ⟨hτ.1, hτ.2.trans hw'w⟩)
    (fun u _ => by simp [hZdef])
    (fun u _ τ hτ => Or.inl (hderw' τ hτ).ne')
    (fun u hu τ hτ s hs => by
      obtain ⟨b1, b2, b3, b4⟩ := hbox τ (hsubw hτ) s hs
      obtain ⟨-, -, d3, d4⟩ := hbox 0 h00 s hs
      obtain ⟨l0, l1⟩ := hlam u hu τ
      refine ⟨b1, b2, ?_, ?_⟩
      · exact abs_convex_le b3 d3 l0 l1
      · have e1 : |Z₀ τ + s / 4| ≤ 3 := abs_le.2 b4
        have e2 : |Z₀ 0 + s / 4| ≤ 3 := abs_le.2 d4
        have e3 := abs_convex_le e1 e2 l0 l1
        have e4 : Z₀ τ + s / 4 + u * β τ * (Z₀ 0 + s / 4 - (Z₀ τ + s / 4)) =
            Z₀ τ + u * β τ * (Z₀ 0 - Z₀ τ) + s / 4 := by ring
        rw [e4] at e3
        exact abs_le.1 e3)
    (fun u _ τ hτ τ' hτ' h1 _ => hXinj hτ hτ' h1)
    (fun u hu τ hτ => by
      obtain ⟨e1, e2, e3⟩ := hnear₀ τ ⟨hτ.1, hτ.2.trans hvr₂⟩
      obtain ⟨l0, l1⟩ := hlam u hu τ
      have key : ∀ g : ℝ → ℝ, |g τ - g 0| ≤ η →
          |g τ + u * β τ * (g 0 - g τ) - g 0| ≤ η := by
        intro g hg
        have e4 : g τ + u * β τ * (g 0 - g τ) - g 0 = (1 - u * β τ) * (g τ - g 0) := by ring
        rw [e4, abs_mul, abs_of_nonneg (sub_nonneg.2 l1)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hg
      refine ⟨e1, ?_, ?_⟩
      · rw [hY00]
        exact key Y₀ e2
      · rw [hZ00]
        exact key Z₀ e3)
  have hv2 : v / 2 ≤ w' := by linarith
  refine ⟨a₁, h₁, v / 2, hiso, half_pos hvpos, hv2.trans hw'w,
    fun τ hτ => hderw' τ ⟨hτ.1, hτ.2.trans hv2⟩, fun τ hτ s hs => ?_,
    fun j' p h => hoff j' p fun hj hmem => ?_, hloc⟩
  · rw [hwin₁ τ ⟨hτ.1, hτ.2.trans hv2⟩ s hs]
    simp [curveRibbon, hYdef, hZdef, hβ1 τ hτ.2]
  · have := h hj
    exact absurd hmem.2 (not_le.2 (lt_of_le_of_lt hvv₀ this))

/-- A smooth function which vanishes at `0` and is positive on an interval `(0, w]` has
nonnegative derivative at `0`. -/
theorem deriv_nonneg_of_pos_Ioc {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h0 : g 0 = 0) {w : ℝ}
    (hw : 0 < w) (hpos : ∀ τ ∈ Ioc (0 : ℝ) w, 0 < g τ) : 0 ≤ deriv g 0 := by
  have hd : HasDerivAt g (deriv g 0) 0 := (hg.differentiable (by simp) 0).hasDerivAt
  have ht : Filter.Tendsto (slope g 0) (𝓝[>] (0 : ℝ)) (𝓝 (deriv g 0)) :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun τ hτ => ne_of_gt hτ)
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioc_mem_nhdsGT hw] with τ hτ
  rw [slope_def_field, h0, sub_zero, sub_zero]
  exact (div_pos (hpos τ hτ) hτ.1).le

/-- **An immersed end is made straight.**  Let the rectangle `j` leave its end `e` along the
ribbon `(X₀, Y₀, Z₀)` of the chart `ψ × f` as far as the distance `w`, the plane curve being
immersed at the end.  Then the tangle is isotopic to one whose rectangle `j` leaves the end
along the ribbon `(X₁, Y₀ 0, Z₀ 0)` of constant height over a segment orthogonal to the
boundary, as far as a distance `w₁` up to which `X₁` has positive derivative; the new
parametrisation is the old one at the parameters of the rectangle `j` at a distance more than
`v₀` from the end, and on the other rectangles, and what it changes lies over the standard
half-disc of the chart. -/
theorem exists_isotopicB_straightEnd [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) (hp : IsTangleParam I (I.boundary S) c a) {j : Fin m} {e : Bool}
    {w : ℝ} {X₀ Y₀ Z₀ : ℝ → ℝ} (hw : 0 < w) (hw1 : w < 1)
    (hwin : ∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1,
      a j (fromEnd e τ, s) = halfChart ψ f (curveRibbon X₀ Y₀ Z₀ (τ, s)))
    (hX : ContDiff ℝ ∞ X₀) (hY : ContDiff ℝ ∞ Y₀) (hZ : ContDiff ℝ ∞ Z₀) (hX0 : X₀ 0 = 0)
    (hXpos : ∀ τ ∈ Ioc (0 : ℝ) w, 0 < X₀ τ)
    (hbox : ∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1, curveRibbon X₀ Y₀ Z₀ (τ, s) ∈ halfBox)
    (himm : deriv X₀ 0 ≠ 0 ∨ deriv Y₀ 0 ≠ 0) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    ∃ (a₁ : Fin m → ℝ × ℝ → S × ℝ) (h₁ : IsTangleParam I (I.boundary S) c a₁) (w₁ : ℝ)
      (X₁ : ℝ → ℝ),
      (∀ {L : Type} (σ : Fin m → Bool → L),
        (StatedTangle.ofParam hp σ).IsotopicB (StatedTangle.ofParam h₁ σ)) ∧
      0 < w₁ ∧ w₁ ≤ w ∧ ContDiff ℝ ∞ X₁ ∧ X₁ 0 = 0 ∧ (∀ τ ∈ Icc (0 : ℝ) w₁, 0 < deriv X₁ τ) ∧
      (∀ τ ∈ Icc (0 : ℝ) w₁, ∀ s ∈ Icc (-1 : ℝ) 1,
        a₁ j (fromEnd e τ, s) = halfChart ψ f ((X₁ τ, Y₀ 0), Z₀ 0 + s / 4)) ∧
      (∀ j' p, (j' = j → v₀ < fromEnd e p.1) → a₁ j' p = a j' p) ∧
      ∀ j', ∀ p ∈ bandRect, a₁ j' p = a j' p ∨ (a₁ j' p).1 ∈ ψ '' standardHalfDisc := by
  by_cases hY' : deriv Y₀ 0 = 0
  · -- the end is transverse to the boundary
    have hX' : 0 < deriv X₀ 0 :=
      lt_of_le_of_ne (deriv_nonneg_of_pos_Ioc hX hX0 hw hXpos)
        (Ne.symm (himm.resolve_right fun h => h hY'))
    obtain ⟨a₁, h₁, w₁, hiso, hw₁, hw₁w, hder, hwin₁, hoff, hloc⟩ :=
      exists_isotopicB_endWindow_straight hψ hf hp hw hw1 hwin hX hY hZ hX0 hXpos hbox hX' hv₀
    exact ⟨a₁, h₁, w₁, X₀, hiso, hw₁, hw₁w, hX, hX0, hder, hwin₁, hoff, hloc⟩
  · -- the end is first made transverse
    obtain ⟨a₁, h₁, w₁, X₁, hiso₁, hw₁, hw₁w, hX₁, hX₁0, hX₁pos, hX₁', hwin₁, hbox₁, hoff₁, hloc₁⟩ :=
      exists_isotopicB_endWindow_transverse hψ hf hp hw hw1 hwin hX hY hZ hX0 hXpos hbox hY' hv₀
    obtain ⟨a₂, h₂, w₂, hiso₂, hw₂, hw₂w, hder, hwin₂, hoff₂, hloc₂⟩ :=
      exists_isotopicB_endWindow_straight hψ hf h₁ hw₁ (lt_of_le_of_lt hw₁w hw1) hwin₁ hX₁ hY hZ
        hX₁0 hX₁pos hbox₁ hX₁' hv₀
    exact ⟨a₂, h₂, w₂, X₁, fun σ => StatedTangle.IsotopicB.trans (hiso₁ σ) (hiso₂ σ), hw₂,
      hw₂w.trans hw₁w, hX₁, hX₁0, hder, hwin₂,
      fun j' p h => (hoff₂ j' p h).trans (hoff₁ j' p h), fun j' p hp =>
        (hloc₂ j' p hp).elim (fun e => e ▸ hloc₁ j' p hp) Or.inr⟩

end Skein.KRel
