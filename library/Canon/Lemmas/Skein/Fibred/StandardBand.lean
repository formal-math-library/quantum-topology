/-
Bands on cores which are standard at a crossing in a fibre chart are isotopic to the standard
crossing.
-/
import Canon.Lemmas.Skein.Fibred.ThinBand
import Canon.Lemmas.Skein.BandWiden
import Canon.Lemmas.Skein.GridAnalysis

/-!
# Bands on standard cores, made standard

Let a system of core curves be standard at a crossing in a fibre chart `φ`
(`Skein.Fibred.IsStandardCores`).  A family of bands on these cores which is thin and flat along
the two strands of the crossing (`Skein.Fibred.IsStandardCores.exists_thin_band`) is widened,
first along the upper strand and then along the lower one (`Skein.exists_bandIsotopic_widen`),
to the two bands of half-width `1/4` of the standard crossing.  In the image of the standard
ball the widened family is then exactly the standard crossing.

## Main results

* `Skein.Fibred.IsStandardCores.exists_band_of_thin`: a thin flat family of bands on standard
  cores is isotopic to a family which is the standard crossing in the image of the standard ball.
* `Skein.Fibred.IsStandardCores.exists_band`: every family of bands on standard cores is.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open StripSurgery (coord)

/-- Two points of `ℝ³` given by coordinates are equal only if the coordinates are. -/
theorem vec3_inj {a b c a' b' c' : ℝ}
    (h : (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[a', b', c']) :
    a = a' ∧ b = b' ∧ c = c' := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- A differentiable map with a continuous linear left inverse has injective differential. -/
theorem injective_fderiv_of_leftInverse {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {S : V → W} (P : W →L[ℝ] V)
    (hPS : ∀ q, P (S q) = q) {q : V} (hS : DifferentiableAt ℝ S q) :
    Function.Injective (fderiv ℝ S q) := by
  have h1 : HasFDerivAt (fun q => P (S q)) (P.comp (fderiv ℝ S q)) q :=
    P.hasFDerivAt.comp q hS.hasFDerivAt
  have h2 : (fun q => P (S q)) = id := funext hPS
  rw [h2] at h1
  have h3 := h1.unique (hasFDerivAt_id q)
  intro v w hvw
  have hv : P (fderiv ℝ S q v) = v := DFunLike.congr_fun h3 v
  have hw : P (fderiv ℝ S q w) = w := DFunLike.congr_fun h3 w
  rw [← hv, ← hw, hvw]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- A strip `φ (S q)` in a fibre chart, for a smooth map `S` of the plane to `ℝ³` with a
continuous linear left inverse, is smooth with injective differential. -/
theorem IsFibreChart.strip_facts {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFibreChart o p e φ) {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ S)
    (P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ) (hPS : ∀ q, P (S q) = q) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q => φ (S q)) ∧
      ∀ q, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => φ (S q)) q) :=
  ⟨h.contMDiff.comp hS.contMDiff, fun q =>
    StripSurgery.injective_mfderiv_comp_of_isOrientedBall h.isOrientedBall
      (hS.differentiable (by simp) q)
      (injective_fderiv_of_leftInverse P hPS (hS.differentiable (by simp) q))⟩

/-- (FLAT-b) **Fattening a thin standard band.**  A family of bands on cores which are standard
at a crossing in the fibre chart `φ`, which over the windows `|x| ≤ 7/2`, `|y| ≤ 7/2` consists of
flat strips of half-widths `κ₁, κ₂ ≤ 1/4` and has no other point over the square `|x| ≤ 13/4`,
`|y| ≤ 13/4`, is isotopic to a family of bands with the same cores which in the image of the
standard ball is the standard crossing: the strips are widened to the half-width `1/4` over
`|x| ≤ 3`, `|y| ≤ 3`. -/
theorem IsStandardCores.exists_band_of_thin [T2Space M] {o : Manifold.Orientation I M}
    {p : M → F} {n : ℕ} {c : Fin n → ℝ → M}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 3) → M}
    {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ} (hst : IsStandardCores o p c e φ i₁ i₂ t₁ c₁ t₂ c₂)
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hbc : ∀ i s, b i (s, 0) = c i s)
    {e₁ e₂ κ₁ κ₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1) (hκ₁ : 0 < κ₁) (hκ₁' : κ₁ ≤ 1 / 4)
    (hκ₂ : 0 < κ₂) (hκ₂' : κ₂ ≤ 1 / 4)
    (hover : ∀ x ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-2 : ℝ) 2,
      b i₁ (t₁ + c₁ * x, t) = φ !₂[x, e₁ * κ₁ * t, hill x])
    (hunder : ∀ y ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-2 : ℝ) 2,
      b i₂ (t₂ + c₂ * y, t) = φ !₂[e₂ * κ₂ * t, y, -hill y])
    (htube : ∀ i s t, |t| ≤ 1 → ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 13 / 4 →
      |q 1| ≤ 13 / 4 → p (b i (s, t)) = p (φ q) →
      (i = i₁ ∧ ∃ x ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₁ + c₁ * x + m) ∨
        (i = i₂ ∧ ∃ y ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₂ + c₂ * y + m))
    {L : FramedLink I M} (hL : (L : Set M) = bandSet b) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (L' : FramedLink I M), IsBandFamily I b' ∧
      (L' : Set M) = bandSet b' ∧ L.IsotopicB L' ∧ (∀ i s, b' i (s, 0) = c i s) ∧
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s))) ∧
      (∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s))) ∧
      bandSet b' ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) := by
  have hchart := hst.chart
  have hφ := hchart.injective
  have hc₁ := hst.speed_over
  have hc₂ := hst.speed_under
  have hee₁ : e₁ * e₁ = 1 := by rw [← abs_mul_abs_self, he₁, one_mul]
  have hee₂ : e₂ * e₂ = 1 := by rw [← abs_mul_abs_self, he₂, one_mul]
  have hne₁ : e₁ ≠ 0 := fun h => by rw [h, mul_zero] at hee₁; exact zero_ne_one hee₁
  have hne₂ : e₂ ≠ 0 := fun h => by rw [h, mul_zero] at hee₂; exact zero_ne_one hee₂
  have hperc : ∀ i s, c i (s + 1) = c i s := fun i s => by rw [← hbc, ← hbc, hb.2.1]
  have hperk : ∀ i (k : ℤ) s, c i (s + k) = c i s := fun i k s => by
    rw [← hbc, ← hbc]
    exact apply_add_int_of_periodic (hb.2.1 i) k s 0
  -- the speeds are small
  have hs₁ : 8 * |c₁| < 1 := by
    refine eight_mul_abs_lt_one (t₀ := t₁) (hperc i₁) hc₁ fun x hx x' hx' hxx' => ?_
    rw [hst.strand_over x hx, hst.strand_over x' hx'] at hxx'
    exact (vec3_inj (hφ hxx')).1
  have hs₂ : 8 * |c₂| < 1 := by
    refine eight_mul_abs_lt_one (t₀ := t₂) (hperc i₂) hc₂ fun y hy y' hy' hyy' => ?_
    rw [hst.strand_under y hy, hst.strand_under y' hy'] at hyy'
    exact (vec3_inj (hφ hyy')).2.1
  -- the window coordinates
  have hco₁ : ∀ x : ℝ, |x| ≤ 4 → ∀ m : ℤ, coord t₁ c₁ (t₁ + c₁ * x + m) = x := by
    intro x hx m
    refine StripSurgery.coord_apply hc₁ t₁ ?_ m
    rw [abs_mul]
    nlinarith [abs_nonneg x, abs_nonneg c₁]
  have hco₂ : ∀ y : ℝ, |y| ≤ 4 → ∀ m : ℤ, coord t₂ c₂ (t₂ + c₂ * y + m) = y := by
    intro y hy m
    refine StripSurgery.coord_apply hc₂ t₂ ?_ m
    rw [abs_mul]
    nlinarith [abs_nonneg y, abs_nonneg c₂]
  -- the cores over the windows
  have hO : ∀ s, |coord t₁ c₁ s| ≤ 4 →
      c i₁ s = φ !₂[coord t₁ c₁ s, 0, hill (coord t₁ c₁ s)] := by
    intro s hs
    have h1 := StripSurgery.mul_coord hc₁ t₁ s
    have h2 := hperk i₁ (round (s - t₁)) (t₁ + c₁ * coord t₁ c₁ s)
    rw [h1] at h2
    rw [h2]
    exact hst.strand_over _ (abs_le.1 hs)
  have hU : ∀ s, |coord t₂ c₂ s| ≤ 4 →
      c i₂ s = φ !₂[0, coord t₂ c₂ s, -hill (coord t₂ c₂ s)] := by
    intro s hs
    have h1 := StripSurgery.mul_coord hc₂ t₂ s
    have h2 := hperk i₂ (round (s - t₂)) (t₂ + c₂ * coord t₂ c₂ s)
    rw [h1] at h2
    rw [h2]
    exact hst.strand_under _ (abs_le.1 hs)
  -- the two windows are disjoint
  have hdisj : i₁ = i₂ → ∀ s, |coord t₁ c₁ s| ≤ 4 → |coord t₂ c₂ s| ≤ 4 → False := by
    intro hi s h1 h2
    have h3 := hO s h1
    rw [hi, hU s h2] at h3
    exact hst.over_ne_under _ _ h3.symm
  -- the two wide strips
  have hvec : ∀ {f g h : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ h →
      ContDiff ℝ ∞ fun q => (!₂[f q, g q, h q] : EuclideanSpace ℝ (Fin 3)) := by
    intro f g h hf hg hh
    rw [contDiff_piLp]
    intro i
    fin_cases i <;> simpa
  obtain ⟨hg₁s, hg₁d⟩ := hchart.strip_facts
    (S := fun q : ℝ × ℝ => (!₂[q.1, e₁ * q.2, hill q.1] : EuclideanSpace ℝ (Fin 3)))
    (hvec contDiff_fst (contDiff_const.mul contDiff_snd) (contDiff_hill.comp contDiff_fst))
    ((EuclideanSpace.proj (0 : Fin 3)).prod (e₁ • EuclideanSpace.proj (1 : Fin 3)))
    (fun q => Prod.ext (by simp) (by simp [← mul_assoc, hee₁]))
  obtain ⟨hg₂s, hg₂d⟩ := hchart.strip_facts
    (S := fun q : ℝ × ℝ => (!₂[e₂ * q.2, q.1, -hill q.1] : EuclideanSpace ℝ (Fin 3)))
    (hvec (contDiff_const.mul contDiff_snd) contDiff_fst (contDiff_hill.comp contDiff_fst).neg)
    ((EuclideanSpace.proj (1 : Fin 3)).prod (e₂ • EuclideanSpace.proj (0 : Fin 3)))
    (fun q => Prod.ext (by simp) (by simp [← mul_assoc, hee₂]))
  -- the upper band is widened
  have hform₁ : ∀ x ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-2 : ℝ) 2,
      b i₁ (t₁ + c₁ * x, t) = φ !₂[x, e₁ * (κ₁ * t), hill x] := fun x hx t ht => by
    rw [hover x hx t ht, mul_assoc]
  have hginj₁ : InjOn (fun q : ℝ × ℝ => φ !₂[q.1, e₁ * q.2, hill q.1])
      (Icc (-(7 / 2) : ℝ) (7 / 2) ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4)) := by
    intro q _ q' _ h
    obtain ⟨h1, h2, -⟩ := vec3_inj (hφ h)
    exact Prod.ext h1 (mul_left_cancel₀ hne₁ h2)
  have hsep₁ : ∀ q ∈ Icc (-(13 / 4) : ℝ) (13 / 4) ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ i s t,
      |t| ≤ 1 → b i (s, t) = φ !₂[q.1, e₁ * q.2, hill q.1] →
      i = i₁ ∧ |coord t₁ c₁ s| ≤ 7 / 2 := by
    intro q hq i s t ht h
    have hq1 : |q.1| ≤ 13 / 4 := abs_le.2 hq.1
    have hq2 : |q.2| ≤ 1 / 4 := abs_le.2 hq.2
    have hq2' : |e₁ * q.2| ≤ 13 / 4 := by
      rw [abs_mul, he₁, one_mul]
      linarith
    rcases htube i s t ht _ (by simpa using hq1) (by simpa using hq2') (congrArg p h) with
      ⟨hi, x, hx, m, hs⟩ | ⟨hi, y, hy, m, hs⟩
    · have hx' : |x| ≤ 7 / 2 := abs_le.2 ⟨hx.1.le, hx.2.le⟩
      refine ⟨hi, ?_⟩
      rw [hs, hco₁ x (hx'.trans (by norm_num)) m]
      exact hx'
    · exfalso
      have h1 : b i (s, t) = φ !₂[e₂ * κ₂ * t, y, -hill y] := by
        rw [hi, hs, apply_add_int_of_periodic (hb.2.1 i₂) m]
        exact hunder y ⟨hy.1.le, hy.2.le⟩ t
          ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
      rw [h1] at h
      obtain ⟨h2, -, h3⟩ := vec3_inj (hφ h)
      have h4 : |q.1| < 1 := by
        rw [← h2, abs_mul, abs_mul, he₂, one_mul, abs_of_pos hκ₂]
        nlinarith [abs_nonneg t]
      linarith [hill_pos_iff.2 h4, hill_nonneg y]
  obtain ⟨b₁, L₁, hb₁, hL₁, hiso₁, hcore₁, hin₁, hoff₁, halt₁⟩ :=
    exists_bandIsotopic_widen hb i₁ hc₁ hg₁s (κ := κ₁) (K := 1 / 4) (r₀ := 3) (r₁ := 13 / 4)
      (r₂ := 7 / 2) hκ₁ hκ₁' (by norm_num) (by norm_num) (by linarith) hform₁ hginj₁
      (fun q _ => hg₁d q) (fun q _ => hchart.isInteriorPoint _) hsep₁ hL
  -- the lower band is widened
  have hform₂ : ∀ y ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-2 : ℝ) 2,
      b₁ i₂ (t₂ + c₂ * y, t) = φ !₂[e₂ * (κ₂ * t), y, -hill y] := by
    intro y hy t ht
    have hy' : |y| ≤ 7 / 2 := abs_le.2 hy
    have h2 := hco₂ y (hy'.trans (by norm_num)) 0
    rw [Int.cast_zero, add_zero] at h2
    rw [hoff₁ i₂ (t₂ + c₂ * y) t, hunder y hy t ht, mul_assoc]
    rintro ⟨hi, h1, -⟩
    exact hdisj hi.symm (t₂ + c₂ * y) (h1.trans (by norm_num))
      (by rw [h2]; exact hy'.trans (by norm_num))
  have hginj₂ : InjOn (fun q : ℝ × ℝ => φ !₂[e₂ * q.2, q.1, -hill q.1])
      (Icc (-(7 / 2) : ℝ) (7 / 2) ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4)) := by
    intro q _ q' _ h
    obtain ⟨h1, h2, -⟩ := vec3_inj (hφ h)
    exact Prod.ext h2 (mul_left_cancel₀ hne₂ h1)
  have hsep₂ : ∀ q ∈ Icc (-(13 / 4) : ℝ) (13 / 4) ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ i s t,
      |t| ≤ 1 → b₁ i (s, t) = φ !₂[e₂ * q.2, q.1, -hill q.1] →
      i = i₂ ∧ |coord t₂ c₂ s| ≤ 7 / 2 := by
    intro q hq i s t ht h
    have hq1 : |q.1| ≤ 13 / 4 := abs_le.2 hq.1
    have hq2 : |q.2| ≤ 1 / 4 := abs_le.2 hq.2
    have hq2' : |e₂ * q.2| ≤ 1 / 4 := by
      rw [abs_mul, he₂, one_mul]
      exact hq2
    rcases halt₁ i s t ht with h1 | ⟨hi, q', hq', h1⟩
    · rw [h1] at h
      rcases htube i s t ht _ (by simpa using hq2'.trans (by norm_num)) (by simpa using hq1)
        (congrArg p h) with ⟨hi, x, hx, m, hs⟩ | ⟨hi, y, hy, m, hs⟩
      · exfalso
        have h2 : b i (s, t) = φ !₂[x, e₁ * κ₁ * t, hill x] := by
          rw [hi, hs, apply_add_int_of_periodic (hb.2.1 i₁) m]
          exact hover x ⟨hx.1.le, hx.2.le⟩ t
            ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
        rw [h2] at h
        obtain ⟨h3, -, h4⟩ := vec3_inj (hφ h)
        have h5 : |x| < 1 := by
          rw [h3]
          linarith
        linarith [hill_pos_iff.2 h5, hill_nonneg q.1]
      · have hy' : |y| ≤ 7 / 2 := abs_le.2 ⟨hy.1.le, hy.2.le⟩
        refine ⟨hi, ?_⟩
        rw [hs, hco₂ y (hy'.trans (by norm_num)) m]
        exact hy'
    · exfalso
      have h1' : φ !₂[q'.1, e₁ * q'.2, hill q'.1] = b₁ i (s, t) := h1
      rw [← h1'] at h
      obtain ⟨h3, -, h4⟩ := vec3_inj (hφ h)
      have h5 : |q'.1| < 1 := by
        rw [h3]
        linarith
      linarith [hill_pos_iff.2 h5, hill_nonneg q.1]
  obtain ⟨b₂, L₂, hb₂, hL₂, hiso₂, hcore₂, hin₂, hoff₂, halt₂⟩ :=
    exists_bandIsotopic_widen hb₁ i₂ hc₂ hg₂s (κ := κ₂) (K := 1 / 4) (r₀ := 3) (r₁ := 13 / 4)
      (r₂ := 7 / 2) hκ₂ hκ₂' (by norm_num) (by norm_num) (by linarith) hform₂ hginj₂
      (fun q _ => hg₂d q) (fun q _ => hchart.isInteriorPoint _) hsep₂ hL₁
  -- the two strips of the final family
  have hover' : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b₂ i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)) := by
    intro x hx s hs
    have hx' : |x| ≤ 3 := abs_le.2 hx
    have hes : e₁ * s ∈ Icc (-1 : ℝ) 1 := by
      refine abs_le.1 ?_
      rw [abs_mul, he₁, one_mul]
      exact abs_le.2 hs
    have h2 := hco₁ x (hx'.trans (by norm_num)) 0
    rw [Int.cast_zero, add_zero] at h2
    have h3 : e₁ * (1 / 4 * (e₁ * s)) = s / 4 := by linear_combination (s / 4) * hee₁
    rw [hoff₂ i₁ (t₁ + c₁ * x) (e₁ * s), hin₁ x hx (e₁ * s) hes, h3, overStrip]
    rintro ⟨hi, h1, -⟩
    exact hdisj hi (t₁ + c₁ * x) (by rw [h2]; exact hx'.trans (by norm_num))
      (h1.trans (by norm_num))
  have hunder' : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b₂ i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)) := by
    intro y hy s hs
    have hes : e₂ * s ∈ Icc (-1 : ℝ) 1 := by
      refine abs_le.1 ?_
      rw [abs_mul, he₂, one_mul]
      exact abs_le.2 hs
    have h3 : e₂ * (1 / 4 * (e₂ * s)) = s / 4 := by linear_combination (s / 4) * hee₂
    rw [hin₂ y hy (e₂ * s) hes, h3, underStrip]
  -- the bands in the image of the standard ball
  have hset : bandSet b₂ ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) := by
    apply Subset.antisymm
    · rintro z ⟨⟨i, s, t, ht, rfl⟩, q, hq, hqz⟩
      refine ⟨q, ⟨?_, hq⟩, hqz⟩
      rcases halt₂ i s t ht with h1 | ⟨-, q', hq', h1⟩
      · rcases halt₁ i s t ht with h2 | ⟨-, q', hq', h2⟩
        · have h3 : b i (s, t) = φ q := h2.symm.trans (h1.symm.trans hqz.symm)
          rcases htube i s t ht q ((hq 0).trans (by norm_num)) ((hq 1).trans (by norm_num))
            (congrArg p h3) with ⟨hi, x, hx, m, hs⟩ | ⟨hi, y, hy, m, hs⟩
          · have h4 : b i (s, t) = φ !₂[x, e₁ * κ₁ * t, hill x] := by
              rw [hi, hs, apply_add_int_of_periodic (hb.2.1 i₁) m]
              exact hover x ⟨hx.1.le, hx.2.le⟩ t
                ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
            have h5 : q = !₂[x, e₁ * κ₁ * t, hill x] := hφ (h3.symm.trans h4)
            rw [h5]
            refine Or.inl ⟨?_, by simp⟩
            have h6 : |e₁ * κ₁ * t| ≤ 1 / 4 := by
              rw [abs_mul, abs_mul, he₁, one_mul, abs_of_pos hκ₁]
              nlinarith [abs_nonneg t]
            simpa using h6
          · have h4 : b i (s, t) = φ !₂[e₂ * κ₂ * t, y, -hill y] := by
              rw [hi, hs, apply_add_int_of_periodic (hb.2.1 i₂) m]
              exact hunder y ⟨hy.1.le, hy.2.le⟩ t
                ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
            have h5 : q = !₂[e₂ * κ₂ * t, y, -hill y] := hφ (h3.symm.trans h4)
            rw [h5]
            refine Or.inr ⟨?_, by simp⟩
            have h6 : |e₂ * κ₂ * t| ≤ 1 / 4 := by
              rw [abs_mul, abs_mul, he₂, one_mul, abs_of_pos hκ₂]
              nlinarith [abs_nonneg t]
            simpa using h6
        · have h3 : q = !₂[q'.1, e₁ * q'.2, hill q'.1] :=
            hφ (hqz.trans (h1.trans h2.symm))
          rw [h3]
          refine Or.inl ⟨?_, by simp⟩
          have h6 : |e₁ * q'.2| ≤ 1 / 4 := by
            rw [abs_mul, he₁, one_mul]
            exact abs_le.2 hq'.2
          simpa using h6
      · have h3 : q = !₂[e₂ * q'.2, q'.1, -hill q'.1] := hφ (hqz.trans h1.symm)
        rw [h3]
        refine Or.inr ⟨?_, by simp⟩
        have h6 : |e₂ * q'.2| ≤ 1 / 4 := by
          rw [abs_mul, he₂, one_mul]
          exact abs_le.2 hq'.2
        simpa using h6
    · rintro z ⟨q, ⟨hq | hq, hqb⟩, rfl⟩
      · have h1 : |e₁ * (4 * q 1)| ≤ 1 := by
          rw [abs_mul, he₁, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [hq.1]
        have h2 : |4 * q 1| ≤ 1 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [hq.1]
        refine ⟨⟨i₁, t₁ + c₁ * q 0, e₁ * (4 * q 1), h1, ?_⟩, q, hqb, rfl⟩
        rw [hover' (q 0) (abs_le.1 (hqb 0)) (4 * q 1) (abs_le.1 h2)]
        congr 1
        ext k
        fin_cases k <;> simp [overStrip, hq.2]
      · have h1 : |e₂ * (4 * q 0)| ≤ 1 := by
          rw [abs_mul, he₂, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [hq.1]
        have h2 : |4 * q 0| ≤ 1 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [hq.1]
        refine ⟨⟨i₂, t₂ + c₂ * q 1, e₂ * (4 * q 0), h1, ?_⟩, q, hqb, rfl⟩
        rw [hunder' (q 1) (abs_le.1 (hqb 1)) (4 * q 0) (abs_le.1 h2)]
        congr 1
        ext k
        fin_cases k <;> simp [underStrip, hq.2]
  refine ⟨b₂, L₂, hb₂, hL₂, Relation.EqvGen.trans _ _ _ hiso₁.isotopic hiso₂.isotopic,
    fun i s => ?_, hover', hunder', hset⟩
  rw [hcore₂, hcore₁, hbc]

/-- (FLAT) **Every band on standard cores is isotopic to a standard band.**  Let the core system
`c` be standard at a crossing in the fibre chart `φ`.  For every family of bands `b` with cores
`c` and all signs `e₁`, `e₂` there is a family of bands `b'` with the same cores, sweeping out an
isotopic framed link, which in the image of the standard ball is the standard crossing: the upper
and the lower band of the standard crossing are lengthwise pieces of `b' i₁` and `b' i₂`, with
the transverse signs `e₁` and `e₂`. -/
theorem IsStandardCores.exists_band [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 3) → M}
    {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ} (hst : IsStandardCores o p c e φ i₁ i₂ t₁ c₁ t₂ c₂)
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hbc : ∀ i s, b i (s, 0) = c i s)
    {e₁ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1) {L : FramedLink I M}
    (hL : (L : Set M) = bandSet b) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (L' : FramedLink I M), IsBandFamily I b' ∧
      (L' : Set M) = bandSet b' ∧ L.IsotopicB L' ∧ (∀ i s, b' i (s, 0) = c i s) ∧
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s))) ∧
      (∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s))) ∧
      bandSet b' ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) := by
  obtain ⟨b₂, L₂, κ₁, κ₂, hb₂, hL₂, hiso, hbc₂, hκ₁, hκ₁', hκ₂, hκ₂', hover, hunder, htube⟩ :=
    hst.exists_thin_band hp hb hbc he₁ he₂ hL
  obtain ⟨b', L', hb', hL', hiso', h⟩ :=
    hst.exists_band_of_thin hb₂ hbc₂ he₁ he₂ hκ₁ hκ₁' hκ₂ hκ₂' hover hunder htube hL₂
  exact ⟨b', L', hb', hL', Relation.EqvGen.trans _ _ _ hiso hiso', h⟩

end Skein.Fibred
