/-
Shearing the cross-sections of bands in the two windows of a crossing.
-/
import Canon.Lemmas.SkeinStructure.CrossingWindow.Chart
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.BandLengthwiseShear
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Windows of bands and their shear

A family of bands has windows at `pos w`, `w = 0, 1`, if for the parameters `pos w + speed w θ` of
the band `idx w` it follows the picture `f w θ` through the chart.  In the windows of a crossing
the cross-sections may be sheared without changing the isotopy class.

## Main definitions

* `SkeinStructure.CrossingWindow.IsWindowed`: the two windows.
* `SkeinStructure.CrossingWindow.windowSet`: the parameters inside the windows.
* `SkeinStructure.CrossingWindow.sheared`: the bands with sheared cross-sections.

## Main results

* `SkeinStructure.CrossingWindow.eq_of_window_eq`: a parameter lies in at most one window.
* `SkeinStructure.CrossingWindow.isBandFamily_sheared`, `SkeinStructure.CrossingWindow.mk_sheared`.
-/

open Set Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.CrossingWindow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The part of the chart on which a window lives. -/
def window : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 0| ≤ radius + 2 ∧ |q 1| ≤ radius + 1 ∧ |q 2| ≤ 3}

/-- The core lies in the window. -/
theorem core_subset_window : core ⊆ window := fun _ ⟨h0, h1, h2⟩ =>
  ⟨by linarith [six_le_radius], by linarith [six_le_radius], h2⟩

variable {n : ℕ}

/-- The band `idx w` follows the picture `f w` at the parameters `pos w + speed w θ`. -/
structure IsWindowed (C : EuclideanSpace ℝ (Fin 3) → M)
    (f : Fin 2 → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (b : Fin n → ℝ × ℝ → M) (idx : Fin 2 → Fin n)
    (pos speed : Fin 2 → ℝ) : Prop where
  /-- The bands are run in the direction of increasing `θ`. -/
  speed_pos : ∀ w, 0 < speed w
  /-- The picture in a window. -/
  eq : ∀ w θ s, |θ| ≤ radius + 1 → b (idx w) (pos w + speed w * θ, s) = C (f w θ s)

/-- The parameter `t` of the band `k` has the coordinate `x.2.2` in the window `x.1`, after
`x.2.1` periods. -/
def IsCoord (idx : Fin 2 → Fin n) (pos speed : Fin 2 → ℝ) (k : Fin n) (t : ℝ)
    (x : Fin 2 × ℤ × ℝ) : Prop :=
  idx x.1 = k ∧ |x.2.2| < radius ∧ t = pos x.1 + speed x.1 * x.2.2 + x.2.1

/-- The parameters of the band `k` in the interior of its windows. -/
def windowSet (idx : Fin 2 → Fin n) (pos speed : Fin 2 → ℝ) (k : Fin n) : Set ℝ :=
  {t | ∃ x, IsCoord idx pos speed k t x}

variable {C : EuclideanSpace ℝ (Fin 3) → M} {f : Fin 2 → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
  {b : Fin n → ℝ × ℝ → M} {idx : Fin 2 → Fin n} {pos speed : Fin 2 → ℝ} {ζ e : ℝ}

omit [TopologicalSpace M] in
/-- The picture in all periods of a window. -/
theorem IsWindowed.eq_add_int (hW : IsWindowed C f b idx pos speed)
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) (w : Fin 2) (m : ℤ) {θ : ℝ}
    (hθ : |θ| ≤ radius + 1) (s : ℝ) :
    b (idx w) (pos w + speed w * θ + m, s) = C (f w θ s) := by
  rw [apply_add_int_of_periodic (hper _) m, hW.eq w θ s hθ]

/-- A point of a crossing lies in the window. -/
theorem crossingPoint_mem_window (hζ : |ζ| = 1) (he : |e| = 1) (w : Fin 2) {θ s : ℝ}
    (hθ : |θ| ≤ radius + 1) (hs : |s| ≤ 1) : crossingPoint ζ e w θ s ∈ window := by
  refine ⟨?_, hθ, ?_⟩
  · show |strandSign w * θ + e * s / 2| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_strandSign, one_mul, abs_div, abs_mul, he, one_mul, abs_two]
    linarith
  · show |ζ * strandSign w * hill θ| ≤ 3
    rw [abs_mul, abs_mul, hζ, abs_strandSign, one_mul, one_mul, abs_of_nonneg (hill_nonneg θ)]
    linarith [hill_le_one θ]

/-- A point of the sheared crossing lies in the window. -/
theorem shearedPoint_mem_window (hζ : |ζ| = 1) (he : |e| = 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (w : Fin 2) {T s : ℝ} (hT : |T| ≤ radius) (hs : |s| ≤ 1) :
    shearedPoint ζ e u w (T, s) ∈ window := by
  have h1 := abs_shearTime_sub_le he hu w (p := (T, s)) hs
  have h2 : |shearTime e u w (T, s)| ≤ radius + 1 / 4 := by
    calc |shearTime e u w (T, s)| = |(shearTime e u w (T, s) - T) + T| := by rw [sub_add_cancel]
      _ ≤ |shearTime e u w (T, s) - T| + |T| := abs_add_le _ _
      _ ≤ _ := by linarith
  refine ⟨?_, h2.trans (by linarith), ?_⟩
  · show |strandSign w * shearTime e u w (T, s) + e * s / 2| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_strandSign, one_mul, abs_div, abs_mul, he, one_mul, abs_two]
    linarith
  · show |ζ * strandSign w * hill T| ≤ 3
    rw [abs_mul, abs_mul, hζ, abs_strandSign, one_mul, one_mul, abs_of_nonneg (hill_nonneg T)]
    linarith [hill_le_one T]

omit [TopologicalSpace M] in
/-- A parameter lies in at most one window. -/
theorem eq_of_window_eq (hW : IsWindowed C (crossingPoint ζ e) b idx pos speed)
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) (hζ : |ζ| = 1) (he : |e| = 1)
    (hinj : InjOn C window) {w w' : Fin 2} {m m' : ℤ} {θ θ' : ℝ} (hi : idx w = idx w')
    (hθ : |θ| ≤ radius + 1) (hθ' : |θ'| ≤ radius + 1)
    (h : pos w + speed w * θ + m = pos w' + speed w' * θ' + m') :
    w = w' ∧ m = m' ∧ θ = θ' := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hp : crossingPoint ζ e w θ 0 = crossingPoint ζ e w' θ' 0 :=
    hinj (crossingPoint_mem_window hζ he w hθ h0) (crossingPoint_mem_window hζ he w' hθ' h0)
      (by rw [← hW.eq_add_int hper w m hθ 0, ← hW.eq_add_int hper w' m' hθ' 0, h, hi])
  rw [crossingPoint, crossingPoint, point_inj] at hp
  obtain ⟨hx, rfl, hh⟩ := hp
  have hz : ζ ≠ 0 := fun h => by simp [h] at hζ
  have hσ : strandSign w = strandSign w' := by
    rcases eq_or_ne θ 0 with rfl | hne
    · rw [hill_zero, mul_one, mul_one] at hh
      exact mul_left_cancel₀ hz hh
    · exact mul_right_cancel₀ hne (by linarith)
  obtain rfl : w = w' := by
    fin_cases w <;> fin_cases w' <;> simp [strandSign] at hσ ⊢ <;> norm_num at hσ
  exact ⟨rfl, by exact_mod_cast (add_left_cancel h), rfl⟩

/-- The bands with the cross-sections in the windows sheared to the stage `u`. -/
def sheared (C : EuclideanSpace ℝ (Fin 3) → M) (ζ e : ℝ) (b : Fin n → ℝ × ℝ → M)
    (idx : Fin 2 → Fin n) (pos speed : Fin 2 → ℝ) (u : ℝ) (k : Fin n) (p : ℝ × ℝ) : M :=
  haveI := Classical.propDecidable (p.1 ∈ windowSet idx pos speed k)
  if h : p.1 ∈ windowSet idx pos speed k then
    C (shearedPoint ζ e u h.choose.1 (h.choose.2.2, p.2))
  else b k p

omit [TopologicalSpace M] in
/-- Outside the windows the bands are unchanged. -/
theorem sheared_of_notMem {u : ℝ} {k : Fin n} {p : ℝ × ℝ}
    (h : p.1 ∉ windowSet idx pos speed k) : sheared C ζ e b idx pos speed u k p = b k p := by
  rw [sheared, dif_neg h]

omit [TopologicalSpace M] in
/-- In a window the sheared bands follow the sheared crossing. -/
theorem sheared_eq (hW : IsWindowed C (crossingPoint ζ e) b idx pos speed)
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) (hζ : |ζ| = 1) (he : |e| = 1)
    (hinj : InjOn C window) (u : ℝ) (w : Fin 2) (m : ℤ) {θ : ℝ} (hθ : |θ| ≤ radius + 1) (s : ℝ) :
    sheared C ζ e b idx pos speed u (idx w) (pos w + speed w * θ + m, s) =
      C (shearedPoint ζ e u w (θ, s)) := by
  by_cases h : pos w + speed w * θ + m ∈ windowSet idx pos speed (idx w)
  · obtain ⟨hi, hlt, heq⟩ := h.choose_spec
    obtain ⟨hw, -, hθ'⟩ := eq_of_window_eq hW hper hζ he hinj hi.symm hθ (by linarith) heq
    rw [sheared, dif_pos h, ← hw, ← hθ']
  · rw [sheared_of_notMem h]
    have hr : radius ≤ |θ| := by
      by_contra hlt
      exact h ⟨(w, m, θ), rfl, not_le.1 hlt, rfl⟩
    rw [shearedPoint_of_radius_le ζ e u w (p := (θ, s)) hr, hW.eq_add_int hper w m hθ s]

omit [TopologicalSpace M] in
/-- Without shear the bands are the given ones. -/
theorem sheared_zero (hW : IsWindowed C (crossingPoint ζ e) b idx pos speed)
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) :
    sheared C ζ e b idx pos speed 0 = b := by
  funext k ⟨t, s⟩
  by_cases h : t ∈ windowSet idx pos speed k
  · obtain ⟨hi, hlt, heq⟩ := h.choose_spec
    rw [sheared, dif_pos h, shearedPoint_zero]
    generalize h.choose = x at hi hlt heq ⊢
    obtain ⟨w, m, θ⟩ := x
    simp only at hi hlt heq ⊢
    subst hi heq
    exact (hW.eq_add_int hper w m (by linarith) s).symm
  · exact sheared_of_notMem h

/-- The windows are periodic. -/
theorem add_one_mem_windowSet_iff {k : Fin n} {t : ℝ} :
    t + 1 ∈ windowSet idx pos speed k ↔ t ∈ windowSet idx pos speed k := by
  constructor
  · rintro ⟨⟨w, m, θ⟩, hi, hlt, h⟩
    exact ⟨(w, m - 1, θ), hi, hlt, by simp only at h; push_cast; linarith⟩
  · rintro ⟨⟨w, m, θ⟩, hi, hlt, h⟩
    exact ⟨(w, m + 1, θ), hi, hlt, by simp only at h; push_cast; linarith⟩

/-- Every parameter either has a coordinate in a closed window, or near it the windows are
empty. -/
theorem exists_coord_or_eventually_notMem (hs : ∀ w, 0 < speed w) (k : Fin n) (t : ℝ) :
    (∃ w m θ, idx w = k ∧ |θ| ≤ radius ∧ t = pos w + speed w * θ + (m : ℤ)) ∨
      ∀ᶠ t' in 𝓝 t, t' ∉ windowSet idx pos speed k := by
  by_cases hex : ∀ w, idx w = k →
      speed w * radius < ‖((t - pos w : ℝ) : UnitAddCircle)‖
  · refine Or.inr ?_
    have hopen : ∀ᶠ t' in 𝓝 t, ∀ w, idx w = k →
        speed w * radius < ‖((t' - pos w : ℝ) : UnitAddCircle)‖ := by
      refine eventually_all.2 fun w => ?_
      by_cases hw : idx w = k
      · have hc : Continuous fun t' : ℝ => ‖((t' - pos w : ℝ) : UnitAddCircle)‖ :=
          continuous_norm.comp ((AddCircle.continuous_mk' 1).comp
              (continuous_id.sub continuous_const))
        exact (continuousAt_const.eventually_lt hc.continuousAt (hex w hw)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h hw
    filter_upwards [hopen] with t' ht'
    rintro ⟨⟨w, m, θ⟩, hi, hlt, h⟩
    simp only at hi hlt h
    have h1 := ht' w hi
    rw [h, UnitAddCircle.norm_eq] at h1
    have h2 : |pos w + speed w * θ + m - pos w - round (pos w + speed w * θ + m - pos w)| ≤
        |speed w * θ| :=
      (round_le _ m).trans_eq (by congr 1; ring)
    rw [abs_mul, abs_of_pos (hs w)] at h2
    nlinarith [hs w]
  · push Not at hex
    obtain ⟨w, hi, hle⟩ := hex
    rw [UnitAddCircle.norm_eq] at hle
    refine Or.inl ⟨w, round (t - pos w), (t - pos w - round (t - pos w)) / speed w, hi, ?_, ?_⟩
    · rwa [abs_div, abs_of_pos (hs w), div_le_iff₀ (hs w), mul_comm radius]
    · field_simp [(hs w).ne']
      ring

omit [TopologicalSpace M] in
/-- Near a parameter the sheared bands are the sheared crossing or the given bands. -/
theorem sheared_eventually (hW : IsWindowed C (crossingPoint ζ e) b idx pos speed)
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) (hζ : |ζ| = 1) (he : |e| = 1)
    (hinj : InjOn C window) (k : Fin n) (t : ℝ) :
    (∃ w m θ, idx w = k ∧ |θ| ≤ radius ∧ t = pos w + speed w * θ + (m : ℤ) ∧
      ∀ᶠ t' in 𝓝 t, ∀ u s, sheared C ζ e b idx pos speed u k (t', s) =
        C (shearedPoint ζ e u w ((t' - pos w - m) / speed w, s))) ∨
      ∀ᶠ t' in 𝓝 t, ∀ u s, sheared C ζ e b idx pos speed u k (t', s) = b k (t', s) := by
  rcases exists_coord_or_eventually_notMem (idx := idx) (pos := pos) hW.speed_pos k t with
    ⟨w, m, θ, hi, hθ, ht⟩ | h
  · refine Or.inl ⟨w, m, θ, hi, hθ, ht, ?_⟩
    have hv := hW.speed_pos w
    have hev : ∀ᶠ t' in 𝓝 t, |(t' - pos w - m) / speed w| < radius + 1 := by
      have hc : Continuous fun t' : ℝ => |(t' - pos w - m) / speed w| := by fun_prop
      refine hc.continuousAt.eventually_lt continuousAt_const ?_
      rw [show (t - pos w - m) / speed w = θ by rw [ht]; field_simp; ring]
      linarith
    filter_upwards [hev] with t' ht' u s
    conv_lhs => rw [← hi, show t' = pos w + speed w * ((t' - pos w - m) / speed w) + m by
      field_simp; ring]
    exact sheared_eq hW hper hζ he hinj u w m ht'.le s
  · exact Or.inr (h.mono fun _ h _ _ => sheared_of_notMem h)

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M}

omit [IsManifold I ∞ M] in
/-- The sheared bands depend smoothly on the stage and the parameters. -/
theorem contMDiff_sheared (hb : IsBandFamily I b)
    (hW : IsWindowed C (crossingPoint ζ e) b idx pos speed) (hζ : |ζ| = 1) (he : |e| = 1)
    (hC : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ C) (hinj : InjOn C window) (k : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      fun p : ℝ × ℝ × ℝ => sheared C ζ e b idx pos speed p.1 k p.2 := by
  rintro ⟨u, t, s⟩
  have htend : Tendsto (fun p : ℝ × ℝ × ℝ => p.2.1) (𝓝 (u, t, s)) (𝓝 t) :=
    (continuous_fst.comp continuous_snd).tendsto _
  rcases sheared_eventually hW hb.2.1 hζ he hinj k t with ⟨w, m, θ, -, -, -, hev⟩ | hev
  · have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
        shearedPoint ζ e p.1 w ((p.2.1 - pos w - m) / speed w, p.2.2) :=
      (contDiff_shearedPoint ζ e w).comp (contDiff_fst.prodMk
        ((((contDiff_fst.comp contDiff_snd).sub contDiff_const).sub contDiff_const).div_const _
          |>.prodMk (contDiff_snd.comp contDiff_snd)))
    exact ((hC.comp hsm.contMDiff) _).congr_of_eventuallyEq
      ((htend.eventually hev).mono fun p hp => hp p.1 p.2.2)
  · exact ((hb.1 k).comp contDiff_snd.contMDiff _).congr_of_eventuallyEq
      ((htend.eventually hev).mono fun p hp => hp p.1 p.2.2)

/-- The differential of an oriented chart is bijective. -/
theorem bijective_mfderiv_of_preserves
    (ho : (Manifold.Orientation.euclidean 3).Preserves o C) (q : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I C q) := by
  obtain ⟨A, hA, -⟩ := ho q
  exact (show ⇑A = ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I C q) from funext hA) ▸ A.bijective

/-- The differential of the sheared crossing is injective. -/
theorem injective_fderiv_shearedPoint (he : |e| = 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (w : Fin 2)
    {v : ℝ} (hv : 0 < v) (c : ℝ) {t s : ℝ} (hs : |s| ≤ 1) :
    Function.Injective
      (fderiv ℝ (fun p : ℝ × ℝ => shearedPoint ζ e u w ((p.1 - c) / v, p.2)) (t, s)) := by
  set S : ℝ × ℝ → ℝ := fun p => shearTime e u w ((p.1 - c) / v, p.2) with hS
  have harg : ContDiff ℝ ∞ fun p : ℝ × ℝ => (u, (p.1 - c) / v, p.2) :=
    contDiff_const.prodMk (((contDiff_fst.sub contDiff_const).div_const _).prodMk contDiff_snd)
  have hSd : ContDiff ℝ ∞ S := (contDiff_shearTime e w).comp harg
  have hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => shearedPoint ζ e u w ((p.1 - c) / v, p.2) :=
    (contDiff_shearedPoint ζ e w).comp harg
  have hline : HasDerivAt (fun x => S (x, s))
      (fderiv ℝ S (t, s) (1, 0)) t :=
    ((hSd.differentiable (by simp)) (t, s)).hasFDerivAt.comp_hasDerivAt t
      (f := fun x => (x, s)) ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))
  have hd : DifferentiableAt ℝ (fun T => shearTime e u w (T, s)) ((t - c) / v) :=
    ((contDiff_shearTime e w).comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
      )).differentiable (by simp) |>.differentiableAt
  have hline' : HasDerivAt (fun x => S (x, s))
      (deriv (fun T => shearTime e u w (T, s)) ((t - c) / v) * (1 / v)) t :=
    (hd.hasDerivAt.comp t (h := fun x => (x - c) / v)
      (((hasDerivAt_id t).sub_const c).div_const v) :)
  have hpos : fderiv ℝ S (t, s) (1, 0) ≠ 0 := by
    rw [hline.unique hline']
    exact (mul_pos (deriv_shearTime_pos he hu w hs _) (by positivity)).ne'
  set R : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (1 : Fin 3)).prod
      ((2 * e) • (EuclideanSpace.proj (0 : Fin 3) -
        strandSign w • EuclideanSpace.proj (1 : Fin 3))) with hR
  have heq : (fun p : ℝ × ℝ => R (shearedPoint ζ e u w ((p.1 - c) / v, p.2))) =
      fun p => (S p, p.2) := by
    have h2 : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
    funext p
    simp [hR, hS, shearedPoint, point]
    linear_combination p.2 * h2
  have h1 := injective_fderiv_lengthwiseShear ((hSd.differentiable (by simp)) (t, s)) hpos
  rw [← heq] at h1
  have h2 : fderiv ℝ (fun p : ℝ × ℝ => R (shearedPoint ζ e u w ((p.1 - c) / v, p.2))) (t, s) =
      R.comp (fderiv ℝ (fun p : ℝ × ℝ => shearedPoint ζ e u w ((p.1 - c) / v, p.2)) (t, s)) :=
    (R.hasFDerivAt.comp (t, s) ((hF.differentiable (by simp)) (t, s)).hasFDerivAt).fderiv
  rw [h2, ContinuousLinearMap.coe_comp] at h1
  exact h1.of_comp

omit [TopologicalSpace M] in
/-- A point of a sheared window in which the heights differ from those of a band is in the
core; any other is a point of the given bands. -/
theorem sheared_point_cases (hW : IsWindowed C (crossingPoint ζ e) b idx pos speed)
    (hper : ∀ i s t, b i (s + 1, t) = b i (s, t)) (hζ : |ζ| = 1) (he : |e| = 1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (w : Fin 2) (m : ℤ) {T s : ℝ} (hT : |T| < radius) (hs : |s| ≤ 1) :
    (|T| ≤ 2 ∧ shearedPoint ζ e u w (T, s) ∈ core) ∨
      (|shearTime e u w (T, s)| < radius ∧ C (shearedPoint ζ e u w (T, s)) =
        b (idx w) (pos w + speed w * shearTime e u w (T, s) + m, s)) := by
  have h1 := abs_le.1 (abs_shearTime_sub_le he hu w (p := (T, s)) hs)
  rcases le_or_gt |T| 2 with h | h
  · obtain ⟨h3, h4⟩ := abs_le.1 h
    refine Or.inl ⟨h, ?_, ?_, ?_⟩
    · show |strandSign w * shearTime e u w (T, s) + e * s / 2| ≤ 6
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_strandSign, one_mul, abs_div, abs_mul, he, one_mul, abs_two]
      have : |shearTime e u w (T, s)| ≤ 5 := abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
      linarith
    · show |shearTime e u w (T, s)| ≤ 6
      exact abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · show |ζ * strandSign w * hill T| ≤ 3
      rw [abs_mul, abs_mul, hζ, abs_strandSign, one_mul, one_mul, abs_of_nonneg (hill_nonneg T)]
      linarith [hill_le_one T]
  · refine Or.inr ?_
    have hS : 1 ≤ |shearTime e u w (T, s)| := by
      rcases lt_abs.1 h with h | h
      · exact le_abs.2 (Or.inl (by linarith [h1.1]))
      · exact le_abs.2 (Or.inr (by linarith [h1.2]))
    have hlt : |shearTime e u w (T, s)| < radius := by
      have hm := strictMono_shearTime he hu w hs
      obtain ⟨h3, h4⟩ := abs_lt.1 hT
      have hR : (0 : ℝ) ≤ radius := by linarith [six_le_radius]
      have ha : shearTime e u w (radius, s) = radius := by
        simp [shearTime, ramp_eq_zero (le_abs_self radius)]
      have hb : shearTime e u w (-radius, s) = -radius := by
        simp [shearTime, ramp_eq_zero (T := -radius) (by rw [abs_neg]; exact le_abs_self _)]
      rw [abs_lt]
      exact ⟨hb ▸ hm h3, ha ▸ hm h4⟩
    refine ⟨hlt, ?_⟩
    rw [hW.eq_add_int hper w m (by linarith) s, crossingPoint, hill_of_one_le hS, shearedPoint,
      hill_of_one_le (by linarith : (1 : ℝ) ≤ |T|)]

/-- The sheared bands form a family of bands. -/
theorem isBandFamily_sheared (hb : IsBandFamily I b)
    (hW : IsWindowed C (crossingPoint ζ e) b idx pos speed) (hζ : |ζ| = 1) (he : |e| = 1)
    (hC : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ C)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o C) (hinj : InjOn C window)
    (hclear : ∀ k t, t ∉ windowSet idx pos speed k → ∀ s, |s| ≤ 1 → b k (t, s) ∉ C '' core)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsBandFamily I (sheared C ζ e b idx pos speed u) := by
  have hsm := contMDiff_sheared hb hW hζ he hC hinj
  refine ⟨fun k => (hsm k).comp
      ((contDiff_const (c := u)).prodMk contDiff_id).contMDiff, fun k t s => ?_,
    fun k t s hs => ?_, fun k k' t s t' s' hs hs' heq => ?_, fun k t s hs => ?_⟩
  · by_cases h : t ∈ windowSet idx pos speed k
    · obtain ⟨⟨w, m, θ⟩, hi, hlt, h⟩ := h
      simp only at hi hlt h
      subst hi h
      rw [show pos w + speed w * θ + (m : ℝ) + 1 = pos w + speed w * θ + ((m + 1 : ℤ) : ℝ) by
        push_cast; ring, sheared_eq hW hb.2.1 hζ he hinj u w _ (by linarith),
        sheared_eq hW hb.2.1 hζ he hinj u w _ (by linarith)]
    · rw [sheared_of_notMem (p := (t + 1, s)) (add_one_mem_windowSet_iff.not.2 h),
        sheared_of_notMem (p := (t, s)) h, hb.2.1]
  · have htend : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝 (t, s)) (𝓝 t) := continuous_fst.tendsto _
    rcases sheared_eventually hW hb.2.1 hζ he hinj k t with ⟨w, m, θ, -, -, -, hev⟩ | hev
    · rw [Filter.EventuallyEq.mfderiv_eq (f := fun p : ℝ × ℝ =>
        C (shearedPoint ζ e u w ((p.1 - pos w - m) / speed w, p.2)))
        ((htend.eventually hev).mono fun p hp => hp u p.2)]
      have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
          shearedPoint ζ e u w ((p.1 - pos w - m) / speed w, p.2) :=
        (contDiff_shearedPoint ζ e w).comp (contDiff_const.prodMk
          ((((contDiff_fst.sub contDiff_const).sub contDiff_const).div_const _).prodMk
            contDiff_snd))
      erw [mfderiv_comp (t, s) (g := C) (hC.mdifferentiableAt (by simp))
        (hsm.contMDiff.mdifferentiableAt (by simp))]
      rw [mfderiv_eq_fderiv]
      refine (bijective_mfderiv_of_preserves ho _).1.comp ?_
      have := injective_fderiv_shearedPoint (ζ := ζ) he hu w (hW.speed_pos w) (pos w + m)
        (t := t) hs
      simp only [sub_add_eq_sub_sub] at this
      exact this
    · rw [Filter.EventuallyEq.mfderiv_eq (f := b k)
        ((htend.eventually hev).mono fun p hp => hp u p.2)]
      exact hb.2.2.1 k t s hs
  · -- a point of a window and a point outside the windows are never equal
    have mixed : ∀ (k₁ : Fin n) (t₁ s₁ : ℝ) (k₂ : Fin n) (t₂ s₂ : ℝ), |s₁| ≤ 1 → |s₂| ≤ 1 →
        t₁ ∈ windowSet idx pos speed k₁ → t₂ ∉ windowSet idx pos speed k₂ →
        sheared C ζ e b idx pos speed u k₁ (t₁, s₁) ≠ sheared C ζ e b idx pos speed u k₂ (t₂, s₂)
        := by
      intro k₁ t₁ s₁ k₂ t₂ s₂ hs₁ hs₂ ⟨⟨w, m, T⟩, hi, hT, h⟩ h₂ heq
      simp only at hi hT h
      subst hi h
      rw [sheared_eq hW hb.2.1 hζ he hinj u w m (by linarith), sheared_of_notMem h₂] at heq
      rcases sheared_point_cases hW hb.2.1 hζ he hu w m hT hs₁ with ⟨-, hc⟩ | ⟨hlt, hp⟩
      · exact hclear k₂ t₂ h₂ s₂ hs₂ ⟨_, hc, heq⟩
      · rw [hp] at heq
        obtain ⟨rfl, -, l, hl⟩ := hb.2.2.2.1 _ _ _ _ _ _ hs₁ hs₂ heq
        exact h₂ ⟨(w, m + l, shearTime e u w (T, s₁)), rfl, hlt, by simp [hl, add_assoc]⟩
    by_cases h : t ∈ windowSet idx pos speed k <;> by_cases h' : t' ∈ windowSet idx pos speed k'
    · obtain ⟨⟨w, m, T⟩, hi, hT, h⟩ := h
      obtain ⟨⟨w', m', T'⟩, hi', hT', h'⟩ := h'
      simp only at hi hT h hi' hT' h'
      subst hi h hi' h'
      rw [sheared_eq hW hb.2.1 hζ he hinj u w m (by linarith),
        sheared_eq hW hb.2.1 hζ he hinj u w' m' (by linarith)] at heq
      have hp := hinj (shearedPoint_mem_window hζ he hu w hT.le hs)
        (shearedPoint_mem_window hζ he hu w' hT'.le hs') heq
      rw [shearedPoint, shearedPoint, point_inj] at hp
      obtain ⟨hx, hθ, hh⟩ := hp
      have he0 : e ≠ 0 := fun h => by simp [h] at he
      have hww : w = w' := by
        by_contra hne
        have hσ : strandSign w' = -strandSign w := by
          fin_cases w <;> fin_cases w' <;> simp [strandSign] at hne ⊢
        have hsmall : 2 * |shearTime e u w (T, s)| ≤ 1 := by
          rw [← hθ, hσ] at hx
          have h3 : 2 * strandSign w * shearTime e u w (T, s) = e * (s' - s) / 2 := by linarith
          have h4 := congrArg abs h3
          rw [abs_mul, abs_mul, abs_strandSign, abs_div, abs_mul, he, abs_two, mul_one,
            one_mul] at h4
          have h5 := abs_sub s' s
          linarith
        have hz : ∀ (v : Fin 2) (T₀ s₀ : ℝ), |s₀| ≤ 1 →
            2 * |shearTime e u v (T₀, s₀)| ≤ 1 → 0 < hill T₀ := by
          intro v T₀ s₀ hs₀ hv
          refine hill_pos_iff.2 ?_
          have h5 := abs_le.1 (abs_shearTime_sub_le he hu v (p := (T₀, s₀)) hs₀)
          have h6 := abs_le.1 (show |shearTime e u v (T₀, s₀)| ≤ 1 / 2 by linarith)
          exact abs_lt.2 ⟨by linarith [h5.2], by linarith [h5.1]⟩
        have h1 := hz w T s hs hsmall
        have h2 := hz w' T' s' hs' (hθ ▸ hsmall)
        rw [hσ] at hh
        have h0 : ζ * strandSign w * (hill T + hill T') = 0 := by linarith
        have hz0 : ζ * strandSign w ≠ 0 := by
          refine mul_ne_zero (fun h => by simp [h] at hζ) fun h => ?_
          have := abs_strandSign w
          simp [h] at this
        linarith [(mul_eq_zero.1 h0).resolve_left hz0]
      subst hww
      rw [hθ, add_right_inj, div_left_inj' two_ne_zero, mul_right_inj' he0] at hx
      subst hx
      obtain rfl : T = T' := (strictMono_shearTime he hu w hs).injective hθ
      exact ⟨rfl, rfl, m' - m, by push_cast; ring⟩
    · exact absurd heq (mixed _ _ _ _ _ _ hs hs' h h')
    · exact absurd heq.symm (mixed _ _ _ _ _ _ hs' hs h' h)
    · rw [sheared_of_notMem h, sheared_of_notMem h'] at heq
      exact hb.2.2.2.1 k k' t s t' s' hs hs' heq
  · rcases sheared_eventually hW hb.2.1 hζ he hinj k t with ⟨w, m, θ, -, -, -, hev⟩ | hev
    · rw [hev.self_of_nhds u s]
      exact (hC.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
        (bijective_mfderiv_of_preserves ho _).2 BoundarylessManifold.isInteriorPoint
    · rw [hev.self_of_nhds u s]
      exact hb.2.2.2.2 k t s hs

/-- The sheared bands are isotopic to the given ones. -/
theorem mk_sheared (hb : IsBandFamily I b)
    (hW : IsWindowed C (crossingPoint ζ e) b idx pos speed) (hζ : |ζ| = 1) (he : |e| = 1)
    (hC : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ C)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o C) (hinj : InjOn C window)
    (hclear : ∀ k t, t ∉ windowSet idx pos speed k → ∀ s, |s| ≤ 1 → b k (t, s) ∉ C '' core)
    (h1 : IsBandFamily I (sheared C ζ e b idx pos speed 1)) :
    OrientedLinkClass.mk (sheared C ζ e b idx pos speed 1) h1 = OrientedLinkClass.mk b hb := by
  refine (Quotient.sound (Relation.EqvGen.rel _ _ ?_)).symm
  exact ⟨sheared C ζ e b idx pos speed, Equiv.refl _, fun _ => 1,
    contMDiff_sheared hb hW hζ he hC hinj,
    fun u hu => isBandFamily_sheared hb hW hζ he hC ho hinj hclear hu, fun _ => abs_one,
    sheared_zero hW hb.2.1, fun i s t => by rw [one_mul]; rfl⟩

end SkeinStructure.CrossingWindow
