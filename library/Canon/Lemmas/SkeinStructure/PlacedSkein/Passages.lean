/-
Curves that show the standard crossing run along its strands with constant speed.
-/
import Canon.Lemmas.Homfly.Writhe.Crossing
import Canon.Lemmas.SkeinStructure.PlacedSkein.Cores
import Canon.Lemmas.SkeinStructure.PlacedSkein.Squeeze

/-!
# The strands of a crossing in a link

A framed link over a plane region that shows the standard positive crossing in a cube can be
parametrised so that it runs along the two strands, squeezed into the cube, with constant speed.

## Main results

* `SkeinStructure.PlacedSkein.exists_standardCurves`: the curves.
-/

open Set Function Homfly Homfly.Writhe Skein SkeinStructure.BandBridge
open scoped ContDiff Manifold

noncomputable section

namespace SkeinStructure.PlacedSkein

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ}

/-- A smooth cut-off of the standard cube. -/
private def cubeCut (p : R3) : ℝ :=
  ∏ k, (1 - MonotoneInterpolation.switch (23 / 8) 3 (p k)) *
    (1 - MonotoneInterpolation.switch (23 / 8) 3 (-p k))

private theorem contDiff_cubeCut : ContDiff ℝ ∞ cubeCut := by
  have h (k : Fin 3) : ContDiff ℝ ∞ fun p : R3 => p k := contDiff_euclidean.1 contDiff_id k
  have h2 := MonotoneInterpolation.contDiff_switch (23 / 8) 3
  exact contDiff_prod fun k _ => (contDiff_const.sub (h2.comp (h k))).mul
    (contDiff_const.sub (h2.comp (h k).neg))

private theorem cubeCut_mem (p : R3) : cubeCut p ∈ Icc (0 : ℝ) 1 := by
  have h (t : ℝ) : 1 - MonotoneInterpolation.switch (23 / 8) 3 t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (MonotoneInterpolation.switch_le_one _ _ _),
      sub_le_self _ (MonotoneInterpolation.switch_nonneg _ _ _)⟩
  exact ⟨Finset.prod_nonneg fun k _ => mul_nonneg (h _).1 (h _).1,
    Finset.prod_le_one (fun k _ => mul_nonneg (h _).1 (h _).1) fun k _ =>
      mul_le_one₀ (h _).2 (h _).1 (h _).2⟩

private theorem mem_standardBall_of_cubeCut_ne {p : R3} (h : cubeCut p ≠ 0) :
    p ∈ standardBall := fun k => by
  have h1 := Finset.prod_ne_zero_iff.1 h k (Finset.mem_univ k)
  rw [mul_ne_zero_iff] at h1
  have h2 : (23 / 8 : ℝ) < 3 := by norm_num
  refine abs_le.2 ⟨le_of_not_ge fun h3 => h1.2 ?_, le_of_not_ge fun h3 => h1.1 ?_⟩
  · rw [MonotoneInterpolation.switch_of_ge h2 (by linarith), sub_self]
  · rw [MonotoneInterpolation.switch_of_ge h2 h3, sub_self]

private theorem cubeCut_eq_one {p : R3} (h : ∀ k, |p k| ≤ 23 / 8) : cubeCut p = 1 :=
  Finset.prod_eq_one fun k _ => by
    have h2 : (23 / 8 : ℝ) < 3 := by norm_num
    rw [MonotoneInterpolation.switch_of_le h2 (abs_le.1 (h k)).2,
      MonotoneInterpolation.switch_of_le h2 (by linarith [(abs_le.1 (h k)).1])]
    norm_num

/-- Along curves that show the standard crossing, an increasing function of both horizontal
coordinates grows in the cube. -/
private theorem deriv_pos_of_shows {n : ℕ} {c N v : Fin n → ℝ → R3}
    (hS : Shows crossArcs crossNormal c N) (h : IsFramed c v) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hd : ∀ t, 0 < deriv g t) {i : Fin n} {t : ℝ} (ht : c i t ∈ standardBall) :
    0 < deriv (fun t => g (c i t 0) + g (c i t 1)) t := by
  obtain ⟨r, x, hx, e⟩ := hS.mem i t ht
  obtain ⟨i', u, e', ⟨p, hp, hp'⟩, -⟩ := hS.exists_eq r x hx
  obtain ⟨rfl, e2, -⟩ := h.eq_of_eq (e.trans e'.symm)
  have hc := ((h.contDiff i).differentiable (by simp) t).hasDerivAt
  have hk (k : Fin 3) : HasDerivAt (fun t => c i t k) (p * deriv (crossArcs r) x k) t := by
    have h1 := (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hc
    rw [e2, hp'] at h1
    exact h1
  have hgk (k : Fin 3) := (hg.differentiable (by simp) (c i t k)).hasDerivAt.comp t (hk k)
  refine lt_of_lt_of_eq ?_ ((hgk 0).add (hgk 1)).deriv.symm
  have h3 := mul_pos (hd (c i t 0)) hp
  have h4 := mul_pos (hd (c i t 1)) hp
  fin_cases r
  · simpa [crossArcs, (hasDerivAt_crossArcs x).1.deriv, Knot.BallCurve.vec] using h3
  · simpa [crossArcs, (hasDerivAt_crossArcs x).2.deriv, Knot.BallCurve.vec] using h4

/-- A slide that inverts the cube carries a link with a crossing in it to curves that show the
standard crossing. -/
private theorem exists_shows {φ : R3 → R3}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ) {T : ClosedLink F}
    (hT : ShowsPicture φ positiveCrossing T.1) :
    ∃ J : R3 → R3, BallStandard.IsSlide J ∧ (∀ x ∈ standardBall, J (φ x) = x) ∧
      ∃ N v, Shows crossArcs crossNormal (fun k t => J ((T.1.2.2.2 k).1 t)) N ∧
        IsFramed (fun k t => J ((T.1.2.2.2 k).1 t)) v := by
  obtain ⟨J, hJ, he, hd⟩ := exists_slide_chart hφ
  have h := isSurfaceTangle_mapCurves T.2 hJ
  exact ⟨J, hJ, he, _, _, normalField_crossArcs ▸ shows_of_showsPicture h
    (β := crossArcs) (f := verticalField) crossArcs_mem_iff
    (showsPicture_mapCurves hJ he T.2 hd hT), h.isFramed⟩

/-- **The curves of a link with a crossing** in the cube `φ`, parametrised so that they run along
the two strands, squeezed by `s`, with constant speed. -/
theorem exists_standardCurves {φ : R3 → R3} (hφ : IsChartIn (thickening F) φ) {T : ClosedLink F}
    (hT : ShowsPicture φ positiveCrossing T.1) {s g : ℝ → ℝ} (hs : ContDiff ℝ ∞ s)
    (hg : ContDiff ℝ ∞ g) (hgd : ∀ t, 0 < deriv g t) (hs2 : ∀ t, |t| ≤ 2 → s t = t)
    (hs3 : ∀ t, |s t| < 23 / 8) (hgs : ∀ t, |t| ≤ 5 → g (s t) = t) :
    ∃ c f : Fin T.1.2.1 → ℝ → R3, IsCurvesIn F c f ∧ (closedCurves c f).points = T.1.points ∧
      (∀ i, ∃ t, c i t ∉ φ '' standardBall) ∧
      ∀ r, ∃ i t₀ k, 0 < k ∧ ∀ x, |x| ≤ 4 → c i (t₀ + k * x) = φ (crossArcs r (s x)) := by
  obtain ⟨J, hJ, he, N, v, hS, hv⟩ := exists_shows hφ.1 hT
  obtain ⟨hγ, hγp⟩ := isCurvesIn_closedLink T
  have hJs : ContDiff ℝ ∞ J := contMDiff_iff_contDiff.1 hJ.contMDiff
  have hk (k : Fin 3) : ContDiff ℝ ∞ fun p : R3 => J p k := contDiff_euclidean.1 hJs k
  -- the new parameters
  choose σ k hk0 hσ hσd hσ1 hσl using fun i => exists_speed (hγ.1.contDiff i) (hγ.1.periodic i)
    (w := fun p => g (J p 0) + g (J p 1)) (χ := fun p => cubeCut (J p))
    ((hg.comp (hk 0)).add (hg.comp (hk 1))) (contDiff_cubeCut.comp hJs) (fun p => cubeCut_mem _)
    fun t ht => deriv_pos_of_shows hS hv hg hgd (mem_standardBall_of_cubeCut_ne ht)
  obtain ⟨hc, hcp⟩ := isCurvesIn_comp hγ (Equiv.refl _) hσ hσd hσ1
  have hball i t := mem_standardBall_iff hJ he ((T.1.2.2.2 i).1 t)
  refine ⟨_, _, hc, hcp.trans hγp, fun i => not_forall.1 fun hall => ?_, fun r => ?_⟩
  · -- a curve in the cube would move on for ever
    have hall' t : J ((T.1.2.2.2 i).1 t) ∈ standardBall := by
      obtain ⟨u, rfl⟩ := surjective_of_period (hσ i).continuous (hσ1 i) t
      exact (hball i _).2 (hall u)
    have h := strictMono_of_deriv_pos (fun t => deriv_pos_of_shows hS hv (g := id) contDiff_id
      (fun t => by simp) (hall' t)) zero_lt_one
    have h1 := hγ.1.periodic i 0
    rw [zero_add] at h1
    simp only [h1, lt_irrefl] at h
  · have hmem x : crossArcs r (s x) ∈ standardBall :=
      (crossArcs_mem_iff r _).2 (abs_le.1 ((hs3 x).le.trans (by norm_num)))
    have hr : ContDiff ℝ ∞ (crossArcs r) := isPicture_crossArcs.contDiff r
    obtain ⟨i, l, hl, hil⟩ := hγ.1.exists_lift (γ := fun x => φ (crossArcs r (s x)))
      ((contMDiff_iff_contDiff.1 hφ.1.1).comp (hr.comp hs)) fun x => by
        obtain ⟨i, u, e, -⟩ := hS.exists_eq r (s x) (abs_le.1 ((hs3 x).le.trans (by norm_num)))
        exact ⟨i, u, hJ.2.1 ((he _ (hmem x)).trans e.symm)⟩
    have hJl x : J ((T.1.2.2.2 i).1 (l x)) = crossArcs r (s x) :=
      (congrArg J (hil x)).symm.trans (he _ (hmem x))
    have hg0 : g 0 = 0 := by
      have h := hgs 0 (by norm_num)
      rwa [hs2 0 (by norm_num)] at h
    obtain ⟨t₀, ht₀⟩ := hσl i l 5 (by norm_num) hl fun x hx => by
      have h1 := hs3 x
      have h2 := hgs x hx.le
      have h3 := abs_hill_le_one (s x)
      dsimp only
      rw [hJl]
      fin_cases r
      · refine ⟨cubeCut_eq_one fun k => ?_, ?_⟩
        · fin_cases k <;> simp [crossArcs, Knot.overArc] <;> linarith
        · simp [crossArcs, Knot.overArc, h2, hg0]
      · refine ⟨cubeCut_eq_one fun k => ?_, ?_⟩
        · fin_cases k <;> simp [crossArcs, Knot.underArc] <;> linarith
        · simp [crossArcs, Knot.underArc, h2, hg0]
    exact ⟨i, t₀, k i, hk0 i, fun x hx =>
      (congrArg (T.1.2.2.2 i).1 (ht₀ x (by linarith))).trans (hil x).symm⟩

end SkeinStructure.PlacedSkein
