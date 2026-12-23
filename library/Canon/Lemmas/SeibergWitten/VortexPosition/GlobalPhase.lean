/-
Two solutions of nearly the same length differ by a map to the circle.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxTransition
import Canon.Lemmas.Manifold.PhaseDerivative
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxCover
import Canon.Lemmas.SeibergWitten.VortexPosition.LocalPhase
import Canon.Lemmas.SeibergWitten.VortexPosition.PhaseAt
import Canon.Lemmas.SeibergWitten.VortexPosition.SmallPartition
import Canon.Lemmas.SeibergWitten.VortexPosition.TimeMove
import Canon.Lemmas.SeibergWitten.VortexSurface.Derivative

/-!
# Global phases

The first parts of two solutions of the Seiberg-Witten equations with a large perturbation `r` are
sections of a line bundle. If they have nearly the same length and bounded mass, then there is a
map from `ℝ × Y` to the circle that takes one solution to the other, up to small errors.

## Main result

* `SeibergWitten.VortexPosition.exists_global_phase`
-/

open Complex EmbeddedContact Manifold Metric MonopoleFloer Set
open SeibergWitten.LargeField hiding boxFrame
open FurtherProofs.InstantonKnot (cylinderFrame)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (leftMul pathDeriv_unit_eq_frameDeriv)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {Φ : ℂ × ℂ → ℝ × Y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb

/-- **Phases near the points of a box**, at all times. -/
theorem exists_isPhaseAt_of_isThickPath {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {q : ℂ × ℂ → ℍ[ℝ]} {C : ℝ}
    (hΦ : IsBox (leftMul he v) (ball 0 2) Φ J) (hJ : IsNearlyStandard J C (ball 0 2))
    (hq : ContDiffOn ℝ ∞ q (ball 0 2)) (hq1 : ∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖q p‖ = 1 ∧
      imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) (E R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z z', IsThickPath he u v b E r z → IsThickPath he u v b E r z' →
      (∀ t y, |‖alphaPath he u v z t y‖ - ‖alphaPath he u v z' t y‖| ≤ 1 / K) → ∀ s,
        ∀ c ∈ ball (0 : ℂ × ℂ) 1, ball c (R / √r) ⊆ ball 0 (3 / 2) ∧ ∃ g : ℝ × Y → ℂ,
          ∀ p ∈ ball c (R / √r), IsPhaseAt he u (alphaPath he u v z) (alphaPath he u v z') δ √r z z'
            g (raise s (Φ p)) := by
  have h1 (k : Fin 4) := (isCompact_closedBall (0 : ℂ × ℂ) (3 / 2)).exists_bound_of_continuousOn
    ((continuousOn_boxFrame he isOpen_ball hΦ.contMDiffOn hΦ.injective_boxDeriv k).mono
      (closedBall_subset_ball (by norm_num)))
  choose B hB using h1
  set D := ∑ k, |B k| + 1
  have hD (k : Fin 4) : B k ≤ D := by
    have h2 := Finset.single_le_sum (f := fun k => |B k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)
    linarith [le_abs_self (B k)]
  have hD1 : 1 ≤ D := le_add_of_nonneg_left (by positivity)
  have h2 : closure (ball (0 : ℂ × ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  obtain ⟨K, hK0, hK⟩ := exists_local_phase hdir hn hv hv1 hb (U := ball 0 1)
    (h2 ▸ isCompact_closedBall _ _) (h2 ▸ closedBall_subset_ball one_lt_two) isOpen_ball hΦ hq hq1
    hJ E R (div_pos hδ (one_pos.trans_le hD1))
  refine ⟨K + 4 * R ^ 2, by positivity, fun r hr z z' hz hz' hzz s c hc => ?_⟩
  have hr0 : 0 < r := hK0.trans_le (by linarith [sq_nonneg R])
  have h3 : ball c (R / √r) ⊆ ball 0 (3 / 2) := by
    have h4 : 2 * R ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
    have h5 : R / √r ≤ 1 / 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 hr0)]
      linarith
    exact ball_subset_ball' (by linarith [mem_ball.1 hc])
  refine ⟨h3, ?_⟩
  obtain ⟨f, hf, h4⟩ := hK r (by linarith [sq_nonneg R]) _ _ (hz.comp_add_const s)
    (hz'.comp_add_const s) (fun t y => (hzz (t + s) y).trans (by gcongr; linarith [sq_nonneg R]))
    c hc
  have h5 (a : ℝ → Y → Fin 3 → ℝ) : lineConnection he u a (raise s ∘ Φ) q =
      lineConnection he u (fun t => a (t + s)) Φ q := by
    funext p
    simp only [lineConnection, EmbeddedContact.boxDeriv_raise]
    rfl
  have h9 : ball c (R / √r) ⊆ ball 0 2 := h3.trans (ball_subset_ball (by norm_num))
  have h10 (z : ℝ → MonopoleFloer.Field Y) (p) (hp : p ∈ ball c (R / √r)) :=
    spinorSMul_lineCoordinate (z := z) (Φ := raise s ∘ Φ) (x := p) hn hv1 (hq1 p (h9 hp))
  refine exists_isPhaseAt isOpen_ball (hΦ.raise s) hn isOpen_ball h9 hf
    (w := lineCoordinate he u v z (raise s ∘ Φ) q) (w' := lineCoordinate he u v z' (raise s ∘ Φ) q)
    (fun p hp => ⟨(hq1 p (h9 hp)).1, (h10 z p hp).symm, (h10 z' p hp).symm⟩) (C := D) (ε := δ / D)
    (div_le_self hδ.le hD1) (by positivity) (div_mul_cancel₀ _ (by positivity)).le
    (Real.sqrt_nonneg r) fun p hp => ?_
  obtain ⟨h6, h7, h8⟩ := h4 p hp
  refine ⟨fun k => ?_, h6, h7, fun x => ?_⟩
  · rw [boxFrame_raise]
    exact (hB k p (ball_subset_closedBall (h3 hp))).trans (hD k)
  · rw [h5, h5]
    exact h8 x

/-- **Global phases**: two solutions of nearly the same length differ by a map to the circle, up to
small errors. -/
theorem exists_global_phase (E : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ K, 0 < K ∧ ∀ r, K ≤ r → ∀ z z',
    IsThickPath he u v b E r z → IsThickPath he u v b E r z' →
    (∀ t y, |‖alphaPath he u v z t y‖ - ‖alphaPath he u v z' t y‖| ≤ 1 / K) →
      ∃ g : ℝ × Y → ℂ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g ∧ ∀ t y, ‖g (t, y)‖ = 1 ∧
        ‖deriv (fun s => g (s, y)) t‖ ≤ ε * √r ∧
        let x := gaugeField he u (fun y => g (t, y)) (z t)
        ‖x.1 y - (z' t).1 y‖ ≤ ε * √r ∧ ‖x.2 y - (z' t).2 y‖ ≤ ε := by
  obtain ⟨m, Φ, J, q, C, hbox, hcov⟩ := exists_boxes (he := he) (u := u) hdir hn hv hv1
  choose hΦ hJ hq hq1 using hbox
  -- the constants of the coordinates
  obtain ⟨B, N, hpart⟩ := exists_partition_of_boxes he (U := fun _ : Fin m => ball (0 : ℂ × ℂ) 1)
    (fun _ => isOpen_ball) (fun j => ⟨(hΦ j).contMDiffOn.mono (ball_subset_ball one_le_two),
      (hΦ j).injOn.mono (ball_subset_ball one_le_two),
      fun p hp => (hΦ j).injective_boxDeriv p (ball_subset_ball one_le_two hp)⟩) hcov
  choose R₀ K₀ hR₀ hlong using fun j =>
    exists_le_norm_alphaPath hdir hn hv hv1 hb (hΦ j) (hJ j) (hq j) (hq1 j) E
  choose L d hL hd hLd using fun i j => (hΦ i).exists_mem_ball_raise_eq (hΦ j) isOpen_ball
    isOpen_ball (isCompact_closedBall (0 : ℂ × ℂ) 1) (closedBall_subset_ball one_lt_two)
    (isCompact_closedBall (0 : ℂ × ℂ) 1) (closedBall_subset_ball one_lt_two)
  choose c hc0 hc using fun j => exists_norm_boxComponent_le (he := he)
    (isCompact_closedBall (0 : ℂ × ℂ) (3 / 2)) (closedBall_subset_ball (by norm_num)) isOpen_ball
    (hΦ j).contMDiffOn
  obtain ⟨κ, hκ, hβ⟩ := exists_norm_sq_betaPath_le (he := he) hdir hn hv hv1 hb
  obtain ⟨D, hD1, hDN, hDB, hDj, hDij⟩ : ∃ D : ℝ, 1 ≤ D ∧ N ≤ D ∧ B ≤ D ∧
      (∀ j, R₀ j ≤ D ∧ K₀ j ≤ D ∧ c j ≤ D) ∧ ∀ i j, L i j ≤ D ∧ (d i j)⁻¹ ≤ D := by
    obtain ⟨D₁, h1⟩ := Finite.exists_le R₀
    obtain ⟨D₂, h2⟩ := Finite.exists_le K₀
    obtain ⟨D₃, h3⟩ := Finite.exists_le c
    obtain ⟨D₄, h4⟩ := Finite.exists_le fun p : Fin m × Fin m => L p.1 p.2
    obtain ⟨D₅, h5⟩ := Finite.exists_le fun p : Fin m × Fin m => (d p.1 p.2)⁻¹
    refine ⟨1 + N + |B| + |D₁| + |D₂| + |D₃| + |D₄| + |D₅|, ?_, ?_, ?_, fun j => ⟨?_, ?_, ?_⟩,
      fun i j => ⟨?_, ?_⟩⟩
    all_goals
      have k0 := N.cast_nonneg (α := ℝ)
      have k1 := abs_nonneg B
      have k2 := abs_nonneg D₁
      have k3 := abs_nonneg D₂
      have k4 := abs_nonneg D₃
      have k5 := abs_nonneg D₄
      have k6 := abs_nonneg D₅
    · linarith
    · linarith
    · linarith [le_abs_self B]
    · linarith [le_abs_self D₁, h1 j]
    · linarith [le_abs_self D₂, h2 j]
    · linarith [le_abs_self D₃, h3 j]
    · linarith [le_abs_self D₄, h4 (i, j)]
    · linarith [le_abs_self D₅, h5 (i, j)]
  -- the errors of the local phases
  set M := 4 + 8 * D ^ 2
  set T := M * (D ^ 2 + 1) + 1
  set δ := min ε 1 / (8 * T)
  have hδ : 0 < δ := by positivity
  choose K₁ hK₁ hphase using fun j => exists_isPhaseAt_of_isThickPath hdir hn hv hv1 hb (hΦ j)
    (hJ j) (hq j) (hq1 j) E (1 + D + D ^ 2) hδ
  obtain ⟨K₂, hK₂⟩ := Finite.exists_le K₁
  refine ⟨|K₂| + D ^ 4 + κ + 128 * κ / ε ^ 2 + 1, by positivity, fun r hr z z' hz hz' hzz => ?_⟩
  have hD4 : 0 ≤ D ^ 4 := by positivity
  have hκε : 0 ≤ 128 * κ / ε ^ 2 := by positivity
  have hr0 : 0 < r := by linarith [abs_nonneg K₂]
  have hr1 : 0 < √r := Real.sqrt_pos.2 hr0
  have hDr : D ^ 2 ≤ √r := Real.le_sqrt_of_sq_le (by
    rw [← pow_mul, show 2 * 2 = 4 from rfl]
    linarith [abs_nonneg K₂])
  have hD2 : D ≤ D ^ 2 := le_self_pow₀ hD1 two_ne_zero
  have hDr' : D ≤ r := by linarith [le_self_pow₀ hD1 four_ne_zero, abs_nonneg K₂]
  have hKr (j : Fin m) : K₁ j ≤ |K₂| := (hK₂ j).trans (le_abs_self _)
  obtain ⟨σ, χ, j, s, a, hχ, hχ1⟩ := hpart √r (hDB.trans (hD2.trans hDr))
  have ha (i : σ) : a i ∈ ball (0 : ℂ × ℂ) 1 := (hχ i).1 (mem_closedBall_self (by positivity))
  choose hball g hg using fun i => hphase (j i) r (by linarith [hKr (j i)]) z z' hz hz'
    (fun t y => (hzz t y).trans (one_div_le_one_div_of_le (hK₁ _) (by linarith [hKr (j i)])))
    (s i) (a i) (ha i)
  have hgg (i i' : σ) (p) (hp : p ∈ tsupport (χ i) ∩ tsupport (χ i')) :
      ‖g i p - g i' p‖ ≤ δ * M := by
    obtain ⟨x, hx, rfl⟩ := (hχ i).2.2.1 hp.1
    obtain ⟨x', hx', hxx'⟩ := (hχ i').2.2.1 hp.2
    have hx1 := ball_subset_closedBall ((hχ i).1 (ball_subset_closedBall hx))
    have hx1' := ball_subset_closedBall ((hχ i').1 (ball_subset_closedBall hx'))
    obtain ⟨y, hy, hα⟩ := hlong (j i) r ((hDj (j i)).2.1.trans hDr') _ (hz.comp_add_const (s i)) x
      hx1
    have h2 : ball x (R₀ (j i) / √r) ⊆ ball (a i) ((1 + D + D ^ 2) / √r) := by
      refine ball_subset_ball' ((add_le_add_right (mem_ball.1 hx).le _).trans ?_)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith [(hDj (j i)).1, sq_nonneg D]) hr1.le
    refine (norm_sub_le_of_isPhaseAt (he := he) (u := u) (z := z) (z' := z') (x := x)
      isOpen_ball ((hΦ (j i)).raise (s i)) hn (c := c (j i)) (δ := δ) (ρ := √r)
      (R := R₀ (j i) / √r) (g := g i) (g' := g i') (h2.trans ((hball i).trans
        (ball_subset_ball (by norm_num)))) (fun p hp k => ?_) (fun p hp => ⟨hg i p (h2 hp), ?_⟩) hy
      one_half_pos hα).trans ?_
    · rw [boxForms_raise]
      have h3 := ball_subset_closedBall (hball i (h2 hp))
      exact Fin.cases (hc (j i) p h3 none) (fun k => hc (j i) p h3 (some k)) k
    · have h3 : R₀ (j i) / √r ≤ d (j i) (j i') := by
        rw [div_le_iff₀ hr1]
        have h4 := mul_le_mul_of_nonneg_left (hDij (j i) (j i')).2 (hd (j i) (j i')).le
        rw [mul_inv_cancel₀ (hd (j i) (j i')).ne'] at h4
        calc R₀ (j i) ≤ 1 * D := by linarith [(hDj (j i)).1]
          _ ≤ d (j i) (j i') * D * D := by gcongr
          _ = d (j i) (j i') * D ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hDr (hd _ _).le
      obtain ⟨p', hp', h4⟩ := hLd (j i) (j i') (s i) (s i') x hx1 x' hx1' hxx'.symm _ h3 p hp
      rw [Function.comp_apply, h4]
      refine hg i' p' (ball_subset_ball' ((add_le_add_right (mem_ball.1 hx').le _).trans ?_) hp')
      have h5 : L (j i) (j i') * R₀ (j i) ≤ D ^ 2 := by
        rw [sq]
        exact mul_le_mul (hDij _ _).1 (hDj _).1 (hR₀ _).le (by positivity)
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hr1.le
    · have h3 : c (j i) * R₀ (j i) ≤ D ^ 2 := by
        rw [sq]
        exact mul_le_mul (hDj _).2.2 (hDj _).1 (hR₀ _).le (by positivity)
      have h4 : 8 * c (j i) * (δ * √r) * (R₀ (j i) / √r) = 8 * δ * (c (j i) * R₀ (j i)) := by
        field_simp
      have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8 * δ by positivity)
      rw [h4, div_div_eq_mul_div, div_one]
      linarith [show δ * M = 4 * δ + 8 * δ * D ^ 2 by ring]
  have hT : 0 < 8 * T := by positivity
  have hδT : δ * (8 * T) = min ε 1 := div_mul_cancel₀ _ hT.ne'
  have hMT : M * 2 + 1 ≤ T := by
    have h1 : 0 ≤ M * (D ^ 2 - 1) := mul_nonneg (by positivity) (by linarith)
    linarith [show T = M * 2 + 1 + M * (D ^ 2 - 1) by ring]
  have hδM := mul_le_mul_of_nonneg_left hMT hδ.le
  have hη : δ * M ≤ 1 / 2 := by linarith [min_le_right ε 1]
  have hrad (i : σ) : ball (a i) (1 / √r) ⊆ ball (a i) ((1 + D + D ^ 2) / √r) :=
    ball_subset_ball (div_le_div_of_nonneg_right (by linarith) hr1.le)
  obtain ⟨γ, hγ, hγ1⟩ := exists_phase_frameDeriv_sub_le (e := cylinderFrame e) (χ := χ) (g := g)
    (a := halfDifference z z') (B := fun _ => B * √r) (c := fun _ => δ * √r) hη
    (fun i => (hχ i).2.1)
    (fun i p => ⟨((hχ i).2.2.2 p.1 p.2).1, fun k => by
      rw [← pathDeriv_unit_eq_frameDeriv (f := fun t y => χ i (t, y))
        ((hχ i).2.1.mdifferentiableAt (by simp))]
      exact ((hχ i).2.2.2 p.1 p.2).2 k⟩) hχ1
    (fun i p hp => by
      obtain ⟨x, hx, rfl⟩ := (hχ i).2.2.1 hp
      have h1 := hg i x (hrad i hx)
      exact ⟨h1.contMDiffAt, h1.norm_eq_one, h1.norm_frameDeriv_sub_le⟩) hgg
  refine ⟨γ, hγ, fun t y => ?_⟩
  obtain ⟨h1, ⟨i, hi, h2⟩, h3⟩ := hγ1 (t, y)
  -- the lengths of the parts of the two spinors
  have hsmall (z) (hz : IsThickPath he u v b E r z) :
      ‖alphaPath he u v z t y‖ ≤ 2 ∧ ‖betaPath he u v z t y‖ ≤ ε / 8 := by
    obtain ⟨B, hB⟩ := hz.exists_le
    have h4 := hβ r (by linarith [abs_nonneg K₂]) z B hz.toIsPath (fun t y => (hB t y).1) t y
    have h5 : κ / r ≤ 1 := (div_le_one hr0).2 (by linarith [abs_nonneg K₂])
    have h6 : 128 * κ ≤ r * ε ^ 2 :=
      (div_le_iff₀ (by positivity)).1 (by linarith [abs_nonneg K₂])
    have h7 := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ r * _).trans h4) hκ
    constructor
    · refine (sq_le_sq₀ (norm_nonneg _) zero_le_two).1 ?_
      linarith
    · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (le_of_mul_le_mul_left ?_ hr0)
      have h8 := mul_le_mul_of_nonneg_left (show 1 - ‖alphaPath he u v z t y‖ ^ 2 + κ / r ≤ 2 by
        linarith [sq_nonneg ‖alphaPath he u v z t y‖]) hκ.le
      linarith [show r * (ε / 8) ^ 2 = r * ε ^ 2 / 64 by ring]
  have h4 : IsPhaseAt he u (alphaPath he u v z) (alphaPath he u v z') (ε / 2) √r z z' γ
      (t, y) := by
    refine ⟨hγ _, h1, ?_, fun k => (h3 k).trans ?_⟩
    · have h4 := norm_sub_le_norm_sub_add_norm_sub
        (spinorSMul (direction he u y) (γ (t, y)) (alphaPath he u v z t y))
        (spinorSMul (direction he u y) (g i (t, y)) (alphaPath he u v z t y))
        (alphaPath he u v z' t y)
      rw [← Cylinder.spinorSMul_sub_left, Cylinder.norm_spinorSMul_eq
        (by simpa [dotProduct, Fin.sum_univ_three, sq] using hn y)] at h4
      have h5 := mul_le_mul h2 (hsmall z hz).1 (norm_nonneg _)
        ((norm_nonneg _).trans h2)
      obtain ⟨x, hx, h6⟩ := (hχ i).2.2.1 hi
      have h7 := (hg i x (hrad i hx)).norm_sub_le
      simp only [h6] at h7
      linarith [min_le_left ε 1]
    · have h4 : N * B ≤ D ^ 2 := by
        rw [sq]
        exact (mul_le_mul_of_nonneg_left hDB N.cast_nonneg).trans
          (mul_le_mul_of_nonneg_right hDN (by positivity))
      have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ δ * M * √r by positivity)
      have h6 := mul_le_mul_of_nonneg_right (min_le_left ε 1) hr1.le
      rw [← hδT] at h6
      have h7 : 0 ≤ δ * M * √r := by positivity
      linarith [show δ * (8 * T) * √r = 8 * (D ^ 2 * (δ * M * √r) + δ * M * √r + δ * √r) by ring,
        show N * (B * √r) * (δ * M) = N * B * (δ * M * √r) by ring, mul_pos hε hr1]
  obtain ⟨h5, h6⟩ := h4.norm_gaugeField_fst_sub_le
  have h7 := h4.norm_gaugeField_snd_sub_le hn
  have h8 := mul_pos hε hr1
  exact ⟨h1, by linarith, by linarith, by linarith [(hsmall z hz).2, (hsmall z' hz').2]⟩

end SeibergWitten.VortexPosition
