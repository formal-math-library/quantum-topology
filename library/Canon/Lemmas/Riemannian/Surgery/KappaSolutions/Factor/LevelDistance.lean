/-
The distance of a level of a function with unit parallel gradient.
-/
import Canon.Lemmas.Manifold.LevelBoxes
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Factor.PotentialLines
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.SmoothSplitting

/-!
# The distance of a level

For a function with unit gradient on a complete manifold of non-negative curvature the segments
between points of a level stay in it.  So a metric on the level for which the inclusion is
isometric has as distance the distance of the manifold.

* `Riemannian.riemannianEDist_le_of_isometric`: an isometric map does not increase distances.
* `Riemannian.HasUnitGradient.eq_of_dist_le`: the segments stay in the level.
* `Riemannian.HasUnitGradient.riemannianEDist_level`: the distance of the level.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open Coord (Space)
open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {m n : ℕ}

section Isometric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Space m) N] [IsManifold (𝓡 m) ∞ N]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {h : ContMDiffRiemannianMetric (𝓡 m) ∞ (Space m) (fun x : N => TangentSpace (𝓡 m) x)}
  {f : N → M}

/-- The length of a curve and of its image under an isometric map agree. -/
theorem pathELength_comp_of_isometric (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (hiso : ∀ x v, h.inner x v v =
      g.inner (f x) (mfderiv (𝓡 m) (𝓡 n) f x v) (mfderiv (𝓡 m) (𝓡 n) f x v))
    {γ : ℝ → N} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 m) 1 γ (Icc a b)) :
    letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 m) x) := ⟨h.toRiemannianMetric⟩
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    Manifold.pathELength (𝓡 n) (f ∘ γ) a b = Manifold.pathELength (𝓡 m) γ a b := by
  let _ : RiemannianBundle (fun x : N => TangentSpace (𝓡 m) x) := ⟨h.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo, Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hd : mfderiv 𝓘(ℝ) (𝓡 n) (f ∘ γ) t =
      (mfderiv (𝓡 m) (𝓡 n) f (γ t)).comp (mfderiv 𝓘(ℝ) (𝓡 m) γ t) :=
    mfderiv_comp t ((hf _).mdifferentiableAt (by simp))
      ((hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero)
  rw [hd, enorm_tangentSpace_eq g, enorm_tangentSpace_eq h, hiso]
  rfl

/-- **An isometric map does not increase distances.** -/
theorem riemannianEDist_le_of_isometric (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (hiso : ∀ x v, h.inner x v v =
      g.inner (f x) (mfderiv (𝓡 m) (𝓡 n) f x v) (mfderiv (𝓡 m) (𝓡 n) f x v)) (x y : N) :
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) (f x) (f y)) ≤
      (letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 m) x) := ⟨h.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 m) x y) := by
  let _ : RiemannianBundle (fun x : N => TangentSpace (𝓡 m) x) := ⟨h.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  refine le_of_forall_gt fun d hd => ?_
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hd
  refine lt_of_le_of_lt ?_ hlen
  exact (Manifold.riemannianEDist_le_pathELength ((hf.of_le (by simp)).comp_contMDiffOn hγ)
    (congrArg f hγ0) (congrArg f hγ1) zero_le_one).trans_eq
      (pathELength_comp_of_isometric hf hiso hγ)

end Isometric

variable {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
  {φ : M → ℝ} {c : ℝ}

/-- A point between two points of a level, at distances that add up to theirs, is in the level. -/
theorem HasUnitGradient.eq_of_dist_le (hu : HasUnitGradient g φ)
    (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    (hM : _root_.LocalModels.IsNonnegCurved M) {x y z : M} (hx : φ x = c) (hy : φ y = c)
    (hz : dist x z + dist z y ≤ dist x y) : φ z = c := by
  obtain ⟨P, -, -, hsq, -⟩ := hu.exists_splitting hφ hd hM
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
  · have : dist x z = 0 := le_antisymm
      (by linarith [dist_nonneg (x := z) (y := y)]) dist_nonneg
    rw [← dist_eq_zero.1 this, hx]
  have ht : dist x z / dist x y ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg dist_nonneg h0.le,
      (div_le_one h0).2 (by linarith [dist_nonneg (x := z) (y := y)])⟩
  rw [_root_.LocalModels.affine_of_splitting hsq ht (L := dist x y)
    (by rw [div_mul_cancel₀ _ h0.ne'])
    (by rw [sub_mul, one_mul, div_mul_cancel₀ _ h0.ne']; linarith) le_rfl, hx, hy]
  ring

/-- **The distance of the level** is that of the manifold. -/
theorem HasUnitGradient.riemannianEDist_level [ChartedSpace (Space m) {x : M // φ x = c}]
    [IsManifold (𝓡 m) ∞ {x : M // φ x = c}]
    {h : ContMDiffRiemannianMetric (𝓡 m) ∞ (Space m)
      (fun x : {x : M // φ x = c} => TangentSpace (𝓡 m) x)}
    (hu : HasUnitGradient g φ) (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist x y))
    (hM : _root_.LocalModels.IsNonnegCurved M)
    (hval : ContMDiff (𝓡 m) (𝓡 n) ∞ (Subtype.val : {x : M // φ x = c} → M))
    (hiso : ∀ x v, h.inner x v v = g.inner (x : M) (mfderiv (𝓡 m) (𝓡 n) Subtype.val x v)
      (mfderiv (𝓡 m) (𝓡 n) Subtype.val x v))
    (hlift : ∀ {γ : ℝ → {x : M // φ x = c}} {s : Set ℝ} {t : ℝ},
      ContMDiffWithinAt 𝓘(ℝ) (𝓡 n) 1 (Subtype.val ∘ γ) s t → t ∈ s →
        ContMDiffWithinAt 𝓘(ℝ) (𝓡 m) 1 γ s t)
    (x y : {x : M // φ x = c}) :
    letI : RiemannianBundle (fun x : {x : M // φ x = c} => TangentSpace (𝓡 m) x) :=
      ⟨h.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 m) x y = ENNReal.ofReal (dist (x : M) y) := by
  let _ : RiemannianBundle (fun x : {x : M // φ x = c} => TangentSpace (𝓡 m) x) :=
    ⟨h.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  refine le_antisymm ?_ ((hd _ _).ge.trans (riemannianEDist_le_of_isometric hval hiso x y))
  rcases (dist_nonneg (x := (x : M)) (y := y)).eq_or_lt with h0 | h0
  · obtain rfl := Subtype.ext (dist_eq_zero.1 h0.symm)
    simp [Manifold.riemannianEDist_self]
  set L := dist (x : M) y with hL
  obtain ⟨γ, δ, hδ, hγ0, hγL, hγ, hγd⟩ := exists_minimal_geodesic g h0 (hd (x : M) y) (by
    simp_rw [hd, ENNReal.ofReal_le_ofReal_iff h0.le, dist_comm (x : M)]
    exact isCompact_closedBall (x : M) _)
  have hdγ : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → dist (γ s) (γ t) = t - s := fun s t hs hst ht =>
    (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (sub_nonneg.2 hst)).1
      ((hd _ _).symm.trans (hγd s t hs hst ht))
  have hlev : ∀ t ∈ Icc 0 L, φ (γ t) = c := fun t ht =>
    hu.eq_of_dist_le hφ hd hM x.2 y.2 (le_of_eq (by
      nth_rw 1 [← hγ0]
      nth_rw 1 [← hγL]
      rw [hdγ 0 t le_rfl ht.1 ht.2, hdγ t L ht.1 ht.2 le_rfl]
      ring))
  classical
  set σ : ℝ → {x : M // φ x = c} := fun t => if ht : φ (γ t) = c then ⟨γ t, ht⟩ else x with hσ
  have hσγ : EqOn (Subtype.val ∘ σ) γ (Icc 0 L) := fun t ht => by
    simp only [hσ, Function.comp_apply, dif_pos (hlev t ht)]
  have hsub : Icc 0 L ⊆ Ioo (-δ) (L + δ) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the geodesic is smooth, of unit speed
  have hsmooth : ∀ t ∈ Icc 0 L, ContMDiffAt 𝓘(ℝ) (𝓡 n) 1 γ t ∧
      g.inner (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)) (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)) = 1 :=
    fun t ht => by
    obtain ⟨⟨e, he, J, htJ, hm', hJ⟩, hunit⟩ := hγ t (hsub ht)
    have hJs : ContDiffOn ℝ ∞ (e ∘ γ) J := (hJ.contDiffOn (isMetricOn_chartMetric g he)).1
    have hat : ContMDiffAt 𝓘(ℝ) (𝓡 n) 1 γ t := by
      refine (((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞)
        (IsManifold.subset_maximalAtlas he)).contMDiffAt
          (e.open_target.mem_nhds (hJ.mem t htJ))).of_le (by simp)).comp t
        ((contMDiffAt_iff_contDiffAt.2 ((hJs.contDiffAt (hJ.isOpen.mem_nhds htJ)).of_le
          (by simp)))) |>.congr_of_eventuallyEq ?_
      filter_upwards [hJ.isOpen.mem_nhds htJ] with s hs
      exact (e.left_inv (hm' hs)).symm
    refine ⟨hat, ?_⟩
    rw [← chartMetric_apply_mfderiv g he (hm' htJ)]
    have hd' : mfderiv (𝓡 n) (𝓡 n) e (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t (1 : ℝ)) =
        deriv (e ∘ γ) t := by
      have h1 := mfderiv_comp t (mdifferentiableAt_atlas (I := 𝓡 n) he (hm' htJ))
        (hat.mdifferentiableAt one_ne_zero)
      rw [mfderiv_eq_fderiv] at h1
      exact (congrArg (fun L : ℝ →L[ℝ] Space n => L 1) h1).symm.trans fderiv_apply_one_eq_deriv
    rw [hd']
    exact hunit e he (hm' htJ)
  have hσ1 : ContMDiffOn 𝓘(ℝ) (𝓡 m) 1 σ (Icc 0 L) := fun t ht =>
    hlift ((hsmooth t ht).1.contMDiffWithinAt.congr hσγ (hσγ ht)) ht
  have hσ0 : σ 0 = x := Subtype.ext ((hσγ (left_mem_Icc.2 h0.le)).trans hγ0)
  have hσL : σ L = y := Subtype.ext ((hσγ (right_mem_Icc.2 h0.le)).trans hγL)
  refine (Manifold.riemannianEDist_le_pathELength hσ1 hσ0 hσL h0.le).trans_eq ?_
  rw [← pathELength_comp_of_isometric hval hiso hσ1, Manifold.pathELength_congr hσγ,
    Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  refine (setLIntegral_congr_fun measurableSet_Icc (g := fun _ => 1) fun t ht =>
    (enorm_tangentSpace_eq g _).trans
      ((congrArg (fun r => ENNReal.ofReal √r) (hsmooth t ht).2).trans (by simp))).trans ?_
  simp [Real.volume_Icc]

end Riemannian
