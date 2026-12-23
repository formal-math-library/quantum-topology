import Canon.Other.Proofs.Lemmas.Knot.Virtual.SideChart
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Topology.Plane.PlanePair
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Pushing a point beside the projection onto it

Inside a side chart a point beside the line of the projection is carried onto that line by a
diffeomorphism that moves no point of the other side across the line.

## Main results

* `Canon.SurfaceLink.IsSideChart.exists_push`.
-/

noncomputable section

open Set Filter Function Module Metric OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

namespace Canon

open SmoothDisc (cross)

/-- A linear map of planes that carries the standard vectors to a positive pair is bijective. -/
theorem bijective_of_isPositiveFrame
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : IsPositiveFrame o (planeFrame (A (1, 0)) (A (0, 1)))) : Bijective A := by
  have hinj : Injective A := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    by_contra hne
    have hsq : 0 < u.1 * u.1 - u.2 * (-u.2) := by
      have : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
        by_contra! hb
        exact hne (Prod.ext hb.1 hb.2)
      rcases this with hb | hb <;> nlinarith [mul_self_pos.2 hb, mul_self_nonneg u.1,
        mul_self_nonneg u.2]
    have := (isPositiveFrame_map_iff h u (-u.2, u.1)).2 hsq
    rw [hu] at this
    exact (linearIndependent_of_isPositiveFrame this).ne_zero 0 rfl
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp) (f := A.toLinearMap)).1 hinj⟩

/-- An orientation-preserving map carries positive pairs to positive pairs. -/
theorem isPositiveFrame_planeFrame_map
    {o o' : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {v w : EuclideanSpace ℝ (Fin 2)}
    (hD : PreservesOrientation D.toLinearMap o o') (h : IsPositiveFrame o (planeFrame v w)) :
    IsPositiveFrame o' (planeFrame (D v) (D w)) := by
  obtain ⟨hrank, hD⟩ := hD
  refine (congrArg (IsPositiveFrame o') (funext fun k => ?_)).mp ((hD _).1 h)
  simp only [frameMap, planeFrame, Fin.cast_eq_self]
  generalize Fin.cast finrank_euclideanSpace_fin k = i
  fin_cases i <;> rfl

theorem norm_planePair_le (v : EuclideanSpace ℝ (Fin 2)) : ‖planePair v‖ ≤ ‖v‖ := by
  rw [planePair_apply, Prod.norm_def]
  exact max_le (PiLp.norm_apply_le v 0) (PiLp.norm_apply_le v 1)

theorem bijective_planePair : Bijective planePair :=
  ⟨fun _ _ h => plane_ext (congrArg Prod.fst h) (congrArg Prod.snd h),
    fun z => ⟨planePoint z.1 z.2, rfl⟩⟩

/-- The shrinking of the space onto a ball keeps the signs of the coordinates. -/
theorem exists_univBall_eq_smul {s : ℝ} (hs : 0 < s) (q : EuclideanSpace ℝ (Fin 2)) :
    ∃ k : ℝ, 0 < k ∧ univBall (0 : EuclideanSpace ℝ (Fin 2)) s q = k • q := by
  refine ⟨s * (Real.sqrt (1 + ‖q‖ ^ 2))⁻¹, by positivity, ?_⟩
  rw [univBall, dif_pos hs]
  show (unitBallBall (0 : EuclideanSpace ℝ (Fin 2)) s hs) (univUnitBall q) = _
  rw [unitBallBall_apply, univUnitBall_apply, vadd_eq_add, add_zero, smul_smul]

namespace SurfaceLink

variable {S : ClosedOrientedManifold 2} {L : SurfaceLink S} {i : Fin L.numComponents} {t : ℝ}
  {left : Bool} {r : ℝ} {φ : ℝ × ℝ → S.carrier}

namespace IsSideChart

variable (hφ : L.IsSideChart i t left r φ)
include hφ

/-- A side chart has bijective differentials. -/
theorem bijective_mfderiv {z : ℝ × ℝ} (hz : z ∈ ball (0 : ℝ × ℝ) r) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) φ z) :=
  bijective_of_isPositiveFrame (A := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) φ z) (hφ.positive z hz)

/-- A side chart is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt {z : ℝ × ℝ} (hz : z ∈ ball (0 : ℝ × ℝ) r) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ φ z :=
  isLocalDiffeomorphAt_of_injOn isOpen_ball hφ.contMDiffOn hφ.injOn
    (fun _ hy => hφ.bijective_mfderiv hy) hz

/-- A side chart carries open sets to open sets. -/
theorem isOpen_image {s : Set (ℝ × ℝ)} (hs : IsOpen s) (hsr : s ⊆ ball 0 r) :
    IsOpen (φ '' s) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [← (map_nhds_and_contMDiffAt_invFunOn isOpen_ball hφ.contMDiffOn hφ.injOn (hsr hz)
    (hφ.bijective_mfderiv (hsr hz))).1]
  exact image_mem_map (hs.mem_nhds hz)

/-- Inside a square of a side chart some point of the chosen side is carried to the centre by an
isotopy supported in the square that carries no point of the other side to the line or across
it. -/
theorem exists_push {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    ∃ (g : S.carrier → S.carrier) (q : ℝ × ℝ), IsIsotopicToIdIn (𝓡 2) (φ '' ball 0 s) g ∧
      q ∈ ball (0 : ℝ × ℝ) s ∧ 0 < q.1 ∧ g (φ q) = φ 0 ∧
      ∀ z ∈ ball (0 : ℝ × ℝ) s, z.1 < 0 → ∀ z' ∈ ball (0 : ℝ × ℝ) s,
        g (φ z) = φ z' → z'.1 < 0 := by
  set B := univBall (0 : EuclideanSpace ℝ (Fin 2)) s with hB
  have hBmem : ∀ q, planePair (B q) ∈ ball (0 : ℝ × ℝ) s := fun q => by
    rw [mem_ball_zero_iff]
    refine (norm_planePair_le _).trans_lt ?_
    rw [← mem_ball_zero_iff, ← univBall_target (0 : EuclideanSpace ℝ (Fin 2)) hs]
    exact B.map_source (by rw [hB, univBall_source]; exact mem_univ _)
  have hBinj : Injective B := fun a b h => by
    have := B.injOn (show a ∈ B.source by rw [hB, univBall_source]; exact mem_univ _)
      (show b ∈ B.source by rw [hB, univBall_source]; exact mem_univ _) h
    exact this
  set e : EuclideanSpace ℝ (Fin 2) → S.carrier := φ ∘ planePair ∘ B with he
  have hsub : ball (0 : ℝ × ℝ) s ⊆ ball 0 r := ball_subset_ball hsr
  have hinj : Injective e := fun a b h =>
    hBinj (bijective_planePair.1 (hφ.injOn (hsub (hBmem a)) (hsub (hBmem b)) h))
  have hPB : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ (planePair ∘ B) := fun q => by
    have hsm : ContDiff ℝ ∞ (planePair ∘ B) := planePair.contDiff.comp contDiff_univBall
    have hleft : ∀ a, (B.symm (B a)) = a := fun a =>
      B.left_inv (by rw [hB, univBall_source]; exact mem_univ _)
    refine isLocalDiffeomorphAt_of_injOn isOpen_univ hsm.contMDiff.contMDiffOn
      (fun a _ b _ h => hBinj (bijective_planePair.1 h)) (fun a _ => ?_) (mem_univ q)
    rw [mfderiv_eq_fderiv]
    have hd : DifferentiableAt ℝ B.symm (B a) :=
      ((contDiffOn_univBall_symm (n := ⊤)).contDiffAt (isOpen_ball.mem_nhds (by
        rw [← univBall_target (0 : EuclideanSpace ℝ (Fin 2)) hs]
        exact B.map_source (by rw [hB, univBall_source]; exact mem_univ _)))).differentiableAt
        (by simp)
    have hBd : DifferentiableAt ℝ B a := (contDiff_univBall (n := ⊤)).differentiable (by simp) a
    have hinjd : Injective (fderiv ℝ B a) := by
      have h1 : fderiv ℝ (B.symm ∘ B) a = (fderiv ℝ B.symm (B a)).comp (fderiv ℝ B a) :=
        fderiv_comp a hd hBd
      rw [show B.symm ∘ B = id from funext hleft, fderiv_id] at h1
      exact LeftInverse.injective (g := fderiv ℝ B.symm (B a)) fun v =>
        (DFunLike.congr_fun h1 v).symm
    have hfd : fderiv ℝ (planePair ∘ B) a = planePair.comp (fderiv ℝ B a) :=
      (planePair.hasFDerivAt.comp a hBd.hasFDerivAt).fderiv
    rw [hfd]
    exact bijective_planePair.comp ⟨hinjd,
      (LinearMap.injective_iff_surjective (f := (fderiv ℝ B a).toLinearMap)).1 hinjd⟩
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e := fun q =>
    (hPB q).comp (K := 𝓡 2) (P := S.carrier) (hφ.isLocalDiffeomorphAt (hsub (hBmem q)))
  -- a small translation in the disc
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((χ.contDiff (n := ⊤)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set a : ℝ := 1 / (2 * (C + 1))
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  set v : EuclideanSpace ℝ (Fin 2) := planePoint (-a) 0
  have hvn : ‖v‖ = a := by
    rw [(norm_planePoint_axis (-a)).1, abs_neg, abs_of_pos ha]
  have hX : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 2) => χ q • v :=
    χ.contDiff.smul contDiff_const
  have hsmall : ∀ q : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) => χ q • v) q‖₊ ≤ 1 / 2 := fun q => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_smul_const (χ.contDiffAt (n := ⊤)
      |>.differentiableAt (by simp)), ContinuousLinearMap.norm_smulRight_apply, hvn]
    calc ‖fderiv ℝ χ q‖ * a ≤ (C + 1) * (1 / (2 * (C + 1))) :=
          mul_le_mul ((hC q).trans (by linarith)) le_rfl ha.le (by positivity)
      _ = ((1 / 2 : NNReal) : ℝ) := by push_cast; field_simp
  have hrange : range e ⊆ φ '' ball 0 s := range_subset_iff.2 fun q => ⟨_, hBmem q, rfl⟩
  refine ⟨_, planePair (B (planePoint a 0)), isIsotopicToIdIn_extendById_of_supported hloc hinj
    hrange (isSupportedDiffeotopic_add hX hsmall χ.hasCompactSupport.smul_right), hBmem _, ?_, ?_,
    fun z hz hz₁ z' hz' he' => ?_⟩
  · obtain ⟨k, hk, hk'⟩ := exists_univBall_eq_smul hs (planePoint a 0)
    rw [planePair_apply, hB, hk']
    simpa [planePoint] using mul_pos hk ha
  · show extendById e _ (e (planePoint a 0)) = _
    have hval : planePoint a 0 + χ (planePoint a 0) • v = 0 := by
      rw [χ.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, (norm_planePoint_axis a).1, abs_of_pos ha]
        exact ha1), one_smul]
      exact plane_ext (by simp [v, planePoint]) (by simp [v, planePoint])
    rw [extendById_apply hinj, hval, he]
    simp [hB, -planePair_apply]
  · have hout : ∀ x ∉ range e, extendById e (fun q => q + χ q • v) x = x := fun x hx =>
      extend_apply' _ _ _ hx
    by_cases hmem : φ z ∈ range e
    · obtain ⟨q, hq⟩ := hmem
      rw [← hq, extendById_apply hinj] at he'
      have hqz : planePair (B q) = z := hφ.injOn (hsub (hBmem q)) (hsub hz) hq
      have hz'' : planePair (B (q + χ q • v)) = z' :=
        hφ.injOn (hsub (hBmem _)) (hsub hz') he'
      obtain ⟨k, hk, hk'⟩ := exists_univBall_eq_smul hs q
      obtain ⟨k', hk₁, hk''⟩ := exists_univBall_eq_smul hs (q + χ q • v)
      rw [← hqz, planePair_apply, hB, hk'] at hz₁
      simp only [PiLp.smul_apply, smul_eq_mul] at hz₁
      rw [← hz'', planePair_apply, hB, hk'']
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, v, planePoint,
        Matrix.cons_val_zero]
      have := χ.nonneg (x := q)
      have hq0 : q 0 < 0 := by nlinarith
      nlinarith [mul_nonneg this ha.le]
    · rw [hout _ hmem] at he'
      exact (hφ.injOn (hsub hz) (hsub hz') he') ▸ hz₁

end IsSideChart

end SurfaceLink

end Canon
