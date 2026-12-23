/-
Repeated derivatives of functions on the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral

/-!
# Repeated derivatives on the product

We write down rules for the repeated derivatives along the frame of the product of the line with a
framed three-manifold: for sums and pairs of functions, for functions that do not depend on the
time, for products that vanish, and after a change of the direction of time.

## Main results

* `SeibergWitten.VortexSurface.pathDerivs_congr`: the derivatives are local.
* `SeibergWitten.VortexSurface.pathDerivs_add`: sums of functions.
* `SeibergWitten.VortexSurface.pathDerivs_prodMk`: pairs of functions.
* `SeibergWitten.VortexSurface.exists_norm_pathDerivs_const_le`: functions on the three-manifold.
* `SeibergWitten.VortexSurface.bilin_pathDerivs_eq`: products that vanish.
* `SeibergWitten.VortexSurface.norm_pathDerivs_neg_time`: the reversed time.
-/

open Filter Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The derivative is linear in the direction. -/
theorem isLinearMap_pathDeriv (f : ℝ → Y → V) (t : ℝ) (y : Y) :
    IsLinearMap ℝ (pathDeriv e f t y) where
  map_add a b := by
    simp only [pathDeriv, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, add_smul]
    abel
  map_smul c a := by
    simp only [pathDeriv, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul, smul_eq_mul, mul_smul, smul_add]

/-- Derivatives of pairs. -/
theorem pathDeriv_prodMk {f : ℝ → Y → V} {g : ℝ → Y → W} {t : ℝ} {y : Y}
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) (fun p : ℝ × Y => f p.1 p.2) (t, y))
    (hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) (fun p : ℝ × Y => g p.1 p.2) (t, y))
    (h : ℍ[ℝ]) : pathDeriv e (fun t y => (f t y, g t y)) t y h =
      (pathDeriv e f t y h, pathDeriv e g t y h) := by
  have h0 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V × W)
      (fun p : ℝ × Y => (f p.1 p.2, g p.1 p.2)) (t, y) := hf.prodMk_space hg
  have h1 := pathDeriv_comp (e := e) (f := fun t y => (f t y, g t y)) (g := Prod.fst) h0
    differentiableAt_fst h
  have h2 := pathDeriv_comp (e := e) (f := fun t y => (f t y, g t y)) (g := Prod.snd) h0
    differentiableAt_snd h
  rw [fderiv_fst] at h1
  rw [fderiv_snd] at h2
  exact Prod.ext h1.symm h2.symm

/-- The repeated derivatives are local. -/
theorem pathDerivs_congr {f g : ℝ → Y → V} {p : ℝ × Y}
    (h : ∀ᶠ q : ℝ × Y in 𝓝 p, f q.1 q.2 = g q.1 q.2) (l : List (Fin 4)) :
    ∀ᶠ q : ℝ × Y in 𝓝 p, pathDerivs e f l q.1 q.2 = pathDerivs e g l q.1 q.2 := by
  induction l with
  | nil => exact h
  | cons k l ih =>
    filter_upwards [eventually_eventually_nhds.2 ih] with q hq
    exact congrFun (pathDeriv_congr hq) (unit k)

theorem pathDerivs_zero (l : List (Fin 4)) (t : ℝ) (y : Y) :
    pathDerivs e (fun _ _ => (0 : V)) l t y = 0 := by
  have h : pathDerivs e (fun _ _ => (0 : V)) l = fun _ _ => 0 := by
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [pathDerivs, ih]
      funext t y
      simp [pathDeriv, frameDeriv_fun_const]
  rw [h]

variable [IsManifold (𝓡 3) ∞ Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

include he

/-- All derivatives of smooth functions are smooth. -/
theorem contMDiff_pathDerivs {f : ℝ → Y → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => f p.1 p.2)
    (l : List (Fin 4)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => pathDerivs e f l p.1 p.2 := by
  induction l with
  | nil => exact hf
  | cons k l ih => exact contMDiff_pathDeriv he ih (unit k)

/-- All derivatives of sums. -/
theorem pathDerivs_add {f g : ℝ → Y → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => g p.1 p.2)
    (l : List (Fin 4)) : pathDerivs e (fun t y => f t y + g t y) l =
      fun t y => pathDerivs e f l t y + pathDerivs e g l t y := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    funext t y
    rw [pathDerivs, ih]
    exact pathDeriv_add ((contMDiff_pathDerivs he hf l).mdifferentiableAt (by simp))
      ((contMDiff_pathDerivs he hg l).mdifferentiableAt (by simp)) (unit k)

/-- All derivatives after a change of the direction of time. -/
theorem norm_pathDerivs_neg_time {f : ℝ → Y → V}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => f p.1 p.2)
    (l : List (Fin 4)) (t : ℝ) (y : Y) :
    ‖pathDerivs e (fun t => f (-t)) l t y‖ = ‖pathDerivs e f l (-t) y‖ := by
  obtain ⟨c, hc, h⟩ : ∃ c : ℝ, ‖c‖ = 1 ∧ pathDerivs e (fun t => f (-t)) l =
      fun t y => c • pathDerivs e f l (-t) y := by
    induction l with
    | nil => exact ⟨1, by simp, by simp [pathDerivs]⟩
    | cons k l ih =>
      obtain ⟨c, hc, h⟩ := ih
      cases k using Fin.cases with
      | zero =>
        refine ⟨-c, by rwa [norm_neg], funext fun t => funext fun y => ?_⟩
        refine (congrArg (fun g => pathDeriv e g t y (unit 0)) h).trans ?_
        refine (pathDeriv_unit_zero _ _ _).trans (.trans ?_
          (congrArg (-c • ·) (pathDeriv_unit_zero (e := e) (pathDerivs e f l) (-t) y)).symm)
        rw [deriv_fun_const_smul_field, deriv_comp_neg (fun t => pathDerivs e f l t y), smul_neg,
          neg_smul]
      | succ k =>
        refine ⟨c, hc, funext fun t => funext fun y => ?_⟩
        refine (congrArg (fun g => pathDeriv e g t y (unit k.succ)) h).trans ?_
        refine (pathDeriv_unit_succ _ _ _ _).trans (.trans ?_
          (congrArg (c • ·) (pathDeriv_unit_succ (e := e) (pathDerivs e f l) (-t) y k)).symm)
        exact frameDeriv_clm_apply e k (c • ContinuousLinearMap.id ℝ V)
          (differentiableAt_and_mdifferentiableAt
            ((contMDiff_pathDerivs he hf l).mdifferentiable (by simp) (-t, y))).2
  rw [h, norm_smul, hc, one_mul]

/-- All derivatives of pairs. -/
theorem pathDerivs_prodMk {f : ℝ → Y → V} {g : ℝ → Y → W}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => g p.1 p.2)
    (l : List (Fin 4)) : pathDerivs e (fun t y => (f t y, g t y)) l =
      fun t y => (pathDerivs e f l t y, pathDerivs e g l t y) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    funext t y
    rw [pathDerivs, ih]
    exact pathDeriv_prodMk ((contMDiff_pathDerivs he hf l).mdifferentiableAt (by simp))
      ((contMDiff_pathDerivs he hg l).mdifferentiableAt (by simp)) (unit k)

/-- All derivatives of a smooth function on the three-manifold are bounded. -/
theorem exists_norm_pathDerivs_const_le [CompactSpace Y] {f : Y → V}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (l : List (Fin 4)) :
    ∃ C, ∀ t y, ‖pathDerivs e (fun _ => f) l t y‖ ≤ C := by
  have h1 : ∃ g : Y → V, pathDerivs e (fun _ => f) l = fun _ => g := by
    induction l with
    | nil => exact ⟨f, rfl⟩
    | cons k l ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨fun y => pathDeriv e (fun _ => g) 0 y (unit k), ?_⟩
      funext t y
      simp [pathDerivs, hg, pathDeriv]
  obtain ⟨g, hg⟩ := h1
  have h2 := contMDiff_pathDerivs he (f := fun _ => f) (hf.comp contMDiff_snd) l
  rw [hg] at h2
  have h3 : Continuous g := h2.continuous.comp
    ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h3.continuousOn
  exact ⟨C, fun t y => by rw [hg]; exact hC y trivial⟩

/-- **The derivatives of a product that vanishes.** -/
theorem bilin_pathDerivs_eq (B : V →L[ℝ] W →L[ℝ] Z) {f : ℝ → Y → V} {g : ℝ → Y → W}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, W) ∞ fun p : ℝ × Y => g p.1 p.2)
    (h : ∀ t y, B (f t y) (g t y) = 0) (t : ℝ) (y : Y) (k : Fin 4) :
    B (f t y) (pathDeriv e g t y (unit k)) = -B (pathDeriv e f t y (unit k)) (g t y) ∧
      B (f t y) (pathDerivs e g [k, k] t y) = -B (pathDerivs e f [k, k] t y) (g t y) -
        (2 : ℝ) • B (pathDeriv e f t y (unit k)) (pathDeriv e g t y (unit k)) := by
  have h0 {F : ℝ → Y → Z} (hF : ∀ t y, F t y = 0) (t : ℝ) (y : Y) :
      pathDeriv e F t y (unit k) = 0 := by
    have h1 : F = fun _ _ => 0 := funext₂ hF
    simp [h1, pathDeriv, frameDeriv_fun_const]
  have hf1 : IsSmoothFunctionFamily fun t y => pathDeriv e f t y (unit k) :=
    contMDiff_pathDeriv he hf (unit k)
  have hg1 : IsSmoothFunctionFamily fun t y => pathDeriv e g t y (unit k) :=
    contMDiff_pathDeriv he hg (unit k)
  have df (t : ℝ) (y : Y) := hf.mdifferentiableAt (by simp) (x := (t, y))
  have dg (t : ℝ) (y : Y) := hg.mdifferentiableAt (by simp) (x := (t, y))
  have df1 := ContMDiff.mdifferentiableAt hf1 (by simp) (x := (t, y))
  have dg1 := ContMDiff.mdifferentiableAt hg1 (by simp) (x := (t, y))
  have h1 (t : ℝ) (y : Y) : B (pathDeriv e f t y (unit k)) (g t y) +
      B (f t y) (pathDeriv e g t y (unit k)) = 0 := by
    rw [← pathDeriv_bilin B (df t y) (dg t y)]
    exact h0 h t y
  have h2 := h0 h1 t y
  rw [pathDeriv_add (f := fun t y => B (pathDeriv e f t y (unit k)) (g t y))
    (g := fun t y => B (f t y) (pathDeriv e g t y (unit k)))
    (ContMDiff.mdifferentiableAt (isSmoothFunctionFamily_bilin B hf1 hg) (by simp))
    (ContMDiff.mdifferentiableAt (isSmoothFunctionFamily_bilin B hf hg1) (by simp)),
    pathDeriv_bilin B df1 (dg t y), pathDeriv_bilin B (df t y) dg1] at h2
  refine ⟨eq_neg_of_add_eq_zero_right (h1 t y), ?_⟩
  simp only [pathDerivs]
  linear_combination (norm := module) h2

end SeibergWitten.VortexSurface
