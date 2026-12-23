import Canon.Other.Proofs.Lemmas.Manifold.CollaredDomain
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame

/-!
# Radial collars of round spheres

A round sphere of radius `a` in space has a collar along its radii: with `σ > 0` it runs outwards
and fills the open ball of radius `a * exp (σ / 8)` without the centre, with `σ < 0` it runs
inwards and fills the outside of the closed ball of that radius.

## Main results

* `Canon.Manifold.RadialCollar.isLocalDiffeomorph_collarMap`, `mem_range_collarMap`;
* `Canon.Manifold.RadialCollar.det_differential_collarMap_pos`: it preserves the orientation of
  the sphere times the line exactly when `σ > 0`.
-/

open scoped Manifold Topology ContDiff
open Function Set TopologicalSpace Topology Metric Module Real

noncomputable section

namespace Canon.Manifold.RadialCollar

variable {c : EuclideanSpace ℝ (Fin 3)} {σ a : ℝ}

/-- The distance from the centre. -/
def radius (σ a s : ℝ) : ℝ :=
  a * exp (σ * collarProfile s / 4)

/-- The extended collar. -/
def collarMap (c : EuclideanSpace ℝ (Fin 3)) (σ a : ℝ) (p : UnitSphere 2 × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  c + radius σ a p.2 • (p.1 : EuclideanSpace ℝ (Fin 3))

theorem radius_zero : radius σ a 0 = a := by
  simp [radius, collarProfile_zero]

theorem radius_pos (ha : 0 < a) (s : ℝ) : 0 < radius σ a s :=
  mul_pos ha (exp_pos _)

theorem collarMap_zero (y : UnitSphere 2) :
    collarMap c σ a (y, 0) = c + a • (y : EuclideanSpace ℝ (Fin 3)) := by
  rw [collarMap, radius_zero]

theorem norm_collarMap_sub (ha : 0 < a) (p : UnitSphere 2 × ℝ) :
    ‖collarMap c σ a p - c‖ = radius σ a p.2 := by
  rw [collarMap, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
    abs_of_pos (radius_pos ha _)]

theorem collarMap_sub_ne_zero (ha : 0 < a) (p : UnitSphere 2 × ℝ) : collarMap c σ a p - c ≠ 0 := by
  rw [← norm_pos_iff, norm_collarMap_sub ha]
  exact radius_pos ha _

theorem strictMono_radius (ha : 0 < a) (hσ : 0 < σ) : StrictMono (radius σ a) := fun s t h ↦ by
  have := mul_lt_mul_of_pos_left (strictMono_collarProfile h) hσ
  exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (by linarith)) ha

theorem strictAnti_radius (ha : 0 < a) (hσ : σ < 0) : StrictAnti (radius σ a) := fun s t h ↦ by
  have := mul_lt_mul_of_neg_left (strictMono_collarProfile h) hσ
  exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (by linarith)) ha

theorem le_radius_iff (ha : 0 < a) (hσ : 0 < σ) {s : ℝ} : a ≤ radius σ a s ↔ 0 ≤ s := by
  conv_lhs => lhs; rw [← radius_zero (σ := σ) (a := a)]
  exact (strictMono_radius ha hσ).le_iff_le

theorem radius_le_iff (ha : 0 < a) (hσ : σ < 0) {s : ℝ} : radius σ a s ≤ a ↔ 0 ≤ s := by
  conv_lhs => rhs; rw [← radius_zero (σ := σ) (a := a)]
  exact (strictAnti_radius ha hσ).le_iff_ge

theorem radius_lt (ha : 0 < a) (hσ : 0 < σ) (s : ℝ) : radius σ a s < a * exp (σ / 8) := by
  have := mul_lt_mul_of_pos_left (collarProfile_lt_half s) hσ
  exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (by linarith)) ha

theorem lt_radius (ha : 0 < a) (hσ : σ < 0) (s : ℝ) : a * exp (σ / 8) < radius σ a s := by
  have := mul_lt_mul_of_neg_left (collarProfile_lt_half s) hσ
  exact mul_lt_mul_of_pos_left (exp_lt_exp.2 (by linarith)) ha

/-- The value of the profile at a distance from the centre. -/
def profileAt (σ a t : ℝ) : ℝ :=
  4 / σ * log (t / a)

theorem profileAt_radius (ha : 0 < a) (hσ : σ ≠ 0) (s : ℝ) :
    profileAt σ a (radius σ a s) = collarProfile s := by
  rw [profileAt, radius, mul_div_cancel_left₀ _ ha.ne', log_exp]
  field_simp

theorem radius_profileInv (ha : 0 < a) (hσ : σ ≠ 0) {t : ℝ} (ht : 0 < t)
    (h : profileAt σ a t < 1 / 2) : radius σ a (collarProfileInv (profileAt σ a t)) = t := by
  rw [radius, collarProfile_profileInv h, profileAt,
    show σ * (4 / σ * log (t / a)) / 4 = log (t / a) by field_simp, exp_log (div_pos ht ha)]
  field_simp

/-- The direction from the centre. -/
def direction (v : EuclideanSpace ℝ (Fin 3)) : UnitSphere 2 :=
  if h : v = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩ else ⟨‖v‖⁻¹ • v, by simp [norm_smul, h]⟩

theorem coe_direction {v : EuclideanSpace ℝ (Fin 3)} (h : v ≠ 0) :
    (direction v : EuclideanSpace ℝ (Fin 3)) = ‖v‖⁻¹ • v := by
  simp [direction, h]

theorem contMDiffOn_direction : ContMDiffOn (𝓡 3) (𝓡 2) ∞ direction {0}ᶜ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let U : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hU : ContMDiff (𝓡 3) (𝓡 3) ∞
      fun z : U ↦ ‖(z : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (z : EuclideanSpace ℝ (Fin 3)) := fun z ↦
    contMDiffAt_subtype_iff.2 (((contDiffAt_norm ℝ z.2).inv (norm_ne_zero_iff.2 z.2)).smul
      contDiffAt_id).contMDiffAt
  have h : ContMDiff (𝓡 3) (𝓡 2) ∞ fun z : U ↦ direction z :=
    (hU.codRestrict_sphere fun z ↦ by
      simp [norm_smul, show (z : EuclideanSpace ℝ (Fin 3)) ≠ 0 from z.2]).congr
      fun z ↦ Subtype.ext (coe_direction z.2)
  exact fun z hz ↦ (contMDiffAt_subtype_iff.1 (h ⟨z, hz⟩)).contMDiffWithinAt

theorem contMDiff_collarMap : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (collarMap c σ a) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hr : ContDiff ℝ ∞ (radius σ a) :=
    contDiff_const.mul ((contDiff_const.mul contDiff_collarProfile).div_const 4).exp
  exact contMDiff_const.add ((hr.contMDiff.comp contMDiff_snd).smul
    (contMDiff_coe_sphere.comp contMDiff_fst))

/-- The extended collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collarMap (ha : 0 < a) (hσ : σ ≠ 0) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (collarMap c σ a) := fun p ↦
  have hcont : ContinuousOn (fun v : EuclideanSpace ℝ (Fin 3) ↦ profileAt σ a ‖v - c‖) {c}ᶜ :=
    continuousOn_const.mul (((continuous_id.sub continuous_const).norm.div_const a).continuousOn.log
      fun v hv ↦ div_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hv)) ha.ne')
  ⟨{ toFun := collarMap c σ a
     invFun := fun v ↦ (direction (v - c), collarProfileInv (profileAt σ a ‖v - c‖))
     source := univ
     target := {c}ᶜ ∩ (fun v ↦ profileAt σ a ‖v - c‖) ⁻¹' Iio (1 / 2)
     map_source' := fun q _ ↦ by
       refine ⟨sub_ne_zero.1 (collarMap_sub_ne_zero ha q), ?_⟩
       rw [mem_preimage, norm_collarMap_sub ha, profileAt_radius ha hσ]
       exact collarProfile_lt_half _
     map_target' := fun _ _ ↦ mem_univ _
     left_inv' := fun q _ ↦ by
       refine Prod.ext (Subtype.ext ?_) ?_
       · rw [coe_direction (collarMap_sub_ne_zero ha q), norm_collarMap_sub ha, collarMap,
           add_sub_cancel_left, inv_smul_smul₀ (radius_pos ha _).ne']
       · dsimp only
         rw [norm_collarMap_sub ha, profileAt_radius ha hσ, collarProfileInv_profile]
     right_inv' := fun v hv ↦ by
       have hne : v - c ≠ 0 := sub_ne_zero.2 hv.1
       rw [collarMap, radius_profileInv ha hσ (norm_pos_iff.2 hne) hv.2, coe_direction hne,
         smul_inv_smul₀ (norm_ne_zero_iff.2 hne), add_sub_cancel]
     open_source := isOpen_univ
     open_target := hcont.isOpen_inter_preimage isOpen_compl_singleton isOpen_Iio
     contMDiffOn_toFun := contMDiff_collarMap.contMDiffOn
     contMDiffOn_invFun := by
       refine (contMDiffOn_direction.comp (contMDiff_id.sub contMDiff_const).contMDiffOn
         fun v hv ↦ sub_ne_zero.2 hv.1).prodMk ?_
       refine (contDiffOn_collarProfileInv.comp (fun v hv ↦ ?_) fun v hv ↦ hv.2).contMDiffOn
       refine (contDiffAt_const.mul (((contDiffAt_norm ℝ (sub_ne_zero.2 hv.1)).comp v
         (contDiffAt_id.sub contDiffAt_const)).div_const a |>.log
           (div_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hv.1)) ha.ne'))).contDiffWithinAt },
    mem_univ p, fun _ _ ↦ rfl⟩

theorem injective_collarMap (ha : 0 < a) (hσ : σ ≠ 0) : Injective (collarMap c σ a) :=
  fun p q h ↦ by
  have hn : radius σ a p.2 = radius σ a q.2 := by
    rw [← norm_collarMap_sub ha p, ← norm_collarMap_sub ha q, h]
  have h₂ : p.2 = q.2 := strictMono_collarProfile.injective <| by
    rw [← profileAt_radius ha hσ, ← profileAt_radius ha hσ, hn]
  refine Prod.ext (Subtype.ext ?_) h₂
  rw [collarMap, collarMap, h₂, add_right_inj] at h
  exact smul_right_injective _ (radius_pos ha q.2).ne' h

/-- Every point at a suitable distance from the centre is on the extended collar. -/
theorem mem_range_collarMap (ha : 0 < a) (hσ : σ ≠ 0) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ c)
    (h : profileAt σ a ‖v - c‖ < 1 / 2) : v ∈ range (collarMap c σ a) := by
  have hne : v - c ≠ 0 := sub_ne_zero.2 hv
  refine ⟨(direction (v - c), collarProfileInv (profileAt σ a ‖v - c‖)), ?_⟩
  rw [collarMap, radius_profileInv ha hσ (norm_pos_iff.2 hne) h, coe_direction hne,
    smul_inv_smul₀ (norm_ne_zero_iff.2 hne), add_sub_cancel]

/-- The zero section is the sphere. -/
theorem image_zero (ha : 0 < a) (hσ : σ ≠ 0) :
    collarMap c σ a '' {p | p.2 = 0} = {v | ‖v - c‖ = a} := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ofPred_eq, norm_collarMap_sub ha, show p.2 = 0 from hp, radius_zero]
  · intro hv
    have hv' : v ≠ c := fun e ↦ ha.ne' (by simpa [e] using hv.symm)
    obtain ⟨p, rfl⟩ := mem_range_collarMap ha hσ hv' (by
      rw [show ‖v - c‖ = a from hv, profileAt, div_self ha.ne', log_one, mul_zero]; norm_num)
    refine ⟨p, ?_, rfl⟩
    rw [mem_ofPred_eq, norm_collarMap_sub ha] at hv
    refine strictMono_collarProfile.injective ?_
    rw [← profileAt_radius ha hσ, hv, profileAt, div_self ha.ne', log_one, mul_zero,
      collarProfile_zero]

/-- The differential of a map that runs along the radii, at the distance `ρ` from the centre. -/
theorem differential_radialLines {ρ : ℝ → ℝ} (p : UnitSphere 2 × ℝ) (hr : DifferentiableAt ℝ ρ p.2)
    (v : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
        (fun q : UnitSphere 2 × ℝ ↦ c + ρ q.2 • (q.1 : EuclideanSpace ℝ (Fin 3))) p (v, τ) =
      (τ * deriv ρ p.2) • (p.1 : EuclideanSpace ℝ (Fin 3)) + ρ p.2 • sphereIncl p.1 v := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hF (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ c + q.1 • q.2)
        (q.1 • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)) +
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).smulRight q.2) q :=
    (hasFDerivAt_fst.fun_smul hasFDerivAt_snd).const_add c
  have h₁ := (hr.hasDerivAt.hasFDerivAt.hasMFDerivAt).comp p
    (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ)) p)
  have h₂ := (((contMDiff_coe_sphere (m := 1) (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
    p.1).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp p
    (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ)) p)
  have h₃ : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (fun q : UnitSphere 2 × ℝ ↦ (ρ q.2, (q.1 : EuclideanSpace ℝ (Fin 3)))) p _ :=
    ⟨h₁.1.prodMk h₂.1, h₁.2.prodMk h₂.2⟩
  have h := (hF _).hasMFDerivAt.comp p h₃
  refine (DFunLike.congr_fun h.mfderiv ((v, τ) : EuclideanSpace ℝ (Fin 2) × ℝ)).trans ?_
  show ρ p.2 • sphereIncl p.1 v + (τ • deriv ρ p.2) • (p.1 : EuclideanSpace ℝ (Fin 3)) = _
  rw [smul_eq_mul, add_comm]

theorem differentiable_radius : Differentiable ℝ (radius σ a) :=
  (differentiable_const a).mul
    (((differentiable_const σ).mul differentiable_collarProfile).div_const 4).exp

/-- The differential of the collar. -/
theorem differential_collarMap (p : UnitSphere 2 × ℝ) (v : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (collarMap c σ a) p (v, τ) =
      (τ * deriv (radius σ a) p.2) • (p.1 : EuclideanSpace ℝ (Fin 3)) +
        radius σ a p.2 • sphereIncl p.1 v :=
  differential_radialLines p (differentiable_radius _) v τ

theorem deriv_radius (s : ℝ) :
    deriv (radius σ a) s = σ * (a * exp (σ * collarProfile s / 4) * deriv collarProfile s / 4) := by
  have h : HasDerivAt (radius σ a)
      (a * (exp (σ * collarProfile s / 4) * (σ * deriv collarProfile s / 4))) s :=
    (((differentiable_collarProfile s).hasDerivAt.const_mul σ).div_const 4).exp.const_mul a
  rw [h.deriv]
  ring

/-- A positive frame of the sphere followed by the positive direction of the line goes to a frame
whose sign in space is that of `σ`. -/
theorem det_differential_collarMap_pos (ha : 0 < a) (hσ : σ ≠ 0) {p : UnitSphere 2 × ℝ}
    {v : Fin 2 → EuclideanSpace ℝ (Fin 2)}
    (hv : IsPositiveFrame (sphereTangentOrientation p.1)
      (v ∘ Fin.cast finrank_euclideanSpace_fin)) :
    0 < σ * (Matrix.of
      ![(differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (collarMap c σ a) p (v 0, 0)).ofLp,
        (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (collarMap c σ a) p (v 1, 0)).ofLp,
        (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (collarMap c σ a) p (0, 1)).ofLp]).det := by
  rw [isPositiveFrame_sphereTangentOrientation_two] at hv
  simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] at hv
  simp only [differential_collarMap, zero_mul, zero_smul, zero_add, one_mul, _root_.map_zero,
    smul_zero, add_zero]
  set k := deriv (radius σ a) p.2 with hk
  have hd : (Matrix.of ![(radius σ a p.2 • sphereIncl p.1 (v 0)).ofLp,
      (radius σ a p.2 • sphereIncl p.1 (v 1)).ofLp,
      (k • (p.1 : EuclideanSpace ℝ (Fin 3))).ofLp]).det = radius σ a p.2 ^ 2 * k *
      (Matrix.of ![(p.1 : EuclideanSpace ℝ (Fin 3)).ofLp,
        (sphereIncl p.1 (v 0)).ofLp, (sphereIncl p.1 (v 1)).ofLp]).det := by
    simp [Matrix.det_fin_three]
    ring
  rw [hd, hk, deriv_radius]
  have h1 : 0 < σ * σ := mul_self_pos.2 hσ
  have h2 := radius_pos (σ := σ) ha p.2
  have h3 : 0 < a * exp (σ * collarProfile p.2 / 4) * deriv collarProfile p.2 / 4 := by
    have := deriv_collarProfile_pos p.2
    positivity
  nlinarith [mul_pos (mul_pos h1 (mul_pos h3 (pow_pos h2 2))) hv]

/-- The collar of the sphere, read in space. -/
def halfCollar (c : EuclideanSpace ℝ (Fin 3)) (σ a : ℝ) (p : UnitSphere 2 × EuclideanHalfSpace 1) :
    EuclideanSpace ℝ (Fin 3) :=
  collarMap c σ a (Prod.map id halfLineCoord p)

theorem differential_halfCollar (ha : 0 < a) (hσ : σ ≠ 0) (p : UnitSphere 2 × EuclideanHalfSpace 1)
    (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    differential ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) (halfCollar c σ a) p v =
      differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (collarMap c σ a) (p.1, halfLineCoord p.2)
        (v.1, v.2 0) := by
  rw [show halfCollar c σ a = collarMap c σ a ∘ Prod.map id halfLineCoord from rfl,
    differential_comp ((isLocalDiffeomorph_collarMap ha hσ _).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap
        ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero)),
    CollaredDomain.differential_map_halfLineCoord]
  rfl

theorem bijective_differential_halfCollar (ha : 0 < a) (hσ : σ ≠ 0)
    (p : UnitSphere 2 × EuclideanHalfSpace 1) :
    Bijective (differential ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) (halfCollar c σ a) p) := by
  have hd : Bijective (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    ⟨fun a b hab ↦ PiLp.ext fun i ↦ by rwa [Subsingleton.elim i 0],
      fun a ↦ ⟨WithLp.toLp 2 fun _ ↦ a, rfl⟩⟩
  rw [show (differential ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) (halfCollar c σ a) p : _ → _) =
      differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (collarMap c σ a) (p.1, halfLineCoord p.2) ∘
        Prod.map id (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) from
    funext fun v ↦ differential_halfCollar ha hσ p v]
  exact (bijective_differential (isLocalDiffeomorph_collarMap ha hσ _) (by simp)).comp
    (bijective_id.prodMap hd)

theorem exists_positive_frame
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    ∃ v : Fin 2 → EuclideanSpace ℝ (Fin 2),
      IsPositiveFrame o (v ∘ Fin.cast finrank_euclideanSpace_fin) := by
  induction o using Module.Ray.ind with | h f hf =>
  set g : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → ℝ := fun v ↦
    f (v ∘ Fin.cast finrank_euclideanSpace_fin) with hg
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb : g b ≠ 0 := (f.map_basis_ne_zero_iff
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm))).2 hf |> fun h ↦ by
      rw [Basis.coe_reindex] at h
      exact h
  simp only [isPositiveFrame_rayOfNeZero]
  rcases hb.lt_or_gt with h | h
  · refine ⟨b ∘ Equiv.swap 0 1, ?_⟩
    have e : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    have hs := f.map_swap (b ∘ Fin.cast e) (i := Fin.cast e.symm 0) (j := Fin.cast e.symm 1)
      (by simp)
    have he : (b ∘ Equiv.swap 0 1) ∘ Fin.cast finrank_euclideanSpace_fin =
        (b ∘ Fin.cast e) ∘ Equiv.swap (Fin.cast e.symm 0) (Fin.cast e.symm 1) :=
      funext fun i ↦ congrArg b (by simp [(Fin.cast_injective _).map_swap])
    rw [he, hs]
    simp only [g] at h
    linarith
  · exact ⟨b, h⟩

/-- A collar runs with the orientation of the sphere times the half-line exactly when it runs
outwards. -/
theorem preservesOrientationAt_halfCollar (ha : 0 < a) (hσ : σ ≠ 0)
    (p : UnitSphere 2 × EuclideanHalfSpace 1) :
    PreservesOrientationAt
      ((ManifoldOrientation.sphere 2).prod (ManifoldOrientation.halfSpace 1))
      (if 0 < σ then standardOrientation 3 else -standardOrientation 3) (halfCollar c σ a) p := by
  obtain ⟨v, hv⟩ := exists_positive_frame (sphereTangentOrientation p.1)
  have hone : IsPositiveFrame (euclideanOrientation 1) fun _ ↦ EuclideanSpace.single 0 (1 : ℝ) := by
    simp [isPositiveFrame_euclidean_det]
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) := by
    simp
  have hdet := det_differential_collarMap_pos (c := c) (p := Prod.map id halfLineCoord p) ha hσ hv
  set A := differential ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) (halfCollar c σ a) p
  set fr := frameMap A.toLinearMap hfin (prodFrame (v ∘ Fin.cast finrank_euclideanSpace_fin)
    fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)) with hfr
  have hfrdet : (Matrix.of fun i j : Fin 3 ↦ fr (Fin.cast finrank_euclideanSpace_fin.symm j) i) =
      (Matrix.of ![(differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (collarMap c σ a)
        (Prod.map id halfLineCoord p) (v 0, 0)).ofLp,
        (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (collarMap c σ a)
          (Prod.map id halfLineCoord p) (v 1, 0)).ofLp,
        (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (collarMap c σ a)
          (Prod.map id halfLineCoord p) (0, 1)).ofLp]).transpose := by
    have hl (k : Fin 2) : Fin.cast hfin (Fin.cast finrank_euclideanSpace_fin.symm k.castSucc) =
        prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))
          (Sum.inl (Fin.cast finrank_euclideanSpace_fin.symm k)) :=
      Fin.ext (by simp [prodFrameEquiv])
    have hr : Fin.cast hfin (Fin.cast finrank_euclideanSpace_fin.symm (Fin.last 2)) =
        prodFrameEquiv (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))
          (Sum.inr (Fin.cast finrank_euclideanSpace_fin.symm 0)) :=
      Fin.ext (by simp [prodFrameEquiv])
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp only [Matrix.transpose_apply, Matrix.of_apply, hfr, frameMap, hr, prodFrame, comp_apply,
        Equiv.symm_apply_apply, Sum.elim_inr, ContinuousLinearMap.coe_coe, A,
        differential_halfCollar ha hσ]
      simp [Prod.map]
    · simp only [Matrix.transpose_apply, Matrix.of_apply, hfr, frameMap, hl, prodFrame, comp_apply,
        Equiv.symm_apply_apply, Sum.elim_inl, ContinuousLinearMap.coe_coe, A,
        differential_halfCollar ha hσ]
      fin_cases k <;> simp [Prod.map]
  refine preservesOrientation_of_isPositiveFrame (bijective_differential_halfCollar ha hσ p)
    (v := prodFrame (v ∘ Fin.cast finrank_euclideanSpace_fin)
      fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)) ?_ hfin ?_
  · rw [ManifoldOrientation.prod_orient, isPositiveFrame_prodOrientation_iff]
    exact .inl ⟨hv, hone⟩
  · rw [← hfr]
    split_ifs with hs
    · show IsPositiveFrame (euclideanOrientation 3) fr
      rw [isPositiveFrame_euclidean_det, hfrdet, Matrix.det_transpose]
      exact (mul_pos_iff_of_pos_left hs).1 hdet
    · show IsPositiveFrame (-euclideanOrientation 3) fr
      have hne : σ < 0 := lt_of_le_of_ne (not_lt.1 hs) hσ
      unfold euclideanOrientation
      rw [Basis.orientation, isPositiveFrame_neg_rayOfNeZero, Basis.det_reindex, Basis.det_apply]
      refine lt_of_eq_of_lt ?_ (neg_of_mul_pos_right hdet hne.le)
      exact (congrArg Matrix.det hfrdet).trans (Matrix.det_transpose _)

end Canon.Manifold.RadialCollar
