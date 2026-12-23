/-
Maps between the cones on two tetrahedra compose, have inverses and carry charts to charts.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoldSymmetry
import Canon.Lemmas.WebFoams.Corner.LorentzFamily
import Canon.Lemmas.WebFoams.Tetrahedral.SeamCoordinates

/-!
# Maps between cones on tetrahedra

A cone map carries the cone on a tetrahedron to the cone on another one and is the radial extension
of a Lorentz map across each of the four seams.  The cone maps form a groupoid, which contains the
isometries of space, and they carry charts of the first cone to charts of the second.

## Main results

* `WebFoams.isConeMap_isometry`, `WebFoams.IsConeMap.comp`, `WebFoams.IsConeMap.exists_inverse`: the
  groupoid.
* `WebFoams.IsConeMap.isConeChart`: the charts.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.WebAtlas FoamBifolds

noncomputable section

namespace WebFoams

/-! ### Lorentz maps -/

section Lorentz

variable {L M : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)}

/-- Future null vectors go to future null vectors. -/
theorem IsFuture.null (h : IsFuture L) (x : E3) (hx : x ≠ 0) :
    0 < (L (‖x‖, x)).1 ∧ ‖(L (‖x‖, x)).2‖ = (L (‖x‖, x)).1 :=
  IsFutureLorentz.null (L := LinearMap.toContinuousLinearMap L) h x hx

/-- Composites of Lorentz maps that keep the future. -/
theorem IsFuture.comp (hM : IsFuture M) (hL : IsFuture L) : IsFuture (M ∘ₗ L) := by
  refine ⟨fun a b => (hM.1 _ _).trans (hL.1 _ _), fun x hx => ?_⟩
  obtain ⟨h0, h1⟩ := hL.null x hx
  have h3 := hM.2 (L (‖x‖, x)).2 (norm_pos_iff.1 (h1 ▸ h0))
  rwa [h1] at h3

/-- The isometries of space are Lorentz maps that keep the future. -/
theorem isFuture_liftMap (O : E3 ≃ₗᵢ[ℝ] E3) : IsFuture (liftMap O) :=
  ⟨lorentz_liftMap O, fun x hx => by simpa [liftMap] using hx⟩

/-- The identity is one. -/
theorem isFuture_id : IsFuture LinearMap.id :=
  ⟨fun _ _ => rfl, fun _ hx => norm_pos_iff.2 hx⟩

theorem radial_zero (L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)) : radial L 0 = 0 := by
  simp [radial]

theorem radial_id (x : E3) : radial LinearMap.id x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radial]
  · simp [radial, div_self (norm_ne_zero_iff.2 hx)]

/-- The radial extension of a Lorentz map has one for its inverse. -/
theorem IsFuture.exists_inverse (hL : IsFuture L) : ∃ M, IsFuture M ∧
    (∀ x, radial M (radial L x) = x) ∧ ∀ x, radial L (radial M x) = x := by
  have h : IsFutureLorentz (LinearMap.toContinuousLinearMap L) := hL
  exact ⟨_, h.inverse, h.radial_inverse_radial, h.radial_radial_inverse⟩

end Lorentz

/-! ### Frames across a ray -/

/-- Two orthonormal frames across a ray differ by an isometry. -/
theorem IsNormalFrame.exists_isometry {u : Space} {A B : E3 →ₗ[ℝ] SpaceTime}
    (hA : IsNormalFrame u A) (hB : IsNormalFrame u B) (hu : ‖u‖ = 1) :
    ∃ O : E3 ≃ₗᵢ[ℝ] E3, ∀ y, A y = B (O y) := by
  obtain ⟨Λ, hΛ⟩ := hB.exists_equiv hu
  have h1 (y : E3) : A y = B (Λ.symm (A y)).2 := by
    have h2 : A y = (Λ.symm (A y)).1 • (0, u) + B (Λ.symm (A y)).2 := by
      rw [← hΛ, Λ.apply_symm_apply]
    have h3 := congrArg (fun p : SpaceTime => ⟪u, p.2⟫) h2
    simp only [Prod.snd_add, Prod.smul_snd, inner_add_right, inner_smul_right, (hB _).1, (hA y).1,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, add_zero] at h3
    rwa [← h3, zero_smul, zero_add] at h2
  let T : E3 →ₗᵢ[ℝ] E3 :=
    { toLinearMap := LinearMap.snd ℝ ℝ Space ∘ₗ Λ.symm.toLinearEquiv.toLinearMap ∘ₗ A
      norm_map' := fun y => by
        change ‖(Λ.symm (A y)).2‖ = ‖y‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← (hB _).2, ← h1, (hA y).2] }
  exact ⟨T.toLinearIsometryEquiv rfl, h1⟩

/-- There are orthonormal frames across each ray. -/
theorem exists_isNormalFrame {u : Space} (hu : ‖u‖ = 1) : ∃ A : E3 →ₗ[ℝ] SpaceTime,
    IsNormalFrame u A := by
  let e : Space := pt 1 0 0
  have he : ‖e‖ = ‖u‖ := by
    rw [hu, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq]
    simp [e, sq3]
  let R : Space ≃ₗᵢ[ℝ] Space := (ℝ ∙ (e - u))ᗮ.reflection
  have hR : R e = u := Submodule.reflection_sub he
  let A : E3 →ₗ[ℝ] SpaceTime :=
    { toFun := fun y => (y 0, R (pt 0 (y 1) (y 2)))
      map_add' := fun y z => Prod.ext rfl <| by
        rw [Prod.snd_add, ← map_add]
        exact congrArg R (coord_ext fun k => by fin_cases k <;> simp)
      map_smul' := fun r y => Prod.ext rfl <| by
        rw [Prod.smul_snd, ← map_smul]
        exact congrArg R (coord_ext fun k => by fin_cases k <;> simp) }
  refine ⟨A, fun y => ⟨?_, ?_⟩⟩
  · change ⟪u, R (pt 0 (y 1) (y 2))⟫ = 0
    rw [← hR, R.inner_map_map, inner_eq_coords]
    simp [e]
  · change y 0 ^ 2 + ‖R (pt 0 (y 1) (y 2))‖ ^ 2 = ‖y‖ ^ 2
    rw [R.norm_map, norm_sq_eq, norm_sq_eq]
    simp [sq3]
    ring

/-! ### The groupoid of cone maps -/

section Maps

variable {v v' v'' : Fin 4 → Space} {mid mid' mid'' : Fin 4 → Fin 4 → Space}
  {G G' : SpaceTime → SpaceTime}

/-- The isometries of space are cone maps. -/
theorem isConeMap_isometry (hv : ∀ i, ‖v i‖ = 1) (mid : Fin 4 → Fin 4 → Space)
    (R : Space ≃ₗᵢ[ℝ] Space) : IsConeMap v mid (fun i => R (v i)) (fun j k => R (mid j k))
      (fun p => (p.1, R p.2)) where
  continuous := by fun_prop
  bijective := Function.bijective_id.prodMap R.bijective
  smul r _ p := Prod.ext rfl (R.map_smul r p.2)
  mem_iff p := by
    refine and_congr_right fun _ => exists_congr fun j => exists_congr fun k =>
      and_congr_right fun _ => exists_congr fun s => exists_congr fun t => exists_congr fun r =>
        and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    simp only [← map_smul, ← map_add, R.injective.eq_iff]
  isLocalDiffeomorphAt p _ :=
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      R.toContinuousLinearEquiv).toDiffeomorph.isLocalDiffeomorph p
  seam i := by
    obtain ⟨A, hA⟩ := exists_isNormalFrame (hv i)
    refine ⟨A, (LinearMap.id.prodMap R.toLinearEquiv.toLinearMap) ∘ₗ A, LinearMap.id, hA,
      fun y => ⟨(R.inner_map_map _ _).trans (hA y).1, ?_⟩, isFuture_id, .of_forall fun y => ?_⟩
    · exact (congrArg (fun r => (A y).1 ^ 2 + r ^ 2) (R.norm_map _)).trans (hA y).2
    · rw [radial_id]
      exact Prod.ext rfl (R.map_add _ _)

/-- The image of a ray under a cone map. -/
theorem IsConeMap.apply_ray (h : IsConeMap v mid v' mid' G) (i : Fin 4) {r : ℝ} (hr : 0 ≤ r) :
    G (0, r • v i) = (0, r • v' i) := by
  obtain ⟨A, A', L, -, -, -, hG⟩ := h.seam i
  have h1 : G (0, v i) = (0, v' i) := by simpa [radial] using hG.self_of_nhds
  have h2 := h.smul r hr (0, v i)
  rwa [h1, Prod.smul_mk, Prod.smul_mk, smul_zero] at h2

/-- Points off the rays go to points off the rays. -/
theorem IsConeMap.apply_ne (h : IsConeMap v mid v' mid' G) {p : SpaceTime}
    (hp : ∀ i, ∀ r : ℝ, 0 ≤ r → p ≠ (0, r • v i)) (i : Fin 4) (r : ℝ) (hr : 0 ≤ r) :
    G p ≠ (0, r • v' i) := fun e =>
  hp i r hr (h.bijective.1 (e.trans (h.apply_ray i hr).symm))

/-- **Composites of cone maps.** -/
theorem IsConeMap.comp (h' : IsConeMap v' mid' v'' mid'' G') (h : IsConeMap v mid v' mid' G)
    (hv' : ∀ i, ‖v' i‖ = 1) : IsConeMap v mid v'' mid'' (G' ∘ G) where
  continuous := h'.continuous.comp h.continuous
  bijective := h'.bijective.comp h.bijective
  smul r hr p := by simp only [Function.comp_apply, h.smul r hr, h'.smul r hr]
  mem_iff p := (h'.mem_iff _).trans (h.mem_iff p)
  isLocalDiffeomorphAt p hp :=
    (h.isLocalDiffeomorphAt p hp).comp _ _ (h'.isLocalDiffeomorphAt _ (h.apply_ne hp))
  seam i := by
    obtain ⟨A, B, L, hA, hB, hL, hG⟩ := h.seam i
    obtain ⟨B', C, M, hB', hC, hM, hG'⟩ := h'.seam i
    obtain ⟨O, hO⟩ := hB.exists_isometry hB' (hv' i)
    have h1 := (isFuture_liftMap O).comp hL
    refine ⟨A, C, M ∘ₗ liftMap O ∘ₗ L, hA, hC, hM.comp h1, ?_⟩
    have h2 : Tendsto (fun y => O (radial L y)) (𝓝 0) (𝓝 (O (radial L 0))) :=
      (O.continuous.comp (continuous_radial hL.null)).tendsto 0
    rw [radial_zero, map_zero] at h2
    filter_upwards [hG, h2.eventually hG'] with y h3 h4
    rw [Function.comp_apply, h3, hO, h4, map_radial, radial_radial M h1.null]

/-- **Inverses of cone maps.** -/
theorem IsConeMap.exists_inverse (h : IsConeMap v mid v' mid' G) :
    ∃ G', IsConeMap v' mid' v mid G' := by
  have h0 : G 0 = 0 := by simpa using h.smul 0 le_rfl 0
  obtain ⟨c, hc, hcG⟩ : ∃ c > 0, ∀ p, c * ‖p‖ ≤ ‖G p‖ := by
    obtain ⟨a, ha, hm⟩ := (isCompact_sphere (0 : SpaceTime) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one) h.continuous.norm.continuousOn
    refine ⟨‖G a‖, norm_pos_iff.2 fun e => ?_, fun p => ?_⟩
    · have h1 := h.bijective.1 (e.trans h0.symm)
      simp [h1] at ha
    · rcases eq_or_ne p 0 with rfl | hp
      · simp
      · have h1 := norm_pos_iff.2 hp
        have h2 := hm (show ‖p‖⁻¹ • p ∈ Metric.sphere (0 : SpaceTime) 1 by
          simp [norm_smul, inv_mul_cancel₀ h1.ne'])
        have h3 : ‖G a‖ ≤ ‖G (‖p‖⁻¹ • p)‖ := h2
        rw [h.smul _ (inv_nonneg.2 h1.le), norm_smul, norm_inv, norm_norm] at h3
        rwa [← le_inv_mul_iff₀' h1]
  have h1 : IsProperMap G := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨h.continuous, ?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono hcG (tendsto_norm_cobounded_atTop.const_mul_atTop hc)
  let e := (Equiv.ofBijective G h.bijective).toHomeomorphOfContinuousClosed h.continuous
    h1.isClosedMap
  have he (p : SpaceTime) : e p = G p := rfl
  have hr (i : Fin 4) (r : ℝ) (hr : 0 ≤ r) : e.symm (0, r • v' i) = (0, r • v i) := by
    rw [Homeomorph.symm_apply_eq, he, h.apply_ray i hr]
  refine ⟨e.symm, e.symm.continuous, e.symm.bijective, fun r hr p => ?_, fun p => ?_,
    fun p hp => ?_, fun i => ?_⟩
  · rw [Homeomorph.symm_apply_eq, he, h.smul r hr, ← he, e.apply_symm_apply]
  · rw [← h.mem_iff, ← he, e.apply_symm_apply]
  · have h2 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := e.symm)
      (h.isLocalDiffeomorphAt (e.symm p) fun i r hr' hi => hp i r hr' ?_)
      ((Diffeomorph.refl 𝓘(ℝ, SpaceTime) SpaceTime ∞).isLocalDiffeomorph _)
      (.of_forall fun u => e.symm_apply_apply u)
    · rwa [← he, e.apply_symm_apply] at h2
    · rw [← e.apply_symm_apply p, hi, he, h.apply_ray i hr']
  · obtain ⟨A, B, L, hA, hB, hL, hG⟩ := h.seam i
    obtain ⟨M, hM, h2, h3⟩ := hL.exists_inverse
    refine ⟨B, A, M, hB, hA, hM, ?_⟩
    have h4 := (continuous_radial hM.null).tendsto 0
    rw [radial_zero] at h4
    filter_upwards [h4.eventually hG] with y h5
    rw [Homeomorph.symm_apply_eq, he, h5, h3]

/-- The points of a chart over a ray are on an axis. -/
theorem IsConeChart.exists_axis_of_ray {q : Coord 4 → SpaceTime} (h : IsConeChart v mid q)
    {x : Coord 4} {i : Fin 4} {r : ℝ} (hr : 0 ≤ r) (hx : q x = (0, r • v i)) :
    ∃ k, ∀ l, l ≠ k → x l = 0 := by
  obtain ⟨k, c, φ, A, L, h0, -, -, -, hq⟩ := h.seam i
  have h1 : q (c • EuclideanSpace.single k 1) = (0, v i) := by
    simpa [h0, corner_zero, radial] using hq.self_of_nhds
  have h2 : q (√r • c • EuclideanSpace.single k 1) = q x := by
    rw [h.smul _ (Real.sqrt_nonneg r), h1, hx, Real.sq_sqrt hr, Prod.smul_mk, smul_zero]
  obtain ⟨s, -, rfl⟩ := (h.eq_iff _ _).1 h2
  exact ⟨k, fun l hl => by simp [signAct, hl]⟩

/-- **Cone maps carry charts to charts.** -/
theorem IsConeMap.isConeChart {q : Coord 4 → SpaceTime} (h : IsConeMap v mid v' mid' G)
    (hv : ∀ i, ‖v i‖ = 1) (hq : IsConeChart v mid q) : IsConeChart v' mid' (G ∘ q) where
  continuous := h.continuous.comp hq.continuous
  surjective := h.bijective.2.comp hq.surjective
  smul r hr x := by
    rw [Function.comp_apply, hq.smul r hr, h.smul _ (sq_nonneg r), Function.comp_apply]
  eq_iff x y := h.bijective.1.eq_iff.trans (hq.eq_iff x y)
  mem_iff x := (h.mem_iff _).trans (hq.mem_iff x)
  isLocalDiffeomorphAt x hx := by
    refine (hq.isLocalDiffeomorphAt x hx).comp _ _ (h.isLocalDiffeomorphAt _ fun i r hr e => ?_)
    obtain ⟨k, hk⟩ := hq.exists_axis_of_ray hr e
    obtain ⟨l, m, hl, hm, hlm⟩ :=
      (by decide : ∀ k : Fin 4, ∃ l m : Fin 4, l ≠ k ∧ m ≠ k ∧ l ≠ m) k
    exact FurtherTheorems.DottedFoams.isFree_iff_forall_pair.1 hx l (Finset.mem_univ l) m
      (Finset.mem_univ m) hlm (hk l hl) (hk m hm)
  isNormalAt x J hJ hJ2 := by
    obtain ⟨φ, ψ, p, hφ, h0, hψ, hp, he⟩ := hq.isNormalAt x J hJ hJ2
    have h1 : p 0 = 0 := by
      have h2 := hp.2.2.1 0
      have h3 : stretch J 0 (0 : Coord 4) = 0 := by
        ext k
        simp [stretch]
      simpa [h3] using h2
    have h2 : ψ 0 = q x := by rw [← h0, he.self_of_nhds, h1]
    refine ⟨φ, G ∘ ψ, p, hφ, h0, hψ.comp _ _ ?_, hp, he.mono fun y => congrArg G⟩
    rw [h2]
    refine h.isLocalDiffeomorphAt _ fun i r hr e => ?_
    obtain ⟨k, hk⟩ := hq.exists_axis_of_ray hr e
    have h3 : Finset.univ.erase k ⊆ J := fun l hl => by
      rw [hJ, Finset.mem_filter]
      exact ⟨Finset.mem_univ l, hk l (Finset.ne_of_mem_erase hl)⟩
    have h4 := Finset.card_le_card h3
    rw [hJ2, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin] at h4
    omega
  seam i := by
    obtain ⟨k, c, φ, A, L, h0, hφ, hA, hL, he⟩ := hq.seam i
    obtain ⟨B, B', M, hB, hB', hM, hG⟩ := h.seam i
    obtain ⟨O, hO⟩ := hA.exists_isometry hB (hv i)
    have h1 := (isFuture_liftMap O).comp hL
    refine ⟨k, c, φ, B', M ∘ₗ liftMap O ∘ₗ L, h0, hφ, hB', hM.comp h1, ?_⟩
    have h2 : Tendsto (fun y => O (radial L (corner y))) (𝓝 0) (𝓝 (O (radial L (corner 0)))) :=
      (O.continuous.comp ((continuous_radial hL.null).comp continuous_corner)).tendsto 0
    rw [corner_zero, radial_zero, map_zero] at h2
    filter_upwards [he, h2.eventually hG] with y h3 h4
    rw [Function.comp_apply, h3, hO, h4, map_radial, radial_radial M h1.null]

end Maps

end WebFoams
