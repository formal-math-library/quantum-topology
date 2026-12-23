/-
A rotated stereographic chart that contains a given Seifert surface of a knot of the 3-sphere.
-/
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.StandardForms.Blanchfield.Chart
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# A rotated chart around a Seifert surface

Let `R` be a rotation of `ℝ⁴`.  The map `x ↦ R (stereoInv x)` is a chart of the 3-sphere with
positive frames, defined off the point `R e₃`; its inverse extends to a map of the open set of
`ℝ⁴` off the half line through `R e₃` that is constant along half lines.  A Seifert surface that
avoids `R e₃` is the image of an oriented surface of `ℝ³`.

## Main results

* `StandardForms.Blanchfield.exists_rotation_pole`: a rotation carries the pole to a given point.
* `StandardForms.Blanchfield.exists_orientedSurface_preimage`: the knot and the surface of `ℝ³`.
* `StandardForms.Blanchfield.det_rotated_frame`: the frames of the chart.
* `StandardForms.Blanchfield.radial_chart_spec`: the derivatives of the extended inverse.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Filter Knot

noncomputable section

namespace StandardForms.Blanchfield

/-- The determinant of a linear isometry preceded by the reflection that reverses `v` is the
opposite of that of the isometry. -/
theorem det_reflection_trans {v : EuclideanSpace ℝ (Fin 4)} (hv : v ≠ 0)
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    LinearMap.det
        (((ℝ ∙ v)ᗮ.reflection.trans R).toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      -LinearMap.det
        (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  have h := Submodule.det_reflection (𝕜 := ℝ) ((ℝ ∙ v)ᗮ)
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h
  have hc : (((ℝ ∙ v)ᗮ.reflection.trans R).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
        ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    LinearMap.ext fun _ => rfl
  rw [hc, LinearMap.det_comp, h, mul_neg_one]

/-- **A rotation moves the pole to any point of the sphere.** -/
theorem exists_rotation_pole (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      LinearMap.det
          (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 ∧
        R (EuclideanSpace.single 3 1) = q := by
  by_cases hq : (q : EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 1
  · refine ⟨LinearIsometryEquiv.refl ℝ _, ?_, hq.symm⟩
    exact LinearMap.det_id
  have h0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
    norm_ne_zero_iff.1 (by simp)
  have hv : EuclideanSpace.single 3 1 - (q : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
    sub_ne_zero.2 (Ne.symm hq)
  refine ⟨(ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection.trans
    ((ℝ ∙ (EuclideanSpace.single 3 1 - (q : EuclideanSpace ℝ (Fin 4))))ᗮ.reflection.trans
      (LinearIsometryEquiv.refl ℝ _)), ?_, ?_⟩
  · rw [det_reflection_trans h0, det_reflection_trans hv]
    simp
  · have h1 : (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection
        (EuclideanSpace.single 3 1) = EuclideanSpace.single 3 1 :=
      Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by
          simp [EuclideanSpace.inner_single_left]))
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_refl, id_eq, h1]
    exact Submodule.reflection_sub (by simp [norm_eq_of_mem_sphere])

/-- **The surface of `ℝ³`.**  A Seifert surface of a knot of the sphere that avoids the image of
the pole under the rotation `R` is the image of an oriented surface, with a smooth positive
normal, of a knot of `ℝ³` that goes to the given knot. -/
theorem exists_orientedSurface_preimage [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1)]
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hF : IsSeifertSurface K F) {g : ℕ}
    (hg : Surface.IsOfType F g 1 0)
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hR : ∀ x ∈ F, (x : EuclideanSpace ℝ (Fin 4)) ≠ R (EuclideanSpace.single 3 1)) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      (∀ s, Manifold.sphereDiffeomorph (n := 3) R (stereoInv (k 0 s)) = K 0 s) ∧
      IsSeifertMatrix.IsOrientedSurface k
        ((fun y => Manifold.sphereDiffeomorph (n := 3) R (stereoInv y)) ⁻¹' F) ν ∧
      Surface.IsOfType
        ↥((fun y => Manifold.sphereDiffeomorph (n := 3) R (stereoInv y)) ⁻¹' F) g 1 0 := by
  set L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 := K.rotate R.symm with hL
  have hpole : ∀ x ∈ F, R.symm (x : EuclideanSpace ℝ (Fin 4)) ≠ EuclideanSpace.single 3 1 :=
    fun x hx h => hR x hx (by rw [← h, LinearIsometryEquiv.apply_symm_apply])
  have hLpole : ∀ i t, L i t ≠ spherePole := by
    intro i t h
    refine hpole (K i t) (hF.carrier_subset (mem_iUnion.2 ⟨i, mem_range_self t⟩)) ?_
    rw [← Link.coe_rotate_apply, ← hL, h]
    rfl
  obtain ⟨k, hk⟩ : ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, k.toSphere = L := by
    have hισ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ≠ spherePole →
        stereoInv (stereoProj x) = x := fun _ hx => stereoInv_stereoProj_of_ne_spherePole hx
    have hσinj : Set.InjOn (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => stereoProj y)
        {spherePole}ᶜ := fun x hx y hy hxy => by
      rw [← hισ x hx, ← hισ y hy]
      exact congrArg stereoInv hxy
    have hσd := Link.injective_mfderiv_of_rightInverse (n := 3) contMDiff_stereoInv
      contMDiffOn_stereoProj_coe hισ
    obtain ⟨Kf, -, hKf⟩ := Link.exists_isSmoothFamily_comp (n := 3)
      contMDiffOn_stereoProj_coe hσinj hσd (Link.isSmoothFamily_const L) (fun _ => hLpole)
    refine ⟨Kf 0, Link.ext fun i t => ?_⟩
    rw [Link.toSphere_apply, hKf, hισ _ (hLpole i t)]
  set Ψ := Manifold.sphereDiffeomorph (n := 3) R.symm with hΨ
  have hcar : L.carrier = Ψ '' K.carrier := Link.carrier_map _ _ _ _ _
  have hLG : IsSeifertSurface L (Ψ '' F) := hF.image Ψ (by simp) hcar
  have hGpole : spherePole ∉ Ψ '' F := by
    rintro ⟨x, hx, h⟩
    exact hpole x hx (by rw [← Manifold.coe_sphereDiffeomorph (n := 3), ← hΨ, h]; rfl)
  have hpre : (fun y => Manifold.sphereDiffeomorph (n := 3) R (stereoInv y)) ⁻¹' F =
      stereoInv ⁻¹' (Ψ '' F) := by
    ext y
    refine ⟨fun hy => ⟨_, hy, Subtype.ext ?_⟩, ?_⟩
    · simp [hΨ]
    · rintro ⟨x, hx, h⟩
      show Manifold.sphereDiffeomorph (n := 3) R (stereoInv y) ∈ F
      rw [← h]
      convert hx
      exact Subtype.ext (by simp [hΨ])
  rw [← hk] at hLG
  have hS := hLG.of_toSphere hGpole
  have hSg : Surface.IsOfType ↥(stereoInv ⁻¹' (Ψ '' F)) g 1 0 :=
    isOfType_preimage_stereoInv hGpole (hg.of_homeomorph (Ψ.toHomeomorph.image F))
  obtain ⟨ν, S, hν, -⟩ := hS.exists_isSeifertMatrixOn hSg
  refine ⟨k, ν, fun s => Subtype.ext ?_, by rw [hpre]; exact hν, by rw [hpre]; exact hSg⟩
  rw [Manifold.coe_sphereDiffeomorph, ← Link.toSphere_apply, hk, hL, Link.coe_rotate_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- **The frames of a rotated chart.**  For a rotation `R` the determinant of a point of the
chart and three vectors carried by its derivative is a positive multiple of their triple
product. -/
theorem det_rotated_frame (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hdet : LinearMap.det
      (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ J : ℝ, 0 < J ∧ ∀ u v w,
      (Matrix.of ![(R (stereoInv x : EuclideanSpace ℝ (Fin 4))).ofLp,
        (fderiv ℝ (fun y => R (stereoInv y : EuclideanSpace ℝ (Fin 4))) x u).ofLp,
        (fderiv ℝ (fun y => R (stereoInv y : EuclideanSpace ℝ (Fin 4))) x v).ofLp,
        (fderiv ℝ (fun y => R (stereoInv y : EuclideanSpace ℝ (Fin 4))) x w).ofLp]).det =
      J * tripleProduct u v w := by
  have hd : ∀ y, DifferentiableAt ℝ
      (fun z : EuclideanSpace ℝ (Fin 3) => (stereoInv z : EuclideanSpace ℝ (Fin 4))) y := fun y =>
    contDiff_coe_stereoInv.differentiable (by simp) y
  have hD : ∀ y v, fderiv ℝ (fun z => R (stereoInv z : EuclideanSpace ℝ (Fin 4))) y v =
      R (fderiv ℝ (fun z => (stereoInv z : EuclideanSpace ℝ (Fin 4))) y v) := fun y v => by
    have h := (R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp y
      (hd y).hasFDerivAt).fderiv
    exact DFunLike.congr_fun h v
  let j : EuclideanSpace ℝ (Fin 3) → ℝ := fun y =>
    (Matrix.of ![(stereoInv y : EuclideanSpace ℝ (Fin 4)).ofLp,
      (fderiv ℝ (fun z => (stereoInv z : EuclideanSpace ℝ (Fin 4))) y
        (EuclideanSpace.single 0 1)).ofLp,
      (fderiv ℝ (fun z => (stereoInv z : EuclideanSpace ℝ (Fin 4))) y
        (EuclideanSpace.single 1 1)).ofLp,
      (fderiv ℝ (fun z => (stereoInv z : EuclideanSpace ℝ (Fin 4))) y
        (EuclideanSpace.single 2 1)).ofLp]).det
  have hj : 0 < j x := by
    have hcont : Continuous j := by
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun i' => ?_)
      fin_cases i
      · exact (PiLp.continuous_apply 2 _ i').comp contDiff_coe_stereoInv.continuous
      all_goals
        exact (PiLp.continuous_apply 2 _ i').comp
          ((contDiff_coe_stereoInv.continuous_fderiv (by simp)).clm_apply continuous_const)
    by_contra h
    obtain ⟨y, hy⟩ :=
      intermediate_value_univ x 0 hcont ⟨not_lt.1 h, det_frame_stereoInv_zero.le⟩
    exact det_frame_ne_zero (f := fun z => (stereoInv z : EuclideanSpace ℝ (Fin 4)))
      (fun z => norm_eq_of_mem_sphere _) (hd y) (fderiv_coe_stereoInv_injective y) hy
  refine ⟨j x, hj, fun u v w => ?_⟩
  simp only [hD]
  have hcons : ∀ a b c d : EuclideanSpace ℝ (Fin 4),
      (Fin.cons (R a) ![R b, R c, R d] : Fin 4 → EuclideanSpace ℝ (Fin 4)) =
        (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘
          Fin.cons a ![b, c, d] := fun a b c d => by
    funext i
    fin_cases i <;> rfl
  have hrow : ∀ a b c d : EuclideanSpace ℝ (Fin 4),
      (Matrix.of ![(R a).ofLp, (R b).ofLp, (R c).ofLp, (R d).ofLp]).det =
        (Matrix.of ![a.ofLp, b.ofLp, c.ofLp, d.ofLp]).det := by
    intro a b c d
    refine ((det_basisFun_cons (R a) ![R b, R c, R d]).symm).trans ?_
    rw [hcons]
    rw [Module.Basis.det_comp, hdet, one_mul, det_basisFun_cons]
    rfl
  rw [hrow]
  exact det_frame_eq_mul_tripleProduct (fun z => (stereoInv z : EuclideanSpace ℝ (Fin 4))) x u v w

/-- **The extended inverse of the rotated chart.**  It is smooth off the half line through the
omitted point, takes `R (stereoInv x)` to `x`, has derivative vanishing along half lines and
inverse to that of the chart on the tangent space of the sphere. -/
theorem radial_chart_spec (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1) (hpole : y ≠ R (EuclideanSpace.single 3 1)) :
    let P : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) :=
      fun z => stereoProj (‖z‖⁻¹ • R.symm z)
    R (stereoInv (P y) : EuclideanSpace ℝ (Fin 4)) = y ∧
      ContDiffAt ℝ 1 P y ∧
      (∀ᶠ z in 𝓝 y, R (stereoInv (P z) : EuclideanSpace ℝ (Fin 4)) = ‖z‖⁻¹ • z) ∧
      fderiv ℝ P y y = 0 ∧
      (∀ v, ⟪y, v⟫ = 0 →
        fderiv ℝ (fun x => R (stereoInv x : EuclideanSpace ℝ (Fin 4))) (P y) (fderiv ℝ P y v) = v) ∧
      ∀ a, fderiv ℝ P y (fderiv ℝ (fun x => R (stereoInv x : EuclideanSpace ℝ (Fin 4))) (P y) a) =
        a := by
  intro P
  have hy0 : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hy]; exact one_ne_zero)
  have h3 : (‖y‖⁻¹ • R.symm y) 3 ≠ 1 := fun h => by
    rw [hy, inv_one, one_smul] at h
    refine hpole ?_
    have h1 := EuclideanSpace.inner_single_left (𝕜 := ℝ) (3 : Fin 4) (1 : ℝ) (R.symm y)
    rw [h] at h1
    have h2 : R.symm y = EuclideanSpace.single 3 1 := by
      rw [← sub_eq_zero, ← @norm_eq_zero (EuclideanSpace ℝ (Fin 4)),
        ← sq_eq_zero_iff, norm_sub_sq_real, LinearIsometryEquiv.norm_map, hy, real_inner_comm, h1]
      simp
      norm_num
    rw [← h2, LinearIsometryEquiv.apply_symm_apply]
  have hN : ∀ z : EuclideanSpace ℝ (Fin 4), z ≠ 0 → ContDiffAt ℝ ∞
      (fun z => ‖z‖⁻¹ • R.symm z) z := fun z hz =>
    ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)).smul
      R.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin 4) | z 3 ≠ 1} :=
    isOpen_ne_fun ((EuclideanSpace.proj (3 : Fin 4)).continuous) continuous_const
  have hP : ContDiffAt ℝ ∞ P y :=
    ContDiffAt.comp (f := fun z => ‖z‖⁻¹ • R.symm z) (g := stereoProj) y
      (contDiffOn_stereoProj.contDiffAt (hopen.mem_nhds h3)) (hN y hy0)
  have hev : ∀ᶠ z in 𝓝 y, R (stereoInv (P z) : EuclideanSpace ℝ (Fin 4)) = ‖z‖⁻¹ • z := by
    filter_upwards [(hN y hy0).continuousAt.preimage_mem_nhds (hopen.mem_nhds h3),
      isOpen_ne.mem_nhds hy0] with z hz hz0
    show R (stereoInv (stereoProj (‖z‖⁻¹ • R.symm z)) : EuclideanSpace ℝ (Fin 4)) = _
    rw [stereoInv_stereoProj (by
      rw [norm_smul, norm_inv, norm_norm, LinearIsometryEquiv.norm_map,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)]) hz, map_smul,
      LinearIsometryEquiv.apply_symm_apply]
  have hPy : R (stereoInv (P y) : EuclideanSpace ℝ (Fin 4)) = y := by
    rw [hev.self_of_nhds, hy, inv_one, one_smul]
  have hDP : HasFDerivAt P (fderiv ℝ P y) y := (hP.differentiableAt (by simp)).hasFDerivAt
  have hι : ∀ x, HasFDerivAt (fun z => R (stereoInv z : EuclideanSpace ℝ (Fin 4)))
      (fderiv ℝ (fun z => R (stereoInv z : EuclideanSpace ℝ (Fin 4))) x) x := fun x =>
    ((R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      contDiff_coe_stereoInv).differentiable (by simp) x).hasFDerivAt
  refine ⟨hPy, hP.of_le (by simp), hev, ?_, fun v hv => ?_, fun a => ?_⟩
  · -- `P` is constant along the half line
    have hline : HasDerivAt (fun c : ℝ => c • y) y (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
    have h1 := (show HasFDerivAt P (fderiv ℝ P y) ((1 : ℝ) • y) by
      rwa [one_smul]).comp_hasDerivAt (1 : ℝ) hline
    refine h1.unique ((hasDerivAt_const (1 : ℝ) (P y)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds one_pos] with c hc
    have hc' : 0 < c := hc
    show stereoProj (‖c • y‖⁻¹ • R.symm (c • y)) = stereoProj (‖y‖⁻¹ • R.symm y)
    rw [norm_smul, Real.norm_of_nonneg hc'.le, map_smul, smul_smul, mul_inv,
      mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc'.ne', mul_one]
  · -- the chart undoes it on tangent vectors
    have hline : HasDerivAt (fun s : ℝ => y + s • v) v (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have h1 := (show HasFDerivAt P (fderiv ℝ P y) (y + (0 : ℝ) • v) by
      rwa [zero_smul, add_zero]).comp_hasDerivAt (0 : ℝ) hline
    have h2 := (show HasFDerivAt _
      (fderiv ℝ (fun x => R (stereoInv x : EuclideanSpace ℝ (Fin 4))) (P y))
        ((P ∘ fun s : ℝ => y + s • v) 0) by simpa using hι (P y)).comp_hasDerivAt (0 : ℝ) h1
    refine h2.unique ?_
    have h3' : HasDerivAt (fun s : ℝ => ‖y + s • v‖⁻¹) 0 0 := by
      have hn : ∀ s : ℝ, ‖y + s • v‖ = √(1 + s ^ 2 * ‖v‖ ^ 2) := fun s => by
        rw [← Real.sqrt_sq (norm_nonneg (y + s • v)), norm_add_sq_real, inner_smul_right, hv,
          norm_smul, hy, mul_pow, Real.norm_eq_abs, sq_abs]
        ring_nf
      simp only [hn]
      have h := ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖v‖ ^ 2)).const_add 1).sqrt
        (by simp)
      have h' := h.inv (by simp)
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero, zero_mul,
        zero_div, neg_zero] at h'
      exact h'
    have h4 := h3'.smul hline
    simp only [zero_smul, add_zero, hy, inv_one, one_smul] at h4
    refine h4.congr_of_eventuallyEq ?_
    have ht : Tendsto (fun s : ℝ => y + s • v) (𝓝 0) (𝓝 y) := by
      simpa using hline.continuousAt.tendsto
    filter_upwards [ht.eventually hev] with s hs
    exact hs
  · have hid : P ∘ (fun x => R (stereoInv x : EuclideanSpace ℝ (Fin 4))) = id := by
      funext x
      show stereoProj (‖R (stereoInv x : EuclideanSpace ℝ (Fin 4))‖⁻¹ •
        R.symm (R (stereoInv x : EuclideanSpace ℝ (Fin 4)))) = x
      rw [LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere, inv_one, one_smul,
        LinearIsometryEquiv.symm_apply_apply, stereoProj_stereoInv]
    have h1 := (show HasFDerivAt P (fderiv ℝ P y)
      (R (stereoInv (P y) : EuclideanSpace ℝ (Fin 4))) by rwa [hPy]).comp (P y) (hι (P y))
    rw [hid] at h1
    exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id (P y))) a

end StandardForms.Blanchfield
