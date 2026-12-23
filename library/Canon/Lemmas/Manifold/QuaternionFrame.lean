/-
The quaternion framing of the 3-sphere: the three vector fields `p ↦ p i`, `p j`, `p k`.
-/
import Canon.Manifold.Framing
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold3.CliffordChart

/-!
# The quaternion framing of the 3-sphere

The 3-sphere is the set of the quaternions `p = x₀ + x₁ i + x₂ j + x₃ k` of norm one, a subset
of `ℝ⁴`. The three vector fields `p ↦ p i`, `p j`, `p k` are tangent to it, linearly independent
at every point and positively oriented, so they form a framing of the sphere.

* `Manifold.quatMul x a`: the product `x (a₀ i + a₁ j + a₂ k)`, in coordinates.
* `Manifold.quatFrame p`: the linear isomorphism from `ℝ³` to the tangent space of the 3-sphere
  at `p` which, seen in `ℝ⁴`, is `a ↦ p (a₀ i + a₁ j + a₂ k)`
  (`Manifold.mvfderiv_coe_quatFrame`).
* `Manifold.isFraming_quatFrame`: it is a framing for the standard orientation of the sphere.
* `Manifold.quatFrame_symm_apply`: the coordinates of a tangent vector in this frame are its
  scalar products in `ℝ⁴` with `p i`, `p j`, `p k`.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Metric Module

namespace Manifold

/-- The product `x (a₀ i + a₁ j + a₂ k)` of the quaternion `x = x₀ + x₁ i + x₂ j + x₃ k` with an
imaginary quaternion, in coordinates. -/
noncomputable def quatMul (x : EuclideanSpace ℝ (Fin 4)) (a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[-x 1 * a 0 - x 2 * a 1 - x 3 * a 2, x 0 * a 0 - x 3 * a 1 + x 2 * a 2,
    x 3 * a 0 + x 0 * a 1 - x 1 * a 2, -x 2 * a 0 + x 1 * a 1 + x 0 * a 2]

/-- The real part of the product `x (a₀ i + a₁ j + a₂ k)`. -/
theorem quatMul_apply_zero (x : EuclideanSpace ℝ (Fin 4)) (a : EuclideanSpace ℝ (Fin 3)) :
    quatMul x a 0 = -x 1 * a 0 - x 2 * a 1 - x 3 * a 2 := rfl

/-- The `i`-coordinate of the product `x (a₀ i + a₁ j + a₂ k)`. -/
theorem quatMul_apply_one (x : EuclideanSpace ℝ (Fin 4)) (a : EuclideanSpace ℝ (Fin 3)) :
    quatMul x a 1 = x 0 * a 0 - x 3 * a 1 + x 2 * a 2 := rfl

/-- The `j`-coordinate of the product `x (a₀ i + a₁ j + a₂ k)`. -/
theorem quatMul_apply_two (x : EuclideanSpace ℝ (Fin 4)) (a : EuclideanSpace ℝ (Fin 3)) :
    quatMul x a 2 = x 3 * a 0 + x 0 * a 1 - x 1 * a 2 := rfl

/-- The `k`-coordinate of the product `x (a₀ i + a₁ j + a₂ k)`. -/
theorem quatMul_apply_three (x : EuclideanSpace ℝ (Fin 4)) (a : EuclideanSpace ℝ (Fin 3)) :
    quatMul x a 3 = -x 2 * a 0 + x 1 * a 1 + x 0 * a 2 := rfl

/-- The product of a quaternion `x` with an imaginary quaternion is orthogonal to `x`. -/
theorem inner_quatMul_self (x : EuclideanSpace ℝ (Fin 4)) (a : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x (quatMul x a) = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, quatMul_apply_zero, quatMul_apply_one,
    quatMul_apply_two, quatMul_apply_three]
  ring

/-- Multiplication by a quaternion `x` multiplies scalar products of imaginary quaternions by
`‖x‖²`. -/
theorem inner_quatMul_quatMul (x : EuclideanSpace ℝ (Fin 4)) (a b : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (quatMul x a) (quatMul x b) = ‖x‖ ^ 2 * inner ℝ a b := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_three, quatMul_apply_zero,
    quatMul_apply_one, quatMul_apply_two, quatMul_apply_three]
  ring

/-- The product `x (a₀ i + a₁ j + a₂ k)` is continuous in `x` and `a` together. -/
theorem continuous_quatMul :
    Continuous fun q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 3) =>
      quatMul q.1 q.2 := by
  unfold quatMul
  fun_prop

/-- Multiplication of a fixed quaternion with imaginary quaternions, as a linear map. -/
noncomputable def quatMulₗ (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun := quatMul x
  map_add' a b := by
    ext i
    fin_cases i <;>
      simp [quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three] <;>
      ring
  map_smul' r a := by
    ext i
    fin_cases i <;>
      simp [quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three] <;>
      ring

/-- The product of a unit quaternion `p` with an imaginary quaternion is tangent to the
3-sphere at `p`: it lies in the image of the derivative of the inclusion of the sphere in `ℝ⁴`. -/
theorem quatMul_mem_range (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (a : EuclideanSpace ℝ (Fin 3)) :
    quatMulₗ (p : EuclideanSpace ℝ (Fin 4)) a ∈
      (mvfderiv (𝓡 3)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
          p).toLinearMap.range := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h := range_mvfderiv_subtypeVal (n := 3) p
  rw [h]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (inner_quatMul_self _ a)

/-- The derivative of the inclusion of the 3-sphere in `ℝ⁴` is injective at every point. -/
theorem injective_mvfderiv_coe_sphere_three (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Function.Injective
      (mvfderiv (𝓡 3)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
          p).toLinearMap := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  exact injective_mvfderiv_subtypeVal_sphere (n := 3) p

/-- The tangent vector of the 3-sphere at `p` whose image in `ℝ⁴` is `p (a₀ i + a₁ j + a₂ k)`,
as a linear map of `a`. -/
noncomputable def quatFrameMap (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] TangentSpace (𝓡 3) p :=
  (LinearEquiv.ofInjective _ (injective_mvfderiv_coe_sphere_three p)).symm.toLinearMap ∘ₗ
    (quatMulₗ (p : EuclideanSpace ℝ (Fin 4))).codRestrict _ (quatMul_mem_range p)

/-- The image in `ℝ⁴` of the tangent vector `Manifold.quatFrameMap p a` is the product
`p (a₀ i + a₁ j + a₂ k)`. -/
theorem mvfderiv_coe_quatFrameMap (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (a : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p
        (quatFrameMap p a) =
      quatMul (p : EuclideanSpace ℝ (Fin 4)) a := by
  have h := (LinearEquiv.ofInjective _ (injective_mvfderiv_coe_sphere_three p)).apply_symm_apply
    ((quatMulₗ (p : EuclideanSpace ℝ (Fin 4))).codRestrict _ (quatMul_mem_range p) a)
  exact congrArg Subtype.val h

/-- The linear map `Manifold.quatFrameMap p` is injective. -/
theorem injective_quatFrameMap (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Function.Injective (quatFrameMap p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h1 := mvfderiv_coe_quatFrameMap p a
  rw [ha, map_zero] at h1
  have h2 := inner_quatMul_quatMul (p : EuclideanSpace ℝ (Fin 4)) a a
  rw [← h1, inner_zero_left, norm_eq_of_mem_sphere p] at h2
  simpa using h2.symm

/-- The frame of the tangent space of the 3-sphere at `p` formed by `p i`, `p j`, `p k`. -/
noncomputable def quatFrame (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  LinearEquiv.ofInjectiveEndo (quatFrameMap p) (injective_quatFrameMap p)

/-- The image in `ℝ⁴` of the tangent vector `Manifold.quatFrame p a` is the product
`p (a₀ i + a₁ j + a₂ k)`: the three vectors of the quaternion frame at `p` are `p i`, `p j`
and `p k`. -/
theorem mvfderiv_coe_quatFrame (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (a : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p
        (quatFrame p a) =
      quatMul (p : EuclideanSpace ℝ (Fin 4)) a :=
  mvfderiv_coe_quatFrameMap p a

/-- The squares of the four coordinates of a point of the unit sphere of `ℝ⁴` add up to `1`. -/
theorem sum_sq_of_mem_sphere_fin_four (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
      (p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 4))
  rw [norm_eq_of_mem_sphere p] at h
  simp [Fin.sum_univ_four] at h
  linarith

/-- The quaternion frame is positively oriented at every point, for the standard orientation
of the 3-sphere: the determinant of `(p, p i, p j, p k)` is `‖p‖⁴ = 1`. -/
theorem quatFrame_orientation (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (quatFrame p)
      ((Manifold.Orientation.euclidean 3).toFun 0) = (Manifold.sphereOrientation 3).toFun p := by
  have h := (Manifold.map_basisFun_orientation_eq_sphereOrientation_iff 3 p (quatFrame p)
    rfl).2 ?_
  · rw [finCongr_refl, _root_.Orientation.reindex_refl] at h
    exact h
  · have hcons : (Fin.cons (p : EuclideanSpace ℝ (Fin 4)) (fun j : Fin 3 =>
          mvfderiv (𝓡 3)
              (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p
            (quatFrame p (EuclideanSpace.single j (1 : ℝ)))) :
          Fin 4 → EuclideanSpace ℝ (Fin 4)) =
        ![(p : EuclideanSpace ℝ (Fin 4)),
          quatMul (p : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1),
          quatMul (p : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 1 1),
          quatMul (p : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 2 1)] := by
      ext j : 1
      fin_cases j
      · rfl
      · exact mvfderiv_coe_quatFrame p _
      · exact mvfderiv_coe_quatFrame p _
      · exact mvfderiv_coe_quatFrame p _
    rw [hcons, Manifold3.det_basisFun_fin_four]
    simp [quatMul_apply_zero, quatMul_apply_one, quatMul_apply_two, quatMul_apply_three]
    have h1 := sum_sq_of_mem_sphere_fin_four p
    refine lt_of_lt_of_eq (?_ : (0 : ℝ) < ((p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
      (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 + (p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
      (p : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) ^ 2) (by ring)
    rw [h1]
    norm_num

/-- The quaternion frame is continuous as a map from `S³ × ℝ³` to the tangent bundle of the
3-sphere. -/
theorem continuous_quatFrame :
    Continuous fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1, quatFrame q.1 q.2⟩ :
        TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  rw [continuous_iff_continuousAt]
  rintro ⟨p₀, a₀⟩
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuous_fst.continuousAt, ?_⟩
  set e := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) p₀ with he
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
    (ne_zero_of_mem_unit_sphere (-p₀))).repr
  let g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) := fun x =>
    U (stereoToFun ((-p₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) x)
  let Ω : Set (EuclideanSpace ℝ (Fin 4)) :=
    {x | innerSL ℝ
      ((-p₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) x ≠ 1}
  have hΩ : IsOpen Ω := isOpen_ne_fun (by fun_prop) continuous_const
  have hg : ContDiffOn ℝ ∞ g Ω :=
    U.toContinuousLinearEquiv.contDiff.comp_contDiffOn contDiffOn_stereoToFun
  have hchart : ⇑(extChartAt (𝓡 3) p₀) = g ∘
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) := by
    funext q
    rfl
  have hsrc : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, q ∈
      (chartAt (EuclideanSpace ℝ (Fin 3)) p₀).source →
      (q : EuclideanSpace ℝ (Fin 4)) ∈ Ω := by
    intro q hq
    have hq' : q ≠ -p₀ := by
      have h1 : (chartAt (EuclideanSpace ℝ (Fin 3)) p₀).source = {-p₀}ᶜ :=
        stereographic'_source (-p₀)
      rw [h1] at hq
      exact hq
    intro h
    apply hq'
    have h2 : inner ℝ ((-p₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))
        (q : EuclideanSpace ℝ (Fin 4)) = 1 := h
    rw [inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)] at h2
    exact (Subtype.ext h2).symm
  have key : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, q ∈
      (chartAt (EuclideanSpace ℝ (Fin 3)) p₀).source →
      ∀ a : EuclideanSpace ℝ (Fin 3),
      (e (⟨q, quatFrame q a⟩ : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).2 =
        fderiv ℝ g (q : EuclideanSpace ℝ (Fin 4)) (quatMul (q : EuclideanSpace ℝ (Fin 4)) a) := by
    intro q hq a
    have h1 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 3) hq
    have hb : q ∈ e.baseSet := hq
    have h2 : (e (⟨q, quatFrame q a⟩ : TangentBundle (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).2 =
        e.continuousLinearMapAt ℝ q (quatFrame q a) := by
      rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hb]
    rw [h2, h1, hchart]
    have hgd : DifferentiableAt ℝ g (q : EuclideanSpace ℝ (Fin 4)) :=
      (hg.contDiffAt (hΩ.mem_nhds (hsrc q hq))).differentiableAt (by simp)
    have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) q :=
      (contMDiff_coe_sphere q).mdifferentiableAt one_ne_zero
    rw [mfderiv_comp q hgd.mdifferentiableAt hι, mfderiv_eq_fderiv]
    have h3 := mvfderiv_coe_quatFrame q a
    exact congrArg (fderiv ℝ g (q : EuclideanSpace ℝ (Fin 4))) h3
  have hev : ∀ᶠ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 3)
      in 𝓝 (p₀, a₀),
      q.1 ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p₀).source :=
    continuous_fst.continuousAt.eventually
      ((chartAt (EuclideanSpace ℝ (Fin 3)) p₀).open_source.mem_nhds (mem_chart_source _ p₀))
  have hfd : ContinuousOn (fderiv ℝ g) Ω := hg.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have hc1 : ContinuousAt
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 3) =>
      fderiv ℝ g (q.1 : EuclideanSpace ℝ (Fin 4))) (p₀, a₀) :=
    ContinuousAt.comp
        (f := fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 3) =>
        (q.1 : EuclideanSpace ℝ (Fin 4)))
      (hfd.continuousAt (hΩ.mem_nhds (hsrc p₀ (mem_chart_source _ p₀))))
      (continuous_subtype_val.comp continuous_fst).continuousAt
  have hc2 : ContinuousAt
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 3) =>
      quatMul (q.1 : EuclideanSpace ℝ (Fin 4)) q.2) (p₀, a₀) :=
    (continuous_quatMul.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).continuousAt
  refine (hc1.clm_apply hc2).congr ?_
  filter_upwards [hev] with q hq
  exact (key q.1 hq q.2).symm

/-- The coordinates of a tangent vector of the 3-sphere in the quaternion frame are the scalar
products, in `ℝ⁴`, of its image with the images `p i`, `p j`, `p k` of the frame vectors. -/
theorem quatFrame_symm_apply (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (w : TangentSpace (𝓡 3) p) (i : Fin 3) :
    (quatFrame p).symm w i =
      inner ℝ (mvfderiv (𝓡 3)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p w)
        (quatMul (p : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single i 1)) := by
  have hw : w = quatFrame p ((quatFrame p).symm w) := ((quatFrame p).apply_symm_apply w).symm
  conv_rhs => rw [hw]
  rw [mvfderiv_coe_quatFrame, inner_quatMul_quatMul, norm_eq_of_mem_sphere p]
  simp [EuclideanSpace.inner_single_right]

/-- The quaternion frame `p ↦ (p i, p j, p k)` is a framing of the 3-sphere for its standard
orientation. -/
theorem isFraming_quatFrame : IsFraming (sphereOrientation 3) quatFrame :=
  ⟨continuous_quatFrame, quatFrame_orientation⟩

end Manifold
