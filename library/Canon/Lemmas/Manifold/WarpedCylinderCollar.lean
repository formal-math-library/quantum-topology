import Canon.Lemmas.Manifold.FlatTorusAngle
import Canon.Lemmas.Manifold.IntervalOverPoint
import Canon.Lemmas.Manifold.PlaneToHalfCylinder
import Canon.Lemmas.Manifold.WarpedCylinderCore

/-!
# The warped cylinder over the circle has no product collar

On the cylinder `ℝ / ℤ × [0, 1]` the warped metric `(1 + t)² g + dt²` is smooth and restricts
to the metric `g` of the circle on the end `t = 0`, but no neighbourhood of that end is a
product: no map of `ℝ / ℤ × [0, ∞)` into the cylinder that starts at the inclusion of the end
pulls the warped metric back to the product metric `g + dt²` on a collar
(`Manifold.FlatTorus.not_exists_collar_warped`).

The proof reads such a map near the base point of the end in the coordinates `(θ, t)` of the
plane at the source (`Manifold.FlatTorus.planeToHalfCylinder`) and in the angle of the circle
(`Manifold.FlatTorus.angleCoord`) and the height at the target; the pair of functions so
obtained is excluded by `Manifold.FlatTorus.not_exists_warped_chart`.
-/

open Set Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FlatTorus

section Coordinates

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] {f : N → FlatTorus 1 × Icc (0 : ℝ) 1} {p : N}

/-- The angle of a differentiable map into the cylinder over the circle is differentiable where
the map takes values over the domain of the chart at the base point. -/
theorem mdifferentiableAt_angleCoord_comp (hf : MDifferentiableAt J ((𝓡 1).prod (𝓡∂ 1)) f p)
    (hp : (f p).1 ∈ (extChartAt (𝓡 1) (proj (0 : EuclideanSpace ℝ (Fin 1)))).source) :
    MDifferentiableAt J 𝓘(ℝ, ℝ) (fun q => angleCoord (f q).1) p :=
  (mdifferentiableAt_angleCoord hp).comp p (mdifferentiableAt_fst.comp p hf)

/-- The rate of the angle of a map into the cylinder over the circle along a tangent vector is
the coordinate of the horizontal part of the image of that vector. -/
theorem mfderiv_angleCoord_comp (hf : MDifferentiableAt J ((𝓡 1).prod (𝓡∂ 1)) f p)
    (hp : (f p).1 ∈ (extChartAt (𝓡 1) (proj (0 : EuclideanSpace ℝ (Fin 1)))).source)
    (v : TangentSpace J p) :
    mfderiv J 𝓘(ℝ, ℝ) (fun q => angleCoord (f q).1) p v =
      (mfderiv J ((𝓡 1).prod (𝓡∂ 1)) f p v).1 0 := by
  have h2 : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡 1)
      (Prod.fst : FlatTorus 1 × Icc (0 : ℝ) 1 → FlatTorus 1) (f p) := mdifferentiableAt_fst
  have e : (fun q => angleCoord (f q).1) = angleCoord ∘ (Prod.fst ∘ f) := rfl
  rw [e, mfderiv_comp p (mdifferentiableAt_angleCoord hp) (h2.comp p hf), mfderiv_comp p h2 hf,
    mfderiv_fst]
  exact mfderiv_angleCoord hp _

/-- Below the top end, the rate of the height of a map into the cylinder along a tangent vector
is the coordinate of the vertical part of the image of that vector. -/
theorem mfderiv_height_comp (hf : MDifferentiableAt J ((𝓡 1).prod (𝓡∂ 1)) f p)
    (hp : ((f p).2 : ℝ) < 1) (v : TangentSpace J p) :
    mfderiv J 𝓘(ℝ, ℝ) (fun q => ((f q).2 : ℝ)) p v =
      (mfderiv J ((𝓡 1).prod (𝓡∂ 1)) f p v).2 0 := by
  have h1 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (f p).2 :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : FlatTorus 1 × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (f p) := mdifferentiableAt_snd
  have e : (fun q => ((f q).2 : ℝ)) = Subtype.val ∘ (Prod.snd ∘ f) := rfl
  rw [e, mfderiv_comp p h1 (h2.comp p hf), mfderiv_comp p h2 hf, mfderiv_snd]
  refine (IntervalOverPoint.mfderiv_subtypeVal (f p).2
    (mfderiv J ((𝓡 1).prod (𝓡∂ 1)) f p v).2).trans ?_
  rw [IntervalOverPoint.chartSign, if_pos hp, one_mul]

end Coordinates

/-- The parametrisation of the half cylinder over the circle by the plane is continuous. -/
theorem continuous_planeToHalfCylinder : Continuous planeToHalfCylinder := by
  unfold planeToHalfCylinder
  refine (continuous_proj.comp ?_).prodMk (continuous_halfLineMk.comp continuous_snd)
  have h : (fun x : ℝ × ℝ => (EuclideanSpace.single (0 : Fin 1) x.1 : EuclideanSpace ℝ (Fin 1))) =
      fun x : ℝ × ℝ => x.1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    funext x
    ext i
    rw [Subsingleton.elim i 0]
    simp
  rw [h]
  fun_prop

/-- The parametrisation sends the points `(θ, 0)` of the plane to the end of the half
cylinder. -/
theorem planeToHalfCylinder_zero (θ : ℝ) :
    planeToHalfCylinder (θ, 0) = (proj (EuclideanSpace.single 0 θ), 0) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (EuclideanSpace.single (0 : Fin 1) (max (0 : ℝ) 0) : EuclideanSpace ℝ (Fin 1)) = 0
  ext i
  simp

/-- The inner product of two vectors of the line is the product of their coordinates. -/
theorem inner_eq_coord_mul (x y : EuclideanSpace ℝ (Fin 1)) : inner ℝ x y = x 0 * y 0 := by
  simp [PiLp.inner_apply, mul_comm]

/-- The warped cylinder over the circle has no product collar at its end `t = 0`: no map `c₀` of
`ℝ / ℤ × [0, ∞)` into the cylinder with `c₀ (y, 0) = (y, 0)` is smooth on a collar
`ℝ / ℤ × [0, ε)` and pulls the warped metric `(1 + t)² g + dt²` back to the product metric
`g + dt²` there. -/
theorem not_exists_collar_warped :
    ¬ ∃ ε : ℝ, 0 < ε ∧
      ∃ c₀ : FlatTorus 1 × EuclideanHalfSpace 1 → FlatTorus 1 × Icc (0 : ℝ) 1,
        (∀ y, c₀ (y, 0) = (y, ⊥)) ∧
        ∀ p : FlatTorus 1 × EuclideanHalfSpace 1, p.2.1 0 < ε →
          ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ c₀ p ∧
            ∀ v w : TangentSpace ((𝓡 1).prod (𝓡∂ 1)) p,
              (1 + ((c₀ p).2 : ℝ)) ^ 2 *
                  inner ℝ (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) c₀ p v).1
                    (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) c₀ p w).1 +
                inner ℝ (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) c₀ p v).2
                  (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) c₀ p w).2 =
                inner ℝ v.1 w.1 + inner ℝ v.2 w.2 := by
  rintro ⟨ε, hε, c₀, h0, h⟩
  -- the open set of the cylinder on which the angle and the height are coordinates
  have hQ0 : planeToHalfCylinder (0, 0) = (proj (0 : EuclideanSpace ℝ (Fin 1)), 0) := by
    rw [planeToHalfCylinder_zero]
    refine congrArg (fun z : EuclideanSpace ℝ (Fin 1) => (proj z, (0 : EuclideanHalfSpace 1))) ?_
    ext i
    simp
  set U : Set (FlatTorus 1 × Icc (0 : ℝ) 1) :=
    {x | x.1 ∈ (extChartAt (𝓡 1) (proj (0 : EuclideanSpace ℝ (Fin 1)))).source ∧ (x.2 : ℝ) < 1}
  have hUo : IsOpen U :=
    ((isOpen_extChartAt_source (I := 𝓡 1) (proj (0 : EuclideanSpace ℝ (Fin 1)))).preimage
      continuous_fst).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hc0 : ContinuousAt c₀ (planeToHalfCylinder (0, 0)) := by
    refine (h _ ?_).1.continuousAt
    rw [hQ0]
    exact hε
  have hmem : c₀ (planeToHalfCylinder (0, 0)) ∈ U := by
    rw [hQ0, h0]
    exact ⟨mem_extChartAt_source _, by simp⟩
  -- a box `[-r/2, r/2] × [0, r/2)` of the plane that the map sends into that open set
  have hev : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, 0), c₀ (planeToHalfCylinder x) ∈ U ∧ x.2 < ε ∧
      angleCoord (proj (EuclideanSpace.single 0 x.1)) = x.1 := by
    have h1 : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, 0), c₀ (planeToHalfCylinder x) ∈ U :=
      (hc0.comp continuous_planeToHalfCylinder.continuousAt).eventually (hUo.mem_nhds hmem)
    have h2 : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, 0), x.2 < ε :=
      (continuous_snd.tendsto _).eventually (gt_mem_nhds hε)
    have h3 : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, 0), angleCoord (proj (EuclideanSpace.single 0 x.1)) = x.1 :=
      (continuous_fst.tendsto ((0 : ℝ), (0 : ℝ))).eventually eventually_angleCoord_proj
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3 using ⟨hx1, hx2, hx3⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hab : -(r / 2) < r / 2 := by linarith
  have hδ : 0 < r / 2 := by linarith
  set B : Set (ℝ × ℝ) := Icc (-(r / 2)) (r / 2) ×ˢ Ico (0 : ℝ) (r / 2)
  have hbox : ∀ x ∈ B, c₀ (planeToHalfCylinder x) ∈ U ∧ x.2 < ε ∧
      angleCoord (proj (EuclideanSpace.single 0 x.1)) = x.1 := by
    rintro ⟨θ, t⟩ ⟨hθ, ht⟩
    refine hball _ ?_
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      max_lt_iff, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hθ.1], by linarith [hθ.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩
  have hbox0 : ∀ θ ∈ Icc (-(r / 2)) (r / 2), ((θ, 0) : ℝ × ℝ) ∈ B := fun θ hθ =>
    ⟨hθ, le_rfl, hδ⟩
  have hcollar : ∀ x ∈ B, (planeToHalfCylinder x).2.1 0 < ε := by
    intro x hx
    change halfLineCoord (halfLineMk x.2) < ε
    rw [halfLineCoord_mk_of_nonneg hx.2.1]
    exact (hbox x hx).2.1
  -- the angle and the height of the map, and their derivatives in the coordinates of the plane
  set gα : FlatTorus 1 × EuclideanHalfSpace 1 → ℝ := fun q => angleCoord (c₀ q).1 with hgα
  set gH : FlatTorus 1 × EuclideanHalfSpace 1 → ℝ := fun q => ((c₀ q).2 : ℝ) with hgH
  set α' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun x =>
    (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) gα (planeToHalfCylinder x)).comp
      planeToHalfCylinderDeriv
  set H' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun x =>
    (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) gH (planeToHalfCylinder x)).comp
      planeToHalfCylinderDeriv
  have hdiff : ∀ x ∈ B,
      MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) c₀ (planeToHalfCylinder x) :=
    fun x hx => (h _ (hcollar x hx)).1.mdifferentiableAt (by simp)
  have hα'_apply : ∀ x ∈ B, ∀ u : ℝ × ℝ,
      α' x u = (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) c₀ (planeToHalfCylinder x)
        (planeToHalfCylinderDeriv u)).1 0 := fun x hx u =>
    mfderiv_angleCoord_comp (hdiff x hx) (hbox x hx).1.1 _
  have hH'_apply : ∀ x ∈ B, ∀ u : ℝ × ℝ,
      H' x u = (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) c₀ (planeToHalfCylinder x)
        (planeToHalfCylinderDeriv u)).2 0 := fun x hx u =>
    mfderiv_height_comp (hdiff x hx) (hbox x hx).1.2 _
  have hsub : Icc (-(r / 2)) (r / 2) ×ˢ Ici (0 : ℝ) ⊆ univ ×ˢ Ici (0 : ℝ) :=
    prod_mono (subset_univ _) subset_rfl
  have hα : ∀ x ∈ B, HasFDerivWithinAt (gα ∘ planeToHalfCylinder) (α' x)
      (Icc (-(r / 2)) (r / 2) ×ˢ Ici (0 : ℝ)) x := fun x hx =>
    (hasFDerivWithinAt_comp_planeToHalfCylinder hx.2.1
      (mdifferentiableAt_angleCoord_comp (hdiff x hx) (hbox x hx).1.1).hasMFDerivAt).mono hsub
  have hgHsmooth : ∀ x ∈ (univ : Set ℝ) ×ˢ Ico (0 : ℝ) ε,
      ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) 1 gH (planeToHalfCylinder x) := by
    intro x hx
    have hx' : (planeToHalfCylinder x).2.1 0 < ε := by
      change halfLineCoord (halfLineMk x.2) < ε
      rw [halfLineCoord_mk_of_nonneg hx.2.1]
      exact hx.2.2
    exact ((contMDiff_subtypeVal_Icc (n := ∞) _).comp _
      (contMDiffAt_snd.comp _ (h _ hx').1)).of_le (by simp)
  have hBsub : B ⊆ (univ : Set ℝ) ×ˢ Ico (0 : ℝ) ε := fun x hx =>
    ⟨mem_univ _, hx.2.1, (hbox x hx).2.1⟩
  have hH : ∀ x ∈ B, HasFDerivWithinAt (gH ∘ planeToHalfCylinder) (H' x)
      (Icc (-(r / 2)) (r / 2) ×ˢ Ici (0 : ℝ)) x := fun x hx =>
    (hasFDerivWithinAt_comp_planeToHalfCylinder hx.2.1
      ((hgHsmooth x (hBsub hx)).mdifferentiableAt one_ne_zero).hasMFDerivAt).mono hsub
  have hHt : ContinuousOn (fun x => H' x (0, 1)) B :=
    (continuousOn_mfderiv_comp_planeToHalfCylinder hgHsmooth (0, 1)).mono hBsub
  -- the three pullback laws in coordinates
  have hlaw : ∀ x ∈ B, ∀ u u' : ℝ × ℝ,
      (1 + gH (planeToHalfCylinder x)) ^ 2 * (α' x u * α' x u') + H' x u * H' x u' =
        u.1 * u'.1 + u.2 * u'.2 := by
    intro x hx u u'
    have e := (h _ (hcollar x hx)).2 (planeToHalfCylinderDeriv u) (planeToHalfCylinderDeriv u')
    rw [inner_eq_coord_mul, inner_eq_coord_mul, inner_eq_coord_mul, inner_eq_coord_mul,
      ← hα'_apply x hx u, ← hα'_apply x hx u', ← hH'_apply x hx u, ← hH'_apply x hx u'] at e
    rw [e]
    obtain ⟨u1, u2⟩ := u
    obtain ⟨u1', u2'⟩ := u'
    rw [planeToHalfCylinderDeriv_apply, planeToHalfCylinderDeriv_apply]
    simp
  refine not_exists_warped_chart (α := gα ∘ planeToHalfCylinder) (H := gH ∘ planeToHalfCylinder)
    hab hδ hα hH hHt ?_ ?_ ?_ ?_ ?_ ?_
  · intro θ hθ
    rw [Function.comp_apply, hgα, planeToHalfCylinder_zero]
    change angleCoord (c₀ (proj (EuclideanSpace.single 0 θ), 0)).1 = θ
    rw [h0]
    exact (hbox _ (hbox0 θ hθ)).2.2
  · intro θ hθ
    rw [Function.comp_apply, hgH, planeToHalfCylinder_zero]
    change ((c₀ (proj (EuclideanSpace.single 0 θ), 0)).2 : ℝ) = 0
    rw [h0]
    rfl
  · intro x _
    exact (c₀ (planeToHalfCylinder x)).2.2.1
  · intro x hx
    have e := hlaw x hx (1, 0) (1, 0)
    simp only [mul_one, mul_zero, add_zero] at e
    simp only [Function.comp_apply]
    linear_combination e
  · intro x hx
    have e := hlaw x hx (1, 0) (0, 1)
    simp only [mul_one, mul_zero, add_zero] at e
    exact e
  · intro x hx
    have e := hlaw x hx (0, 1) (0, 1)
    simp only [mul_one, mul_zero, zero_add] at e
    simp only [Function.comp_apply]
    linear_combination e

end Manifold.FlatTorus
