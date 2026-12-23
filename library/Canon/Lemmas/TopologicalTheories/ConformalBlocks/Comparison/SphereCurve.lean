/-
The standard marked spheres as pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.EquatorChart
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.OnePointSphere

/-!
# The standard spheres as curves

On the round sphere, read as the Riemann sphere, the stereographic coordinate centred at a point
of the equator, turned by a right angle so that north is the positive real direction, is a
holomorphic coordinate: in the coordinate `z` of a pole it is `±(1 - u) / (1 + u)`, where `u` is a
turn of `z`.  These coordinates at the standard points make the standard sphere a pointed curve.

## Main definitions and results

* `BordismB.MarkedSurface.sphereCoord`: the coordinate;
  `BordismB.MarkedSurface.sphereCoord_mem_maximalAtlas`: it is holomorphic.
* `BordismB.MarkedSurface.sphereCoord_equatorTurn`: turns about the centre multiply it.
* `FarTopology.ConformalBlocks.standardCurve`: the standard sphere as a pointed curve.
-/

open Set Filter Metric BordismB FarTopology FarTopology.RoundSphere
open scoped Manifold ContDiff Topology RealInnerProductSpace

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ RoundSphere.chartedSpace

noncomputable section

namespace BordismB.MarkedSurface

open Surface.CircleDomain (planeEquiv)

/-- **The coordinate centred at the point of the equator at the angle `α`**, with north
positive. -/
def sphereCoord (α : ℝ) :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ where
  toFun p := -Complex.I * equatorCoord α p
  invFun z := equatorChart α (Complex.I * z)
  source := {p | ⟪Surface.equatorPoint α, (p : EuclideanSpace ℝ (Fin 3))⟫ ≠ -1}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' z _ := inner_chartVec_ne α _
  left_inv' p hp := Subtype.ext <| by
    show chartVec α (Complex.I * (-Complex.I * equatorCoord α p.1)) = p.1
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul,
      chartVec_equatorCoord (mem_sphere_zero_iff_norm.1 p.2) hp]
  right_inv' z _ := by
    show -Complex.I * equatorCoord α (chartVec α (Complex.I * z)) = z
    rw [equatorCoord_chartVec, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  open_source := isOpen_ne.preimage (by fun_prop)
  open_target := isOpen_univ
  continuousOn_toFun := fun p hp => (continuousAt_const.mul
    ((contDiffAt_equatorCoord hp).continuousAt.comp continuous_subtype_val.continuousAt)
      ).continuousWithinAt
  continuousOn_invFun := ((contMDiff_equatorChart α).continuous.comp
    (continuous_const.mul continuous_id)).continuousOn

/-- The values of the coordinate. -/
theorem sphereCoord_apply (α : ℝ) (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereCoord α p = -Complex.I * equatorCoord α p :=
  rfl

/-- The domain of the coordinate misses the antipode of the centre. -/
theorem mem_sphereCoord_source {α : ℝ} {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    p ∈ (sphereCoord α).source ↔
      ⟪Surface.equatorPoint α, (p : EuclideanSpace ℝ (Fin 3))⟫ ≠ -1 :=
  Iff.rfl

/-- The turned pole coordinate which enters the change to the coordinate at the equator. -/
def poleTurn (α : ℝ) (σ : Sign) (z : ℂ) : ℂ :=
  z * ((Real.cos α : ℂ) - ((σ : ℝ) : ℂ) * (Real.sin α : ℂ) * Complex.I)

/-- Where the point with the coordinate `z` is in the domain the denominator does not vanish. -/
theorem one_add_poleTurn_ne_zero {α : ℝ} {σ : Sign} {z : ℂ}
    (h : poleInverse σ z ∈ (sphereCoord α).source) : 1 + poleTurn α σ z ≠ 0 := by
  intro h0
  refine h ?_
  obtain ⟨x, y⟩ := z
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp [poleTurn, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re] at hre him
  have hσ := σ.mul_self
  have hsc := Real.sin_sq_add_cos_sq α
  have hn : x * x + y * y = 1 := by
    linear_combination ((x * Real.cos α + y * ((σ : ℝ) * Real.sin α)) - 1) * hre +
      (x * (-((σ : ℝ) * Real.sin α)) + y * Real.cos α) * him - (x * x + y * y) * hsc -
      (x * x + y * y) * (Real.sin α) ^ 2 * hσ
  rw [← Surface.equatorFrame_zero]
  simp [poleInverse, polePoint, Surface.equatorFrame_apply, Complex.normSq_mk, hn]
  linear_combination hre

/-- The coordinate in three-space. -/
theorem equatorCoord_apply (α : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    equatorCoord α p = ⟨(-Real.sin α * p 1 + Real.cos α * p 2) /
        (1 + (Real.cos α * p 1 + Real.sin α * p 2)),
      p 0 / (1 + (Real.cos α * p 1 + Real.sin α * p 2))⟩ := by
  rw [equatorCoord, ContinuousLinearEquiv.symm_apply_eq]
  ext i
  fin_cases i <;>
    simp [StereoSphere.unproj, chartIso_symm_apply, Surface.CircleDomain.planeEquiv_zero,
      planeEquiv_one]

/-- **The change from the coordinate of a pole.** -/
theorem sphereCoord_poleInverse {α : ℝ} {σ : Sign} {z : ℂ}
    (h : poleInverse σ z ∈ (sphereCoord α).source) :
    sphereCoord α (poleInverse σ z) =
      ((σ : ℝ) : ℂ) * (1 - poleTurn α σ z) / (1 + poleTurn α σ z) := by
  rw [eq_div_iff (one_add_poleTurn_ne_zero h)]
  obtain ⟨x, y⟩ := z
  set D := 1 + (x * x + y * y) + 2 * (Real.cos α * x + Real.sin α * ((σ : ℝ) * y)) with hD
  have hN : (0 : ℝ) < 1 + (x * x + y * y) := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
  have hd : D ≠ 0 := by
    intro h0
    refine h ?_
    rw [← Surface.equatorFrame_zero]
    simp [poleInverse, polePoint, Surface.equatorFrame_apply, Complex.normSq_mk]
    field_simp
    linear_combination h0
  have hv : sphereCoord α (poleInverse σ ⟨x, y⟩) = ⟨(σ : ℝ) * (1 - (x * x + y * y)) / D,
      -(2 * (Real.cos α * ((σ : ℝ) * y) - Real.sin α * x)) / D⟩ := by
    have hd' : 1 + (Real.cos α * ((1 + (x * x + y * y))⁻¹ * (2 * x)) +
        Real.sin α * ((1 + (x * x + y * y))⁻¹ * (2 * (σ : ℝ) * y))) =
          D / (1 + (x * x + y * y)) := by
      rw [hD]; field_simp
    rw [sphereCoord_apply, equatorCoord_apply]
    apply Complex.ext
    · simp [poleInverse, polePoint, Complex.normSq_mk, Complex.mul_re, hd']
      field_simp
    · simp [poleInverse, polePoint, Complex.normSq_mk, Complex.mul_im, hd']
      field_simp
      ring
  rw [hv]
  have hσ := σ.mul_self
  have hsc := Real.sin_sq_add_cos_sq α
  apply Complex.ext <;>
    simp [poleTurn, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re] <;>
    field_simp
  · rw [hD]
    linear_combination 2 * (σ : ℝ) * (x * x + y * y) * hsc +
      (2 * (σ : ℝ) * (x * x + y * y) * Real.sin α ^ 2 +
        2 * x * Real.sin α * (y * Real.cos α - (σ : ℝ) * x * Real.sin α)) * hσ
  · rw [hD]
    linear_combination -2 * x * Real.sin α *
      (1 + (x * Real.cos α + (σ : ℝ) * y * Real.sin α)) * hσ

/-- The inverse change. -/
theorem poleCoordinate_sphereCoord_symm {α : ℝ} {σ : Sign} {W : ℂ}
    (h : (sphereCoord α).symm W ∈ (poleChart σ).source) :
    (1 + ((σ : ℝ) : ℂ) * W) ≠ 0 ∧ poleCoordinate σ ((sphereCoord α).symm W) =
      (1 - ((σ : ℝ) : ℂ) * W) / (1 + ((σ : ℝ) : ℂ) * W) *
        ((Real.cos α : ℂ) + ((σ : ℝ) : ℂ) * (Real.sin α : ℂ) * Complex.I) := by
  set z := poleCoordinate σ ((sphereCoord α).symm W) with hz
  have hp : poleInverse σ z = (sphereCoord α).symm W := poleInverse_poleCoordinate σ h
  have hm : poleInverse σ z ∈ (sphereCoord α).source :=
    hp ▸ (sphereCoord α).map_target (mem_univ W)
  have hW : W = ((σ : ℝ) : ℂ) * (1 - poleTurn α σ z) / (1 + poleTurn α σ z) := by
    rw [← sphereCoord_poleInverse hm, hp, (sphereCoord α).right_inv (mem_univ W)]
  have hu := one_add_poleTurn_ne_zero hm
  have hσ : (((σ : ℝ) : ℂ)) * ((σ : ℝ) : ℂ) = 1 := by exact_mod_cast σ.mul_self
  have hsW : ((σ : ℝ) : ℂ) * W = (1 - poleTurn α σ z) / (1 + poleTurn α σ z) := by
    rw [hW, mul_div_assoc', ← mul_assoc, hσ, one_mul]
  have h2 : 1 + ((σ : ℝ) : ℂ) * W = 2 / (1 + poleTurn α σ z) := by
    rw [hsW]; field_simp; ring
  refine ⟨h2 ▸ div_ne_zero two_ne_zero hu, ?_⟩
  have hu' : (1 - ((σ : ℝ) : ℂ) * W) / (1 + ((σ : ℝ) : ℂ) * W) = poleTurn α σ z := by
    rw [h2, hsW]; field_simp; ring
  rw [hu', poleTurn, mul_assoc]
  have hsc : (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq α
  have hone : ((Real.cos α : ℂ) - ((σ : ℝ) : ℂ) * (Real.sin α : ℂ) * Complex.I) *
      ((Real.cos α : ℂ) + ((σ : ℝ) : ℂ) * (Real.sin α : ℂ) * Complex.I) = 1 := by
    linear_combination hsc + (Real.sin α : ℂ) ^ 2 * hσ -
      (((σ : ℝ) : ℂ)) ^ 2 * (Real.sin α : ℂ) ^ 2 * Complex.I_sq
  rw [hone, mul_one]

/-- **The coordinate is holomorphic on the Riemann sphere.** -/
theorem sphereCoord_mem_maximalAtlas (α : ℝ) :
    sphereCoord α ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := RoundSphere.isManifold
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · intro p hp
    obtain ⟨σ, hσ⟩ : ∃ σ, p ∈ (poleChart σ).source := by
      obtain ⟨σ, hσ⟩ := chart_mem_atlas ℂ p
      exact ⟨σ, hσ ▸ mem_chart_source ℂ p⟩
    have hm : poleInverse σ (poleCoordinate σ p) ∈ (sphereCoord α).source := by
      rwa [poleInverse_poleCoordinate σ hσ]
    have hF : ContDiffAt ℂ ω (fun z => ((σ : ℝ) : ℂ) * (1 - poleTurn α σ z) /
        (1 + poleTurn α σ z)) (poleCoordinate σ p) := by
      have ht : ContDiff ℂ ω (poleTurn α σ) := contDiff_id.mul contDiff_const
      exact (contDiffAt_const.mul (contDiffAt_const.sub ht.contDiffAt)).div
        (contDiffAt_const.add ht.contDiffAt) (one_add_poleTurn_ne_zero hm)
    refine (((hF.contMDiffAt).comp p ((contMDiffOn_of_mem_maximalAtlas
      (poleChart_mem_maximalAtlas σ)).contMDiffAt
        ((poleChart σ).open_source.mem_nhds hσ))).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(poleChart σ).open_source.mem_nhds hσ,
      (sphereCoord α).open_source.mem_nhds hp] with q hq hq'
    rw [Function.comp_apply, poleChart_apply]
    conv_lhs => rw [← poleInverse_poleCoordinate σ hq]
    exact sphereCoord_poleInverse (by rwa [poleInverse_poleCoordinate σ hq])
  · intro W hW
    obtain ⟨σ, hσ⟩ : ∃ σ, (sphereCoord α).symm W ∈ (poleChart σ).source := by
      obtain ⟨σ, hσ⟩ := chart_mem_atlas ℂ ((sphereCoord α).symm W)
      exact ⟨σ, hσ ▸ mem_chart_source ℂ _⟩
    have hG : ContDiffAt ℂ ω (fun z => (1 - ((σ : ℝ) : ℂ) * z) / (1 + ((σ : ℝ) : ℂ) * z) *
        ((Real.cos α : ℂ) + ((σ : ℝ) : ℂ) * (Real.sin α : ℂ) * Complex.I)) W :=
      ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).div
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
          (poleCoordinate_sphereCoord_symm hσ).1).mul contDiffAt_const
    refine (((contMDiffOn_symm_of_mem_maximalAtlas (poleChart_mem_maximalAtlas σ)).contMDiffAt
      ((poleChart σ).open_target.mem_nhds (mem_univ _))).comp W hG.contMDiffAt
        |>.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [((sphereCoord α).symm.continuousAt hW).preimage_mem_nhds
      ((poleChart σ).open_source.mem_nhds hσ)] with V hV
    rw [Function.comp_apply, ← (poleCoordinate_sphereCoord_symm hV).2]
    exact (poleInverse_poleCoordinate σ hV).symm

/-- **A turn about the centre multiplies the coordinate** by the unit number of its angle. -/
theorem sphereCoord_equatorTurn {α : ℝ} {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p ∈ (sphereCoord α).source) :
    sphereCoord α (Manifold.sphereEquatorTurn α θ hθ p) =
      Complex.exp ((θ ⟪Surface.equatorPoint α, (p : EuclideanSpace ℝ (Fin 3))⟫ : ℝ) * Complex.I) *
        sphereCoord α p := by
  rw [sphereCoord_apply, sphereCoord_apply, Manifold.sphereEquatorTurn_val]
  have hv := chartVec_equatorCoord (α := α) (mem_sphere_zero_iff_norm.1 p.2) hp
  conv_lhs => rw [← hv]
  rw [equatorTurn_equatorChart, equatorCoord_chartVec, hv]
  ring

/-- The coordinate takes the north vector at its centre to a positive number. -/
theorem exists_mfderiv_sphereCoord {n : ℕ} (j : Fin n) :
    ∃ r : ℝ, 0 < r ∧ (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (sphereCoord (standardAngle n j))
      (standardPoint n j) (standardVector n j) : ℂ) = (r : ℂ) := by
  set α := standardAngle n j
  have h0 : equatorChart α 0 = standardPoint n j := by
    refine Subtype.ext ?_
    rw [standardPoint_val]
    show chartVec α 0 = _
    rw [chartVec_apply]
    ext i
    fin_cases i <;> simp [Surface.equatorPoint, α]
  obtain ⟨c, hc, hcv⟩ := exists_mfderiv_equatorChart_I j α 0 (by simpa using h0)
  refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      -Complex.I * equatorCoord α p.1) (standardPoint n j) := by
    have h1 : ContDiffAt ℝ ∞ (fun q => -Complex.I * equatorCoord α q) (standardPoint n j).1 :=
      contDiffAt_const.mul (contDiffAt_equatorCoord (h0 ▸ inner_chartVec_ne α 0))
    exact (h1.contMDiffAt.comp (_ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (contMDiff_coe_sphere (n := 2) _)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_apply (0 : ℂ) (h0.symm ▸ hd)
    ((contMDiff_equatorChart α).mdifferentiableAt (by simp)) Complex.I
  have hf : (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => -Complex.I * equatorCoord α p.1) ∘
      equatorChart α = fun z => -Complex.I * z :=
    funext fun z => congrArg (-Complex.I * ·) (equatorCoord_chartVec α z)
  erw [hf] at hcomp
  rw [mfderiv_eq_fderiv, h0] at hcomp
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (sphereCoord α) (standardPoint n j)
  show L (standardVector n j) = (c⁻¹ : ℝ)
  have hcv' : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (equatorChart α) (0 : ℂ) Complex.I : EuclideanSpace ℝ (Fin 2))
      = c • (standardVector n j : EuclideanSpace ℝ (Fin 2)) := by simpa using hcv
  have h1 : L (c • (standardVector n j : EuclideanSpace ℝ (Fin 2))) = 1 := by
    rw [← hcv']
    refine hcomp.symm.trans ?_
    show fderiv ℝ (ContinuousLinearMap.mul ℝ ℂ (-Complex.I)) 0 Complex.I = 1
    rw [ContinuousLinearMap.fderiv]
    simp
  replace h1 : (c : ℂ) * L (standardVector n j : EuclideanSpace ℝ (Fin 2)) = 1 :=
    (Complex.real_smul.symm.trans (L.map_smul c _).symm).trans h1
  rw [Complex.ofReal_inv]
  exact eq_inv_of_mul_eq_one_right h1

end BordismB.MarkedSurface

namespace FarTopology.ConformalBlocks

open BordismB.MarkedSurface

/-- **The standard sphere as a pointed curve**: the Riemann sphere with the coordinates centred at
the standard points. -/
def standardCurve (n : ℕ) [NeZero n] : PointedCurve (standardSphere n) 0 where
  complexStructure := OnePointSphere.complexStructure
  insertion := ⟨⟨⟨fun i => i.elim (fun p => p.1) fun k => k.elim0, by
      rintro (p | k) (q | k') h
      · exact congrArg Sum.inl (Subtype.ext h)
      all_goals exact Fin.elim0 (by assumption)⟩,
    fun i => i.elim (fun p => sphereCoord (standardAngle n ((standardNumbering n).symm p)))
      fun k => k.elim0⟩, by
    rintro (p | k)
    · obtain ⟨j, rfl⟩ := (standardNumbering n).surjective p
      show sphereCoord _ ∈ _ ∧ _ ∈ (sphereCoord _).source ∧ sphereCoord _ _ = 0
      rw [Equiv.symm_apply_apply]
      have h0 : (sphereCoord (standardAngle n j)).symm 0 = standardPoint n j := by
        refine Subtype.ext ?_
        rw [standardPoint_val]
        show chartVec (standardAngle n j) (Complex.I * 0) = _
        rw [chartVec_apply]
        ext i
        fin_cases i <;> simp [Surface.equatorPoint]
      refine ⟨sphereCoord_mem_maximalAtlas _, ?_, ?_⟩
      · show standardPoint n j ∈ _
        rw [← h0]
        exact (sphereCoord _).map_target (mem_univ 0)
      · show sphereCoord _ (standardPoint n j) = 0
        rw [← h0]
        exact (sphereCoord _).right_inv (mem_univ 0)
    · exact k.elim0⟩
  point_inl _ := rfl
  exists_point_mem x := ⟨Sum.inl (standardNumbering n 0),
    (@PreconnectedSpace.connectedComponent_eq_univ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) _
      RoundSphere.preconnectedSpace_sphere x).symm ▸ mem_univ _⟩
  coord_ray p v hv hr := by
    obtain ⟨j, rfl⟩ := (standardNumbering n).surjective p
    obtain ⟨r, hr0, hrv⟩ := ((ray_eq_iff _ _).1
      (hr.trans (standardSphere_ray_numbering j)).symm).exists_pos_left
      (standardVector_ne_zero n _) hv
    obtain ⟨a, ha, hav⟩ := exists_mfderiv_sphereCoord j
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (sphereCoord (standardAngle n ((standardNumbering n).symm
        (standardNumbering n j)))) (standardPoint n j)
    change (L v).im = 0 ∧ 0 < (L v).re
    have hLv : L v = r • L (standardVector n j) :=
      (congrArg L hrv.symm).trans (L.map_smul r _)
    have hLs : L (standardVector n j) = (a : ℂ) := by
      simp only [L]
      rw [Equiv.symm_apply_apply]
      exact hav
    rw [hLv, hLs]
    simp [hr0, ha]

end FarTopology.ConformalBlocks

end
