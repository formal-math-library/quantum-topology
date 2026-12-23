import Canon.Other.Proofs.Floer.Heegaard.CurveSystem
import Canon.Other.Proofs.Lemmas.Manifold.ImmersionDifferential
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Tube
import Canon.Other.Proofs.TQFT.Circle
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Bands along the circles of a curve system

A smoothly embedded circle of an oriented surface is the core of a band which preserves
orientation. At a point where a positive chart straightens the core, the two coordinates of the
band and of the chart have the same signs, up to one common sign.

## Main results

* `exists_orientedBand`: the band;
* `IsOrientedBand.exists_sign`: the comparison of signs.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.Nice

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : ManifoldOrientation (𝓡 2) S}

/-- The pairs of numbers as the points of the plane. -/
def pairEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

@[simp] theorem pairEquiv_apply (v : EuclideanSpace ℝ (Fin 2)) : pairEquiv v = (v 0, v 1) := rfl

@[simp] theorem pairEquiv_symm_apply_zero (q : ℝ × ℝ) : pairEquiv.symm q 0 = q.1 :=
  congrArg Prod.fst (pairEquiv.apply_symm_apply q)

@[simp] theorem pairEquiv_symm_apply_one (q : ℝ × ℝ) : pairEquiv.symm q 1 = q.2 :=
  congrArg Prod.snd (pairEquiv.apply_symm_apply q)

/-- The standard orientation of the pairs of numbers. -/
def pairOrientation : Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ))) :=
  pushOrientation pairEquiv.toLinearEquiv (euclideanOrientation 2)

/-- A band which carries the standard orientation of the strip to that of the surface. -/
def IsOrientedBand (o : ManifoldOrientation (𝓡 2) S) (e : ℝ × ℝ → S) : Prop :=
  IsAnnularBand (𝓡 2) e ∧
    IsOrientationPreserving (ManifoldOrientation.ofVectorSpace pairOrientation) o e

variable (o) in
/-- A smoothly embedded circle is the core of an oriented band. -/
theorem exists_orientedBand [T2Space S] {f : Circle → S}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f) :
    ∃ e, IsOrientedBand o e ∧ (range fun t => e (t, (0 : ℝ))) = range f := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hexp : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ Circle.exp := contMDiff_circleExp
  have hmul : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => 2 * Real.pi * t :=
    (contDiff_const.mul contDiff_id).contMDiff
  let γ : SimpleClosedCurve (𝓡 2) S :=
    { toFun := fun t => f (Circle.exp (2 * Real.pi * t))
      contMDiff_toFun := (hf.isImmersion.contMDiff.comp hexp).comp hmul
      periodic := fun t => by simp [mul_add]
      injective_mod := fun s t h => by
        obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hf.isEmbedding.injective h)
        exact ⟨-n, mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by push_cast; linarith)⟩
      immersion := fun t h0 => by
        have hc : mfderiv 𝓘(ℝ) (𝓡 2) (fun t => f (Circle.exp (2 * Real.pi * t))) t =
            (mfderiv (𝓡 1) (𝓡 2) f (Circle.exp (2 * Real.pi * t))).comp
              ((mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp (2 * Real.pi * t)).comp
                (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => 2 * Real.pi * t) t)) := by
          rw [← mfderiv_comp t (hexp.mdifferentiableAt (by simp))
            (hmul.mdifferentiableAt (by simp))]
          exact mfderiv_comp t (hf.isImmersion.contMDiff.mdifferentiableAt (by simp))
            ((hexp.comp hmul).mdifferentiableAt (by simp))
        rw [hc] at h0
        have h1 := Canon.Manifold.injective_mfderiv_of_isImmersionAt
          (hf.isImmersion.isImmersionAt _) (by simp) (h0.trans (map_zero _).symm)
        have h2 := TQFT.isOrientationPreserving_circleExp.injective_mfderiv _
          (h1.trans (map_zero _).symm)
        have h3 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => 2 * Real.pi * t) t (1 : ℝ) = 2 * Real.pi := by
          rw [mfderiv_eq_fderiv]
          show fderiv ℝ (fun t : ℝ => 2 * Real.pi * t) t (1 : ℝ) = _
          rw [((hasDerivAt_id' t).const_mul (2 * Real.pi)).hasFDerivAt.fderiv]
          exact (one_smul ℝ _).trans (mul_one _)
        exact (by positivity : (2 * Real.pi) ≠ 0) (h3.symm.trans h2) }
  obtain ⟨e, he, hcore, hpos⟩ := γ.exists_band o pairOrientation
  refine ⟨e, ⟨he, hpos⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨Circle.exp (2 * Real.pi * t), (hcore t).symm⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    refine ⟨s / (2 * Real.pi), (hcore _).trans ?_⟩
    show f (Circle.exp (2 * Real.pi * (s / (2 * Real.pi)))) = _
    rw [mul_div_cancel₀ s (by positivity : (2 * Real.pi) ≠ 0)]

/-- The real sign of a truth value: `1` for true and `-1` for false. -/
def sgn : Bool → ℝ
  | true => 1
  | false => -1

@[simp] theorem sgn_true : sgn true = 1 := rfl

@[simp] theorem sgn_false : sgn false = -1 := rfl

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp

theorem sgn_beq (a b : Bool) : sgn (a == b) = sgn a * sgn b := by cases a <;> cases b <;> simp

theorem exists_sgn_mul_pos {a : ℝ} (ha : a ≠ 0) : ∃ b : Bool, 0 < sgn b * a := by
  rcases lt_or_gt_of_ne ha with h | h
  · exact ⟨false, by simpa using neg_pos.2 h⟩
  · exact ⟨true, by simpa using h⟩

/-- Near a simple zero a function has the sign of its derivative times that of the variable. -/
theorem eventually_mul_pos_of_hasDerivAt {f : ℝ → ℝ} {a k : ℝ} (hf : HasDerivAt f a 0)
    (h0 : f 0 = 0) (hk : 0 < k * a) : ∀ᶠ u in 𝓝[≠] 0, 0 < k * u * f u := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).const_mul k
  filter_upwards [h.eventually_const_lt hk, self_mem_nhdsWithin] with u hu hu0
  rw [slope_def_field, h0, sub_zero, sub_zero] at hu
  have : k * u * f u = k * (f u / u) * u ^ 2 := by field_simp [show u ≠ 0 from hu0]
  rw [this]
  exact mul_pos hu (pow_two_pos_of_ne_zero hu0)

/-- Let a positive chart, followed by a linear map of positive determinant, send a point of the
core of an oriented band to zero and the nearby points of the core to the first axis. Then, up
to a common sign, the band and the chart give the same signs to the two coordinates at the
points close to that point. -/
theorem IsOrientedBand.exists_sign {e : ℝ × ℝ → S} (he : IsOrientedBand o e)
    {c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} (hc : IsPositiveChart o c)
    (R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hR : 0 < R.det) {t₀ : ℝ}
    (hp : e (t₀, 0) ∈ c.source) (h0 : c (e (t₀, 0)) = 0)
    (haxis : ∀ᶠ t in 𝓝 t₀, R (c (e (t, 0))) 1 = 0) :
    ∃ σ : Bool, ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∀ᶠ v in 𝓝[≠] (0 : ℝ),
      e (t₀ + u, v) ∈ c.source ∧ 0 < sgn σ * u * R (c (e (t₀ + u, v))) 0 ∧
        0 < sgn σ * v * R (c (e (t₀ + u, v))) 1 := by
  set G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := c ∘ e with hG
  set W := e ⁻¹' c.source with hW
  have hWo : IsOpen W := c.open_source.preimage he.1.contMDiff.continuous
  have hGs : ContDiffOn ℝ ∞ (R ∘ G) W :=
    R.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_of_mem_maximalAtlas hc.1).comp he.1.contMDiff.contMDiffOn subset_rfl))
  set D := fderiv ℝ (R ∘ G) with hD
  have hDc : ContinuousOn D W := hGs.continuousOn_fderiv_of_isOpen hWo (by simp)
  have hat : ∀ q ∈ W, HasFDerivAt (R ∘ G) (D q) q := fun q hq =>
    ((hGs.differentiableOn (by simp)).differentiableAt (hWo.mem_nhds hq)).hasFDerivAt
  have hcoord : ∀ q ∈ W, ∀ i : Fin 2,
      HasFDerivAt (fun z => R (G z) i) ((EuclideanSpace.proj i).comp (D q)) q := fun q hq i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q (hat q hq)
  have hdet : ∀ q ∈ W,
      0 < D q (1, 0) 0 * D q (0, 1) 1 - D q (0, 1) 0 * D q (1, 0) 1 := by
    intro q hq
    have he' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q :=
      he.1.contMDiff.mdifferentiableAt (by simp)
    have hcd : MDifferentiableAt (𝓡 2) (𝓡 2) c (e q) :=
      (contMDiffAt_of_mem_maximalAtlas hc.1 hq).mdifferentiableAt (by simp)
    have hGd : fderiv ℝ G q = (differential (𝓡 2) (𝓡 2) c (e q)).comp
        (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp q hcd he'
    have hpos : PreservesOrientation ((fderiv ℝ G q).comp
        (pairEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)).toLinearMap
        (euclideanOrientation 2) (euclideanOrientation 2) := by
      rw [hGd]
      exact (preservesOrientation_push pairEquiv.toLinearEquiv (euclideanOrientation 2)).comp
        ((he.2 q).comp (hc.2 (e q) hq))
    have hd := (preservesOrientation_self_iff_det_pos _ _).1 hpos
    have hDq : D q = R.comp (fderiv ℝ G q) := by
      refine (R.hasFDerivAt.comp q ?_).fderiv
      exact (((contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hc.1).comp
        he.1.contMDiff.contMDiffOn (subset_rfl : W ⊆ e ⁻¹' c.source))).differentiableOn
          (by simp)).differentiableAt (hWo.mem_nhds hq)).hasFDerivAt
    have hd' : 0 < ((D q).comp
        (pairEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)).toLinearMap.det := by
      rw [hDq, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.comp_assoc, LinearMap.det_comp]
      exact mul_pos hR hd
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.det_fin_two] at hd'
    simpa [LinearMap.toMatrix_apply] using hd'
  have hW0 : ∀ᶠ t in 𝓝 t₀, (t, (0 : ℝ)) ∈ W :=
    (Continuous.prodMk_left (0 : ℝ)).continuousAt.eventually (hWo.mem_nhds hp)
  have h10 : ∀ᶠ t in 𝓝 t₀, D (t, 0) (1, 0) 1 = 0 := by
    filter_upwards [hW0, eventually_eventually_nhds.2 haxis] with t ht hta
    have h := (hcoord _ ht 1).comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t (0 : ℝ)))
    exact h.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hta)
  have hp0 : (t₀, (0 : ℝ)) ∈ W := hp
  have ha : D (t₀, 0) (1, 0) 0 ≠ 0 := fun h => by
    simpa [h, h10.self_of_nhds] using hdet _ hp0
  obtain ⟨σ, hσ⟩ := exists_sgn_mul_pos ha
  refine ⟨σ, ?_⟩
  have hDt : ContinuousAt (fun t : ℝ => D (t, 0)) t₀ :=
    ContinuousAt.comp (g := D) (f := fun t : ℝ => (t, (0 : ℝ)))
      (hDc.continuousAt (hWo.mem_nhds hp0)) (Continuous.prodMk_left (0 : ℝ)).continuousAt
  have hcont : ContinuousAt (fun t : ℝ => sgn σ * D (t, 0) (1, 0) 0) t₀ :=
    continuousAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt.comp
      (hDt.clm_apply continuousAt_const))
  have hd : ∀ᶠ t in 𝓝 t₀, 0 < sgn σ * D (t, 0) (0, 1) 1 := by
    filter_upwards [hW0, h10, hcont.eventually_const_lt hσ] with t ht h1 hs
    have h := hdet _ ht
    rw [h1, mul_zero, sub_zero] at h
    refine pos_of_mul_pos_right ?_ hs.le
    rw [mul_mul_mul_comm, sgn_mul_self, one_mul]
    exact h
  have hu : ∀ᶠ u in 𝓝[≠] (0 : ℝ), 0 < sgn σ * u * R (G (t₀ + u, 0)) 0 := by
    refine eventually_mul_pos_of_hasDerivAt ?_ (by simp [hG, h0]) hσ
    exact ((hcoord _ hp0 0).comp_hasDerivAt_of_eq (0 : ℝ)
      (HasDerivAt.prodMk ((hasDerivAt_id' (0 : ℝ)).const_add t₀) (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
      (by simp))
  have hsh : Tendsto (fun u : ℝ => t₀ + u) (𝓝[≠] 0) (𝓝 t₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.add continuous_id).tendsto' 0 t₀
      (add_zero _))
  filter_upwards [hu, hsh.eventually hW0, hsh.eventually hd, hsh.eventually haxis] with u hu hW' hd'
    hax
  have hv : ∀ᶠ v in 𝓝[≠] (0 : ℝ), 0 < sgn σ * v * R (G (t₀ + u, v)) 1 := by
    refine eventually_mul_pos_of_hasDerivAt ?_ hax hd'
    exact (hcoord _ hW' 1).comp_hasDerivAt (0 : ℝ)
      (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (t₀ + u)) (hasDerivAt_id' (0 : ℝ)))
  have hin : ∀ᶠ v in 𝓝 (0 : ℝ), (t₀ + u, v) ∈ W :=
    (Continuous.prodMk_right (t₀ + u)).continuousAt.eventually (hWo.mem_nhds hW')
  have hfirst : ∀ᶠ v in 𝓝 (0 : ℝ), 0 < sgn σ * u * R (G (t₀ + u, v)) 0 := by
    refine (continuousAt_const.mul ?_).tendsto.eventually_const_lt hu
    exact (hcoord _ hW' 0).continuousAt.comp (Continuous.prodMk_right (t₀ + u)).continuousAt
  filter_upwards [hv, hin.filter_mono nhdsWithin_le_nhds,
    hfirst.filter_mono nhdsWithin_le_nhds] with v h1 h2 h3
  exact ⟨h2, h3, h1⟩

end Canon.Floer.Heegaard.Nice

end
