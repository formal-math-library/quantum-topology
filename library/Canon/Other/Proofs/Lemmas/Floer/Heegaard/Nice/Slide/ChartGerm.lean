import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Bands
import Canon.Other.Proofs.Skein.Torus.Orientation

/-!
# Germs of bands read in a chart

A chart about a point of the core of a band and a vector across the image of the core give the
germ of a band with that core, in which the fibres are lines of the chart.

## Main definitions

* `Canon.Floer.Heegaard.Nice.coreInChart`, `Canon.Floer.Heegaard.Nice.chartGerm`.

## Main results

* `Canon.Floer.Heegaard.Nice.preservesOrientation_pairs_iff`: positivity by the determinant;
* `Canon.Floer.Heegaard.Nice.IsOrientedBand.deriv_coreInChart_ne_zero`;
* `Canon.Floer.Heegaard.Nice.IsOrientedBand.chartGerm_spec`: such a germ is smooth and positive.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard

open Canon.Skein.Torus (planeOrientation planeManifoldOrientation)

namespace Nice

/-- The orientation of the pairs is the standard one of the plane. -/
theorem pairOrientation_eq : pairOrientation = planeOrientation := by
  rw [pairOrientation, pushOrientation, euclideanOrientation, planeOrientation,
    ← Basis.orientation_map, ← Basis.orientation_reindex]
  congr 1
  refine Basis.eq_of_apply_eq fun i => ?_
  simp only [Basis.reindex_apply, Basis.map_apply, finCongr_symm, finCongr_apply]
  generalize hj : Fin.cast _ _ = j
  generalize hk : Fin.cast _ i = k
  obtain rfl : j = k := by ext; rw [← hj, ← hk]; simp
  fin_cases j <;> ext <;> simp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : ManifoldOrientation (𝓡 2) S}

/-- A linear map of the pairs to the plane keeps the orientation when its determinant is
positive. -/
theorem preservesOrientation_pairs_iff {D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)} :
    PreservesOrientation D.toLinearMap planeOrientation (euclideanOrientation 2) ↔
      0 < D (1, 0) 0 * D (0, 1) 1 - D (0, 1) 0 * D (1, 0) 1 := by
  set J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    D.comp (pairEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)
  have hpush := preservesOrientation_push pairEquiv.toLinearEquiv (euclideanOrientation 2)
  rw [← pairOrientation_eq]
  trans PreservesOrientation J.toLinearMap (euclideanOrientation 2) (euclideanOrientation 2)
  · exact ⟨fun h => hpush.comp h, fun h => hpush.of_comp_right h⟩
  rw [preservesOrientation_self_iff_det_pos,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, J]

/-- The inverse of a positive chart keeps the orientation. -/
theorem preservesOrientationAt_symm {c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    (hc : IsPositiveChart o c) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ c.target) :
    PreservesOrientationAt (standardOrientation 2) o c.symm w := by
  refine PreservesOrientationAt.of_comp_left (g := c) (o'' := standardOrientation 2)
    (hc.2 _ (c.map_target hw)) ?_
    ((contMDiffAt_of_mem_maximalAtlas hc.1 (c.map_target hw)).mdifferentiableAt (by simp))
    (((contMDiffOn_symm_of_mem_maximalAtlas hc.1).contMDiffAt
      (c.open_target.mem_nhds hw)).mdifferentiableAt (by simp))
  refine (preservesOrientationAt_id _).congr ?_
  filter_upwards [c.open_target.mem_nhds hw] with x hx
  exact c.right_inv hx

/-- The core of a band from a time on, in a chart. -/
def coreInChart (c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) (e : ℝ × ℝ → S)
    (x₀ u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  c (e (x₀ + u, 0))

/-- The germ whose fibre at a time is the line of the chart in the direction of `v`. -/
def chartGerm (c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) (e : ℝ × ℝ → S) (x₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ) : S :=
  c.symm (coreInChart c e x₀ q.1 + q.2 • v)

variable {e : ℝ × ℝ → S} {c : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {x₀ u : ℝ}

/-- The core read in a chart is smooth. -/
theorem IsOrientedBand.contDiffAt_coreInChart (he : IsOrientedBand o e) (hc : IsPositiveChart o c)
    (hp : e (x₀ + u, 0) ∈ c.source) : ContDiffAt ℝ ∞ (coreInChart c e x₀) u :=
  contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := c) (f := fun s : ℝ => e (x₀ + s, 0)) u
    (contMDiffAt_of_mem_maximalAtlas hc.1 hp)
    (he.1.contMDiff.comp ((contDiff_const.add contDiff_id).prodMk contDiff_const).contMDiff u))

/-- The core is immersed. -/
theorem IsOrientedBand.deriv_coreInChart_ne_zero (he : IsOrientedBand o e)
    (hc : IsPositiveChart o c) (hp : e (x₀ + u, 0) ∈ c.source) :
    deriv (coreInChart c e x₀) u ≠ 0 := by
  set f : ℝ → ℝ × ℝ := fun s => (x₀ + s, 0)
  have hf : HasDerivAt f (1, 0) u :=
    ((hasDerivAt_id' u).const_add x₀).prodMk (hasDerivAt_const u (0 : ℝ))
  have he' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (f u) :=
    he.1.contMDiff.mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt (𝓡 2) (𝓡 2) c (e (f u)) :=
    (contMDiffAt_of_mem_maximalAtlas hc.1 hp).mdifferentiableAt (by simp)
  have hG : fderiv ℝ (c ∘ e) (f u) = (differential (𝓡 2) (𝓡 2) c (e (f u))).comp
      (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (f u)) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp (f u) hcd he'
  have hbij : Bijective (fderiv ℝ (c ∘ e) (f u)) := by
    rw [hG]
    exact (hc.2 _ hp).bijective.comp (he.1.bijective_mfderiv (f u))
  have hd : DifferentiableAt ℝ (c ∘ e) (f u) := (hcd.comp (f u) he').differentiableAt
  rw [show coreInChart c e x₀ = (c ∘ e) ∘ f from rfl, (hd.hasFDerivAt.comp_hasDerivAt u hf).deriv]
  intro h
  exact one_ne_zero (congrArg Prod.fst (hbij.1 (h.trans (map_zero _).symm)))

/-- A germ of a chart with a vector on the positive side of the core is smooth and positive. -/
theorem IsOrientedBand.chartGerm_spec (he : IsOrientedBand o e) (hc : IsPositiveChart o c)
    (hct : c.target = univ) (hp : e (x₀, 0) ∈ c.source) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : 0 < deriv (coreInChart c e x₀) 0 0 * v 1 - deriv (coreInChart c e x₀) 0 1 * v 0) :
    (∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (chartGerm c e x₀ v) q) ∧
      PreservesOrientationAt planeManifoldOrientation o (chartGerm c e x₀ v) 0 := by
  set L : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => coreInChart c e x₀ q.1 + q.2 • v
  have hp0 : e (x₀ + 0, 0) ∈ c.source := by rwa [add_zero]
  have hW : ∀ᶠ s in 𝓝 (0 : ℝ), e (x₀ + s, 0) ∈ c.source :=
    (he.1.contMDiff.continuous.comp (by fun_prop : Continuous fun s : ℝ => ((x₀ + s, 0) : ℝ × ℝ))
      ).continuousAt.eventually (c.open_source.mem_nhds hp0)
  have hLd : ∀ q : ℝ × ℝ, e (x₀ + q.1, 0) ∈ c.source → ContDiffAt ℝ ∞ L q := fun q hq =>
    ((he.contDiffAt_coreInChart hc hq).comp q contDiffAt_fst).add
      (contDiffAt_snd.smul contDiffAt_const)
  have hsymm : ∀ w, ContMDiffAt (𝓡 2) (𝓡 2) ∞ c.symm w := fun w =>
    (contMDiffOn_symm_of_mem_maximalAtlas hc.1).contMDiffAt
      (c.open_target.mem_nhds (hct ▸ mem_univ w))
  refine ⟨?_, ?_⟩
  · filter_upwards [(continuous_fst.tendsto (0 : ℝ × ℝ)).eventually hW] with q hq
    exact (hsymm (L q)).comp q (hLd q hq).contMDiffAt
  have hd := hLd 0 hp0
  set D := fderiv ℝ L 0
  have hDd : HasFDerivAt L D 0 := (hd.differentiableAt (by simp)).hasFDerivAt
  have hD1 : D (1, 0) = deriv (coreInChart c e x₀) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => L (s, 0)) (D (1, 0)) 0 := hDd.comp_hasDerivAt (0 : ℝ)
      (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ _))
    have h2 : HasDerivAt (fun s : ℝ => L (s, 0)) (deriv (coreInChart c e x₀) 0) 0 := by
      simpa [L] using ((he.contDiffAt_coreInChart hc hp0).differentiableAt (by simp)).hasDerivAt
    exact h1.unique h2
  have hD2 : D (0, 1) = v := by
    have h1 : HasDerivAt (fun s : ℝ => L (0, s)) (D (0, 1)) 0 := hDd.comp_hasDerivAt (0 : ℝ)
      (f := fun s : ℝ => ((0, s) : ℝ × ℝ)) ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' (0 : ℝ)))
    have h2 : HasDerivAt (fun s : ℝ => L (0, s)) v 0 := by
      simpa [L] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (coreInChart c e x₀ 0)
    exact h1.unique h2
  have hL : PreservesOrientation D.toLinearMap planeOrientation (euclideanOrientation 2) :=
    preservesOrientation_pairs_iff.2 (by rw [hD1, hD2]; simpa [mul_comm] using hv)
  have hc' := preservesOrientationAt_symm hc (w := L 0) (hct ▸ mem_univ _)
  refine PreservesOrientationAt.comp (g := c.symm) (f := L) hc' ?_
    ((hsymm _).mdifferentiableAt (by simp)) hDd.differentiableAt.mdifferentiableAt
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) L 0).toLinearMap _ _
  unfold differential
  rw [mfderiv_eq_fderiv]
  exact hL

/-- Across a positive band the determinant of the band read in a positive chart is positive. -/
theorem IsOrientedBand.det_inChart_pos (he : IsOrientedBand o e) (hc : IsPositiveChart o c)
    {q : ℝ × ℝ} (hq : e q ∈ c.source) :
    0 < fderiv ℝ (c ∘ e) q (1, 0) 0 * fderiv ℝ (c ∘ e) q (0, 1) 1 -
      fderiv ℝ (c ∘ e) q (0, 1) 0 * fderiv ℝ (c ∘ e) q (1, 0) 1 := by
  refine preservesOrientation_pairs_iff.1 ?_
  have he' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q :=
    he.1.contMDiff.mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt (𝓡 2) (𝓡 2) c (e q) :=
    (contMDiffAt_of_mem_maximalAtlas hc.1 hq).mdifferentiableAt (by simp)
  have hG : fderiv ℝ (c ∘ e) q = (differential (𝓡 2) (𝓡 2) c (e q)).comp
      (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp q hcd he'
  rw [hG, ← pairOrientation_eq]
  exact (he.2 q).comp (hc.2 _ hq)

end Nice

end Canon.Floer.Heegaard

end
