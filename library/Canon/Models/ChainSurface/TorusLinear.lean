import Canon.Lemmas.Topology.TorusChain.TorusOne
import Canon.Models.ChainSurface.CurveRow
import Canon.Lemmas.Topology.TorusLoop

/-!
# Linear maps of the torus on the one-torus chain

An invertible integer matrix `A` acts on `Circle × Circle` by a monomial map, hence on
`StandardSurface.ChainSpace 1`.  This action is smooth, and its derivative in the charts is the
matrix itself, so it preserves the orientation exactly when the determinant is positive.
-/

open Set Real Topology Filter Manifold StandardSurface LagrangianTorusModel
open StandardSurface.TorusChain.Atlas
open StandardSurface.TorusChain.Smooth StandardSurface.TorusChain.Orient
open StandardSurface.TorusChain.One
open scoped Manifold ContDiff

noncomputable section

namespace StandardSurface.TorusChain.TorusLinear

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

/-- An integer matrix as a linear map of the plane of turns. -/
def lin (A : Matrix (Fin 2) (Fin 2) ℤ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin std2 std2 (A.map fun n => (n : ℝ)))

/-- The coordinates of the image of `u` are the rows of `A` applied to `u`. -/
theorem lin_apply (A : Matrix (Fin 2) (Fin 2) ℤ) (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    lin A u i = A i 0 * u 0 + A i 1 * u 1 := by
  have h := congrArg (fun v => v i) (Matrix.toLin_apply std2 std2 (A.map fun n => (n : ℝ)) u)
  fin_cases i <;> simpa [lin, std2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply,
    EuclideanSpace.basisFun_apply, PiLp.single_apply] using h

/-- The determinant of `lin A` is the determinant of `A`. -/
theorem det_lin (A : Matrix (Fin 2) (Fin 2) ℤ) :
    LinearMap.det (lin A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      (A.det : ℝ) := by
  rw [lin, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin]
  simp [Matrix.det_fin_two]

/-- The monomial map of `A`, read on the flat torus. -/
def flat (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Y2 → Y2 :=
  toY2 ∘ Torus.monomialHomeo A ∘ toY2.symm

/-- The linear map `lin A` is a lift of `flat A`. -/
theorem flat_proj (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) (u : EuclideanSpace ℝ (Fin 2)) :
    flat A (proj u) = proj (lin A u) := by
  have hz : ∀ (n : ℤ) (x : ℝ), Circle.exp x ^ n = Circle.exp ((n : ℝ) * x) := fun n x =>
    (Circle.exp_intCast_mul x n).symm
  have key : ((A : Matrix (Fin 2) (Fin 2) ℤ) |> Torus.monomialMap)
      (Circle.exp (2 * π * u 0), Circle.exp (2 * π * u 1)) =
        (Circle.exp (2 * π * lin A u 0), Circle.exp (2 * π * lin A u 1)) := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Torus.monomialMap, ContinuousMap.coe_mk, hz, ← Circle.exp_add, lin_apply] <;>
      congr 1 <;> ring
  simp only [flat, Function.comp_apply, toY2_symm_proj, Torus.monomialHomeo_apply, ang]
  rw [key]
  rw [toY2_exp (2 * π * lin A u 0, 2 * π * lin A u 1)]
  congr 1
  refine E2_ext ?_ ?_ <;> simp only [turn, pt_zero, pt_one] <;> field_simp

/-- The covering of the flat torus by the plane is onto. -/
theorem surjective_proj : Function.Surjective proj := fun y =>
  ⟨pt (rep 0 y.1) (rep 0 y.2), Prod.ext (coe_rep 0 y.1) (coe_rep 0 y.2)⟩

/-- The covering of the flat torus by the plane is the identity in the charts. -/
theorem hasMFDerivAt_proj (u : EuclideanSpace ℝ (Fin 2)) :
    HasMFDerivAt (𝓡 2) (𝓡 2) proj u (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨(contMDiff_proj u).continuousAt, ?_⟩
  obtain ⟨c, hc⟩ := CurveRow.chart_proj_eventually (proj u) (mem_chart_source _ _)
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id, id]
  exact (((hasFDerivAt_id (𝕜 := ℝ) u).add_const c).congr_of_eventuallyEq hc).hasFDerivWithinAt

/-- `flat A` is smooth. -/
theorem contMDiff_flat (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (flat A) := by
  have h := contMDiffOn_of_lift isOpen_univ (lin A).contDiff.contDiffOn
    fun u _ => flat_proj A u
  rw [image_univ, surjective_proj.range_eq] at h
  exact contMDiffOn_univ.1 h

/-- The derivative of `flat A` in the charts is `lin A`. -/
theorem hasMFDerivAt_flat (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) (y : Y2) :
    HasMFDerivAt (𝓡 2) (𝓡 2) (flat A) y (lin A) := by
  obtain ⟨u, rfl⟩ := surjective_proj y
  have hF := ((contMDiff_flat A).mdifferentiable (by simp) (proj u)).hasMFDerivAt
  have h1 := hF.comp u (hasMFDerivAt_proj u)
  have h2 := (hasMFDerivAt_proj (lin A u)).comp u (lin A).hasFDerivAt.hasMFDerivAt
  have he : flat A ∘ proj = proj ∘ lin A := funext (flat_proj A)
  rw [he] at h1
  have e := hasMFDerivAt_unique h1 h2
  have e' : mfderiv (𝓡 2) (𝓡 2) (flat A) (proj u) = lin A :=
    (ContinuousLinearMap.comp_id _).symm.trans (e.trans (ContinuousLinearMap.id_comp _))
  exact e' ▸ hF

/-- The monomial map of `A` on the one-torus chain. -/
def chainHomeo (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : ChainSpace 1 ≃ₜ ChainSpace 1 :=
  torusOneHomeo.symm.trans ((Torus.monomialHomeo A).trans torusOneHomeo)

/-- Through the diffeomorphism with the flat torus, `chainHomeo A` is `flat A`. -/
theorem chainHomeo_eq (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
    ⇑(chainHomeo A) = diffeoOne.symm ∘ flat A ∘ diffeoOne := by
  funext x
  obtain ⟨p, rfl⟩ := torusOne_bijective.2 x
  apply diffeoOne.injective
  simp only [chainHomeo, Homeomorph.trans_apply, Function.comp_apply,
    ← torusOneHomeo_apply p, Homeomorph.symm_apply_apply]
  simp only [torusOneHomeo_apply, diffeoOne_torusOne, flat, Function.comp_apply,
    Homeomorph.symm_apply_apply]
  exact (diffeoOne_torusOne _).trans (diffeoOne.apply_symm_apply _).symm

/-- `chainHomeo A` is smooth. -/
theorem contMDiff_chainHomeo (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (chainHomeo A) := by
  rw [chainHomeo_eq]
  exact diffeoOne.symm.contMDiff.comp ((contMDiff_flat A).comp diffeoOne.contMDiff)

/-- The inverse of `chainHomeo A` is `chainHomeo A⁻¹`. -/
theorem chainHomeo_symm (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
    ⇑(chainHomeo A).symm = chainHomeo A⁻¹ := by
  rw [chainHomeo, chainHomeo, map_inv]
  rfl

/-- The inverse of the diffeomorphism with the flat torus is the identity in the charts. -/
theorem hasMFDerivAt_diffeoOne_symm (y : Y2) :
    HasMFDerivAt (𝓡 2) (𝓡 2) diffeoOne.symm y
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  have hS := (diffeoOne.symm.mdifferentiable (by simp) y).hasMFDerivAt
  have h1 := (hasMFDerivAt_diffeoOne (diffeoOne.symm y)).comp y hS
  have he : ⇑diffeoOne ∘ ⇑diffeoOne.symm = id := funext diffeoOne.apply_symm_apply
  rw [he] at h1
  have e := hasMFDerivAt_unique h1 (hasMFDerivAt_id y)
  have e' : mfderiv (𝓡 2) (𝓡 2) diffeoOne.symm y = ContinuousLinearMap.id ℝ _ :=
    (ContinuousLinearMap.id_comp _).symm.trans e
  exact e' ▸ hS

/-- The derivative of `chainHomeo A` in the charts is `lin A`. -/
theorem hasMFDerivAt_chainHomeo (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) (x : ChainSpace 1) :
    HasMFDerivAt (𝓡 2) (𝓡 2) (chainHomeo A) x (lin A) := by
  rw [chainHomeo_eq]
  exact ((hasMFDerivAt_diffeoOne_symm _).comp x
    ((hasMFDerivAt_flat A _).comp x (hasMFDerivAt_diffeoOne x)))

/-- The translation of the flat torus by `t` turns in the first angle. -/
def flatShift (t : ℝ) (y : Y2) : Y2 := (y.1 + (t : T), y.2)

/-- In the plane it is the translation by `(t, 0)`. -/
theorem flatShift_proj (t : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    flatShift t (proj u) = proj (u + pt t 0) := by
  simp [flatShift, proj]

/-- Translations depend smoothly on the time and the point together. -/
theorem contMDiff_flatShift :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × Y2 => flatShift p.1 p.2 := by
  intro q
  obtain ⟨u, hu⟩ := surjective_proj q.2
  have hsrc : q.2 ∈ (cu u).source := hu ▸ proj_mem_source u
  have hc : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (cu u) q.2 :=
    (contMDiffOn_of_mem_maximalAtlas (chart2_mem _ _)).contMDiffAt
      ((cu u).open_source.mem_nhds hsrc)
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × Y2 => cu u p.2) q :=
    hc.comp q contMDiffAt_snd
  have hL : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 2) => z.2 + sh u + z.1 • pt 1 0 :=
    (contDiff_snd.add contDiff_const).add (contDiff_fst.smul contDiff_const)
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : ℝ × Y2 => cu u p.2 + sh u + p.1 • pt 1 0) q :=
    hL.contMDiff.contMDiffAt.comp q (contMDiffAt_fst.prodMk_space h1)
  refine ((contMDiff_proj _).comp q h2).congr_of_eventuallyEq ?_
  filter_upwards [((cu u).open_source.preimage continuous_snd).mem_nhds hsrc] with z hz
  conv_lhs => rw [← proj_section u hz, flatShift_proj]
  simp only [Function.comp_apply]
  congr 2
  exact E2_ext (by simp) (by simp)

/-- The translation by `t` turns is a self-homeomorphism of the genus-one chain. -/
def chainShift (t : ℝ) : ChainSpace 1 ≃ₜ ChainSpace 1 :=
  diffeoOne.toHomeomorph.trans
    (((Homeomorph.addRight (t : T)).prodCongr (Homeomorph.refl T)).trans
      diffeoOne.symm.toHomeomorph)

/-- It is the translation, conjugated to the chain. -/
theorem chainShift_eq (t : ℝ) :
    ⇑(chainShift t) = diffeoOne.symm ∘ flatShift t ∘ diffeoOne :=
  rfl

/-- The inverse of the translation by `t` is the translation by `-t`. -/
theorem chainShift_symm (t : ℝ) : ⇑(chainShift t).symm = chainShift (-t) := by
  funext x
  apply (chainShift t).injective
  rw [Homeomorph.apply_symm_apply, chainShift_eq, chainShift_eq]
  simp only [Function.comp_apply, Diffeomorph.apply_symm_apply, flatShift, AddCircle.coe_neg,
    neg_add_cancel_right, Prod.mk.eta, Diffeomorph.symm_apply_apply]

/-- Translations of the chain depend smoothly on the time and the point together. -/
theorem contMDiff_chainShift :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × ChainSpace 1 => chainShift p.1 p.2 :=
  diffeoOne.symm.contMDiff.comp
    (contMDiff_flatShift.comp (contMDiff_fst.prodMk (diffeoOne.contMDiff.comp contMDiff_snd)))

/-- In the charts a translation has the identity as derivative. -/
theorem hasMFDerivAt_chainShift (t : ℝ) (x : ChainSpace 1) :
    HasMFDerivAt (𝓡 2) (𝓡 2) (chainShift t) x
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨u, hu⟩ := surjective_proj (diffeoOne x)
  have hsm : ContMDiff (𝓡 2) (𝓡 2) ∞ (flatShift t) :=
    contMDiff_flatShift.comp (contMDiff_const.prodMk contMDiff_id)
  have hF := (hsm.mdifferentiable (by simp) (diffeoOne x)).hasMFDerivAt
  have h2 := (hasMFDerivAt_proj (u + pt t 0)).comp u
    ((hasFDerivAt_id (𝕜 := ℝ) u).add_const (pt t 0)).hasMFDerivAt
  rw [← hu] at hF
  have h1 := hF.comp u (hasMFDerivAt_proj u)
  rw [show flatShift t ∘ proj = proj ∘ fun w => id w + pt t 0 from
    funext fun w => flatShift_proj t w] at h1
  have e' : mfderiv (𝓡 2) (𝓡 2) (flatShift t) (proj u) = ContinuousLinearMap.id ℝ _ :=
    (ContinuousLinearMap.comp_id _).symm.trans
      ((hasMFDerivAt_unique h1 h2).trans (ContinuousLinearMap.id_comp _))
  have hF' : HasMFDerivAt (𝓡 2) (𝓡 2) (flatShift t) (diffeoOne x)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hu]
    exact e' ▸ hF
  rw [chainShift_eq]
  exact (hasMFDerivAt_diffeoOne_symm _).comp x (hF'.comp x (hasMFDerivAt_diffeoOne x))

end StandardSurface.TorusChain.TorusLinear
