/-
The linearised equation of a holomorphic curve in coordinates of the product.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxTangent
import Canon.Lemmas.SeibergWitten.VortexSurface.Ambient
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveArea
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveImage
import Canon.Lemmas.SeibergWitten.VortexSurface.CurvePoint
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.FamilyOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalField
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceChart

/-!
# The linearised equation of a curve in coordinates

The zeros of a normal section are a holomorphic curve. Let a part of it have coordinates and a frame
of the normal planes. Then the normal fields of the curve are functions, and so are the conormal
spinors. We find the linearised equation from the family of graphs of the multiples of a function.

## Main results

* `SeibergWitten.VortexSurface.exists_isTestField_eq`: functions on a part of a curve extend to the
  product.
* `SeibergWitten.VortexSurface.curveOperator_chart`: the linearised equation at a point.
* `SeibergWitten.VortexSurface.IsSurfaceChart.exists_isCurveChart`: the coordinates on the curve.
* `SeibergWitten.VortexSurface.IsSurfaceChart.eventually_mem_image`: they contain a neighbourhood.
-/

open AngularForm (immersive leftInv leftInv_apply_self mem_immersive_of_injective)
open Complex Filter MeasureTheory Set
open SeibergWitten.DiscSurface SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

section Point

variable {N : Set (ℂ × ℂ)} {G : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  (hG : IsComplexChart he v N G J)
include hG

private theorem contDiffOn_chart : ContDiffOn ℝ ∞ (boxQuaternion he G) N :=
  ContDiffOn.sum fun i _ =>
    (contDiffOn_boxComponent he hG.isOpen hG.contMDiffOn i).smulRight contDiffOn_const

private theorem mdifferentiableAt_chart {x : ℂ × ℂ} (hx : x ∈ N) :
    MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G x :=
  (hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)

/-- The tangent vectors of a graph in the coordinates. -/
private theorem mfderiv_graph_eq {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hz : (z, f z) ∈ N) (a : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun x => G (x, f x)) z a =
      tangentVector e (G (z, f z)) (boxQuaternion he G (z, f z) (a, fderiv ℝ f z a)) := by
  have h1 := mdifferentiableAt_chart hG hz
  have h2 := h1.hasMFDerivAt.comp z (f := fun x => (x, f x))
    ((hasFDerivAt_id z).prodMk hf.hasFDerivAt).hasMFDerivAt
  rw [tangentVector_boxQuaternion, boxDeriv_eq_mfderiv h1]
  exact DFunLike.congr_fun h2.mfderiv a

/-- The derivative of a spinor in coordinates. -/
private theorem hasFDerivAt_comp_chart
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    {x : ℂ × ℂ} (hx : x ∈ N) : HasFDerivAt (fun x => σ (G x).1 (G x).2)
      ((derivMap e σ (G x)).comp (boxQuaternion he G x)) x := by
  have h1 := hσ.mdifferentiableAt (x := G x) (by simp)
  have h2 := mdifferentiableAt_chart hG hx
  refine (h1.comp x h2).differentiableAt.hasFDerivAt.congr_fderiv
    (ContinuousLinearMap.ext fun a => ?_)
  have h3 := (boxDeriv_eq_mfderiv h2 a).symm.trans
    (tangentVector_boxQuaternion (he := he) G x a).symm
  rw [ContinuousLinearMap.comp_apply, derivMap_apply, pathDeriv_eq_mfderiv_apply h1,
    ← mfderiv_eq_fderiv]
  exact (DFunLike.congr_fun (mfderiv_comp x h1 h2) a).trans (congrArg _ h3)

/-- The almost complex structure in coordinates. -/
theorem IsComplexChart.boxQuaternion_apply {x : ℂ × ℂ} (hx : x ∈ N) (a : ℂ × ℂ) :
    boxQuaternion he G x (J x a) = imQ (v (G x).1 (G x).2) * boxQuaternion he G x a := by
  refine injective_tangentVector he (p := G x) ?_
  have h1 := boxDeriv_eq_mfderiv (mdifferentiableAt_chart hG hx)
  rw [← leftMul_tangentVector (he := he), tangentVector_boxQuaternion, tangentVector_boxQuaternion,
    h1, h1, hG.leftMul_apply x hx]

variable
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B) {K : ℝ} {z : ℂ}
  (hz : (z, 0) ∈ N)
  (hGK : ∀ a : ℂ × ℂ,
    ‖a‖ ≤ K * ‖boxQuaternion he G (z, 0) a‖ ∧ ‖boxQuaternion he G (z, 0) a‖ ≤ K * ‖a‖)
  (h0 : ∀ᶠ x in 𝓝 z, G (x, 0) ∈ interior Ω ∧ σ (G (x, 0)).1 (G (x, 0)).2 = 0)
include hu hu0 hv hv1 hσ hz hGK h0

/-- The points of the curve in the coordinates. -/
theorem IsComplexChart.isCurvePoint :
    IsCurvePoint (v (G (z, 0)).1 (G (z, 0)).2) (direction he u (G (z, 0)).2)
      (derivMap e σ (G (z, 0))) (boxQuaternion he G (z, 0)) K := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨h1, h2⟩ := h0.self_of_nhds
  refine ⟨hv1 _ _, hn1 _, hσ.imQ_mul_derivMap hn hv h2,
    hσ.derivMap_imQ_mul hn hn1 hv hv1 h2 (interior_subset h1), fun w hw => ?_, fun a => ?_, hGK⟩
  · rw [← normalVector_eq_adjoint]
    exact hσ.derivMap_normalVector hn hv h2 (interior_subset h1) hw
  · have h3 := (hasFDerivAt_comp_chart hG hσ.contMDiff hz).comp z
      (f := ContinuousLinearMap.inl ℝ ℂ ℂ) (ContinuousLinearMap.inl ℝ ℂ ℂ).hasFDerivAt
    have h4 : (fun x => σ (G x).1 (G x).2) ∘ ContinuousLinearMap.inl ℝ ℂ ℂ =ᶠ[𝓝 z] fun _ => 0 :=
      h0.mono fun x hx => hx.2
    exact DFunLike.congr_fun
      (h3.unique ((hasFDerivAt_const (0 : ℍ[ℝ]) z).congr_of_eventuallyEq h4)) a

/-- The curve is holomorphic. -/
private theorem apply_one_eq : J (z, 0) (1, 0) =
    (J (z, 0) (1, 0)).1.re • (1, 0) + (J (z, 0) (1, 0)).1.im • (I, 0) := by
  have h := hG.isCurvePoint hu hu0 hv hv1 hσ hz hGK h0
  have h1 : (J (z, 0) (1, 0)).2 = 0 := by
    refine h.injective_chartNormal ?_
    rw [← h.apply_eq, hG.boxQuaternion_apply hz, h.apply_imQ_mul, h.apply_tangent, mul_zero,
      neg_zero, map_zero]
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [h1]

/-- The defect of the tangent planes of graphs over the curve, to first order. -/
private theorem hasDerivAt_defect (c p q : ℂ) :
    HasDerivAt (fun s : ℝ => imQ (v (G (z, s • c)).1 (G (z, s • c)).2) *
        boxQuaternion he G (z, s • c) (1, s • p) -
      (J (z, 0) (1, 0)).1.re • boxQuaternion he G (z, s • c) (1, s • p) -
        (J (z, 0) (1, 0)).1.im • boxQuaternion he G (z, s • c) (I, s • q))
      (boxQuaternion he G (z, 0) (fderiv ℝ J (z, 0) (0, c) (1, 0) + J (z, 0) (0, p) -
        (J (z, 0) (1, 0)).1.re • (0, p) - (J (z, 0) (1, 0)).1.im • (0, q))) 0 := by
  have hz' := hG.isOpen.mem_nhds hz
  have h1 (x p : ℂ) : HasDerivAt (fun s : ℝ => (x, s • p)) (0, p) 0 :=
    (hasDerivAt_const _ _).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const p)
  have h2 : (fun s : ℝ => imQ (v (G (z, s • c)).1 (G (z, s • c)).2) *
        boxQuaternion he G (z, s • c) (1, s • p) -
      (J (z, 0) (1, 0)).1.re • boxQuaternion he G (z, s • c) (1, s • p) -
        (J (z, 0) (1, 0)).1.im • boxQuaternion he G (z, s • c) (I, s • q)) =ᶠ[𝓝 0]
      fun s : ℝ => boxQuaternion he G (z, s • c) (J (z, s • c) (1, s • p) -
        (J (z, 0) (1, 0)).1.re • (1, s • p) - (J (z, 0) (1, 0)).1.im • (I, s • q)) := by
    have h3 : ∀ᶠ s : ℝ in 𝓝 0, (z, s • c) ∈ N :=
      (h1 z c).continuousAt.eventually (by simpa using hz')
    filter_upwards [h3] with s hs
    rw [map_sub, map_sub, map_smul, map_smul, hG.boxQuaternion_apply hs]
  have h3 : HasDerivAt (fun s : ℝ => J (z, s • c)) (fderiv ℝ J (z, 0) (0, c)) 0 :=
    ((hG.contDiffOn.contDiffAt hz').differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (h1 z c) (by simp)
  have h4 : HasDerivAt (fun s : ℝ => boxQuaternion he G (z, s • c)) _ 0 :=
    (((contDiffOn_chart hG).contDiffAt hz').differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (h1 z c) (by simp)
  have h5 := ((h3.clm_apply (h1 1 p)).sub ((h1 1 p).const_smul (J (z, 0) (1, 0)).1.re)).sub
    ((h1 I q).const_smul (J (z, 0) (1, 0)).1.im)
  refine ((h4.clm_apply h5).congr_of_eventuallyEq h2).congr_deriv ?_
  have h6 : J (z, 0) (1, 0) - (J (z, 0) (1, 0)).1.re • (1, 0) -
      (J (z, 0) (1, 0)).1.im • (I, 0) = 0 := by
    rw [sub_sub, ← apply_one_eq hG hu hu0 hv hv1 hσ hz hGK h0, sub_self]
  simp only [Pi.sub_apply, Pi.smul_apply, zero_smul, h6, map_zero, zero_add]

/-- **The linearised equation at a point of the curve** in the coordinates. -/
theorem curveOperator_chart [T2Space Y] (hd : IsRetraction e σ d foot R) {g : ℂ → ℂ}
    (hg : ContDiffAt ℝ ∞ g z) {η : ℝ → Y → ℍ[ℝ]}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
    (hηv : ∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y))
    (hηs : IsTestField univ (spread σ d foot η))
    (hηg : ∀ᶠ x in 𝓝 z, η (G (x, 0)).1 (G (x, 0)).2 =
      chartNormal (derivMap e σ (G (x, 0))) (boxQuaternion he G (x, 0)) (g x)) :
    curveOperator he u P B σ (normalField he u v σ d foot η) (G (z, 0)).1 (G (z, 0)).2 =
      chartConormal (v (G (z, 0)).1 (G (z, 0)).2) (derivMap e σ (G (z, 0)))
        (boxQuaternion he G (z, 0))
          (planeOperator (curveLead J) (curveTurn J) (curveTerm J) g z) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have h := hG.isCurvePoint hu hu0 hv hv1 hσ hz hGK h0
  have hz0 := h0.self_of_nhds
  have hNs := (isTestField_normalField hn hv hηs).1
  have hNv (t : ℝ) (y : Y) : imQ (v t y) * normalField he u v σ d foot η t y =
      normalField he u v σ d foot η t y * imQ (direction he u y) :=
    imQ_mul_alphaPart (hv1 t y) (hn1 y)
  obtain ⟨b, hb⟩ := h.exists_chartConormal_eq
    (w := curveOperator he u P B σ (normalField he u v σ d foot η) (G (z, 0)).1 (G (z, 0)).2)
    fun a b ha hb => by
      rw [← normalVector_eq_adjoint]
      exact inner_curveOperator_eq_zero hn hn1 hv hv1 hσ hz0.2 hz0.1 hNs hNv
        (fun a ha => inner_derivMap_normalField hn hn1 hv hv1 hd hσ.contMDiff hη hηv hz0.2 ha)
        ha hb
  -- the family of graphs over the curve
  let F (s : ℝ) (x : ℂ) : ℝ × Y := G (x, s • g x)
  have hF0 (x : ℂ) : F 0 x = G (x, 0) := by simp only [F, zero_smul]
  have hF : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun x : ℝ × ℂ => F x.1 x.2) (0, z) := by
    have h2 : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => (x.2, x.1 • g x.2)) (0, z) :=
      contDiffAt_snd.prodMk (contDiffAt_fst.smul (hg.comp ((0 : ℝ), z) contDiffAt_snd))
    exact ContMDiffAt.comp (g := G) ((0 : ℝ), z)
      (by simpa using hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hz)) h2.contMDiffAt
  have hs0 : ∀ᶠ s : ℝ in 𝓝 0, (z, s • g z) ∈ N := by
    have h2 : ContinuousAt (fun s : ℝ => (z, s • g z)) 0 := by fun_prop
    exact h2.eventually (by simpa using hG.isOpen.mem_nhds hz)
  have hgd := hg.differentiableAt (by simp)
  have hh (s : ℝ) (hs : (z, s • g z) ∈ N) (a : ℂ) :
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (F s) z a = tangentVector e (F s z)
        (boxQuaternion he G (z, s • g z) (a, s • fderiv ℝ g z a)) := by
    have h2 := mfderiv_graph_eq hG (f := fun x => s • g x) (hgd.const_smul s) hs a
    rwa [fderiv_fun_const_smul hgd] at h2
  have hJ0 : imQ (v (F 0 z).1 (F 0 z).2) *
      boxQuaternion he G (z, (0 : ℝ) • g z) (1, (0 : ℝ) • fderiv ℝ g z 1) =
      (J (z, 0) (1, 0)).1.re •
        boxQuaternion he G (z, (0 : ℝ) • g z) (1, (0 : ℝ) • fderiv ℝ g z 1) +
      (J (z, 0) (1, 0)).1.im •
        boxQuaternion he G (z, (0 : ℝ) • g z) (I, (0 : ℝ) • fderiv ℝ g z I) := by
    rw [hF0, zero_smul, zero_smul, zero_smul, ← hG.boxQuaternion_apply hz, ← map_smul,
      ← map_smul, ← map_add, ← apply_one_eq hG hu hu0 hv hv1 hσ hz hGK h0]
  have hηF : ∀ᶠ x in 𝓝 z, normalField he u v σ d foot η (F 0 x).1 (F 0 x).2 =
      deriv (fun s => σ (F s x).1 (F s x).2) 0 := by
    have hzN : ∀ᶠ x in 𝓝 z, (x, (0 : ℂ)) ∈ N :=
      (Continuous.prodMk_left (0 : ℂ)).continuousAt.eventually (hG.isOpen.mem_nhds hz)
    filter_upwards [hzN, h0, hηg] with x hx hx0 hgx
    have h2 : HasDerivAt (fun s : ℝ => (x, s • g x)) (0, g x) 0 :=
      (hasDerivAt_const _ _).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (g x))
    have h3 : HasDerivAt (fun s => σ (F s x).1 (F s x).2) _ 0 :=
      (hasFDerivAt_comp_chart hG hσ.contMDiff hx).comp_hasDerivAt_of_eq 0 h2 (by simp)
    rw [hF0, h3.deriv, normalField, spread_of_eq_zero hd hx0.2]
    exact ((isProj_alphaMap (hv1 _ _) (hn1 _)).map_id _ (hηv _ _)).trans hgx
  have hmain {w : ℍ[ℝ]}
      (hw : imQ (v (F 0 z).1 (F 0 z).2) * w = w * imQ (direction he u (F 0 z).2)) :=
    inner_curveOperator_eq hu hu0 hv hv1 hσ hF (by rw [hF0]; exact hz0.1)
      (by
        filter_upwards [h0] with x hx
        rw [hF0]
        exact hx.2)
      (hs0.mono fun s hs => ⟨hh s hs 1, hh s hs I⟩) hJ0 hNs hNv hηF hw
  rw [(hasDerivAt_defect hG hu hu0 hv hv1 hσ hz hGK h0 (g z) (fderiv ℝ g z 1)
    (fderiv ℝ g z I)).deriv, hF0, zero_smul, zero_smul, ← derivMap_apply, ← hb] at hmain
  have hc : (fderiv ℝ J (z, 0) (0, g z) (1, 0) + J (z, 0) (0, fderiv ℝ g z 1) -
      (J (z, 0) (1, 0)).1.re • (0, fderiv ℝ g z 1) -
        (J (z, 0) (1, 0)).1.im • (0, fderiv ℝ g z I)).2 =
      planeOperator (curveLead J) (curveTurn J) (curveTerm J) g z := by
    simp [planeOperator, curveLead, curveTurn, curveTerm]
    ring
  set c := planeOperator (curveLead J) (curveTurn J) (curveTerm J) g z
  simp only [h.apply_eq, h.inner_chartConormal_star, hc] at hmain
  rw [← hb]
  refine congrArg _ (h.injective_chartNormal (sub_eq_zero.1 ?_))
  have h2 := hmain (w := imQ (v (G (z, 0)).1 (G (z, 0)).2) *
    (chartNormal (derivMap e σ (G (z, 0))) (boxQuaternion he G (z, 0)) b -
      chartNormal (derivMap e σ (G (z, 0))) (boxQuaternion he G (z, 0)) c)) (by
    rw [← map_sub, mul_assoc]
    exact congrArg _ (h.imQ_mul _))
  rw [← sub_eq_zero, ← inner_sub_left, ← mul_sub, inner_self_eq_zero] at h2
  refine (mul_eq_zero.1 h2).resolve_left fun h3 => ?_
  have h4 := norm_imQ (hv1 (G (z, 0)).1 (G (z, 0)).2)
  rw [h3, norm_zero] at h4
  exact zero_ne_one h4

end Point

/-- **Functions on a part of a curve** with compact support extend to the product. -/
theorem exists_isTestField_eq [T2Space Y] [CompactSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσm : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y))
    (hd : IsRetraction e σ d foot R) {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℝ × Y}
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U) (hFi : InjOn F U)
    (hF0 : ∀ z ∈ U, F z ∈ regularSet e σ ∧ σ (F z).1 (F z).2 = 0) {h h' : ℂ → ℍ[ℝ]}
    (hh : ∀ z ∈ U, mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) (h z) ∧
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z I = tangentVector e (F z) (h' z) ∧
      LinearIndependent ℝ ![h z, h' z]) {V : ℂ → ℍ[ℝ]} (hV : ContDiffOn ℝ ∞ V U) {Q : Set ℂ}
    (hQ : IsCompact Q) (hQU : Q ⊆ U) (hV0 : ∀ z ∈ U, z ∉ Q → V z = 0) :
    ∃ η : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧ (∀ z ∈ U, η (F z).1 (F z).2 = V z) ∧
      ∀ t y, σ t y = 0 → (t, y) ∉ F '' Q → η t y = 0 := by
  have hK := hQ.image_of_continuousOn (hF.continuousOn.mono hQU)
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨η, hη⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓘(ℝ, ℝ).prod (𝓡 3)) (n := ⊤)
    (t := fun p : ℝ × Y => ⋂ a ∈ {a : ℍ[ℝ] | (∃ z ∈ U, F z = p ∧ a = V z) ∨
      (σ p.1 p.2 = 0 ∧ p ∉ F '' Q ∨ p ∉ K') ∧ a = 0}, {a})
    (fun p => convex_iInter₂ fun a _ => convex_singleton a) fun p => by
      by_cases hp : p ∈ F '' Q
      · obtain ⟨z₀, hz₀, rfl⟩ := hp
        obtain ⟨T, hT0, -, hTs, -, hT⟩ := exists_discCoordinates hn hn1 hv hv1 hσ hσm hd hU hF
          (fun z hz => (hF0 z hz).2) (hQU hz₀) (hF0 z₀ (hQU hz₀)).1 (hh z₀ (hQU hz₀)).1
          (hh z₀ (hQU hz₀)).2.1 (hh z₀ (hQU hz₀)).2.2
        refine ⟨T.source ∩ interior K', inter_mem (T.open_source.mem_nhds hT0)
          (isOpen_interior.mem_nhds (hKK' (mem_image_of_mem F hz₀))), fun p => V (T p).1,
          hV.contMDiffOn.comp (contDiff_fst.contMDiff.comp_contMDiffOn
            (hTs.mono inter_subset_left)) fun p hp => (hT p hp.1).2.1,
          fun p hp => mem_iInter₂.2 fun a ha => ?_⟩
        obtain ⟨-, h1, h2, -⟩ := hT p hp.1
        rcases ha with ⟨z, hz, rfl, rfl⟩ | ⟨⟨h3, h4⟩ | h3, rfl⟩
        · rw [hd.eq_self _ (hF0 z hz).2] at h2
          exact congrArg V (hFi hz h1 h2).symm
        · rw [hd.eq_self _ h3] at h2
          exact hV0 _ h1 fun h5 => h4 ⟨_, h5, h2.symm⟩
        · exact absurd (interior_subset hp.2) h3
      · refine ⟨(F '' Q)ᶜ, hK.isClosed.isOpen_compl.mem_nhds hp, fun _ => 0, contMDiffOn_const,
          fun p hp => mem_iInter₂.2 fun a ha => ?_⟩
        rcases ha with ⟨z, hz, rfl, rfl⟩ | ⟨-, rfl⟩
        · exact (hV0 z hz fun h => hp ⟨z, h, rfl⟩).symm
        · rfl
  exact ⟨fun t y => η (t, y), ⟨η.contMDiff, .intro hK' fun p hp =>
      mem_iInter₂.1 (hη p) 0 (.inr ⟨.inr hp, rfl⟩), subset_univ _⟩,
    fun z hz => mem_iInter₂.1 (hη (F z)) _ (.inl ⟨z, hz, rfl, rfl⟩),
    fun t y h1 h2 => mem_iInter₂.1 (hη (t, y)) 0 (.inr ⟨.inl ⟨h1, h2⟩, rfl⟩)⟩

/-- The tangent vectors of a part of a curve, and the frame of the normal planes. -/
def surfaceMap (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (F : ℂ → ℝ × Y) (E : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (z : ℂ) : ℂ × ℂ →L[ℝ] ℍ[ℝ] :=
  ((boxQuaternion he (fun x => F x.1) (z, 0)).comp (.inl ℝ ℂ ℂ)).coprod (E z)

namespace IsSurfaceChart

variable {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ}
  (hF : IsSurfaceChart he v K U F E A A' C)
include hF

private theorem exists_chart {z : ℂ} (hz : z ∈ U) : ∃ N G J, IsComplexChart he v N G J ∧
    (z, 0) ∈ N ∧ (∀ᶠ x in 𝓝 z, F x = G (x, 0) ∧ surfaceMap he F E x = boxQuaternion he G (x, 0)) ∧
      A z = curveLead J z ∧ A' z = curveTurn J z ∧ C z = curveTerm J z := by
  obtain ⟨N, G, J, hG, hzN, h⟩ := hF.exists_isComplexChart z hz
  have hN (x : ℂ) (hx : (x, 0) ∈ N) : ∀ᶠ y : ℂ × ℂ in 𝓝 (x, 0), (y.1, 0) ∈ N := by
    have h1 : ContinuousAt (fun y : ℂ × ℂ => (y.1, (0 : ℂ))) (x, 0) := by fun_prop
    exact h1.eventually (hG.isOpen.mem_nhds hx)
  refine ⟨N, G, J, hG, hzN, ?_, (h z hzN).2.2.2⟩
  have h0 : ContinuousAt (fun x : ℂ => (x, (0 : ℂ))) z := by fun_prop
  filter_upwards [h0.eventually (hG.isOpen.mem_nhds hzN)] with x hx
  obtain ⟨-, hGF, hE, -⟩ := h x hx
  refine ⟨hGF.symm, ContinuousLinearMap.ext fun a => ?_⟩
  have h1 := mdifferentiableAt_chart hG hx
  have h2 : E x a.2 = boxQuaternion he G (x, 0) (0, a.2) := by
    refine injective_tangentVector he (p := G (x, 0)) ?_
    rw [tangentVector_boxQuaternion, boxDeriv_eq_mfderiv h1, hE, hGF]
  have h3 := (h1.hasMFDerivAt.comp (x, 0) (f := fun y : ℂ × ℂ => (y.1, (0 : ℂ)))
    (hasFDerivAt_fst.prodMk (hasFDerivAt_const (0 : ℂ) _)).hasMFDerivAt).congr_of_eventuallyEq
      (f₁ := fun y => F y.1) ((hN x hx).mono fun y hy => (h _ hy).2.1.symm)
  have h4 : boxQuaternion he G (x, 0) (a.1, 0) =
      boxQuaternion he (fun y => F y.1) (x, 0) (a.1, 0) := by
    refine injective_tangentVector he (p := G (x, 0)) ?_
    rw [tangentVector_boxQuaternion, boxDeriv_eq_mfderiv h1, hGF]
    exact (DFunLike.congr_fun h3.mfderiv (a.1, (0 : ℂ))).symm.trans
      ((boxDeriv_eq_mfderiv h3.mdifferentiableAt _).symm.trans
        (tangentVector_boxQuaternion _ _ _).symm)
  have h5 : a = (a.1, 0) + (0, a.2) := by simp
  conv_rhs => rw [h5, map_add, h4, ← h2]
  simp [surfaceMap]

private theorem contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U := fun z hz => by
  obtain ⟨N, G, J, hG, hzN, h, -⟩ := hF.exists_chart hz
  have h1 : ContDiff ℝ ∞ fun x : ℂ => (x, (0 : ℂ)) := contDiff_id.prodMk contDiff_const
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun x : ℂ => G (x, 0)) z :=
    ContMDiffAt.comp (g := G) (f := fun x : ℂ => (x, (0 : ℂ))) z
      (hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hzN)) h1.contMDiff.contMDiffAt
  have h3 : F =ᶠ[𝓝 z] fun x => G (x, 0) := h.mono fun x hx => hx.1
  exact (h2.congr_of_eventuallyEq h3).contMDiffWithinAt

theorem contDiffOn_surfaceMap : ContDiffOn ℝ ∞ (surfaceMap he F E) U := fun z hz => by
  obtain ⟨N, G, J, hG, hzN, h, -⟩ := hF.exists_chart hz
  have h1 : ContDiff ℝ ∞ fun x : ℂ => (x, (0 : ℂ)) := contDiff_id.prodMk contDiff_const
  exact (((contDiffOn_chart hG).contDiffAt (hG.isOpen.mem_nhds hzN)).comp z
    h1.contDiffAt |>.congr_of_eventuallyEq (h.mono fun x hx => hx.2)).contDiffWithinAt

theorem mfderiv_eq {z : ℂ} (hz : z ∈ U) (a : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z a =
      tangentVector e (F z) (surfaceMap he F E z (a, 0)) := by
  obtain ⟨N, G, J, hG, hzN, h, -⟩ := hF.exists_chart hz
  have h1 := mfderiv_graph_eq hG (f := fun _ => 0) (differentiableAt_const (0 : ℂ)) hzN a
  have h2 : F =ᶠ[𝓝 z] fun x => G (x, 0) := h.mono fun x hx => hx.1
  obtain ⟨h3, h4⟩ := h.self_of_nhds
  rw [h4, h3, h2.mfderiv_eq]
  simpa using h1

private theorem norm_surfaceMap {z : ℂ} (hz : z ∈ U) (a : ℂ × ℂ) :
    ‖a‖ ≤ K * ‖surfaceMap he F E z a‖ ∧ ‖surfaceMap he F E z a‖ ≤ K * ‖a‖ := by
  have h1 := hF.norm_le z hz a.1 a.2 _ (hF.mfderiv_eq hz a.1)
  have h2 : surfaceMap he F E z a = surfaceMap he F E z (a.1, 0) + E z a.2 := by simp [surfaceMap]
  rwa [h2]

theorem linearIndependent_surfaceMap {z : ℂ} (hz : z ∈ U) :
    LinearIndependent ℝ ![surfaceMap he F E z (1, 0), surfaceMap he F E z (I, 0)] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h1 := (hF.norm_surfaceMap hz (s • (1, 0) + t • (I, 0))).1
  rw [map_add, map_smul, map_smul, hst, norm_zero, mul_zero, norm_le_zero_iff] at h1
  have h2 := congrArg Prod.fst h1
  exact ⟨by simpa using congrArg re h2, by simpa using congrArg im h2⟩

variable
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (h0 : ∀ z ∈ U, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0)

include hσ in
theorem contDiffOn_chartNormal :
    ContDiffOn ℝ ∞ (fun z => chartNormal (derivMap e σ (F z)) (surfaceMap he F E z)) U := by
  have h1 : ContDiffOn ℝ ∞ (fun z => derivMap e σ (F z)) U := contMDiffOn_iff_contDiffOn.1
    ((contMDiff_derivMap (he := he) hσ.contMDiff).comp_contMDiffOn hF.contMDiffOn)
  exact h1.clm_comp (hF.contDiffOn_surfaceMap.clm_comp contDiffOn_const)

include hu hu0 hv hv1 hσ h0

/-- The points of the curve. -/
theorem isCurvePoint {z : ℂ} (hz : z ∈ U) :
    IsCurvePoint (v (F z).1 (F z).2) (direction he u (F z).2) (derivMap e σ (F z))
      (surfaceMap he F E z) K := by
  obtain ⟨N, G, J, hG, hzN, h, -⟩ := hF.exists_chart hz
  obtain ⟨h1, h2⟩ := h.self_of_nhds
  have h3 := hF.norm_surfaceMap hz
  rw [h1, h2] at *
  refine hG.isCurvePoint hu hu0 hv hv1 hσ hzN h3 ?_
  filter_upwards [h, hF.isOpen.mem_nhds hz] with x hx hxU
  rw [← hx.1]
  exact h0 x hxU

theorem contDiffOn_chartConormal : ContDiffOn ℝ ∞ (fun z =>
    chartConormal (v (F z).1 (F z).2) (derivMap e σ (F z)) (surfaceMap he F E z)) U := by
  have h1 : ContDiffOn ℝ ∞ (fun z => surfaceMap he F E z (1, 0)) U :=
    hF.contDiffOn_surfaceMap.clm_apply contDiffOn_const
  have h2 : ContDiffOn ℝ ∞ (fun z => imQ (v (F z).1 (F z).2)) U :=
    imQCLM.contDiff.comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.1 (hv.comp_contMDiffOn hF.contMDiffOn))
  refine ContDiffOn.smul ((h1.norm_sq ℝ).inv fun z hz => ?_)
    (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp_contDiffOn
      ((starQuaternionCLM.contDiff.comp_contDiffOn h1).mul h2)).clm_comp
        (hF.contDiffOn_chartNormal hσ))
  exact pow_ne_zero 2
    (norm_ne_zero_iff.2 (hF.isCurvePoint hu hu0 hv hv1 hσ h0 hz).apply_one_ne_zero)

/-- **The linearised equation at a point of the curve.** -/
private theorem curveOperator_eq [T2Space Y] (hd : IsRetraction e σ d foot R) {z : ℂ} (hz : z ∈ U)
    {g : ℂ → ℂ} (hg : ContDiffAt ℝ ∞ g z) {η : ℝ → Y → ℍ[ℝ]}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2)
    (hηv : ∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y))
    (hηs : IsTestField univ (spread σ d foot η))
    (hηg : ∀ᶠ x in 𝓝 z, η (F x).1 (F x).2 =
      chartNormal (derivMap e σ (F x)) (surfaceMap he F E x) (g x)) :
    curveOperator he u P B σ (normalField he u v σ d foot η) (F z).1 (F z).2 =
      chartConormal (v (F z).1 (F z).2) (derivMap e σ (F z)) (surfaceMap he F E z)
        (planeOperator A A' C g z) := by
  obtain ⟨N, G, J, hG, hzN, h, h1, h2, h3⟩ := hF.exists_chart hz
  have h4 := hF.norm_surfaceMap hz
  obtain ⟨h5, h6⟩ := h.self_of_nhds
  have h7 : planeOperator A A' C g z =
      planeOperator (curveLead J) (curveTurn J) (curveTerm J) g z := by
    simp only [planeOperator, h1, h2, h3]
  rw [h6] at h4
  rw [h5, h6, h7]
  refine curveOperator_chart hG hu hu0 hv hv1 hσ hzN h4 ?_ hd hg hη hηv hηs ?_
  · filter_upwards [h, hF.isOpen.mem_nhds hz] with x hx hxU
    rw [← hx.1]
    exact h0 x hxU
  · filter_upwards [h, hηg] with x hx hxg
    rwa [← hx.1, ← hx.2]

/-- **Conormal spinors are functions** in the coordinates. -/
private theorem exists_isPlaneTest {w : ℝ → Y → ℍ[ℝ]} (hw : IsTestField univ w)
    (hwc : IsConormal he u v σ w) {Q : Set ℂ} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (h : ∀ t y, σ t y = 0 → w t y ≠ 0 → (t, y) ∈ F '' Q) :
    ∃ f, IsPlaneTest U f ∧ ∀ z ∈ U, w (F z).1 (F z).2 =
      chartConormal (v (F z).1 (F z).2) (derivMap e σ (F z)) (surfaceMap he F E z) (f z) := by
  have hp (z : ℂ) (hz : z ∈ U) := hF.isCurvePoint hu hu0 hv hv1 hσ h0 hz
  obtain ⟨k, hk⟩ : ∃ k : ℂ → ℂ →L[ℝ] ℍ[ℝ], k = fun z =>
    chartConormal (v (F z).1 (F z).2) (derivMap e σ (F z)) (surfaceMap he F E z) := ⟨_, rfl⟩
  have hki (z : ℂ) (hz : z ∈ U) : k z ∈ immersive :=
    mem_immersive_of_injective ((injective_iff_map_eq_zero _).2 fun b hb => by
      have h1 := ((hp z hz).norm_chartConormal b).1
      rw [hk] at hb
      rwa [hb, norm_zero, mul_zero, norm_le_zero_iff] at h1)
  have hks : ContDiffOn ℝ ∞ k U := by
    rw [hk]
    exact hF.contDiffOn_chartConormal hu hu0 hv hv1 hσ h0
  let f : ℂ → ℂ := U.indicator fun z => leftInv (k z) (w (F z).1 (F z).2)
  have hf0 (z : ℂ) (hz : z ∉ Q) : f z = 0 := by
    by_cases hzU : z ∈ U
    · have h1 : w (F z).1 (F z).2 = 0 := by
        by_contra h2
        obtain ⟨x, hx, hxz⟩ := h _ _ (h0 z hzU).2 h2
        exact hz (hF.injOn (hQU hx) hzU hxz ▸ hx)
      simp only [f, indicator_of_mem hzU, h1, map_zero]
    · exact indicator_of_notMem hzU _
  have hws : ContDiffOn ℝ ∞ (fun z => w (F z).1 (F z).2) U :=
    contMDiffOn_iff_contDiffOn.1 (hw.1.comp_contMDiffOn hF.contMDiffOn)
  have hfs : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ U
    · have h1 : ContDiffOn ℝ ∞ (fun z => leftInv (k z) (w (F z).1 (F z).2)) U :=
        (AngularForm.contDiffOn_leftInv.comp hks hki).clm_apply hws
      exact (h1.contDiffAt (hF.isOpen.mem_nhds hz)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hF.isOpen.mem_nhds hz) fun x hx => indicator_of_mem hx _)
    · exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
        (hQ.isClosed.isOpen_compl.mem_nhds fun h1 => hz (hQU h1)) hf0)
  refine ⟨f, ⟨hfs, .intro hQ hf0, (closure_minimal (Function.support_subset_iff'.2 hf0)
    hQ.isClosed).trans hQU⟩, fun z hz => ?_⟩
  obtain ⟨b, hb⟩ := (hp z hz).exists_chartConormal_eq (w := w (F z).1 (F z).2)
    fun a b ha hb => by
      rw [← normalVector_eq_adjoint]
      exact hwc _ _ (h0 z hz).2 a b ha hb
  have h1 : k z b = w (F z).1 (F z).2 := by rw [hk, ← hb]
  have h2 : f z = b := (indicator_of_mem hz _).trans
    (by rw [← h1, leftInv_apply_self (hki z hz)])
  rw [h2, hb]

variable [T2Space Y] [CompactSpace Y] (hd : IsRetraction e σ d foot R)
include hd

/-- Functions with compact support in the coordinates extend to the product. -/
private theorem exists_isTestField {V : ℂ → ℍ[ℝ]} (hV : ContDiffOn ℝ ∞ V U) {Q : Set ℂ}
    (hQ : IsCompact Q) (hQU : Q ⊆ U) (hV0 : ∀ z ∈ U, z ∉ Q → V z = 0) :
    ∃ η : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧ (∀ z ∈ U, η (F z).1 (F z).2 = V z) ∧
      ∀ t y, σ t y = 0 → (t, y) ∉ F '' Q → η t y = 0 := by
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  exact exists_isTestField_eq (contMDiff_direction he u hu hu0) hn1 hv hv1 hσ.contMDiff hσ.imQ_mul
    hd hF.isOpen hF.contMDiffOn hF.injOn
    (fun z hz => ⟨hσ.mem_regularSet hn1 hv1 (interior_subset (h0 z hz).1) (h0 z hz).2, (h0 z hz).2⟩)
    (fun z hz => ⟨hF.mfderiv_eq hz 1, hF.mfderiv_eq hz I, hF.linearIndependent_surfaceMap hz⟩) hV hQ
    hQU hV0

/-- **The conormal spinor** of a function in the coordinates. -/
private theorem exists_conormal {f : ℂ → ℂ} (hf : IsPlaneTest U f) : ∃ w : ℝ → Y → ℍ[ℝ],
    IsTestField univ w ∧ IsConormal he u v σ w ∧
    (∀ z ∈ U, w (F z).1 (F z).2 =
      chartConormal (v (F z).1 (F z).2) (derivMap e σ (F z)) (surfaceMap he F E z) (f z)) ∧
    ∀ t y, σ t y = 0 → (t, y) ∉ F '' tsupport f → w t y = 0 := by
  obtain ⟨w, h1, h2, h3⟩ := hF.exists_isTestField hu hu0 hv hv1 hσ h0 hd
    ((hF.contDiffOn_chartConormal hu hu0 hv hv1 hσ h0).clm_apply hf.contDiff.contDiffOn)
    hf.hasCompactSupport hf.tsupport_subset fun z _ hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, map_zero]
  refine ⟨w, h1, fun t y h4 a b ha hb => ?_, h2, h3⟩
  by_cases h5 : (t, y) ∈ F '' tsupport f
  · obtain ⟨z, hz, hzt⟩ := h5
    obtain ⟨rfl, rfl⟩ : t = (F z).1 ∧ y = (F z).2 :=
      ⟨(congrArg Prod.fst hzt).symm, (congrArg Prod.snd hzt).symm⟩
    rw [h2 z (hf.tsupport_subset hz), normalVector_eq_adjoint]
    exact (hF.isCurvePoint hu hu0 hv hv1 hσ h0 (hf.tsupport_subset hz)).inner_chartConormal (f z) a
      hb
  · rw [h3 t y h4 h5, inner_zero_left]

variable (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ], ‖h‖ ≤ C * (‖R t y h‖ +
  ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
include hc

/-- **The normal field** of a function in the coordinates, and its value in the linearised
equation. -/
private theorem exists_normalField {g : ℂ → ℂ} (hg : IsPlaneTest U g) : ∃ η w : ℝ → Y → ℍ[ℝ],
    IsTestField univ η ∧ IsTestField univ w ∧
    (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) ∧
    (∀ t y, σ t y = 0 →
      w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) ∧
    (∀ z ∈ U, η (F z).1 (F z).2 = chartNormal (derivMap e σ (F z)) (surfaceMap he F E z) (g z) ∧
      w (F z).1 (F z).2 = chartConormal (v (F z).1 (F z).2) (derivMap e σ (F z))
        (surfaceMap he F E z) (planeOperator A A' C g z)) ∧
    (∀ t y, σ t y = 0 → (t, y) ∉ F '' tsupport g → η t y = 0 ∧ w t y = 0) ∧
    ∀ Ω' : Set (ℝ × Y), (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ F '' tsupport g → p ∈ Ω') →
      IsTestField Ω' (spread σ d foot η) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨η₁, h1, h2, h3⟩ := hF.exists_isTestField hu hu0 hv hv1 hσ h0 hd
    ((hF.contDiffOn_chartNormal hσ).clm_apply hg.contDiff.contDiffOn) hg.hasCompactSupport
    hg.tsupport_subset fun z _ hz => by rw [image_eq_zero_of_notMem_tsupport hz, map_zero]
  obtain ⟨η, hη⟩ : ∃ η : ℝ → Y → ℍ[ℝ],
      η = fun t y => alphaMap (v t y) (direction he u y) (η₁ t y) := ⟨_, rfl⟩
  have hηs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => η p.1 p.2 := by
    rw [hη]
    exact (contMDiff_alphaMap hn hv).clm_apply h1.1
  have hηv (t : ℝ) (y : Y) : imQ (v t y) * η t y = η t y * imQ (direction he u y) := by
    rw [hη]
    exact imQ_mul_alphaPart (hv1 t y) (hn1 y)
  have hηU (z : ℂ) (hz : z ∈ U) : η (F z).1 (F z).2 =
      chartNormal (derivMap e σ (F z)) (surfaceMap he F E z) (g z) := by
    simp only [hη, h2 z hz]
    exact (isProj_alphaMap (hv1 _ _) (hn1 _)).map_id _
      ((hF.isCurvePoint hu hu0 hv hv1 hσ h0 hz).imQ_mul _)
  have hη0 (t : ℝ) (y : Y) (hσ0 : σ t y = 0) (hty : (t, y) ∉ F '' tsupport g) : η t y = 0 := by
    simp only [hη, h3 t y hσ0 hty, map_zero]
  have hQ : IsCompact (F '' tsupport g) := IsCompact.image_of_continuousOn hg.hasCompactSupport
    (hF.contMDiffOn.continuousOn.mono hg.tsupport_subset)
  have hQr : F '' tsupport g ⊆ regularSet e σ := by
    rintro _ ⟨z, hz, rfl⟩
    have h4 := h0 z (hg.tsupport_subset hz)
    exact hσ.mem_regularSet hn1 hv1 (interior_subset h4.1) h4.2
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap hc
  have hsp (Ω' : Set (ℝ × Y)) (h : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d →
      foot p ∈ F '' tsupport g → p ∈ Ω') : IsTestField Ω' (spread σ d foot η) :=
    isTestField_spread hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0 hC hηs hQ hQr
      (fun t y h4 h5 => by_contra fun h6 => h5 (hη0 t y h4 h6)) h
  obtain ⟨w, hw⟩ : ∃ w, w = curveOperator he u P B σ (normalField he u v σ d foot η) := ⟨_, rfl⟩
  have hwQ : IsTestField (curveRegion σ d foot (F '' tsupport g)) w := hw ▸
    isTestField_curveOperator hn hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor
      (isTestField_normalField hn hv (hsp _ fun p _ h5 _ => h5))
  refine ⟨η, w, ⟨hηs, h1.2.1.mono fun p hp h4 => hp ?_, subset_univ _⟩,
    ⟨hwQ.1, hwQ.2.1, subset_univ _⟩, hηv, fun _ _ _ => by rw [hw], fun z hz => ⟨hηU z hz, ?_⟩,
    fun t y h4 h5 => ⟨hη0 t y h4 h5, by_contra fun h6 => h5 ?_⟩, hsp⟩
  · simp only [hη]
    rw [show η₁ p.1 p.2 = 0 from h4, map_zero]
  · rw [hw]
    exact hF.curveOperator_eq hu hu0 hv hv1 hσ h0 hd hz hg.contDiff.contDiffAt hηs hηv
      (hsp univ fun _ _ _ => mem_univ _)
      (Filter.eventually_of_mem (hF.isOpen.mem_nhds hz) hηU)
  · have h7 : (t, y) ∈ tsupport fun p : ℝ × Y => w p.1 p.2 :=
      subset_tsupport (fun p : ℝ × Y => w p.1 p.2) (show (t, y) ∈ _ from h6)
    have h8 : ‖σ t y‖ < d → foot (t, y) ∈ F '' tsupport g := hwQ.2.2 h7
    rw [h4, norm_zero, hd.eq_self (t, y) h4] at h8
    exact h8 hd.pos

/-- **Norms in mean square** in the coordinates. -/
private theorem curveIntegral_le [MeasurableSpace Y] [BorelSpace Y] {L : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    (hL : ContDiffOn ℝ ∞ L U)
    (hLK : ∀ z ∈ U, ∀ b, ‖b‖ ≤ K ^ 2 * ‖L z b‖ ∧ ‖L z b‖ ≤ K ^ 2 * ‖b‖) {φ : ℝ → Y → ℍ[ℝ]}
    (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2) {Q : Set ℂ} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (h : ∀ t y, σ t y = 0 → φ t y ≠ 0 → (t, y) ∈ F '' Q) {g : ℂ → ℂ}
    (hg : ∀ z ∈ U, φ (F z).1 (F z).2 = L z (g z)) :
    curveIntegral e σ foot (fun t y => ‖φ t y‖ ^ 2) ≤ K ^ 6 * ∫ z in U, ‖g z‖ ^ 2 ∧
      ∫ z in U, ‖g z‖ ^ 2 ≤ K ^ 6 * curveIntegral e σ foot fun t y => ‖φ t y‖ ^ 2 := by
  have hp (z : ℂ) (hz : z ∈ U) := hF.isCurvePoint hu hu0 hv hv1 hσ h0 hz
  have hFc := hF.contMDiffOn.continuousOn
  have hLi (z : ℂ) (hz : z ∈ U) : L z ∈ immersive :=
    mem_immersive_of_injective ((injective_iff_map_eq_zero _).2 fun b hb => by
      have h1 := (hLK z hz b).1
      rwa [hb, norm_zero, mul_zero, norm_le_zero_iff] at h1)
  have hgc : ContinuousOn g U := by
    refine ((AngularForm.contDiffOn_leftInv.comp hL hLi).continuousOn.clm_apply
      (hφ.comp_continuousOn hFc)).congr fun z hz => ?_
    show g z = leftInv (L z) (φ (F z).1 (F z).2)
    rw [hg z hz, leftInv_apply_self (hLi z hz)]
  have hg0 (z : ℂ) (hz : z ∈ U \ Q) : ‖g z‖ ^ 2 = 0 := by
    have h1 : φ (F z).1 (F z).2 = 0 := by
      by_contra h2
      obtain ⟨x, hx, hxz⟩ := h _ _ (h0 z hz.1).2 h2
      exact hz.2 (hF.injOn (hQU hx) hz.1 hxz ▸ hx)
    have h2 := (hLK z hz.1 (g z)).1
    rw [← hg z hz.1, h1, norm_zero, mul_zero] at h2
    rw [le_antisymm h2 (norm_nonneg _), zero_pow two_ne_zero]
  -- the density of the area
  set a : ℂ → ℝ := fun z => √(‖surfaceMap he F E z (1, 0)‖ ^ 2 *
    ‖surfaceMap he F E z (I, 0)‖ ^ 2 -
      ⟪surfaceMap he F E z (1, 0), surfaceMap he F E z (I, 0)⟫ ^ 2)
  have hac : ContinuousOn a U := by
    have h1 (b : ℂ × ℂ) : ContinuousOn (fun z => surfaceMap he F E z b) U :=
      hF.contDiffOn_surfaceMap.continuousOn.clm_apply continuousOn_const
    exact ((((h1 _).norm.pow 2).mul ((h1 _).norm.pow 2)).sub (((h1 _).inner (h1 _)).pow 2)).sqrt
  have h1 : curveIntegral e σ foot (fun t y => ‖φ t y‖ ^ 2) =
      ∫ z in Q, ‖φ (F z).1 (F z).2‖ ^ 2 * a z :=
    curveIntegral_eq_integral hu hu0 hv hv1 hσ hd hc hF.isOpen hQ hQU hF.contMDiffOn hF.injOn h0
      (fun z hz => ⟨hF.mfderiv_eq hz 1, hF.mfderiv_eq hz I, hF.linearIndependent_surfaceMap hz⟩)
      (hφ.norm.pow 2) fun t y h1 h2 => h t y h1 fun h3 => h2 (by simp [h3])
  have h2 : ∫ z in U, ‖g z‖ ^ 2 = ∫ z in Q, ‖g z‖ ^ 2 :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hF.isOpen.measurableSet hQU hg0
  have i1 : IntegrableOn (fun z => ‖φ (F z).1 (F z).2‖ ^ 2 * a z) Q :=
    ((((hφ.comp_continuousOn hFc).norm.pow 2).mul hac).mono hQU).integrableOn_compact hQ
  have i2 : IntegrableOn (fun z => ‖g z‖ ^ 2) Q :=
    ((hgc.norm.pow 2).mono hQU).integrableOn_compact hQ
  rw [h1, h2, ← integral_const_mul, ← integral_const_mul]
  refine ⟨setIntegral_mono_on i1 (i2.const_mul _) hQ.measurableSet fun z hz => ?_,
    setIntegral_mono_on i2 (i1.const_mul _) hQ.measurableSet fun z hz => ?_⟩
  · rw [hg z (hQU hz)]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hLK z (hQU hz) (g z)).2 2)
      (hp z (hQU hz)).sqrt_bounds.2 (Real.sqrt_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  · rw [hg z (hQU hz)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hLK z (hQU hz) (g z)).1 2).trans
      ((le_mul_of_one_le_right (sq_nonneg _) (hp z (hQU hz)).sqrt_bounds.1).trans_eq ?_)
    ring

end IsSurfaceChart

/-- **The linearised equation in a chart** with a frame of the normal planes. The products of the
conormal spinors with a tangent vector are the normal vectors, turned by the field. -/
theorem IsSurfaceChart.exists_isCurveChart [T2Space Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → ℂ →L[ℝ] ℂ} (hF : IsSurfaceChart he v K U F E A A' C)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
    (hd : IsRetraction e σ d foot R)
    (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ], ‖h‖ ≤ C * (‖R t y h‖ +
      ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖)) (hK : 1 ≤ K)
    (h0 : ∀ z ∈ U, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0) :
    ∃ k', IsCurveChart he u v σ P B d foot (K ^ 6) U F
      (fun z => (derivMap e σ (F z)).comp (E z)) k' A A' C ∧ ∀ z ∈ U, ∀ (b : ℂ) (h : ℍ[ℝ]),
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) h →
          h * k' z b = imQ (v (F z).1 (F z).2) * derivMap e σ (F z) (E z b) := by
  have hp (z : ℂ) (hz : z ∈ U) := hF.isCurvePoint hu hu0 hv hv1 hσ h0 hz
  have hk : (fun z => (derivMap e σ (F z)).comp (E z)) =
      fun z => chartNormal (derivMap e σ (F z)) (surfaceMap he F E z) :=
    funext fun z => by rw [chartNormal, surfaceMap, ContinuousLinearMap.coprod_comp_inr]
  rw [hk]
  refine ⟨fun z => chartConormal (v (F z).1 (F z).2) (derivMap e σ (F z)) (surfaceMap he F E z),
    ⟨fun g hg => hF.exists_normalField hu hu0 hv hv1 hσ h0 hd hc hg,
    fun η hη hηs hηv g z hz hg h =>
      hF.curveOperator_eq hu hu0 hv hv1 hσ h0 hd hz hg hη.1 hηv hηs h,
    fun w hw hwc Q hQ hQU h => hF.exists_isPlaneTest hu hu0 hv hv1 hσ h0 hw hwc hQ hQU h,
    fun f hf => hF.exists_conormal hu hu0 hv hv1 hσ h0 hd hf, fun φ hφ Q hQ hQU h g hg => ?_⟩,
    fun z hz b h hh => ?_⟩
  · rcases hg with hg | hg
    · refine hF.curveIntegral_le hu hu0 hv hv1 hσ h0 hd hc (hF.contDiffOn_chartNormal hσ)
        (fun z hz b => ?_) hφ hQ hQU h hg
      obtain ⟨h1, h2⟩ := (hp z hz).norm_chartNormal b
      have h3 : K ≤ K ^ 2 := le_self_pow₀ hK two_ne_zero
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)),
        h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))⟩
    · exact hF.curveIntegral_le hu hu0 hv hv1 hσ h0 hd hc
        (hF.contDiffOn_chartConormal hu hu0 hv hv1 hσ h0)
        (fun z hz b => (hp z hz).norm_chartConormal b) hφ hQ hQU h hg
  · have h1 : h = surfaceMap he F E z (1, 0) :=
      injective_tangentVector he (hh.symm.trans (hF.mfderiv_eq hz 1))
    rw [h1, (hp z hz).mul_chartConormal, ← congrFun hk z, ContinuousLinearMap.comp_apply]

/-- Near a point of a chart all zeros of the section are in the chart. -/
theorem IsSurfaceChart.eventually_mem_image [T2Space Y] [CompactSpace Y] {K : ℝ} {U : Set ℂ}
    {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ}
    (hF : IsSurfaceChart he v K U F E A A' C) (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (h0 : ∀ z ∈ U, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0) {z : ℂ} (hz : z ∈ U) {V : Set ℂ}
    (hV : V ∈ 𝓝 z) : ∀ᶠ x : ℝ × Y in 𝓝 (F z), σ x.1 x.2 = 0 → x ∈ F '' V :=
  hS.eventually_mem_image hF.isOpen hF.contMDiffOn h0 hz (hF.mfderiv_eq hz 1) (hF.mfderiv_eq hz I)
    (hF.linearIndependent_surfaceMap hz) hV

/-- Coordinates of the product in which the curve is a part of the first complex line. -/
theorem IsComplexChart.isSurfaceChart {N : Set (ℂ × ℂ)} {G : ℂ × ℂ → ℝ × Y}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hG : IsComplexChart he v N G J) {K : ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hUN : ∀ z ∈ U, (z, 0) ∈ N) (hGi : InjOn (fun z => G (z, 0)) U)
    (hGK : ∀ z ∈ U, ∀ a : ℂ × ℂ, ‖a‖ ≤ K * ‖boxQuaternion he G (z, 0) a‖ ∧
      ‖boxQuaternion he G (z, 0) a‖ ≤ K * ‖a‖) :
    IsSurfaceChart he v K U (fun z => G (z, 0))
      (fun z => (boxQuaternion he G (z, 0)).comp (.inr ℝ ℂ ℂ)) (curveLead J) (curveTurn J)
      (curveTerm J) where
  isOpen := hU
  injOn := hGi
  exists_isComplexChart z hz := by
    refine ⟨N ∩ Prod.fst ⁻¹' U, G, J, ⟨hG.isOpen.inter (hU.preimage continuous_fst),
      hG.contMDiffOn.mono inter_subset_left, hG.contDiffOn.mono inter_subset_left,
      fun x hx => hG.leftMul_apply x hx.1⟩, ⟨hUN z hz, hz⟩,
      fun x hx => ⟨hx.2, rfl, fun b => ?_, rfl, rfl, rfl⟩⟩
    exact (boxDeriv_eq_mfderiv (mdifferentiableAt_chart hG hx.1) _).symm.trans
      (tangentVector_boxQuaternion _ _ _).symm
  norm_le z hz a b h ha := by
    have h1 := mfderiv_graph_eq hG (f := fun _ => 0) (differentiableAt_const (0 : ℂ)) (hUN z hz) a
    have h2 : h = boxQuaternion he G (z, 0) (a, 0) :=
      injective_tangentVector he (ha.symm.trans (by simpa using h1))
    have h3 := hGK z hz (a, b)
    have h4 : (a, b) = (a, 0) + (0, b) := by simp
    rw [h2]
    rwa [h4, map_add, ← h4] at h3

end SeibergWitten.VortexSurface
