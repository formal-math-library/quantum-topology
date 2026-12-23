/-
The angular form of an embedded manifold and the pull-backs with a bump.
-/
import Canon.Lemmas.StatementNotions.SeamAgreement.InnerForm
import Canon.Lemmas.FieldTheoryResults.BVBFV.ImageParametrix
import Canon.StatementNotions.AngularForm
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The angular form and the pull-backs with a bump

The angular form of an embedded manifold is the pull-back, by the difference of the embedding, of
the angular form made with any radial bump, up to a smooth form.

## Main results

* `StatementNotions.angularForm_eq`: the equality.
* `StatementNotions.isSmoothForm_innerPullback`: the difference is smooth.
-/

open MeasureTheory Module Set Function Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

open AngularForm BVBFV FieldTheoryResults.BVBFV

/-- The orthogonal projection onto the range. -/
theorem starProjection_range {d N : ℕ} {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hA : A ∈ immersive) :
    (LinearMap.range A.toLinearMap).starProjection = rangeProj A := by
  refine ContinuousLinearMap.ext fun v => (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (LinearMap.mem_range_self A.toLinearMap (leftInv A v)) ?_)
  rintro _ ⟨x, rfl⟩
  exact inner_sub_rangeProj hA v x

/-- A family of alternating forms is integrable if its values are. -/
theorem integrable_of_apply {X α : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace α] {μ : Measure α} {k : ℕ}
    {F : α → X [⋀^Fin k]→L[ℝ] ℝ} (h : ∀ v, Integrable (fun a => F a v) μ) : Integrable F μ := by
  let b := finBasis ℝ X
  let ev : (X [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] ((Fin k → Fin (finrank ℝ X)) → ℝ) :=
    { toFun := fun f s => f fun i => b (s i)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hinj : Injective ev := fun f g hfg => ContinuousAlternatingMap.toAlternatingMap_injective
    (b.ext_alternating fun s _ => congrFun hfg s)
  obtain ⟨L, hL⟩ := ev.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  refine (L.toContinuousLinearMap.integrable_comp
    (Integrable.of_eval fun s => h fun i => b (s i))).congr (Eventually.of_forall fun a => ?_)
  exact DFunLike.congr_fun hL (F a)

variable {n N : ℕ} {P : PolarisedManifold n}

theorem tangentVolume_apply {e : P.M → EuclideanSpace ℝ (Fin N)} {y : P.M}
    (h : differentialAt e y ∈ immersive) (v : Fin (n + 1) → EuclideanSpace ℝ (Fin N)) :
    tangentVolume e y v = chartSign P y *
      (√(LinearMap.det ((differentialAt e y).adjoint ∘L differentialAt e y).toLinearMap) *
        detForm (stdBasis (n + 1)) fun i => leftInv (differentialAt e y) (v i)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set A := differentialAt e y
  set g := LinearMap.det (A.adjoint ∘L A).toLinearMap
  have hg : 0 < g := by
    have h0 : A.toLinearMap.normDet ≠ 0 := fun h0 => LinearMap.normDet_eq_zero_iff_ker_ne_bot.1 h0
      (LinearMap.ker_eq_bot.2 (injective_of_mem_immersive h))
    exact (pow_pos (A.toLinearMap.normDet_nonneg.lt_of_ne' h0) 2).trans_eq A.normDet_sq
  have h1 : ∀ v, A.adjoint v = gramMap A (leftInv A v) := fun v =>
    (DFunLike.congr_fun (Ring.mul_inverse_cancel (gramMap A) h) (A.adjoint v)).symm
  have h2 : ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation.volumeFormL rfl)
      (fun i => A.adjoint (v i)) = g * detForm (stdBasis (n + 1)) fun i => leftInv A (v i) := by
    simp only [h1]
    refine Eq.trans ?_ (det_comp_stdBasis (gramMap A) fun i => leftInv A (v i))
    exact DFunLike.congr_fun
      ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation.volumeForm_robust
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) rfl) _
  refine (congrArg (chartSign P y / √g * ·) h2).trans ?_
  have h3 : g / √g = √g := Real.div_sqrt
  rw [← mul_assoc, div_mul_eq_mul_div, mul_div_assoc, h3, mul_assoc]

/-- The differential of the difference of a map at the two points. -/
theorem mfderiv_mapDifference {e : P.M → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) (q : P.M × P.M)
    (v : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N)))
        (mapDifference e e) q v =
      ((v.2, differentialAt e q.1 v.1 - differentialAt e q.2 v.2) :
        EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N)) := by
  have hd : ∀ x, MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x :=
    fun x => he.mdifferentiableAt (by simp)
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  have h1 : MDifferentiableAt II 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (fun x : P.M × P.M => e x.1) q :=
    (hd q.1).comp q mdifferentiableAt_fst
  have h2 : MDifferentiableAt II 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (fun x : P.M × P.M => e x.2) q :=
    (hd q.2).comp q mdifferentiableAt_snd
  show mfderiv II ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (fun x : P.M × P.M =>
    (x.2, ((fun y : P.M × P.M => e y.1) - fun y : P.M × P.M => e y.2) x)) q v = _
  rw [mfderiv_prodMk mdifferentiableAt_snd (h1.sub h2), mfderiv_snd]
  refine Prod.ext rfl ((DFunLike.congr_fun (mvfderiv_sub (I := II) h1 h2) v).trans ?_)
  show mvfderiv II (e ∘ Prod.fst) q v - mvfderiv II (e ∘ Prod.snd) q v = _
  simp only [mvfderiv]
  rw [mfderiv_comp q (hd q.1) mdifferentiableAt_fst, mfderiv_comp q (hd q.2) mdifferentiableAt_snd,
    mfderiv_fst, mfderiv_snd]
  rfl

variable (A : AngularForm.Data (𝓡∂ (n + 1)) P.M N)

/-- The pull-back of the inner part by the difference of the immersion. -/
def innerPullback : P.PairForm n :=
  Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (mapDifference A.e A.e) (innerForm A)

/-- **It is smooth.** -/
theorem isSmoothForm_innerPullback :
    Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (innerPullback A) :=
  (isSmoothForm_innerForm A).pullback (contMDiff_mapDifference A.contMDiff_e A.contMDiff_e)

/-- **The angular form** is the pull-back of the one made with a radial bump, and the inner part. -/
theorem angularForm_eq (ho : A.orientation = P.orientation) (hs : ∀ x, A.s x = 0)
    (hr : ∀ x y, ‖x‖ = ‖y‖ → A.g x = A.g y) (q : P.M × P.M) :
    angularForm A.e q = angularPullback A A.e A.e q + innerPullback A q := by
  obtain ⟨x, y⟩ := q
  set u := A.e x - A.e y
  set δ := A.jet y
  have hδ : δ.1 ∈ immersive := A.derivAt_mem_immersive y
  have hs' : δ.2.2 = 0 := by
    have h0 : A.s = fun _ => 0 := funext hs
    refine Prod.ext (hs y) ?_
    show mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) A.s y = 0
    rw [h0, mfderiv_const]
  have hsign : A.chartSign y = chartSign P y := by
    rw [AngularForm.Data.chartSign, ho]
    rfl
  -- the tangential motions
  let ζ : (Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) →
      Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin N) := fun ξ i =>
    ((ξ i).2, differentialAt A.e x (ξ i).1 - differentialAt A.e y (ξ i).2)
  set κ := (N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹
  set D : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ]
      EuclideanSpace ℝ (Fin N) := mfderiv (𝓡∂ (n + 1))
    𝓘(ℝ, EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
      (fun y => (tangentPlane A.e y).starProjection) y with hD
  have hDδ : D = δ.2.1 := by
    rw [hD, show (fun y => (tangentPlane A.e y).starProjection) = A.proj from
      funext fun y => starProjection_range (A.derivAt_mem_immersive y)]
    rfl
  let F : (tangentPlane A.e y)ᗮ →
      (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ :=
    fun c => (‖u + c‖ ^ N)⁻¹ • ((tangentVolume A.e y).curryLeft u).compContinuousLinearMap
      (differentialAt A.e x ∘L ContinuousLinearMap.fst ℝ _ _ -
        (differentialAt A.e y + D.flip c) ∘L ContinuousLinearMap.snd ℝ _ _)
  have hF : ∀ c ξ, κ * F c ξ = chartSign P y *
      (√(LinearMap.det (δ.1.adjoint ∘L δ.1).toLinearMap) *
        (κ * (‖u + c‖ ^ N)⁻¹ * rayVolume δ u (ζ ξ) 1 c)) := fun c ξ => by
    have h1 := tangentVolume_apply (e := A.e) (y := y) hδ (Fin.cons u fun i =>
      differentialAt A.e x (ξ i).1 - (differentialAt A.e y (ξ i).2 + D (ξ i).2 c))
    have h2 : (detForm (stdBasis (n + 1)) fun i => leftInv (differentialAt A.e y)
        ((Fin.cons u fun i => differentialAt A.e x (ξ i).1 -
          (differentialAt A.e y (ξ i).2 + D (ξ i).2 c) : Fin (n + 1) → _) i)) =
        rayVolume δ u (ζ ξ) 1 c := by
      refine congrArg (detForm (stdBasis (n + 1))) (funext fun i => Fin.cases rfl (fun i => ?_) i)
      show leftInv δ.1 _ = leftInv δ.1 _
      rw [hDδ, one_smul, sub_sub]
      rfl
    refine (congrArg (fun t : ℝ => κ * ((‖u + c‖ ^ N)⁻¹ * t)) h1).trans ?_
    rw [h2]
    show κ * ((‖u + c‖ ^ N)⁻¹ * (chartSign P y * (√(LinearMap.det
      (δ.1.adjoint ∘L δ.1).toLinearMap) * rayVolume δ u (ζ ξ) 1 c))) = _
    ring
  have hL : angularForm A.e (x, y) = ∫ c, κ • F c := by
    rw [integral_smul]
    rfl
  refine ContinuousAlternatingMap.ext fun ξ => ?_
  -- the two pull-backs together
  have hR : (angularPullback A A.e A.e (x, y) + innerPullback A (x, y)) ξ = A.chartSign y *
      (radialValue (thomValue A.g δ) 1 u +
        ∫ ρ in (0 : ℝ)..1, radialKernel (thomValue A.g δ) u ρ) (ζ ξ) := by
    have h1 : (fun i => mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        ((𝓡∂ (n + 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (mapDifference A.e A.e) (x, y) (ξ i)) =
          ζ ξ := funext fun i => mfderiv_mapDifference A.contMDiff_e (x, y) (ξ i)
    refine (congrArg₂ (fun s t : ℝ => s + t) (congrArg (A.angular (y, u)) h1)
      (congrArg (innerForm A (y, u)) h1)).trans ?_
    exact (mul_add (A.chartSign y) _ _).symm
  rw [hR, hL, hsign]
  by_cases hu : rangeProj δ.1 u = 0
  · have hu' : leftInv δ.1 u = 0 := by rw [← leftInv_rangeProj hδ, hu, map_zero]
    have h1 : ∀ c, κ • F c = 0 := fun c => ContinuousAlternatingMap.ext fun ξ => (hF c ξ).trans (by
      rw [rayVolume_eq_zero hu', mul_zero, mul_zero, mul_zero]; rfl)
    have h2 : ∀ ρ, radialKernel (thomValue A.g δ) u ρ = 0 := fun ρ =>
      ContinuousAlternatingMap.ext fun ξ => by
        rw [radialKernel_thomValue_apply A.contDiff_g A.support_g hδ hs']
        simp only [rayVolume_eq_zero hu', mul_zero, integral_zero]
        rfl
    simp only [h1, radialValue, h2, integral_zero, intervalIntegral.integral_zero, add_zero]
    exact (mul_zero _).symm
  · rw [← radialValue_zero_eq_add A.contDiff_g A.support_g hδ hu]
    have h := radialValue_zero_apply A.contDiff_g A.support_g hr A.integral_g hδ hs' hu
    have hint : Integrable fun c => κ • F c := integrable_of_apply fun ξ => by
      refine (((h (ζ ξ)).1.const_mul _).const_mul (chartSign P y)).congr
        (Eventually.of_forall fun c => (hF c ξ).symm)
    refine ((ContinuousAlternatingMap.apply ℝ _ ℝ ξ).integral_comp_comm hint).symm.trans ?_
    rw [(h (ζ ξ)).2, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun c => hF c ξ)

end StatementNotions
