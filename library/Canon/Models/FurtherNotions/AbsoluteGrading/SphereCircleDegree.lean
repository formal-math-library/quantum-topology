/-
The absolute degrees of the generators of `S² × S¹`.
-/
import Canon.Lemmas.HeegaardFloer.TorsionChernClass
import Canon.Lemmas.FurtherNotions.AbsoluteGrading.ExactEnd
import Canon.Models.FurtherTheory.LensDegree.LensGenerators
import Canon.Models.FurtherNotions.AbsoluteGrading.SphereCross
import Canon.Models.FurtherNotions.AbsoluteGrading.WaveTriangles
import Canon.Models.FurtherNotions.PlusHomology.TorsionClass

/-!
# The degrees of the generators of `S² × S¹`

The two-handle cobordism of the unknot with the framing zero leads from the three-sphere to
`S² × S¹`.  Its number `(c₁² - 2 χ - 3 σ) / 4` is `-1 / 2` for every class of triangles that ends in
the diagram with two crossings.  A class of index zero off the basepoint ends in one crossing and
one of index `-1` in the other, so these have the degrees `-1 / 2` and `1 / 2`.

## Main results

* `FurtherNotions.AbsoluteGrading.isTwoHandleTriple`: the triple of the cobordism.
* `FurtherNotions.AbsoluteGrading.deg_sphereCircle`: the degrees of the two generators.
-/

open scoped Manifold ContDiff Real
open Set hiding inclusion
open HeegaardFloer FloerAnalysis FloerAnalysis.FramedUnknot FloerAnalysis.TorusTranslate
open FurtherTheory.OrientationSystems.SphereCircle
open SphereCircleFinger (half upperCurve inclusion bigons)
open FurtherNotions.ChernSquare (single)

noncomputable section

namespace FurtherNotions.AbsoluteGrading

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold Manifold3.finrank_real_complexPlane_eq_three_add_one

/-- The upper circle is the wave from the angle `π` on. -/
theorem upperCurve_apply (i : Fin 1) (u : Circle) : upperCurve i u = wave i (u * half) :=
  Prod.ext rfl (by simp [upperCurve, SineBigon.wave, wave, TorusCircles.graphCurve, AngleTorus.mk])

/-- The upper circle and the wave have the same points. -/
theorem range_upperCurve : range ∘ upperCurve = range ∘ wave := funext fun i => by
  rw [Function.comp_apply, funext (upperCurve_apply i)]
  exact (Equiv.mulRight half).surjective.range_comp (wave i)

/-- The velocity of the upper circle. -/
theorem velocity_upperCurve (i : Fin 1) (u : Circle) :
    velocity (upperCurve i) u = velocity (wave i) (u * half) := by
  rw [funext (upperCurve_apply i)]
  exact SphereCircleFinger.velocity_mul_right (wave i) half u

/-- **The circles are a pointed triple.** -/
theorem isPointedTriple : IsPointedTriple curveA dual upperCurve point := by
  obtain ⟨hS, ha, hb, hc, hab, hac, hbc, htri⟩ :=
    ChernSquare.isPointedTriple ChernSquare.point_mem_offTriple
  have hC : Manifold3.circleSet upperCurve = Manifold3.circleSet wave :=
    congrArg (fun f : Fin 1 → Set AngleTorus => ⋃ i, f i) range_upperCurve
  have hcross : ∀ {γ : Circle → AngleTorus} {j s t},
      crossingSign γ (upperCurve j) s t = crossingSign γ (wave j) s (t * half) := by
    intro γ j s t
    rw [crossingSign, velocity_upperCurve, crossingSign]
  refine ⟨hS, ha, hb, ⟨fun i => ?_, fun i j h => absurd (Subsingleton.elim i j) h, hC ▸ hc.2.2.1,
    hC ▸ hc.2.2.2⟩, hab, fun i j s t e => ?_, fun i j s t e => ?_, hC ▸ htri⟩
  · have : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
    exact SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
      (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl)
      (SphereCircleFinger.isCurveFamily_upperCurve.injective i)
      (SphereCircleFinger.contMDiff_upperCurve i)
      (SphereCircleFinger.isCurveFamily_upperCurve.velocity_ne_zero i)
  · rw [hcross]
    exact hac i j s _ (e.trans (upperCurve_apply j t))
  · rw [hcross]
    exact hbc i j s _ (e.trans (upperCurve_apply j t))

/-- **The triple has one component.** -/
theorem isTwoHandleTriple : IsTwoHandleTriple curveA dual upperCurve point 1 := by
  refine ⟨isPointedTriple, 1, Finset.univ, rfl, fun i j hj => absurd (Subsingleton.elim _ _) hj,
    fun i _ => ?_, fun i hi => absurd (Finset.mem_univ i) hi⟩
  have h : range (upperCurve 0) = range (wave 0) := congrFun range_upperCurve 0
  obtain rfl := Subsingleton.elim 0 i
  rw [Subsingleton.elim ((1 : Equiv.Perm (Fin 1)) 0) 0, h, ChernSquare.inter_dual_wave,
    ncard_singleton]

/-- The circles of the last end cross once in each direction. -/
theorem algebraicIntersection_upperCurve :
    algebraicIntersection (curveA 0) (upperCurve 0) = 0 := by
  rw [← algebraicIntersection_eq_zero]
  refine finsum_mem_eq_of_bijOn _ (((Equiv.refl Circle).prodCongr (Equiv.mulRight half)).bijOn
    fun p => ?_) fun p _ => ?_
  · exact Eq.congr_right (upperCurve_apply 0 p.2).symm
  · rw [crossingSign, velocity_upperCurve]
    rfl

/-- No periodic domain has a part of the line `x = π / 2` in its boundary. -/
theorem eq_zero_of_hasPeriodicBoundary {P : AngleTorus → ℤ} {ja jb jc : Fin 1 → ℤ}
    (h : HasPeriodicBoundary curveA dual upperCurve point P ja jb jc) : jb = 0 := by
  have e := isPointedTriple.sum_boundary_left h 0
  rw [Fin.sum_univ_one, Fin.sum_univ_one, algebraicIntersection_upperCurve,
    ChernSquare.algebraicIntersection_curveA_dual, mul_one, mul_zero, add_zero] at e
  exact funext fun i => Subsingleton.elim 0 i ▸ e

/-- The first circle is the lower circle of the diagram. -/
theorem range_curveA : range ∘ curveA = range ∘ SphereCircleFinger.lowerCurve :=
  range_curves.1.symm

/-- The generators are common points of the first and last circles. -/
theorem mem_torus {x : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus (range ∘ SphereCircleFinger.lowerCurve) ∩ torus (range ∘ upperCurve)) :
    x ∈ torus (range ∘ curveA) ∩ torus (range ∘ upperCurve) := by
  rwa [range_curveA]

/-- A class of disks from a crossing to itself has index zero, and multiplicity zero at the
basepoint. -/
theorem eq_two_mul_of_loop {v : SymmetricProductSpace AngleTorus 1}
    (hv : v ∈ torus (range ∘ curveA) ∩ torus (range ∘ upperCurve))
    (γ : WhitneyClass (torus (range ∘ curveA)) (torus (range ∘ upperCurve)) v v) {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ curveA) (range ∘ upperCurve) γ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ curveA) (range ∘ upperCurve) point
      γ n) : μ = 2 * n := by
  have key : ∀ b : Fin 1 → Set AngleTorus, b = range ∘ SineBigon.wave 1 →
      point ∈ offCurves (range ∘ TorusSlopes.flat) b →
      v ∈ torus (range ∘ TorusSlopes.flat) ∩ torus b →
      ∀ (γ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus b) v v) {μ n : ℤ},
        IsMaslovIndex (range ∘ TorusSlopes.flat) b γ μ →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ TorusSlopes.flat) b point γ n →
          μ = 0 ∧ n = 0 := by
    rintro _ rfl hz hv γ μ n hμ hn
    obtain ⟨f, hf⟩ := exists_isDomain γ
    obtain ⟨m, hm⟩ := FloerTheory.SphereCircleVertex.domain_loop (x := ⟨v, hv⟩) hf
    refine ⟨((SineBigon.isMaslovIndex_iff_height ⟨v, hv⟩ ⟨v, hv⟩ γ μ).1 hμ).trans (sub_self _),
      ((hf _ hz _).1 hn).trans ((hm _ hz).trans ?_)⟩
    rw [← bigons_inclusion, show inclusion point = SphereCircleFinger.outerPoint from
      SphereCircleFinger.inclusion_torusBasepoint, SphereCircleFinger.bigons_outerPoint.2, mul_zero]
  obtain ⟨rfl, rfl⟩ := key _ range_curves.2 (fun h => h.elim isPointedTriple.2.1.2.2.2
    isPointedTriple.2.2.2.1.2.2.2) hv γ hμ hn
  rfl

/-- The one common point of the line `x = π / 2` and the wave is the top generator. -/
theorem isTopIntersectionPoint :
    IsTopIntersectionPoint (range ∘ dual) (range ∘ upperCurve) point (single (π / 2) 1) := by
  have hθ : range (dual 0) ∩ range (upperCurve 0) =
      {AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp 1)} := by
    rw [show range (upperCurve 0) = range (wave 0) from congrFun range_upperCurve 0,
      ChernSquare.inter_dual_wave]
  have hmem : single (π / 2) 1 ∈ torus (range ∘ dual) ∩ torus (range ∘ upperCurve) :=
    ⟨SineBigon.single_mem_torus_iff.2 (hθ.superset rfl).1,
      SineBigon.single_mem_torus_iff.2 (hθ.superset rfl).2⟩
  refine ⟨hmem, fun θ' hθ' => ?_⟩
  obtain ⟨⟨q, hq, rfl⟩, hq'⟩ := id hθ'
  obtain rfl : q = fun _ => AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp 1) := by
    have e : q = fun _ => q 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [e] at hq' ⊢
    exact funext fun _ => hθ.subset ⟨hq 0, SineBigon.single_mem_torus_iff.1 hq'⟩
  obtain ⟨-, -, hb, hc, -, -, hbc, -⟩ := isPointedTriple
  have : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by
    first
      | exact_mod_cast le_top
      | simp
  have hexp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := by
    first
      | exact contMDiff_circleExp
      | exact contMDiff_circleExp.of_le le_top
  have hbs : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (dual i) := fun i => by
    first
      | exact (hb.1 i).contMDiff
      | exact (hb.1 i).isImmersion.contMDiff
  have hcs : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (upperCurve i) := fun i => by
    first
      | exact (hc.1 i).contMDiff
      | exact (hc.1 i).isImmersion.contMDiff
  have hv : ∀ i s, velocity (dual i) s ≠ 0 := by
    intro i s h0
    -- a smooth left inverse of the circle near the point
    obtain ⟨G, hG, hGs⟩ : ∃ G : AngleTorus → Circle,
        ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ G (dual i s) ∧ ∀ᶠ u in nhds s, G (dual i u) = u := by
      have h := (hb.1 i).isImmersion.isImmersionAt s
      let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        (ContinuousLinearMap.fst ℝ _ _).comp h.equiv.symm.toContinuousLinearMap
      have hL : ∀ u ∈ h.domChart.source, L (h.codChart (dual i u)) = h.domChart u := by
        intro u hu
        have hu' : u ∈ (h.domChart.extend (𝓡 1)).source := by
          rwa [OpenPartialHomeomorph.extend_source]
        have e := h.writtenInCharts ((h.domChart.extend (𝓡 1)).map_source hu')
        have e' : h.codChart (dual i (h.domChart.symm (h.domChart u))) =
            h.equiv (h.domChart u, 0) := e
        rw [h.domChart.left_inv hu] at e'
        show (h.equiv.symm (h.codChart (dual i u))).1 = h.domChart u
        rw [e', ContinuousLinearEquiv.symm_apply_apply]
      have h₁ := (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).contMDiffAt
        (h.codChart.open_source.mem_nhds h.mem_codChart_source)
      have h₂ := (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).contMDiffAt
        (h.domChart.open_target.mem_nhds (h.domChart.map_source h.mem_domChart_source))
      refine ⟨fun p => h.domChart.symm (L (h.codChart p)),
        h₂.comp_of_eq (L.contMDiff.contMDiffAt.comp _ h₁) (hL s h.mem_domChart_source), ?_⟩
      filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with u hu
      exact (congrArg h.domChart.symm (hL u hu)).trans (h.domChart.left_inv hu)
    have hk : ∀ p : AngleTorus, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ p) p := fun p =>
      contMDiffOn_chart.contMDiffAt (chart_source_mem_nhds ℂ p)
    have hks : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ (dual i s)).symm
        (chartAt ℂ (dual i s) (dual i s)) :=
      contMDiffOn_chart_symm.contMDiffAt
        ((chartAt ℂ (dual i s)).open_target.mem_nhds (mem_chart_target ℂ (dual i s)))
    have hl : (chartAt ℂ (dual i s)).symm (chartAt ℂ (dual i s) (dual i s)) = dual i s :=
      (chartAt ℂ (dual i s)).left_inv (mem_chart_source ℂ (dual i s))
    have hm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun θ : ℝ => s * Circle.exp θ :=
      contMDiff_const.mul hexp
    have hm0 : s * Circle.exp 0 = s := by rw [Circle.exp_zero, mul_one]
    let a : ℝ → ℂ := fun θ => chartAt ℂ (dual i s) (dual i (s * Circle.exp θ))
    let F : ℂ → ℂ := fun z =>
      chartAt ℂ (upperCurve i s) (upperCurve i (G ((chartAt ℂ (dual i s)).symm z)))
    have da : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ a 0 :=
      (hk (dual i s)).comp_of_eq ((hbs i).comp hm).contMDiffAt (congrArg (dual i) hm0)
    have h0' : deriv a 0 = 0 := h0
    have ha : HasDerivAt a 0 0 :=
      ((contMDiffAt_iff_contDiffAt.1 (da.of_le h1)).differentiableAt
        (by simp)).hasDerivAt.congr_deriv h0'
    have a0 : a 0 = chartAt ℂ (dual i s) (dual i s) :=
      congrArg (fun u => chartAt ℂ (dual i s) (dual i u)) hm0
    have hx : upperCurve i (G ((chartAt ℂ (dual i s)).symm
        (chartAt ℂ (dual i s) (dual i s)))) = upperCurve i s := by
      rw [hl, hGs.self_of_nhds]
    have dF : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F (a 0) := by
      rw [a0]
      exact (hk (upperCurve i s)).comp_of_eq
        ((hcs i).contMDiffAt.comp _ (hG.comp_of_eq hks hl)) hx
    have hd : HasDerivAt (F ∘ a) 0 0 :=
      (((contMDiffAt_iff_contDiffAt.1 (dF.of_le h1)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt 0 ha).congr_deriv (map_zero _)
    have ht : Filter.Tendsto (fun θ : ℝ => s * Circle.exp θ) (nhds 0) (nhds s) :=
      hm.continuous.tendsto' 0 s hm0
    have hsrc : dual i ⁻¹' (chartAt ℂ (dual i s)).source ∈ nhds s :=
      (hbs i).continuous.continuousAt.preimage_mem_nhds (chart_source_mem_nhds ℂ (dual i s))
    have he : (fun θ : ℝ => chartAt ℂ (upperCurve i s) (upperCurve i (s * Circle.exp θ)))
        =ᶠ[nhds 0] F ∘ a := by
      filter_upwards [ht.eventually_mem hsrc, ht.eventually hGs] with θ h₁ h₂
      have h₁' : dual i (s * Circle.exp θ) ∈ (chartAt ℂ (dual i s)).source := h₁
      show chartAt ℂ (upperCurve i s) (upperCurve i (s * Circle.exp θ)) =
        chartAt ℂ (upperCurve i s) (upperCurve i (G ((chartAt ℂ (dual i s)).symm
          (chartAt ℂ (dual i s) (dual i (s * Circle.exp θ))))))
      rw [(chartAt ℂ (dual i s)).left_inv h₁', h₂]
    exact SphereCircleFinger.isCurveFamily_upperCurve.velocity_ne_zero i s
      (hd.congr_of_eventuallyEq he).deriv
  exact ⟨_, 0, 0, MaslovSplice.maslovIndex_refl
      (by
        constructor
        all_goals first
          | exact fun i => (hb.1 i).isEmbedding.injective
          | exact fun i => ((hbs i).comp hexp).of_le h1
          | exact hv
          | exact hb.2.1
          | exact fun i j h => absurd (Subsingleton.elim i j) h
          | simp [velocity, dual])
      SphereCircleFinger.isCurveFamily_upperCurve
      (by
        intro i j s t e h0
        refine hbc i j s t e ?_
        first
          | (rw [crossingSign, h0]; done)
          | (rw [crossingSign, h0]; simp; done)
          | simp [crossingSign, h0]) hmem,
    hasClassMultiplicity_refl (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p')
      (fun k hk => hb.2.2.2 (mem_iUnion.2 ⟨k, hk⟩)) hmem (Equiv.apply_symm_apply _ _),
    by simp [degreeDrop]⟩

/-- The identity of the torus matches the lower halves of the two diagrams. -/
theorem hasSameLowerHalf (hz : inclusion point ∈ SphereCircleFinger.offCircles) :
    HasSameLowerHalf crossDiagram (diagram hz) (Diffeomorph.refl 𝓘(ℝ, ℂ) AngleTorus ∞) := by
  have hd : ∀ x : AngleTorus, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (Diffeomorph.refl 𝓘(ℝ, ℂ) AngleTorus ∞) x : ℂ →L[ℝ] ℂ).det := fun x => by
    rw [Diffeomorph.coe_refl, mfderiv_id]
    exact one_pos.trans_eq (LinearMap.det_id (A := ℝ) (M := ℂ)).symm
  exact ⟨hd, congrArg range range_curveA, rfl⟩

/-- The degree of the crossing in which the triangle of index `μ` ends. -/
theorem deg_eq_of_lastAngle {deg : DegreeFamily} (h₀ : HasSphereBottomZero deg)
    (hc : HasCobordismDegrees deg) (hz : inclusion point ∈ SphereCircleFinger.offCircles)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {μ : ℤ} (hμ : 2 * (μ : ℝ) = ε - 1) (y : (diagram hz).Generator)
    (hy : single (lastAngle ε) 0 = y.1) : deg (diagram hz) y = -1 / 2 - μ := by
  obtain ⟨s, hs⟩ := exists_spinGenerators_eq_univ hz
  have hys : y ∈ (diagram hz).spinGenerators s := hs ▸ mem_univ y
  have hb : bigons (inclusion point) = 0 :=
    (congrArg bigons SphereCircleFinger.inclusion_torusBasepoint).trans
      SphereCircleFinger.bigons_outerPoint.2
  obtain ⟨ψ, hψ, hn⟩ : ∃ ψ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ dual))
      (torus (range ∘ upperCurve)) (single (π / 2) 0) (single (π / 2) 1) (single (lastAngle ε) 0),
      IsTriangleIndex (range ∘ curveA) (range ∘ dual) (range ∘ upperCurve) ψ μ ∧
        IsTriangleMultiplicity point ψ 0 := by
    rw [range_upperCurve]
    exact exists_waveTriangle hε hμ
  have hv := mem_torus (hy ▸ y.2)
  obtain ⟨hs₀, hd₀⟩ := deg_crossGenerator h₀
    (Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single)
  have key := hc.1 crossDiagram (diagram hz) _ s (Diffeomorph.refl 𝓘(ℝ, ℂ) AngleTorus ∞)
    rfl upperCurve 1 crossGenerator y (single (π / 2) 1)
    (fun _ => AngleTorus.mk (Circle.exp (lastAngle ε)) (Circle.exp 0)) ψ _ μ
    (hasTorsionChernClass_of_isRationalHomologySphere _
      (LensDiagram.isRationalHomologySphere LensDiagram.isLensSpaceProjection_coordSphere
        one_pos) _)
    ((FurtherNotions.PlusHomology.hasTorsionChernClass_iff hz hys).2 hb) hs₀ hys one_pos
    (hasSameLowerHalf hz) (fun _ _ => rfl) hy isTwoHandleTriple isTopIntersectionPoint
    ⟨μ, 0, hψ, hn, by ring⟩ (hasTriangleShift_of_exact isTwoHandleTriple one_pos hv
      (fun γ _ _ => eq_two_mul_of_loop hv γ) (fun _ _ _ _ => eq_zero_of_hasPeriodicBoundary) ψ)
  rw [hd₀, sub_zero] at key
  rw [key, triangleDegree]
  norm_num

/-- **The degrees of the generators of** `S² × S¹` are `1 / 2`, at the crossing from which the
bigons start, and `-1 / 2`. -/
theorem deg_sphereCircle {deg : DegreeFamily} (h₀ : HasSphereBottomZero deg)
    (hc : HasCobordismDegrees deg)
    (hz : inclusion SphereCircleFinger.torusBasepoint ∈ SphereCircleFinger.offCircles) :
    deg (diagram hz) (source hz) = 1 / 2 ∧ deg (diagram hz) (target hz) = -1 / 2 := by
  have hs : ∀ {t u : ℝ}, t = u → single t 0 = SineBigon.single (AngleTorus.mk (Circle.exp u) 1) :=
    fun h => by rw [h, single, Circle.exp_zero]
  exact ⟨(deg_eq_of_lastAngle h₀ hc hz (Or.inr rfl) (μ := -1) (by norm_num) (source hz)
      (hs (by simp [lastAngle]))).trans (by norm_num),
    (deg_eq_of_lastAngle h₀ hc hz (Or.inl rfl) (μ := 0) (by norm_num) (target hz)
      (hs (by rw [lastAngle]; ring))).trans (by norm_num)⟩

end FurtherNotions.AbsoluteGrading

end
