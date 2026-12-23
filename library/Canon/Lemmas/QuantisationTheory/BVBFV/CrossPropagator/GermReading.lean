/-
The mean of the charge in straightened coordinates at a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.CollapsedEdges
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FamilyReading
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.ChartPairs
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.KernelRest
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamGerm

/-!
# The mean of the charge in straightened coordinates

In coordinates straight for the height in which the horizontal part `G` of the immersion does not
see it, and on which the sign of the coordinates is `S₀`, the mean of the charge is the mean of
the angular forms of the difference of the images in both directions.  So at a point and a seam
point it is half the germ pair, and the mirror of a coordinate is the reflection at the seam.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.chartReading_meanPullback`
* `QuantisationTheory.BVBFV.CrossPropagator.legKernel_meanPullback`
* `QuantisationTheory.BVBFV.CrossPropagator.exists_isLinearReading_reflection`
-/

open Metric Set Filter Function AngularForm
open scoped Manifold ContDiff Topology
open _root_.BVBFV (PolarisedManifold)
open QuantisationTheory.BVBFV.ClusterLimit
open QuantisationTheory.BVBFV.SeamRegularisation (IsSeamFrame)
open FieldTheoryResults.BVBFV (angularPullback transposeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n N : ℕ}

/-- The angular form of a difference depends on the horizontal part at the two points only. -/
theorem pairAngular_congr {g : Coord N → ℝ} {U : Set (Coord (n + 1))} {c : ℝ}
    {G G' : Coord (n + 1) → Coord N} {ν : Coord N} (hU : IsOpen U) (h : EqOn G' G U)
    {a b : Coord (n + 1)} (ha : a ∈ U) (hb : b ∈ U) :
    pairAngular g U c G' ν (a, b) = pairAngular g U c G ν (a, b) := by
  have hd : ∀ x ∈ U, imageDeriv G' ν x = imageDeriv G ν x := fun x hx => by
    rw [imageDeriv, seamDeriv, (h.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]
    rfl
  have hp : EqOn (fun x => rangeProj (imageDeriv G' ν x)) (fun x => rangeProj (imageDeriv G ν x))
      U := fun x hx => congrArg rangeProj (hd x hx)
  have hj : jetField U (imageDeriv G' ν) 0 b = jetField U (imageDeriv G ν) 0 b := by
    simp only [jetField, hd b hb,
      fderivWithin_congr (𝕜 := ℝ) (f₁ := fun x => rangeProj (imageDeriv G' ν x))
        (f := fun x => rangeProj (imageDeriv G ν x)) hp (hp hb)]
  simp only [pairAngular, fieldAngular, angularLocal, polarLocal, hj, hd a ha, hd b hb, seamImage,
    h ha, h hb]

variable {P : PolarisedManifold (n + 1)} {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}
  {es : P.M → Coord N} {t : P.M → ℝ} {ν : Coord N} {W : Set P.M}
  (hfr : IsSeamFrame A es t ν W) (heW : ∀ x ∈ W, A.e x = es x + t x • ν)
  (hs : ∀ x, A.s x = 0) {y₀ : P.M} {ψ : Coord (n + 2) → Coord (n + 2)}
  {U : Set (Coord (n + 2))} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
  (hinj : ∀ x ∈ U, Injective (fderiv ℝ ψ x))
  (hψt : MapsTo ψ U (interior (extChartAt (𝓡∂ (n + 2)) y₀).target))
  (hψW : MapsTo ((extChartAt (𝓡∂ (n + 2)) y₀).symm ∘ ψ) U W)
  (hℓ : ∀ x ∈ U, t ((extChartAt (𝓡∂ (n + 2)) y₀).symm (ψ x)) = heightForm (n + 1) x)
  {G : Coord (n + 2) → Coord N}
  (hEq : EqOn G (es ∘ (extChartAt (𝓡∂ (n + 2)) y₀).symm ∘ ψ) U)

include hfr heW hs hU hψ hinj hψt hψW hℓ hEq in
/-- **The angular form of the difference of the immersion** at two points, in the coordinates. -/
theorem chartReading_angularPullback {a b : Coord (n + 2)} (ha : a ∈ U) (hb : b ∈ U)
    (hne : rangeProj (imageDeriv G ν b) (seamImage G ν a - seamImage G ν b) ≠ 0) {S₀ : ℝ}
    (hS : straightSign A y₀ ψ b = S₀) :
    chartReading y₀ ψ (angularPullback A A.e A.e) (a, b) = pairAngular A.g U S₀ G ν (a, b) := by
  set e := extChartAt (𝓡∂ (n + 2)) y₀
  set G₀ := es ∘ e.symm ∘ ψ
  have hd : imageDeriv G ν b = imageDeriv G₀ ν b := by
    rw [imageDeriv, imageDeriv, seamDeriv, seamDeriv,
      (hEq.eventuallyEq_of_mem (hU.mem_nhds hb)).fderiv_eq]
  have hval : ∀ x ∈ U, A.e (e.symm (ψ x)) = seamImage G ν x := fun x hx => by
    rw [seamImage, hEq hx, ← hℓ x hx]
    exact heW _ (hψW hx)
  have hproj : A.proj (e.symm (ψ b)) (A.e (e.symm (ψ a)) - A.e (e.symm (ψ b))) ≠ 0 := by
    rw [hval a ha, hval b hb, ← A.rangeProj_derivIn (interior_subset (hψt hb)),
      ← rangeProj_straightened hfr heW y₀ hU hψ hinj hψt hψW hℓ hb]
    rw [hd] at hne
    exact hne
  refine ContinuousAlternatingMap.ext fun v => ?_
  have key := directFamily_eq_angularPullback hfr heW y₀ hU hψ hinj hψt hψW hℓ hs 1
    (pu := ContinuousLinearMap.fst ℝ (Coord (n + 2)) (Coord (n + 2)))
    (pv := ContinuousLinearMap.snd ℝ (Coord (n + 2)) (Coord (n + 2))) (w := (a, b)) ha hb hproj
    fun i => (v i, 0)
  have hab : a ≠ b := fun h0 => hne (by rw [h0, sub_self, map_zero])
  rw [← formInChartB_comp_coordinates (n := n + 1) _ (interior_subset (hψt ha))
    (interior_subset (hψt hb))]
  refine Eq.trans key.symm ?_
  rw [pairAngular_congr hU hEq ha hb, directFamily,
    if_neg (show ¬(ContinuousLinearMap.fst ℝ (Coord (n + 2)) (Coord (n + 2))) (a, b) =
      (ContinuousLinearMap.snd ℝ (Coord (n + 2)) (Coord (n + 2))) (a, b) from hab)]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, pairAngular, fieldAngular,
    ContinuousAlternatingMap.smul_apply, scaledDirect, seamImage, Function.comp_def]
  simp [seamMap, G₀, e, hS, imageDeriv, Function.comp_def]

variable {S₀ : ℝ}

include hfr heW hs hU hψ hinj hψt hψW hℓ hEq in
/-- **The mean of the charge**: the mean of the two directions. -/
theorem chartReading_meanPullback {a b : Coord (n + 2)} (ha : a ∈ U) (hb : b ∈ U)
    (hab : rangeProj (imageDeriv G ν b) (seamImage G ν a - seamImage G ν b) ≠ 0)
    (hba : rangeProj (imageDeriv G ν a) (seamImage G ν b - seamImage G ν a) ≠ 0)
    (hSa : straightSign A y₀ ψ a = S₀) (hSb : straightSign A y₀ ψ b = S₀)
    (v : Fin (n + 1) → Coord (n + 2) × Coord (n + 2)) :
    chartReading y₀ ψ (meanPullback A A.e A.e) (a, b) v =
      2⁻¹ * (pairAngular A.g U S₀ G ν (a, b) v +
        (-1) ^ (n + 2) * pairAngular A.g U S₀ G ν (b, a) fun i => (v i).swap) := by
  rw [← chartReading_angularPullback hfr heW hs hU hψ hinj hψt hψW hℓ hEq ha hb hab hSb,
    ← chartReading_angularPullback hfr heW hs hU hψ hinj hψt hψW hℓ hEq hb ha hba hSa]
  refine Eq.trans ?_ (congrArg (fun x : ℝ => 2⁻¹ * (chartReading y₀ ψ
    (angularPullback A A.e A.e) (a, b) v + (-1) ^ (n + 2) * x))
    (chartReading_transposeForm (n := n + 1) (angularPullback A A.e A.e) (a, b) v))
  rfl

include hfr heW hs hU hψ hinj hψt hψW hℓ hEq in
/-- **At a point and a seam point it is half the germ pair.** -/
theorem legKernel_meanPullback {p : SeamPair (n + 1)} (hp₁ : (seamEnds p).1 ∈ U)
    (hp₂ : (seamEnds p).2 ∈ U)
    (h₁₂ : rangeProj (imageDeriv G ν (seamEnds p).2)
      (seamImage G ν (seamEnds p).1 - seamImage G ν (seamEnds p).2) ≠ 0)
    (h₂₁ : rangeProj (imageDeriv G ν (seamEnds p).1)
      (seamImage G ν (seamEnds p).2 - seamImage G ν (seamEnds p).1) ≠ 0)
    (hS₁ : straightSign A y₀ ψ (seamEnds p).1 = S₀)
    (hS₂ : straightSign A y₀ ψ (seamEnds p).2 = S₀) :
    legKernel (chartReading y₀ ψ (meanPullback A A.e A.e)) p =
      ((-1) ^ n * 2⁻¹ : ℝ) • germPair A.g U S₀ G ν p := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [legKernel, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    show (seamEnds p).swap = ((seamEnds p).2, (seamEnds p).1) from rfl,
    chartReading_meanPullback hfr heW hs hU hψ hinj hψt hψW hℓ hEq hp₂ hp₁ h₂₁ h₁₂ hS₂ hS₁]
  simp only [germPair, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul, Prod.swap,
    show (-1 : ℝ) ^ (n + 1 + 1) = (-1) ^ n by rw [pow_succ, pow_succ]; ring]
  have hsq : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  linear_combination (-(2⁻¹ : ℝ) * pairAngular A.g U S₀ G ν ((seamEnds p).2, (seamEnds p).1)
    (fun i => ((seamEnds (v i)).2, (seamEnds (v i)).1))) * hsq

omit hs in
include hfr heW hU hψ hinj hψt hψW hℓ hEq in
/-- **The reflection is the mirror** in the coordinates near a seam point of them. -/
theorem exists_isLinearReading_reflection (hGh : ∀ x, G x = G (seamInclusion (horizontal x)))
    {Φ : OpenPartialHomeomorph (Coord (n + 2)) (Coord (n + 2))} (hΦ : ψ = Φ.symm)
    (hΦU : Φ.target = U)
    {r : P.M → P.M} (hr : ContMDiffOn (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) ∞ r W)
    (hrW : ∀ x ∈ W, r x ∈ W ∧ r (r x) = x ∧ es (r x) = es x ∧ t (r x) = -t x)
    {w : Coord (n + 2)} (hw : w ∈ U) (hw0 : w 0 = 0)
    (hfix : r ((extChartAt (𝓡∂ (n + 2)) y₀).symm (ψ w)) =
      (extChartAt (𝓡∂ (n + 2)) y₀).symm (ψ w)) :
    ∃ ρ, 0 < ρ ∧ ball w ρ ⊆ U ∧ ∀ u ∈ ball w ρ, mirror u ∈ ball w ρ ∧
      MDifferentiableAt (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) r ((extChartAt (𝓡∂ (n + 2)) y₀).symm (ψ u)) ∧
      IsLinearReading r y₀ ψ y₀ ψ mirror (ball w ρ) u := by
  set I := 𝓡∂ (n + 2)
  set e := extChartAt I y₀
  have hFc := isSeamChart_straightened hfr heW y₀ hU hψ hinj hψt hψW hℓ
  have hmw : mirror w = w := mirror_eq_self hw0
  obtain ⟨ρ, hρ, hρU, hsep⟩ := hFc.exists_ball_rangeProj_ne_zero hw
  set φ := fun u => e.symm (ψ u)
  have hφ : ContinuousOn φ U := ((continuousOn_extChartAt_symm y₀).comp hψ.continuousOn
    fun u hu => interior_subset (hψt hu))
  have hback : Tendsto (fun u => Φ (e (r (φ u)))) (𝓝 w) (𝓝 w) := by
    have h1 : ContinuousAt (fun u => r (φ u)) w :=
      (hr.continuousOn.continuousAt (hfr.isOpen.mem_nhds (hψW hw))).comp
        (hφ.continuousAt (hU.mem_nhds hw))
    have hsrc : φ w ∈ e.source := e.map_target (interior_subset (hψt hw))
    have h2 : ContinuousAt e (φ w) :=
      (continuousOn_extChartAt y₀).continuousAt ((isOpen_extChartAt_source y₀).mem_nhds hsrc)
    have hψw : e (φ w) = Φ.symm w := by
      rw [← hΦ]; exact e.right_inv (interior_subset (hψt hw))
    have h3 : ContinuousAt Φ (Φ.symm w) :=
      Φ.continuousAt (Φ.map_target (hΦU ▸ hw))
    have h4 := ((h3.comp_of_eq h2 hψw).comp_of_eq h1 hfix).tendsto
    have h5 : ((Φ ∘ e) ∘ fun u => r (φ u)) w = w := by
      show Φ (e (r (φ w))) = w
      rw [hfix, hψw, Φ.right_inv (hΦU ▸ hw)]
    rw [h5] at h4
    exact h4
  have hsr : ∀ᶠ u in 𝓝 w, r (φ u) ∈ e.source ∧ e (r (φ u)) ∈ Φ.source := by
    have h1 : ContinuousAt (fun u => r (φ u)) w :=
      (hr.continuousOn.continuousAt (hfr.isOpen.mem_nhds (hψW hw))).comp
        (hφ.continuousAt (hU.mem_nhds hw))
    have hsrc : r (φ w) ∈ e.source := hfix.symm ▸ e.map_target (interior_subset (hψt hw))
    refine Filter.Eventually.and (h1.preimage_mem_nhds
      ((isOpen_extChartAt_source y₀).mem_nhds hsrc))
      ((((continuousOn_extChartAt y₀).continuousAt ((isOpen_extChartAt_source y₀).mem_nhds
        hsrc)).comp (f := fun u => r (φ u)) h1).preimage_mem_nhds (Φ.open_source.mem_nhds ?_))
    show e (r (φ w)) ∈ Φ.source
    rw [hfix, e.right_inv (interior_subset (hψt hw)), hΦ]
    exact Φ.map_target (hΦU ▸ hw)
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hsr.and (hback.eventually (ball_mem_nhds w hρ)))
  refine ⟨min ρ ρ₁, lt_min hρ hρ₁,
    (ball_subset_ball (min_le_left _ _)).trans (ball_subset_closedBall.trans hρU), fun u hu => ?_⟩
  have hm : ∀ x ∈ ball w (min ρ ρ₁), mirror x ∈ ball w (min ρ ρ₁) := fun x hx => by
    rw [mem_ball, dist_eq_norm, ← hmw, ← map_sub, norm_mirror, ← dist_eq_norm]
    exact hx
  have hsub : ball w (min ρ ρ₁) ⊆ U :=
    (ball_subset_ball (min_le_left _ _)).trans (ball_subset_closedBall.trans hρU)
  have key : ∀ x ∈ ball w (min ρ ρ₁), r (φ x) = φ (mirror x) := fun x hx => by
    obtain ⟨⟨hs1, hs2⟩, hz⟩ := hball x (ball_subset_ball (min_le_right _ _) hx)
    set z := Φ (e (r (φ x)))
    have hzU : z ∈ U := hρU (ball_subset_closedBall hz)
    have hφz : φ z = r (φ x) := by
      show e.symm (ψ z) = _
      rw [hΦ, Φ.left_inv hs2, e.left_inv hs1]
    have hme : seamImage G ν z = seamImage G ν (mirror x) := by
      obtain ⟨hrx, -, hre, hrt⟩ := hrW (φ x) (hψW (hsub hx))
      have hGm : G (mirror x) = G x := by
        rw [hGh (mirror x), hGh x]
        congr 2
      have hGz : G z = es (φ z) := hEq hzU
      have hGx : G x = es (φ x) := hEq (hsub hx)
      have hz0 : heightForm (n + 1) z = -heightForm (n + 1) x := by
        rw [← hℓ z hzU, ← hℓ x (hsub hx)]
        show t (φ z) = -t (φ x)
        rw [hφz]
        exact hrt
      rw [seamImage, seamImage, hGm, hGz, hGx, hz0, hφz]
      have hmz : heightForm (n + 1) (mirror x) = -heightForm (n + 1) x := by simp
      rw [hre, hmz]
    have hzm : z = mirror x := by_contra fun h => hsep z (ball_subset_closedBall hz) (mirror x)
      (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) (hm x hx))) h (by
        rw [seamImage, seamImage, hEq hzU, hEq (hsub (hm x hx))] at hme
        rw [seamMap, seamMap, hme, sub_self, map_zero])
    rw [← hφz, hzm]
  refine ⟨hm u hu, (hr.contMDiffAt (hfr.isOpen.mem_nhds (hψW (hsub hu)))).mdifferentiableAt
      (by simp), hu, isOpen_ball.uniqueDiffWithinAt hu,
    (hψ.contDiffAt (hU.mem_nhds (hsub hu))).differentiableAt (by simp),
    (hψ.contDiffAt (hU.mem_nhds (hsub (hm u hu)))).differentiableAt (by simp), fun x hx => ?_⟩
  exact ⟨interior_subset (hψt (hsub hx)), interior_subset (hψt (hsub (hm x hx))), key x hx⟩

end QuantisationTheory.BVBFV.CrossPropagator

end
