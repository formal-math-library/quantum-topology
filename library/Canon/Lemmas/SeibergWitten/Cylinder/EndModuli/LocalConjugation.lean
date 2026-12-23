/-
Conjugations on balls of charts with bounded one-forms, and their transitions.
-/
import Canon.Lemmas.Manifold.ChartPrimitive
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Phase
import Canon.Lemmas.SeibergWitten.HomologousConjugation

/-!
# Conjugations on balls of charts

On a ball of a chart any two fields are conjugate, and the inequality of Poincaré makes the
conjugation move one one-form within a multiple of the `L²` distance of the curvatures of the
other.  Two such conjugations differ on a ball by a phase, whose angle can be chosen bounded in
`L²` by the two one-forms.

## Main results

* `SeibergWitten.Cylinder.exists_chartPatch_conjugating`: any two fields are conjugate on a ball.
* `SeibergWitten.Cylinder.exists_chartPatch_bounded_conjugation`: with a bounded one-form.
* `SeibergWitten.Cylinder.exists_chartPatch_phase`: the transitions.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix ENNReal NNReal
open Set Filter Quaternion Manifold MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

/-- Phases do not see whole turns. -/
theorem phaseQuat_sub_two_pi (n : Fin 3 → ℝ) (φ : ℝ) (k : ℤ) :
    phaseQuat n (φ - k * (2 * Real.pi)) = phaseQuat n φ := by
  rw [phaseQuat, phaseQuat, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A smooth angle gives a smooth phase. -/
theorem contMDiff_phaseQuat {n : M → Fin 3 → ℝ} (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => phaseQuat (n x) (φ x) := by
  have hc : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => Real.cos (φ x) • (1 : ℍ[ℝ]) :=
    (Real.contDiff_cos.comp_contMDiff hφ).smul contMDiff_const
  refine (hc.add ((Real.contDiff_sin.comp_contMDiff hφ).smul
    (imQCLM.contMDiff.comp hn))).congr fun x => ?_
  simp only [phaseQuat]
  congr 1
  ext <;> simp

/-- Two unit maps on a vector space are conjugate near a closed ball. -/
theorem exists_conjugating_closedBall {n m : E → Fin 3 → ℝ}
    (hn : ContDiff ℝ ∞ n) (hm : ContDiff ℝ ∞ m) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hm1 : ∀ y, m y ⬝ᵥ m y = 1) (p : E) (R : ℝ) :
    ∃ (W : Set E) (g : E → ℍ[ℝ]), IsOpen W ∧ Metric.closedBall p R ⊆ W ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℍ[ℝ]) ∞ g W ∧
      ∀ y ∈ W, normSq (g y) = 1 ∧ imQ (m y) = star (g y) * imQ (n y) * g y := by
  have hc : ∀ f : E → Fin 3 → ℝ, ContDiff ℝ ∞ f → (∀ y, f y ⬝ᵥ f y = 1) →
      ∃ (W : Set E) (g : E → ℍ[ℝ]), IsOpen W ∧ Metric.closedBall p R ⊆ W ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℍ[ℝ]) ∞ g W ∧
        ∀ y ∈ W, normSq (g y) = 1 ∧ imQ (f y) = star (g y) * imQ (f p) * g y := fun f hf hf1 =>
    exists_conjugating_of_continuousOn (I := 𝓘(ℝ, E)) (isCompact_closedBall p R)
      (N := fun t y => f (p + t • (y - p)))
      ((hf.continuous.comp (continuous_const.add
        (continuous_fst.smul (continuous_snd.sub continuous_const)))).continuousOn)
      (fun t _ y _ => hf1 _) contMDiff_const hf.contMDiff (fun _ => hf1 p) hf1
      (fun y _ => by simp) (fun y _ => by simp)
  obtain ⟨W₁, g₁, hW₁, hB₁, hg₁, h₁⟩ := hc n hn hn1
  obtain ⟨W₂, g₂, hW₂, hB₂, hg₂, h₂⟩ := hc m hm hm1
  obtain ⟨q, hq, hq'⟩ := exists_normSq_eq_one_conjugating (hn1 p) (hm1 p)
  refine ⟨W₁ ∩ W₂, fun y => star (g₁ y) * q * g₂ y, hW₁.inter hW₂, subset_inter hB₁ hB₂, ?_,
    fun y hy => ?_⟩
  · exact ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp_contMDiffOn
      (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp_contMDiffOn
        (starQuaternionCLM.contMDiff.comp_contMDiffOn (hg₁.mono inter_subset_left))).clm_apply
          contMDiffOn_const)).clm_apply (hg₂.mono inter_subset_right)
  · obtain ⟨e1, e1'⟩ := h₁ y hy.1
    obtain ⟨e2, e2'⟩ := h₂ y hy.2
    refine ⟨by rw [map_mul, map_mul, Quaternion.normSq_star, e1, hq, e2, one_mul, one_mul], ?_⟩
    have hs : g₁ y * star (g₁ y) = 1 := by rw [Quaternion.self_mul_star, e1, Quaternion.coe_one]
    rw [e2', hq', e1', star_mul, star_mul, star_star]
    calc star (g₂ y) * (star q * imQ (n p) * q) * g₂ y
        = star (g₂ y) * (star q * ((g₁ y * star (g₁ y)) * imQ (n p) * (g₁ y * star (g₁ y))) *
            q) * g₂ y := by rw [hs, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]

variable [BoundarylessManifold I M] [T2Space M] {he : IsLocalFrameOn I E ∞ e univ}

/-- **Any two fields are conjugate on a ball of a chart**, by a map defined everywhere. -/
theorem exists_chartPatch_conjugating {n m : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hm : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hn1 : ∀ x, n x ⬝ᵥ n x = 1) (hm1 : ∀ x, m x ⬝ᵥ m x = 1) (x₀ : M) {p : E} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hR : Metric.closedBall p R ⊆ (extChartAt I x₀).target) :
    ∃ g : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ x, normSq (g x) = 1) ∧
      ∀ x ∈ chartPatch I x₀ p r, imQ (m x) = star (g x) * imQ (n x) * g x := by
  obtain ⟨κ, ψ, hκ, hψ, hκR, -, -, -, hψκ⟩ := exists_chartMaps (I := I) x₀ hr hrR hR
  obtain ⟨W, G, hW, hBW, hG, hGW⟩ := exists_conjugating_closedBall (hn.comp hψ).contDiff
    (hm.comp hψ).contDiff (fun y => hn1 _) (fun y => hm1 _) p R
  refine ⟨fun x => G (κ x), fun x => ((hG.contMDiffAt (hW.mem_nhds (hBW (hκR x)))).comp x (hκ x)),
    fun x => (hGW _ (hBW (hκR x))).1, fun x hx => ?_⟩
  have h := (hGW _ (hBW (hκR x))).2
  simp only [Function.comp_apply, hψκ x hx] at h
  exact h

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

variable (he) in
/-- **Conjugations with bounded one-forms**: on a ball of a chart a conjugation into a second
field can be chosen so that it moves the one-form within a multiple of the distance of the
curvatures on the double ball. -/
theorem exists_chartPatch_bounded_conjugation (x₀ : M) {p : E} {s : ℝ} (hs : 0 < s)
    (hs3 : Metric.closedBall p (3 * s) ⊆ (extChartAt I x₀).target) :
    ∃ C : ℝ≥0, ∀ (u v : (x : M) → TangentSpace I x),
      ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) →
      (∀ x, direction he u x ⬝ᵥ direction he u x = 1) →
      ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he v) →
      (∀ x, direction he v x ⬝ᵥ direction he v x = 1) →
      ∀ a b : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
        ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b →
      ∃ g : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ x, normSq (g x) = 1) ∧
        (∀ x ∈ chartPatch I x₀ p s,
          imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x) ∧
        eLpNorm (fun x i => a x i + conjugationForm he u g x i - b x i) 2
            ((frameVolume e).restrict (chartPatch I x₀ p s)) ≤
          C * eLpNorm (fun x (k : Fin 3) =>
            curvature he u x (a x) (fun i => frameDeriv e i a x) (k + 1) (k + 2) -
              curvature he v x (b x) (fun i => frameDeriv e i b x) (k + 1) (k + 2)) 2
            ((frameVolume e).restrict (chartPatch I x₀ p (2 * s))) := by
  obtain ⟨C, hC⟩ := exists_chartPatch_primitive he x₀ hs hs3
  refine ⟨C, fun u v hu hu1 hv hv1 a b ha hb => ?_⟩
  obtain ⟨g, hg, hg1, hgv⟩ := exists_chartPatch_conjugating hu hv hu1 hv1 x₀
    (by positivity : 0 < 2 * s) (by linarith : 2 * s < 3 * s) hs3
  obtain ⟨w, -, -, hw⟩ := exists_field_direction (e := e)
    (v := fun y => conjVec (g y) (direction he u y))
    (by
      simp only [conjVec]
      exact imVecCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_star_quaternion hg)
          (imQCLM.contMDiff.comp hu)) hg))
    (fun y => by rw [conjVec_dotProduct_conjVec, hg1, hu1]; norm_num) he
  have hgw : ∀ y, imQ (direction he w y) = star (g y) * imQ (direction he u y) * g y := fun y => by
    rw [hw]
    exact imQ_conjVec _ _
  have hwd : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he w) := by
    rw [hw]
    simp only [conjVec]
    exact imVecCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_star_quaternion hg)
        (imQCLM.contMDiff.comp hu)) hg)
  have hw1 : ∀ y, direction he w y ⬝ᵥ direction he w y = 1 := fun y => by
    rw [hw, conjVec_dotProduct_conjVec, hg1, hu1]
    norm_num
  set β : M → Fin 3 → ℝ := fun x i => a x i + conjugationForm he u g x i - b x i
  have hβ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ β :=
    (ha.add (contMDiff_conjugationForm hu hg)).sub hb
  obtain ⟨γ, hγ, hγb⟩ := hC β hβ
  set φ : M → ℝ := fun y => (-(1 / 2) : ℝ) • γ y
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := ((-(1 / 2) : ℝ) • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hγ
  have hP := contMDiff_phaseQuat hwd hφ
  refine ⟨fun y => g y * phaseQuat (direction he w y) (φ y),
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hg hP,
    fun y => by rw [map_mul, hg1, normSq_phaseQuat (hw1 y), one_mul], fun x hx => ?_, ?_⟩
  · have h2 := hgv x (chartPatch_mono x₀ p (by linarith) hx)
    rw [star_mul, h2]
    calc star (g x) * imQ (direction he u x) * g x
        = star (phaseQuat (direction he w x) (φ x)) * imQ (direction he w x) *
            phaseQuat (direction he w x) (φ x) := by
          rw [star_phaseQuat_mul_imQ_mul (hw1 x), hgw]
      _ = _ := by rw [hgw]; simp only [mul_assoc]
  · refine le_trans (le_of_eq (eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)))
      (hγb.trans (mul_le_mul' le_rfl (le_of_eq (eLpNorm_congr_ae ?_))))
    · funext i
      have hd : frameDeriv e i φ x = -(1 / 2) * frameDeriv e i γ x :=
        frameDeriv_clm_apply e i ((-(1 / 2) : ℝ) • ContinuousLinearMap.id ℝ ℝ)
          (hγ.mdifferentiableAt (by simp))
      simp only [conjugationForm_mul (hg.mdifferentiableAt (by simp))
        (hP.mdifferentiableAt (by simp)) (normSq_phaseQuat (hw1 x) _) (hgw x), Pi.add_apply,
        conjugationForm_phaseQuat hwd hw1 (hφ.mdifferentiableAt (by simp)), hd, β]
      ring
    · filter_upwards [ae_restrict_mem (isOpen_chartPatch x₀ p _).measurableSet] with x hx
      funext k
      exact frameCurl_conjugate_sub hu hu1 hg hg1 (isOpen_chartPatch x₀ p _) hgv ha hb hx k

variable (he) in
/-- **Transitions**: two conjugations of the same fields on a ball differ there by a phase of an
angle bounded in `L²` by the difference of their one-forms. -/
theorem exists_chartPatch_phase (x₀ : M) {p : E} {s : ℝ} (hs : 0 < s)
    (hs3 : Metric.closedBall p (3 * s) ⊆ (extChartAt I x₀).target) :
    ∃ C : ℝ≥0, ∀ (u v : (x : M) → TangentSpace I x),
      ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) →
      ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he v) →
      (∀ x, direction he u x ⬝ᵥ direction he u x = 1) →
      (∀ x, direction he v x ⬝ᵥ direction he v x = 1) →
      ∀ g g' : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g' →
      (∀ x, normSq (g x) = 1) → (∀ x, normSq (g' x) = 1) →
      (∀ x ∈ chartPatch I x₀ p (2 * s),
        imQ (direction he v x) = star (g x) * imQ (direction he u x) * g x) →
      (∀ x ∈ chartPatch I x₀ p (2 * s),
        imQ (direction he v x) = star (g' x) * imQ (direction he u x) * g' x) →
      ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧
        (∀ x ∈ chartPatch I x₀ p s, g' x = g x * phaseQuat (direction he v x) (φ x) ∧
          ∀ i, conjugationForm he u g' x i =
            conjugationForm he u g x i + 2 * frameDeriv e i φ x) ∧
        eLpNorm φ 2 ((frameVolume e).restrict (chartPatch I x₀ p s)) ≤
          C * (1 + eLpNorm (fun x i => conjugationForm he u g' x i - conjugationForm he u g x i) 2
            ((frameVolume e).restrict (chartPatch I x₀ p s))) := by
  obtain ⟨C₀, hC₀⟩ := exists_chartPatch_constant he x₀ hs hs3
  have := isLocallyFiniteMeasure_frameVolume he
  set μ := (frameVolume e).restrict (chartPatch I x₀ p s)
  have h1 : Metric.closedBall p s ⊆ (extChartAt I x₀).target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hs3
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2
    ((measure_mono (chartPatch_subset_image x₀ p s)).trans_lt
      (isCompact_image_closedBall x₀ h1).measure_lt_top).ne
  set Cπ : ℝ≥0 := (μ univ ^ (2⁻¹ : ℝ) * ENNReal.ofReal Real.pi).toNNReal
  refine ⟨max (C₀ * 2⁻¹) Cπ, fun u v hu hv hu1 hv1 g g' hg hg' hg1 hg1' hgv hgv' => ?_⟩
  have hR : Metric.closedBall p (3 * s / 2) ⊆ (extChartAt I x₀).target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hs3
  obtain ⟨κ, ψ, hκ, hψ, -, -, hψR, -, hψκ⟩ :=
    exists_chartMaps (I := I) x₀ (r := s) hs (by linarith : s < 3 * s / 2) hR
  have hψW : ∀ y, ψ y ∈ chartPatch I x₀ p (2 * s) := fun y => by
    obtain ⟨z, hz, hzy⟩ := hψR y
    rw [← hzy]
    refine ⟨(extChartAt I x₀).map_target (hR hz), ?_⟩
    rw [mem_preimage, (extChartAt I x₀).right_inv (hR hz)]
    exact Metric.closedBall_subset_ball (by linarith) hz
  set h : M → ℍ[ℝ] := fun x => g' x * star (g x)
  have hh : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ h :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hg' (contMDiff_star_quaternion hg)
  have hcomm := fun x (hx : x ∈ chartPatch I x₀ p (2 * s)) =>
    commute_mul_star_of_conjugate (hg1 x) (hg1' x) (hgv x hx) (hgv' x hx)
  let reCLM : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ({ toFun := QuaternionAlgebra.re, map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl } : ℍ[ℝ] →ₗ[ℝ] ℝ)
  set A : E → ℝ := fun y => (h (ψ y)).re
  set B : E → ℝ := fun y => imVec (h (ψ y)) ⬝ᵥ direction he u (ψ y)
  have hA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ A := reCLM.contMDiff.comp (hh.comp hψ)
  have hB : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ B := by
    have hdot : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => q.1 ⬝ᵥ q.2 := by
      simp only [dotProduct, Fin.sum_univ_three]
      fun_prop
    exact hdot.comp_contMDiff ((imVecCLM.contMDiff.comp (hh.comp hψ)).prodMk_space (hu.comp hψ))
  have hAB : ∀ y, A y ^ 2 + B y ^ 2 = 1 := fun y => by
    obtain ⟨e1, e2, -⟩ := hcomm _ (hψW y)
    rw [← (eq_re_add_smul_imQ_of_commute (hu1 _) e1).2]
    exact e2
  -- the lift
  have hf1 : ∀ y, (⟨A y, B y⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := fun y => by
    show _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_mk, ← pow_two, ← pow_two,
      hAB, Real.sqrt_one]
  let f : C(E, Circle) := ⟨fun y => ⟨⟨A y, B y⟩, hf1 y⟩, Continuous.subtype_mk
    (Complex.equivRealProdCLM.symm.continuous.comp (hA.continuous.prodMk hB.continuous)) hf1⟩
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (f p)
  obtain ⟨t, ⟨-, ht⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f p t₀ ht₀
  have htAB : ∀ y, Real.cos (t y) = A y ∧ Real.sin (t y) = B y := fun y => by
    have h' := congrArg (fun z : Circle => (z : ℂ)) (congrFun ht y)
    simp only [Function.comp_apply, Circle.coe_exp] at h'
    have hre := congrArg Complex.re h'
    have him := congrArg Complex.im h'
    rw [Complex.exp_ofReal_mul_I_re] at hre
    rw [Complex.exp_ofReal_mul_I_im] at him
    exact ⟨hre, him⟩
  have hts : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ t := fun y =>
    contMDiffAt_argument (hA y) (hB y) t.continuous.continuousAt (Eventually.of_forall htAB)
  set φ₀ : M → ℝ := fun x => t (κ x)
  have hφ₀ : ContMDiff I 𝓘(ℝ) ∞ φ₀ := hts.comp hκ
  -- normalised
  obtain ⟨c, hc⟩ := hC₀ φ₀ hφ₀
  set k : ℤ := round (c / (2 * Real.pi))
  set φ : M → ℝ := fun x => φ₀ x - k * (2 * Real.pi)
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := hφ₀.sub contMDiff_const
  have hdφ : ∀ i x, frameDeriv e i φ x = frameDeriv e i φ₀ x := fun i x => by
    have h1 := frameDeriv_fun_add e i (hφ.mdifferentiableAt (x := x) (by simp))
      (mdifferentiableAt_const (c := (k : ℝ) * (2 * Real.pi)))
    simp only [φ, sub_add_cancel, frameDeriv_fun_const, add_zero] at h1
    exact h1.symm
  have hgl : ∀ x ∈ chartPatch I x₀ p s, g' x = g x * phaseQuat (direction he v x) (φ x) := by
    intro x hx
    have hx2 := chartPatch_mono x₀ p (by linarith : s ≤ 2 * s) hx
    obtain ⟨e1, -, e3⟩ := hcomm x hx2
    have e4 := eq_phaseQuat_of_commute (hu1 x) e1 (φ := φ₀ x)
      (by simp [φ₀, (htAB (κ x)).1, A, h, hψκ x hx])
      (by simp [φ₀, (htAB (κ x)).2, B, h, hψκ x hx])
    rw [e3, e4, phaseQuat_sub_two_pi]
    exact phaseQuat_mul_of_conjugate (hg1 x) (hgv x hx2) _
  have hform : ∀ x ∈ chartPatch I x₀ p s, ∀ i, conjugationForm he u g' x i =
      conjugationForm he u g x i + 2 * frameDeriv e i φ x := fun x hx i => by
    have hev : g' =ᶠ[𝓝 x] fun y => g y * phaseQuat (direction he v y) (φ y) := by
      filter_upwards [(isOpen_chartPatch x₀ p s).mem_nhds hx] with y hy using hgl y hy
    rw [conjugationForm_congr hev,
      conjugationForm_mul (hg.mdifferentiableAt (by simp))
        ((contMDiff_phaseQuat hv hφ).mdifferentiableAt (by simp)) (normSq_phaseQuat (hv1 x) _)
        (hgv x (chartPatch_mono x₀ p (by linarith) hx)),
      conjugationForm_phaseQuat hv hv1 (hφ.mdifferentiableAt (by simp))]
    rfl
  refine ⟨φ, hφ, fun x hx => ⟨hgl x hx, hform x hx⟩, ?_⟩
  set d : M → Fin 3 → ℝ := fun x i => conjugationForm he u g' x i - conjugationForm he u g x i
  have hsum : φ = (fun x => φ₀ x - c) + fun _ => c - k * (2 * Real.pi) := by
    funext x
    simp [φ]
  have hconst : eLpNorm (fun _ : M => c - k * (2 * Real.pi)) 2 μ ≤ Cπ := by
    refine (eLpNorm_le_of_ae_bound
      (C := Real.pi) (Eventually.of_forall fun _ => ?_)).trans ?_
    · have h1 : c - k * (2 * Real.pi) = (c / (2 * Real.pi) - k) * (2 * Real.pi) := by
        field_simp
      rw [Real.norm_eq_abs, h1, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      calc |c / (2 * Real.pi) - k| * (2 * Real.pi) ≤ 1 / 2 * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right (abs_sub_round _) (by positivity)
        _ = Real.pi := by ring
    · rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _)) ENNReal.ofReal_ne_top)]
      simp
  have hd : eLpNorm (fun x i => frameDeriv e i φ₀ x) 2 μ = (2⁻¹ : ℝ≥0) * eLpNorm d 2 μ := by
    have he2 : (fun x i => frameDeriv e i φ₀ x) =ᵐ[μ] (2⁻¹ : ℝ) • d := by
      filter_upwards [ae_restrict_mem (isOpen_chartPatch x₀ p s).measurableSet] with x hx
      funext i
      simp [d, hform x hx i, hdφ]
    rw [eLpNorm_congr_ae he2, eLpNorm_const_smul]
    congr 1
    rw [← ofReal_norm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), ENNReal.ofReal]
    congr 1
    ext
    simp
  calc eLpNorm φ 2 μ
      ≤ eLpNorm (fun x => φ₀ x - c) 2 μ + eLpNorm (fun _ : M => c - k * (2 * Real.pi)) 2 μ := by
        rw [hsum]
        exact eLpNorm_add_le (hφ₀.continuous.sub continuous_const).aestronglyMeasurable
          aestronglyMeasurable_const (by norm_num)
    _ ≤ (max (C₀ * 2⁻¹) Cπ : ℝ≥0) * eLpNorm d 2 μ + (max (C₀ * 2⁻¹) Cπ : ℝ≥0) * 1 := by
        refine add_le_add (hc.trans ?_)
          (hconst.trans ((ENNReal.coe_le_coe.2 (le_max_right _ _)).trans (mul_one _).symm.le))
        rw [hd, ← mul_assoc, ← ENNReal.coe_mul]
        exact mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_left _ _)) le_rfl
    _ = _ := by rw [← mul_add, add_comm]

end SeibergWitten.Cylinder

end
