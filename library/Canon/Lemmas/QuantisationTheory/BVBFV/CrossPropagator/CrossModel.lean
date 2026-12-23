/-
The two kernels of the propagator between the pieces near a seam point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.CornerGerm
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.CrossIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.SideKernels

/-!
# The two kernels of a corner

Constant factors come out of image germs, kernels of forms and products of kernels.  Let two side
kernels be multiples of the image germ less smooth kernels vanishing on the seam.  With the sign of
the seam chart in the first and a cut-off with small support they are a corner model.
The sign of straightened coordinates is `1` or `-1` and so locally constant.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.exists_straightSign_eq`
* `QuantisationTheory.BVBFV.CrossPropagator.exists_crossModel`
-/

open MeasureTheory Metric Set Filter Function AngularForm
open scoped Manifold ContDiff Topology NNReal
open _root_.BVBFV (PolarisedManifold)
open QuantisationTheory.BVBFV.ClusterLimit

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n N : ℕ}

section Linear

variable {g : Coord N → ℝ} {U : Set (Coord (n + 1))} {G : Coord (n + 1) → Coord N} {ν : Coord N}

/-- The image germ is linear in its factor. -/
theorem germKernel_mul (a c : ℝ) (p : SeamPair n) :
    germKernel g U (a * c) G ν p = a • germKernel g U c G ν p := by
  ext v
  simp only [germKernel, germPair, pairAngular, fieldAngular, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul]
  ring

/-- The kernel of a multiple of a form. -/
theorem legKernel_smul (a : ℝ)
    (F : Coord (n + 1) × Coord (n + 1) → (Coord (n + 1) × Coord (n + 1)) [⋀^Fin n]→L[ℝ] ℝ) :
    legKernel (a • F) = a • legKernel F := by
  funext p
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM _).map_smul a _

/-- A factor of the first kernel comes out of the product, which sees each kernel at one point. -/
theorem physicalProduct_congr {k k' K K' : SeamPair n → SeamPair n [⋀^Fin n]→L[ℝ] ℝ} {a : ℝ}
    {x y : Coord (n + 1)} {z : EuclideanSpace ℝ (Fin n)}
    (h : k (z, seamDifference x z) = a • K (z, seamDifference x z))
    (h' : k' (z, seamDifference y z) = K' (z, seamDifference y z))
    (v : Fin n → Coord (n + 1) × Coord (n + 1)) :
    physicalProduct k k' x y z v = a * physicalProduct K K' x y z v := by
  simp only [physicalProduct, secondSlot_apply, h, h']
  rw [show (a • K (z, seamDifference x z)).compContinuousLinearMap seamPairFirst =
    a • (K (z, seamDifference x z)).compContinuousLinearMap seamPairFirst from
      (ContinuousAlternatingMap.compContinuousLinearMapCLM _).map_smul a _,
    Manifold.WedgeAlgebra.wedgeAt_smul_left, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

/-- A corner model is one at a smaller radius which contains the cut-off. -/
theorem IsCornerModel.mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} {k k' : SeamPair n → SeamPair n [⋀^Fin n]→L[ℝ] ℝ}
    {Φ Ψ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ}
    {F F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) →
      (X × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
    {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] X}
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {ε ε' : ℝ} {z₀ : EuclideanSpace ℝ (Fin n)} (h : IsCornerModel χ k k' Φ Ψ F F' π Γ ε z₀)
    (hε' : 0 < ε') (hle : ε' ≤ ε) (hsupp : ∀ z, z ∉ closedBall z₀ (ε' / 4) → χ z = 0) :
    IsCornerModel χ k k' Φ Ψ F F' π Γ ε' z₀ :=
  have hdom : polarDomain ε' z₀ ⊆ polarDomain ε z₀ := fun p hp =>
    ⟨⟨hp.1.1, hp.1.2.trans hle⟩, closedBall_subset_closedBall hle hp.2.1, hp.2.2⟩
  have h4 : closedBall z₀ (ε' / 4) ⊆ closedBall z₀ (ε / 4) :=
    closedBall_subset_closedBall (by linarith)
  { pos := hε'
    polar := ⟨_, h.polar.choose_spec.mono hle⟩
    polar' := ⟨_, h.polar'.choose_spec.mono hle⟩
    law := fun p hp => h.law p (hdom hp)
    law' := fun p hp => h.law' p (hdom hp)
    face := fun b hb => h.face b (h4 hb)
    face' := fun b hb => h.face' b (h4 hb)
    flat := fun b hb => h.flat b (h4 hb)
    flat' := fun b hb => h.flat' b (h4 hb)
    horizontal_shear := h.horizontal_shear
    shear_eq := h.shear_eq
    lipschitz := h.lipschitz
    support := hsupp }

/-- **A Lipschitz cut-off**, one near a point and supported near it. -/
theorem exists_lipschitz_cutOff {E : Type*} [NormedAddCommGroup E] (z₀ : E) {r : ℝ} (hr : 0 < r) :
    ∃ χ : E → ℝ, (∃ K : ℝ≥0, LipschitzWith K χ) ∧ (∀ z, z ∉ closedBall z₀ (2 * r) → χ z = 0) ∧
      ∀ z ∈ closedBall z₀ r, χ z = 1 := by
  refine ⟨fun z => max 0 (min 1 (2 - r⁻¹ * dist z z₀)), ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine ⟨⟨r⁻¹, (inv_pos.2 hr).le⟩, LipschitzWith.const_max (LipschitzWith.const_min
      (LipschitzWith.of_dist_le_mul fun a b => ?_) 1) 0⟩
    rw [Real.dist_eq, show 2 - r⁻¹ * dist a z₀ - (2 - r⁻¹ * dist b z₀) =
      r⁻¹ * (dist b z₀ - dist a z₀) by ring, abs_mul, abs_of_pos (inv_pos.2 hr)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hr).le
    rw [dist_comm a b]
    exact (Real.dist_eq _ _).symm.le.trans (dist_dist_dist_le_left b a z₀)
  · show max 0 _ = (0 : ℝ)
    rw [mem_closedBall, not_le] at hz
    have h := mul_lt_mul_of_pos_left hz (inv_pos.2 hr)
    rw [show r⁻¹ * (2 * r) = 2 by field_simp] at h
    rw [max_eq_left]
    exact (min_le_right _ _).trans (by linarith)
  · show max (0 : ℝ) (min 1 _) = 1
    have h := mul_le_mul_of_nonneg_left (mem_closedBall.1 hz) (inv_pos.2 hr).le
    rw [inv_mul_cancel₀ hr.ne'] at h
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]

end Linear

variable {P : PolarisedManifold (n + 1)} {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {y₀ : P.M}
  {ψ : Coord (n + 2) → Coord (n + 2)} {U : Set (Coord (n + 2))}

/-- The sign of straightened coordinates squares to one. -/
theorem straightSign_mul_self (hinj : ∀ x ∈ U, Injective (fderiv ℝ ψ x))
    (hψt : MapsTo ψ U (extChartAt (𝓡∂ (n + 2)) y₀).target) {u : Coord (n + 2)} (hu : u ∈ U) :
    straightSign A y₀ ψ u * straightSign A y₀ ψ u = 1 := by
  have hd := det_fderiv_ne_zero hinj hu
  rw [straightSign, A.signIn_eq_frameSign (hψt hu)]
  unfold Manifold.frameSign
  have habs : |LinearMap.det (fderiv ℝ ψ u).toLinearMap| *
      |LinearMap.det (fderiv ℝ ψ u).toLinearMap| = LinearMap.det (fderiv ℝ ψ u).toLinearMap *
        LinearMap.det (fderiv ℝ ψ u).toLinearMap := abs_mul_abs_self _
  split_ifs <;> (field_simp; linarith)

/-- **It is locally constant.** -/
theorem exists_straightSign_eq (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hinj : ∀ x ∈ U, Injective (fderiv ℝ ψ x))
    (hψt : MapsTo ψ U (interior (extChartAt (𝓡∂ (n + 2)) y₀).target)) {w : Coord (n + 2)}
    (hw : w ∈ U) :
    ∀ᶠ u in 𝓝 w, straightSign A y₀ ψ u = straightSign A y₀ ψ w := by
  have hc := ((continuousOn_straightSign (A := A) y₀ hU hψ hinj hψt).continuousAt
    (hU.mem_nhds hw)).eventually (ball_mem_nhds (straightSign A y₀ ψ w) zero_lt_one)
  filter_upwards [hc, hU.mem_nhds hw] with u hu huU
  rw [Real.dist_eq] at hu
  have h1 := straightSign_mul_self (A := A) hinj (hψt.mono_right interior_subset) huU
  have h2 := straightSign_mul_self (A := A) hinj (hψt.mono_right interior_subset) hw
  rcases mul_self_eq_mul_self_iff.1 (h1.trans h2.symm) with h | h
  · exact h
  · rw [h] at hu h1
    have h3 : |(-2 : ℝ) * straightSign A y₀ ψ w| = 2 := by
      rw [abs_mul, show |straightSign A y₀ ψ w| = 1 from
        (abs_eq zero_le_one).2 (mul_self_eq_one_iff.1 h2)]
      norm_num
    rw [show -straightSign A y₀ ψ w - straightSign A y₀ ψ w = -2 * straightSign A y₀ ψ w by ring,
      h3] at hu
    linarith

variable {g : Coord N → ℝ} {εg : ℝ} (hg : ContDiff ℝ ∞ g) (hε : ∀ x, g x ≠ 0 → ‖x‖ ≤ εg)
  {G : Coord (n + 2) → Coord N} {ν : Coord N} (hF : IsSeamChart G ν (heightForm (n + 1)) U)
  (hGh : ∀ y, G y = G (seamInclusion (horizontal y)))

include hg hε hF hGh in
/-- **The two kernels of a corner.**  Near a seam point, let two kernels be `c` and `c'` times the
germ less smooth kernels `Γ₂` and `Γ₁`.  Their product times `σ` is that of a corner model. -/
theorem exists_crossModel (c c' σ : ℝ) {z₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hz₀ : seamInclusion z₀ ∈ U)
    {Γ₂ Γ₁ : Coord (n + 2) × Coord (n + 2) →
      (Coord (n + 2) × Coord (n + 2)) [⋀^Fin (n + 1)]→L[ℝ] ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hΓ₂ : ContDiffOn ℝ ∞ Γ₂ ((closedBall (seamInclusion z₀) δ ∩ {z | 0 ≤ z 0}) ×ˢ
      (closedBall (seamInclusion z₀) δ ∩ {z | 0 ≤ z 0})))
    (hΓ₁ : ContDiffOn ℝ ∞ Γ₁ ((closedBall (seamInclusion z₀) δ ∩ {z | 0 ≤ z 0}) ×ˢ
      (closedBall (seamInclusion z₀) δ ∩ {z | 0 ≤ z 0})))
    (hv₂ : ∀ a ∈ closedBall (seamInclusion z₀) δ, ∀ b ∈ closedBall (seamInclusion z₀) δ,
      a 0 = 0 → b 0 = 0 → ∀ v : Fin (n + 1) → Coord (n + 2) × Coord (n + 2),
        (∀ i, (v i).1 0 = 0 ∧ (v i).2 0 = 0) → Γ₂ (a, b) v = 0)
    (hv₁ : ∀ a ∈ closedBall (seamInclusion z₀) δ, ∀ b ∈ closedBall (seamInclusion z₀) δ,
      a 0 = 0 → b 0 = 0 → ∀ v : Fin (n + 1) → Coord (n + 2) × Coord (n + 2),
        (∀ i, (v i).1 0 = 0 ∧ (v i).2 0 = 0) → Γ₁ (a, b) v = 0) :
    ∃ ε χ k k' Φ Ψ, 0 < ε ∧ 2 * ε ≤ δ ∧ Continuous χ ∧
      (∀ z ∈ closedBall z₀ (ε / 8), χ z = 1) ∧
      (∀ b ∈ closedBall z₀ ε, seamInclusion b ∈ U) ∧
      IsCornerModel χ k k' Φ Ψ (seamGermFlat g G ν (σ * c)) (seamGermFlat g G ν c')
        (seamGermMotion G ν U) (seamGermShear G ν U) ε z₀ ∧
      ∀ (K₂ K₁ : SeamPair (n + 1) → SeamPair (n + 1) [⋀^Fin (n + 1)]→L[ℝ] ℝ)
        (x y : Coord (n + 2)) (θ : EuclideanSpace ℝ (Fin (n + 1))),
        K₂ (θ, seamDifference x θ) = c • germKernel g U 1 G ν (θ, seamDifference x θ) -
          legKernel Γ₂ (θ, seamDifference x θ) →
        K₁ (θ, seamDifference y θ) = c' • germKernel g U 1 G ν (θ, seamDifference y θ) -
          legKernel Γ₁ (θ, seamDifference y θ) →
        ∀ v, σ * physicalProduct K₂ K₁ x y θ v = physicalProduct k k' x y θ v := by
  obtain ⟨ε₀, hε₀, hU₀, Φ, Ψ, hmodel⟩ :=
    exists_isCornerModel_germ hg hε hF hGh (σ * c) c' hz₀
  set ε := min ε₀ (δ / 2)
  have hεp : 0 < ε := lt_min hε₀ (half_pos hδ)
  have h2 : 2 * ε ≤ δ := by linarith [min_le_right ε₀ (δ / 2)]
  obtain ⟨χ, hχ, hsupp, hone⟩ := exists_lipschitz_cutOff z₀ (show 0 < ε / 8 by linarith)
  rw [show 2 * (ε / 8) = ε / 4 by ring] at hsupp
  have hsupp₀ : ∀ z, z ∉ closedBall z₀ (ε₀ / 4) → χ z = 0 := fun z hz => hsupp z fun h =>
    hz (closedBall_subset_closedBall (by linarith [min_le_left ε₀ (δ / 2)]) h)
  have hM := (hmodel χ hχ hsupp₀).mono hεp (min_le_left _ _) hsupp
  set T : Set (Coord (n + 2)) := closedBall (seamInclusion z₀) δ ∩ {z | 0 ≤ z 0}
  have hT : closedBall (seamInclusion z₀) (2 * ε) ∩ {y | 0 ≤ y 0} ⊆ T :=
    inter_subset_inter_left _ (closedBall_subset_closedBall h2)
  have hM' := hM.sub_legKernel (F := σ • Γ₂) (hΓ₂.const_smul σ) hT
    (fun a ha b hb ha0 hb0 v hv => by
      rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
        hv₂ a ha.1 b hb.1 ha0 hb0 v hv, smul_zero])
    (F' := Γ₁) hΓ₁ fun a ha b hb => hv₁ a ha.1 b hb.1
  refine ⟨ε, χ, _, _, _, _, hεp, h2, hχ.choose_spec.continuous, hone,
    fun b hb => hU₀ b (closedBall_subset_closedBall (min_le_left _ _) hb), hM',
    fun K₂ K₁ x y θ hK₂ hK₁ v => (physicalProduct_congr ?_ ?_ v).symm⟩
  · rw [Pi.sub_apply, legKernel_smul, Pi.smul_apply, hK₂, smul_sub, smul_smul, ← germKernel_mul,
      mul_one]
  · rw [Pi.sub_apply, hK₁, ← germKernel_mul, mul_one]

end QuantisationTheory.BVBFV.CrossPropagator

end
