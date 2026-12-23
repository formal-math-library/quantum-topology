/-
The flux of the image charges through a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PolarLegFamily
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CollarLeg
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.HemisphereValue
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.RadiusValue
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamGerm

/-!
# The flux of the image charges

Let a propagator be, near a seam point on the diagonal, the pull-back of the mean `h` of an angular
form minus its reflection in one point, up to a smooth form.  As a leg in collar coordinates its
polar form at radius zero then integrates over the hemisphere to the degree of the coordinates:
the point and its image contribute one half each.

## Main results

* `QuantisationTheory.BVBFV.integral_polar_collarLeg`: the flux.
-/

open MeasureTheory Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology RealInnerProductSpace
open AngularForm
open Manifold
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Density

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}
  (A : AngularForm.Data I M N)

/-- A radial weight without section gives a density that depends on the length alone. -/
theorem density_eq_of_norm_eq {y : M} (hs : A.s y = 0)
    (hg : ∀ a b, ‖a‖ = ‖b‖ → A.g a = A.g b) {v w : EuclideanSpace ℝ (Fin (n + 1))}
    (h : ‖derivAt I A.e y v‖ = ‖derivAt I A.e y w‖) : A.density y v = A.density y w := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [weight]
  congr 1
  refine hg _ _ ?_
  have hd : (A.jet y).2.2.1 = 0 := hs
  have hperp : ∀ u, ⟪derivAt I A.e y u, normalPart (A.jet y) x⟫ = 0 :=
    fun u => (real_inner_comm _ _).trans (inner_sub_rangeProj (A.derivAt_mem_immersive y) x u)
  simp only [hd, sub_zero]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_add_sq_real, norm_add_sq_real, hperp, hperp, h]

end Density

section Reading

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold J ∞ S] {P Q : PolarisedManifold n} {k : ℕ}

/-- A pull-back by a product read on vectors at the second point alone. -/
theorem formInChartB_pullback_prodMap_zero {F : Q.M → P.M} {G : S → P.M} {a₀ : Q.M} {b₀ : S}
    {a₁ b₁ : P.M} {z : PointVector n} {w : E}
    (hz : z ∈ (extChartAt (𝓡∂ (n + 1)) a₀).target) (hw : w ∈ (extChartAt J b₀).target)
    (hF : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) F
      ((extChartAt (𝓡∂ (n + 1)) a₀).symm z))
    (hG : MDifferentiableAt J (𝓡∂ (n + 1)) G ((extChartAt J b₀).symm w))
    (hFs : F ((extChartAt (𝓡∂ (n + 1)) a₀).symm z) ∈ (extChartAt (𝓡∂ (n + 1)) a₁).source)
    (hGs : G ((extChartAt J b₀).symm w) ∈ (extChartAt (𝓡∂ (n + 1)) b₁).source)
    (α : P.PairForm k) (v : Fin k → E) :
    Manifold.formInChartB ((𝓡∂ (n + 1)).prod J) (a₀, b₀)
        (Manifold.pullback ((𝓡∂ (n + 1)).prod J) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (Prod.map F G) α) (z, w) (fun i => ((0 : PointVector n), v i)) =
      Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (a₁, b₁) α
        (extChartAt (𝓡∂ (n + 1)) a₁ (F ((extChartAt (𝓡∂ (n + 1)) a₀).symm z)),
          extChartAt (𝓡∂ (n + 1)) b₁ (G ((extChartAt J b₀).symm w)))
        fun i => ((0 : PointVector n), fderivWithin ℝ
          (extChartAt (𝓡∂ (n + 1)) b₁ ∘ G ∘ (extChartAt J b₀).symm) (range J) w (v i)) := by
  set I := 𝓡∂ (n + 1)
  set g₁ := extChartAt I a₁ ∘ F ∘ (extChartAt I a₀).symm
  set g₂ := extChartAt I b₁ ∘ G ∘ (extChartAt J b₀).symm
  have h1 : DifferentiableWithinAt ℝ g₁ (range I) z :=
    (((mdifferentiableAt_extChartAt (by simpa [I] using hFs)).comp _ hF
      ).comp_mdifferentiableWithinAt z (mdifferentiableWithinAt_extChartAt_symm hz)
      ).differentiableWithinAt
  have h2 : DifferentiableWithinAt ℝ g₂ (range J) w :=
    (((mdifferentiableAt_extChartAt (by simpa [I] using hGs)).comp _ hG
      ).comp_mdifferentiableWithinAt w (mdifferentiableWithinAt_extChartAt_symm hw)
      ).differentiableWithinAt
  have hzw : (z, w) ∈ (extChartAt (I.prod J) (a₀, b₀)).target := by
    rw [extChartAt_prod]; exact ⟨hz, hw⟩
  have hu : UniqueDiffWithinAt ℝ (range (I.prod J)) (z, w) :=
    (I.prod J).uniqueDiffOn _ (extChartAt_target_subset_range _ hzw)
  have hd : HasFDerivWithinAt (Prod.map g₁ g₂)
      ((fderivWithin ℝ g₁ (range I) z).prodMap (fderivWithin ℝ g₂ (range J) w))
      (range (I.prod J)) (z, w) := by
    rw [ModelWithCorners.range_prod]
    exact (h1.hasFDerivWithinAt.comp (f := Prod.fst) (s := range I ×ˢ range J) (z, w)
      hasFDerivWithinAt_fst fun q hq => hq.1).prodMk
        (h2.hasFDerivWithinAt.comp (f := Prod.snd) (z, w) hasFDerivWithinAt_snd fun q hq => hq.2)
  have hsym : (extChartAt (I.prod J) (a₀, b₀)).symm (z, w) =
      ((extChartAt I a₀).symm z, (extChartAt J b₀).symm w) := by
    rw [extChartAt_prod]; rfl
  rw [formInChartB_pullback_apply_eq (y₀ := (a₁, b₁)) hzw
      (by rw [hsym, extChartAt_prod]; exact ⟨hFs, hGs⟩)
      (by rw [hsym]; exact hF.prodMap hG) α,
    show extChartAt (I.prod I) (a₁, b₁) ∘ Prod.map F G ∘
      (extChartAt (I.prod J) (a₀, b₀)).symm = Prod.map g₁ g₂ by
      rw [extChartAt_prod, extChartAt_prod]; rfl,
    hd.fderivWithin hu, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg _ (funext fun i => Prod.ext (by simp) rfl)

end Reading

variable {n N : ℕ} {P Q : PolarisedManifold n} {A₀ : AngularForm.Data (𝓡∂ (n + 1)) P.M N}
  {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)}
  {r : P.M → P.M} {W₀ : Set P.M}
  (hW : SeamRegularisation.IsSeamFrame A₀ es t ν W₀)
  (heW : ∀ x ∈ W₀, A₀.e x = es x + t x • ν)
  (hr : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ r W₀)
  (hrW : ∀ x ∈ W₀, r x ∈ W₀ ∧ r (r x) = x ∧ es (r x) = es x ∧ t (r x) = -t x)

include hW heW hr hrW in
/-- **The two sides of a seam in coordinates.**  Coordinates `Ψ` in which the height is a multiple
of the first coordinate and the seam part ignores it take the mirror to the reflection, and have a
differential whose composite with the immersion keeps lengths under the mirror. -/
theorem mirror_fderiv_coordinates {x : P.M} (hx : x ∈ W₀) (hrx : r x = x) {a : SeamVector n}
    {Ψ : PointVector n → PointVector n} (hΨd : DifferentiableAt ℝ Ψ (seamInclusion a))
    (hΨa : Ψ (seamInclusion a) = extChartAt (𝓡∂ (n + 1)) x x) {c : ℝ}
    (hΨt : ∀ᶠ z in 𝓝 (seamInclusion a),
      es ((extChartAt (𝓡∂ (n + 1)) x).symm (Ψ z)) =
          es ((extChartAt (𝓡∂ (n + 1)) x).symm (Ψ (seamInclusion (horizontal z)))) ∧
        t ((extChartAt (𝓡∂ (n + 1)) x).symm (Ψ z)) = c * z 0) :
    HasFDerivAt
        ((extChartAt (𝓡∂ (n + 1)) x ∘ r ∘ (extChartAt (𝓡∂ (n + 1)) x).symm) ∘ Ψ)
        ((fderiv ℝ Ψ (seamInclusion a)).comp mirror) (seamInclusion a) ∧
      ∀ b, ‖derivAt (𝓡∂ (n + 1)) A₀.e x (fderiv ℝ Ψ (seamInclusion a) (mirror b))‖ =
        ‖derivAt (𝓡∂ (n + 1)) A₀.e x (fderiv ℝ Ψ (seamInclusion a) b)‖ := by
  set I := 𝓡∂ (n + 1)
  set χ := extChartAt I x
  set D := fderiv ℝ Ψ (seamInclusion a)
  set G := A₀.e ∘ χ.symm
  set L := derivAt I A₀.e x
  set R := χ ∘ r ∘ χ.symm
  have hint : range I ∈ 𝓝 (χ x) := mem_interior_iff_mem_nhds.1 (hW.isInteriorPoint x hx)
  have hGd : HasFDerivAt G L (χ x) :=
    ((A₀.contMDiff_e.mdifferentiableAt (by simp) : MDifferentiableAt I _ A₀.e x).hasMFDerivAt.2
      ).hasFDerivAt hint
  have hRd : HasFDerivAt R (fderiv ℝ R (χ x)) (χ x) := by
    have h : MDifferentiableAt I I r x :=
      (hr.contMDiffAt (hW.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    have h' := h.hasMFDerivAt.2.hasFDerivAt hint
    simp only [writtenInExtChartAt, hrx] at h'
    exact h'.differentiableAt.hasFDerivAt
  have hRx : R (χ x) = χ x := by simp [R, χ, hrx]
  have hΨd' := hΨd.hasFDerivAt
  have hK : HasFDerivAt (R ∘ Ψ) ((fderiv ℝ R (χ x)).comp D) (seamInclusion a) :=
    (hΨa.symm ▸ hRd : HasFDerivAt R _ (Ψ (seamInclusion a))).comp _ hΨd'
  have hι : (mirror : PointVector n →L[ℝ] PointVector n) (seamInclusion a) = seamInclusion a := by
    ext i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp
  -- near the seam point the coordinates stay in the frame
  have hnear : ∀ᶠ z in 𝓝 (seamInclusion a), χ.symm (Ψ z) ∈ W₀ ∧
      r (χ.symm (Ψ z)) ∈ χ.source := by
    have hcs : ContinuousAt χ.symm (χ x) := continuousAt_extChartAt_symm x
    have hc : Tendsto (fun z => χ.symm (Ψ z)) (𝓝 (seamInclusion a)) (𝓝 x) := by
      have h := ContinuousAt.comp_of_eq hcs hΨd.continuousAt hΨa
      rwa [ContinuousAt, Function.comp_apply, hΨa, extChartAt_to_inv] at h
    have hrc : Tendsto r (𝓝 x) (𝓝 x) := by
      have h := (hr.contMDiffAt (hW.isOpen.mem_nhds hx)).continuousAt
      rwa [ContinuousAt, hrx] at h
    exact (hc.eventually (hW.isOpen.mem_nhds hx)).and
      ((hrc.comp hc).eventually (extChartAt_source_mem_nhds (I := I) x))
  have hm : Tendsto (mirror : PointVector n →L[ℝ] PointVector n) (𝓝 (seamInclusion a))
      (𝓝 (seamInclusion a)) := by
    have h := (mirror (n := n)).continuous.tendsto (seamInclusion a)
    rwa [hι] at h
  have hp : Tendsto (fun z : PointVector n => seamInclusion (horizontal z))
      (𝓝 (seamInclusion a)) (𝓝 (seamInclusion a)) := by
    have h : Tendsto (fun z : PointVector n => seamInclusion (horizontal z))
        (𝓝 (seamInclusion a)) (𝓝 (seamInclusion (horizontal (seamInclusion a)))) :=
      (seamInclusion.comp (horizontal (n := n))).continuous.tendsto _
    rwa [horizontal_seamInclusion] at h
  have hhm : ∀ z : PointVector n, horizontal (mirror z) = horizontal z := fun z => by
    ext i; simp
  have hmain : G ∘ R ∘ Ψ =ᶠ[𝓝 (seamInclusion a)] G ∘ Ψ ∘ mirror := by
    filter_upwards [hnear, hm.eventually hnear, hΨt, hm.eventually hΨt]
      with z ⟨hz, hzs⟩ ⟨hmz, _⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    obtain ⟨hr1, -, hr3, hr4⟩ := hrW _ hz
    show A₀.e (χ.symm (χ (r (χ.symm (Ψ z))))) = A₀.e (χ.symm (Ψ (mirror z)))
    rw [χ.left_inv hzs, heW _ hr1, heW _ hmz, hr3, hr4, h1, h2, h3, h4, hhm, mirror_zero,
      mul_neg]
  have hLi : Injective L := A₀.injective_mfderiv x
  have hGΨ : HasFDerivAt (G ∘ Ψ) (L.comp D) (seamInclusion a) :=
    (hΨa.symm ▸ hGd : HasFDerivAt G L (Ψ (seamInclusion a))).comp _ hΨd'
  have hGΨm : HasFDerivAt (G ∘ Ψ ∘ mirror) ((L.comp D).comp mirror) (seamInclusion a) :=
    (show HasFDerivAt (G ∘ Ψ) (L.comp D) (mirror (seamInclusion a)) by
      rw [hι]; exact hGΨ).comp _ mirror.hasFDerivAt
  have heq : (fderiv ℝ R (χ x)).comp D = D.comp mirror := by
    refine ContinuousLinearMap.ext fun v => hLi ?_
    exact DFunLike.congr_fun (((show HasFDerivAt G L ((R ∘ Ψ) (seamInclusion a)) by
      rw [comp_apply, hΨa, hRx]; exact hGd).comp _ hK).unique
        (hGΨm.congr_of_eventuallyEq hmain)) v
  refine ⟨heq ▸ hK, fun b => ?_⟩
  -- the seam part is orthogonal to the normal
  have hperp : ∀ v : SeamVector n, ⟪ν, L (D (seamInclusion v))⟫ = 0 := fun v => by
    have h1 : HasFDerivAt (G ∘ Ψ ∘ seamInclusion) ((L.comp D).comp seamInclusion) a :=
      hGΨ.comp a seamInclusion.hasFDerivAt
    have h2 : HasFDerivAt (innerSL ℝ ν ∘ (G ∘ Ψ ∘ seamInclusion))
        ((innerSL ℝ ν).comp ((L.comp D).comp seamInclusion)) a :=
      (innerSL ℝ ν).hasFDerivAt.comp a h1
    have h3 : (innerSL ℝ ν ∘ (G ∘ Ψ ∘ seamInclusion)) =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
      filter_upwards [(seamInclusion.continuous.tendsto a).eventually (hnear.and hΨt)]
        with b ⟨⟨hb, _⟩, _, hb2⟩
      show ⟪ν, A₀.e (χ.symm (Ψ (seamInclusion b)))⟫ = 0
      rw [heW _ hb, hb2, seamInclusion_zero, mul_zero, zero_smul, add_zero,
        hW.inner_horizontal _ hb]
    exact DFunLike.congr_fun (h2.unique ((hasFDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq h3)) v
  have hsplit : ∀ v : PointVector n, L (D v) =
      L (D (seamInclusion (horizontal v))) + (c * v 0) • ν := by
    have h1 : G ∘ Ψ =ᶠ[𝓝 (seamInclusion a)] fun z =>
        (G ∘ Ψ ∘ seamInclusion.comp horizontal) z + (c * z 0) • ν := by
      filter_upwards [hnear, hp.eventually hnear, hΨt, hp.eventually hΨt]
        with z ⟨hz, _⟩ ⟨hpz, _⟩ ⟨h1, h2⟩ ⟨_, h4⟩
      show A₀.e (χ.symm (Ψ z)) =
        A₀.e (χ.symm (Ψ (seamInclusion (horizontal z)))) + (c * z 0) • ν
      rw [heW _ hz, heW _ hpz, h1, h2, h4, seamInclusion_zero, mul_zero, zero_smul, add_zero]
    have hpe : (seamInclusion.comp horizontal) (seamInclusion a) = seamInclusion a := by
      simp [horizontal_seamInclusion]
    have h2 := ((show HasFDerivAt (G ∘ Ψ) (L.comp D)
        ((seamInclusion.comp horizontal) (seamInclusion a)) by rw [hpe]; exact hGΨ).comp _
          (seamInclusion.comp horizontal).hasFDerivAt).add
      ((((EuclideanSpace.proj (0 : Fin (n + 1)) : PointVector n →L[ℝ] ℝ).hasFDerivAt
        (x := seamInclusion a)).const_mul c).smul_const ν)
    intro v
    exact DFunLike.congr_fun (hGΨ.unique (h2.congr_of_eventuallyEq h1)) v
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [hsplit (mirror b), hsplit b, hhm, mirror_zero, norm_add_sq_real, norm_add_sq_real,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm, hperp]
  simp [norm_smul]

include hW heW hr hrW in
/-- **The flux of the image charges through the seam.** -/
theorem integral_polar_collarLeg (hs : ∀ x, A₀.s x = 0)
    (hgr : ∀ a b, ‖a‖ = ‖b‖ → A₀.g a = A₀.g b) {f : Q.M → P.M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) {S : Type} [TopologicalSpace S]
    [ChartedSpace (SeamVector n) S] [IsManifold (𝓡 n) ∞ S] {j : S → Q.M}
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j) {η γ : Q.PairForm n}
    (hγ : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ) {σ : ℝ} {s₀ : S}
    {Φ : PointVector n → PointVector n} {W : Set (SeamVector n)} {T : Set (PointVector n)}
    {A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}
    (hL : IsPolarLeg s₀ id W T (collarLeg η j (j s₀) Φ) A) (hΦ : ContinuousOn Φ T)
    (hmem : ∀ z ∈ T, 0 ≤ z 0 → Φ z ∈ (extChartAt (𝓡∂ (n + 1)) (j s₀)).target ∧
      (z 0 = 0 → (extChartAt (𝓡∂ (n + 1)) (j s₀)).symm (Φ z) =
        j ((extChartAt (𝓡 n) s₀).symm (horizontal z))))
    {a : SeamVector n} (ha : a ∈ W) {s : S} (hsa : (extChartAt (𝓡 n) s₀).symm a = s)
    (hxW : f (j s) ∈ W₀) (hrx : r (f (j s)) = f (j s)) (hγ₀ : n = 0 → γ (j s, j s) = 0)
    (hη : ∀ᶠ q in 𝓝 (j s, j s), η q =
      σ • Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map f f) (meanPullback A₀ A₀.e A₀.e -
          Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
            (Prod.map r id) (meanPullback A₀ A₀.e A₀.e)) q - γ q)
    {Ψ : PointVector n → PointVector n} (hΨd : DifferentiableAt ℝ Ψ (seamInclusion a))
    (hD : Injective (fderiv ℝ Ψ (seamInclusion a)))
    (hΨ : ∀ᶠ z in 𝓝 (seamInclusion a), 0 ≤ z 0 → Ψ z = extChartAt (𝓡∂ (n + 1)) (f (j s))
      (f ((extChartAt (𝓡∂ (n + 1)) (j s₀)).symm (Φ z))))
    {c : ℝ} (hΨt : ∀ᶠ z in 𝓝 (seamInclusion a),
      es ((extChartAt (𝓡∂ (n + 1)) (f (j s))).symm (Ψ z)) =
          es ((extChartAt (𝓡∂ (n + 1)) (f (j s))).symm (Ψ (seamInclusion (horizontal z)))) ∧
        t ((extChartAt (𝓡∂ (n + 1)) (f (j s))).symm (Ψ z)) = c * z 0) :
    ∫ b : SeamVector n, (‖polarPoint 1 b‖ ^ n)⁻¹ *
        A (a, 0, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b)
          (fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) =
      σ * (-1) ^ n * A₀.chartSign (f (j s)) *
        ((fderiv ℝ Ψ (seamInclusion a)).toLinearMap.det /
          |(fderiv ℝ Ψ (seamInclusion a)).toLinearMap.det|) := by
  classical
  set I := 𝓡∂ (n + 1)
  set II := I.prod I
  set IJ := I.prod (𝓡 n)
  set x := f (j s) with hxdef
  set χ := extChartAt I x
  set e := extChartAt I (j s₀)
  set e₀ := extChartAt (𝓡 n) s₀
  set h := meanPullback A₀ A₀.e A₀.e
  set R := χ ∘ r ∘ χ.symm
  set D := fderiv ℝ Ψ (seamInclusion a) with hDdef
  set L := derivAt I A₀.e x
  set ι : SeamVector n →L[ℝ] PointVector n := seamInclusion
  -- the seam in the coordinates
  have hat : a ∈ e₀.target := hL.param_mapsTo ha
  have hseam : ∀ᶠ b in 𝓝 a, b ∈ e₀.target ∧ Ψ (ι b) = χ (f (j (e₀.symm b))) := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) s₀).mem_nhds hat,
      hL.isOpen_parameters.mem_nhds ha, (ι.continuous.tendsto a).eventually hΨ]
      with b hb hbW hbΨ
    refine ⟨hb, ?_⟩
    rw [hbΨ (seamInclusion_zero b).ge, (hmem _ (hL.incl_mem b hbW)
      (seamInclusion_zero b).ge).2 (seamInclusion_zero b), horizontal_seamInclusion]
  have hΨa : Ψ (ι a) = χ x := by rw [hseam.self_of_nhds.2, hsa]
  obtain ⟨hK', hnorm⟩ := mirror_fderiv_coordinates hW heW hr hrW hxW hrx hΨd hΨa hΨt
  have hK : HasFDerivAt (R ∘ Ψ) (D.comp mirror) (ι a) := hK'
  -- the vectors at the seam point
  set w : Fin n → PointVector n := fun i => D (ι (EuclideanSpace.single i 1))
  have hG : MDifferentiableAt (𝓡 n) I (f ∘ j) (e₀.symm a) :=
    (hf.comp hj).mdifferentiableAt (by simp)
  have hG' : fderivWithin ℝ (χ ∘ (f ∘ j) ∘ e₀.symm) (range (𝓡 n)) a = D.comp ι := by
    rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
    refine ((hΨd.hasFDerivAt.comp a ι.hasFDerivAt).congr_of_eventuallyEq ?_).fderiv
    exact hseam.mono fun b hb => hb.2.symm
  have hrd : MDifferentiableAt I I r x :=
    (hr.contMDiffAt (hW.isOpen.mem_nhds hxW)).mdifferentiableAt (by simp)
  -- the leg on the vectors at the seam
  have hread : ∀ (u : PointVector n) (α : P.PairForm n), Φ u ∈ e.target →
      f (e.symm (Φ u)) ∈ χ.source →
      Manifold.formInChartB IJ (j s₀, s₀) (Manifold.pullback IJ II
        (Prod.map f (f ∘ j)) α) (Φ u, a) (fun i => (0, EuclideanSpace.single i 1)) =
      Manifold.formInChartB II (x, x) α (χ (f (e.symm (Φ u))), χ x) fun i => (0, w i) :=
    fun u α hu hsrc => by
    have := formInChartB_pullback_prodMap_zero (a₁ := x) (b₁ := x) hu hat
      (hf.mdifferentiableAt (by simp)) hG hsrc
      (by rw [comp_apply, hsa]; exact mem_extChartAt_source x) α
      fun i => EuclideanSpace.single i 1
    rw [hG', comp_apply, hsa] at this
    exact this
  have hrefl : ∀ y ∈ χ.target, MDifferentiableAt I I r (χ.symm y) → r (χ.symm y) ∈ χ.source →
      Manifold.formInChartB II (x, x) (Manifold.pullback II II (Prod.map r id) h) (y, χ x)
          (fun i => (0, w i)) =
        Manifold.formInChartB II (x, x) h (R y, χ x) fun i => (0, w i) := fun y hy hdy hsy => by
    have hxt : χ x ∈ χ.target := mem_extChartAt_target x
    have := formInChartB_pullback_prodMap_zero (a₁ := x) (b₁ := x) (G := id) hy hxt hdy
      mdifferentiableAt_id hsy (by simp [χ]) h w
    rw [id_eq, χ.left_inv (mem_extChartAt_source x)] at this
    refine this.trans (congrArg _ (funext fun i => Prod.ext rfl ?_))
    show fderivWithin ℝ (χ ∘ id ∘ χ.symm) (range I) (χ x) (w i) = w i
    have hid : χ ∘ id ∘ χ.symm =ᶠ[𝓝[range I] χ x] id :=
      eventually_of_mem (extChartAt_target_mem_nhdsWithin x) fun z hz => χ.right_inv hz
    rw [hid.fderivWithin_eq_of_mem (extChartAt_target_subset_range x hxt),
      fderivWithin_id (I.uniqueDiffOn _ (extChartAt_target_subset_range x hxt))]
    rfl
  have hRx : R (χ x) = χ x := by simp [R, χ, hrx]
  set T' : PointVector n ≃L[ℝ] PointVector n :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap hD).toContinuousLinearEquiv
  have hT' : ∀ v, T' v = D v := fun v => rfl
  -- the value at each direction
  have key : ∀ b : SeamVector n, (‖polarPoint 1 b‖ ^ n)⁻¹ *
      A (a, 0, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b) (fun i => (0, EuclideanSpace.single i 1)) =
      σ * (2 * (-1) ^ n) * A₀.polar x ((0 : ℝ), χ x, L (T' (polarPoint 1 b)))
        (fun i => ((0 : ℝ), (0 : PointVector n),
          L (T' (seamInclusion (EuclideanSpace.single i 1))))) := fun b => by
    set p := polarPoint 1 b
    have hp0 : 0 < ‖p‖ := norm_polarPoint_pos one_pos b
    have hpne : p ≠ 0 := norm_pos_iff.1 hp0
    set u : ℝ → PointVector n := fun ρ => ι a + ρ • p
    have hu : Tendsto u (𝓝[>] 0) (𝓝 (ι a)) := by
      have h : Continuous u := by fun_prop
      simpa [u] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have hu0 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < u ρ 0 :=
      eventually_mem_nhdsWithin.mono fun ρ (hρ : 0 < ρ) => by simpa [u, ι, p] using hρ
    have huT : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), u ρ ∈ T :=
      hu.eventually (hL.isOpen_points.mem_nhds (hL.incl_mem a ha))
    have hut : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Φ (u ρ) ∈ e.target :=
      (huT.and hu0).mono fun ρ hρ => (hmem _ hρ.1 hρ.2.le).1
    have hΦa := hmem _ (hL.incl_mem a ha) (seamInclusion_zero a).ge
    have hΦu : Tendsto (fun ρ => Φ (u ρ)) (𝓝[>] 0) (𝓝[e.target] (Φ (ι a))) :=
      tendsto_nhdsWithin_iff.2 ⟨(hΦ.continuousAt
        (hL.isOpen_points.mem_nhds (hL.incl_mem a ha))).tendsto.comp hu, hut⟩
    have hy : Tendsto (fun ρ => e.symm (Φ (u ρ))) (𝓝[>] 0) (𝓝 (j s)) := by
      have h := ((continuousOn_extChartAt_symm (I := I) (j s₀)) _ hΦa.1).tendsto.comp hΦu
      rwa [hΦa.2 (seamInclusion_zero a), horizontal_seamInclusion, hsa] at h
    have hfy : Tendsto (fun ρ => f (e.symm (Φ (u ρ)))) (𝓝[>] 0) (𝓝 x) :=
      (hf.continuous.tendsto _).comp hy
    have hΨu : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Ψ (u ρ) = χ (f (e.symm (Φ (u ρ)))) :=
      ((hu.eventually hΨ).and hu0).mono fun ρ hρ => hρ.1 hρ.2.le
    -- the difference quotients
    have hline : HasDerivAt u p 0 := by
      simpa [u] using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add (ι a)
    have hu00 : u 0 = ι a := by simp [u]
    have hd₁ : Tendsto (fun ρ => ρ⁻¹ • (Ψ (u ρ) - χ x)) (𝓝[>] 0) (𝓝 (D p)) := by
      have h := (hΨd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hu00.symm
        ).tendsto_slope_zero_right
      simpa [u, hΨa] using h
    have hd₂ : Tendsto (fun ρ => ρ⁻¹ • (R (Ψ (u ρ)) - χ x)) (𝓝[>] 0)
        (𝓝 (D (mirror p))) := by
      have h := (hK.comp_hasDerivAt_of_eq 0 hline hu00.symm).tendsto_slope_zero_right
      simpa only [comp_apply, ContinuousLinearMap.comp_apply, zero_add, hu00, hΨa, hRx] using h
    have hlim₁ : Tendsto (fun ρ => Ψ (u ρ)) (𝓝[>] 0) (𝓝 (χ x)) := by
      rw [← hΨa]; exact hΨd.continuousAt.tendsto.comp hu
    have hlim₂ : Tendsto (fun ρ => R (Ψ (u ρ))) (𝓝[>] 0) (𝓝 (χ x)) := by
      have h := hK.continuousAt.tendsto.comp hu
      simpa only [Function.comp_def, hΨa, hRx] using h
    have hpos : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ := eventually_mem_nhdsWithin
    have hm : mirror p ≠ 0 := norm_pos_iff.1 (by rw [norm_mirror]; exact hp0)
    have hP₁ := tendsto_scaled_meanPullback A₀ (hW.isInteriorPoint x hxW) (hs x) hgr hpos
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hlim₁ tendsto_const_nhds
      ((map_ne_zero_iff D hD).2 hpne) hd₁
      (tendsto_const_nhds (x := fun i => ((0 : PointVector n), w i)))
    have hP₂ := tendsto_scaled_meanPullback A₀ (hW.isInteriorPoint x hxW) (hs x) hgr hpos
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hlim₂ tendsto_const_nhds
      ((map_ne_zero_iff D hD).2 hm) hd₂
      (tendsto_const_nhds (x := fun i => ((0 : PointVector n), w i)))
    -- the smooth form does not count
    set γf := fun z : PointVector n => Manifold.formInChartB IJ (j s₀, s₀)
      (Manifold.pullback IJ II (Prod.map id j : Q.M × S → Q.M × Q.M) γ) (z, a)
      fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))
    have hγlim : Tendsto (fun ρ => ρ ^ n * γf (Φ (u ρ))) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousOn γf e.target := by
        have h := ((hγ.pullback (contMDiff_id.prodMap hj)) (j s₀, s₀)).continuousOn
        rw [extChartAt_prod] at h
        exact (ContinuousAlternatingMap.apply ℝ (PointVector n × SeamVector n) ℝ
          fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))).continuous
          |>.comp_continuousOn (h.comp (continuous_id.prodMk continuous_const).continuousOn
            fun z hz => ⟨hz, hat⟩)
      have h1 := ((continuous_pow n).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) |>.mul ((hc _ hΦa.1).tendsto.comp hΦu)
      refine Eq.subst (motive := fun v => Tendsto _ _ (𝓝 v)) ?_ h1
      rcases Nat.eq_zero_or_pos n with hn | hn
      · have : γf (Φ (ι a)) = 0 := by
          have he : (extChartAt IJ (j s₀, s₀)).symm (Φ (ι a), a) = (j s, s) := by
            rw [extChartAt_prod]
            refine Prod.ext ?_ hsa
            show e.symm (Φ (ι a)) = j s
            rw [hΦa.2 (seamInclusion_zero a), horizontal_seamInclusion, hsa]
          have h0 : ∀ Y : Q.M × S, Y = (j s, s) → ∀ V, γ (Prod.map id j Y) V = 0 := by
            rintro _ rfl V
            show γ (j s, j s) V = 0
            rw [hγ₀ hn]
            rfl
          simp only [γf, Manifold.formInChartB, Manifold.pullback]
          exact h0 _ he _
        rw [this, mul_zero]
      · simp [hn.ne']
    -- the leg near radius zero
    have hleg : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ^ n * collarLeg η j (j s₀) Φ s₀ (u ρ, a)
        (fun i => (0, EuclideanSpace.single i 1)) =
      σ * (ρ ^ n * Manifold.formInChartB II (x, x) h (Ψ (u ρ), χ x) (fun i => (0, w i)) -
        ρ ^ n * Manifold.formInChartB II (x, x) h (R (Ψ (u ρ)), χ x) (fun i => (0, w i))) -
        ρ ^ n * γf (Φ (u ρ)) := by
      have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (f (e.symm (Φ (u ρ))) ∈ W₀ ∧
          f (e.symm (Φ (u ρ))) ∈ χ.source ∧ r (f (e.symm (Φ (u ρ)))) ∈ χ.source) ∧
          η (e.symm (Φ (u ρ)), j s) = σ • Manifold.pullback II II (Prod.map f f)
            (h - Manifold.pullback II II (Prod.map r id) h) (e.symm (Φ (u ρ)), j s) -
              γ (e.symm (Φ (u ρ)), j s) := by
        have hrc : Tendsto r (𝓝 x) (𝓝 x) := by
          have h := hrd.continuousAt
          rwa [ContinuousAt, hrx] at h
        exact ((hfy.eventually (hW.isOpen.mem_nhds hxW)).and ((hfy.eventually
          (extChartAt_source_mem_nhds (I := I) x)).and ((hrc.comp hfy).eventually
            (extChartAt_source_mem_nhds (I := I) x)))).and
              ((hy.prodMk_nhds tendsto_const_nhds).eventually hη)
      filter_upwards [hev, hut, hΨu] with ρ ⟨⟨hW', hs', hrs'⟩, hη'⟩ hu' hΨu'
      set y := e.symm (Φ (u ρ))
      set v : Fin n → PointVector n × SeamVector n := fun i => (0, EuclideanSpace.single i 1)
      have hq : (extChartAt IJ (j s₀, s₀)).symm (Φ (u ρ), a) = (y, s) := by
        rw [extChartAt_prod]; exact Prod.ext rfl hsa
      have h1 : collarLeg η j (j s₀) Φ s₀ (u ρ, a) v =
          σ * Manifold.formInChartB IJ (j s₀, s₀) (Manifold.pullback IJ II
            (Prod.map f (f ∘ j)) (h - Manifold.pullback II II (Prod.map r id) h))
              (Φ (u ρ), a) v - γf (Φ (u ρ)) := by
        rw [collarLeg, ContinuousAlternatingMap.compContinuousLinearMap_apply,
          show (Prod.map f (f ∘ j) : Q.M × S → P.M × P.M) = Prod.map f f ∘ Prod.map id j from rfl,
          Manifold.pullback_comp ((hf.prodMap hf).mdifferentiable (by simp))
            ((contMDiff_id.prodMap hj).mdifferentiable (by simp))]
        have hv : ((fderiv ℝ Φ (u ρ)).prodMap (ContinuousLinearMap.id ℝ (SeamVector n))) ∘ v = v :=
          funext fun i => Prod.ext (show fderiv ℝ Φ (u ρ) 0 = 0 from map_zero _) rfl
        have h0 : ∀ Y : Q.M × S, Y = (y, s) → ∀ V, η (Prod.map id j Y) V =
            σ * Manifold.pullback II II (Prod.map f f)
              (h - Manifold.pullback II II (Prod.map r id) h) (Prod.map id j Y) V -
                γ (Prod.map id j Y) V := by
          rintro _ rfl V
          exact DFunLike.congr_fun hη' V
        rw [hv]
        exact h0 _ hq _
      have h2 : χ (f y) ∈ χ.target := χ.map_source hs'
      have h3 := hrefl (χ (f y)) h2
        (by rw [χ.left_inv hs']
            exact (hr.contMDiffAt (hW.isOpen.mem_nhds hW')).mdifferentiableAt (by simp))
        (by rw [χ.left_inv hs']; exact hrs')
      rw [h1, hread _ _ hu' hs', hΨu']
      show ρ ^ n * (σ * (Manifold.formInChartB II (x, x) h (χ (f y), χ x) _ -
        Manifold.formInChartB II (x, x) (Manifold.pullback II II (Prod.map r id) h)
          (χ (f y), χ x) _) - _) = _
      rw [h3]
      ring
    -- its limit by the polar form
    set q₀ : PolarArgument n (SeamVector n) := (a, 0, ‖p‖⁻¹ • p) with hq₀
    have hθ : ‖‖p‖⁻¹ • p‖ = 1 := norm_smul_inv_norm hpne
    have hdir : ∀ ρ : ℝ, (ρ * ‖p‖) • (‖‖p‖⁻¹ • p‖⁻¹ • (‖p‖⁻¹ • p)) = ρ • p := fun ρ => by
      rw [hθ, inv_one, one_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hp0.ne', mul_one]
    have hdom₀ : q₀ ∈ polarLegDomain W T :=
      ⟨polarPoint_mem (mem_univ _) le_rfl one_pos b, ha, by simpa [q₀] using hL.incl_mem a ha⟩
    have hdom : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        ((a, ρ * ‖p‖, ‖p‖⁻¹ • p) : PolarArgument n (SeamVector n)) ∈ polarLegDomain W T ∧
          0 < ρ * ‖p‖ :=
      (huT.and hpos).mono fun ρ hρ => ⟨⟨polarPoint_mem (mem_univ _) (mul_pos hρ.2 hp0).le
        one_pos b, ha, by simpa only [hdir] using hρ.1⟩, mul_pos hρ.2 hp0⟩
    have hA : Tendsto (fun ρ => A (a, ρ * ‖p‖, ‖p‖⁻¹ • p)
        fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) (𝓝[>] 0)
        (𝓝 (A q₀ fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ)))) := by
      refine ((ContinuousAlternatingMap.apply ℝ (PointVector n × SeamVector n) ℝ
        fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))).continuous.tendsto _).comp
        (((hL.polar_smooth.continuousOn) q₀ hdom₀).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨?_, hdom.mono fun ρ hρ => hρ.1⟩))
      have h : Continuous fun ρ : ℝ =>
          ((a, ρ * ‖p‖, ‖p‖⁻¹ • p) : PolarArgument n (SeamVector n)) := by fun_prop
      simpa [q₀] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have heq := (((hP₁.sub hP₂).const_mul σ).sub hγlim).congr' (EventuallyEq.symm hleg)
    have hA' := hA.congr' (hdom.mono fun ρ hρ => show _ = ‖p‖ ^ n *
        (ρ ^ n * collarLeg η j (j s₀) Φ s₀ (u ρ, a) fun i => (0, EuclideanSpace.single i 1)) by
      have h1 := DFunLike.congr_fun (hL.polar_eq _ hρ.1 hρ.2)
        fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))
      simp only [hdir, id_eq, fderiv_id, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h1
      rw [← mul_assoc, ← mul_pow, mul_comm ‖p‖ ρ]
      erw [h1]
      rw [mul_inv_cancel_left₀ (pow_ne_zero n hρ.2.ne')])
    rw [show A q₀ _ = _ from tendsto_nhds_unique hA' (heq.const_mul (‖p‖ ^ n)),
      inv_mul_cancel_left₀ (pow_ne_zero n hp0.ne'), sub_zero]
    simp only [zero_sub]
    -- the two limits
    rw [A₀.polar_zero_apply x ((map_ne_zero_iff D hD).2 hpne) fun i => -w i,
      A₀.polar_zero_apply x ((map_ne_zero_iff D hD).2 hm) fun i => -w i,
      A₀.polar_zero_apply x ((map_ne_zero_iff T' T'.injective).2 hpne)
        fun i => T' (seamInclusion (EuclideanSpace.single i 1))]
    have hdens : (∫ ρ in Ioi (0 : ℝ), ρ ^ n * A₀.density x (ρ • D (mirror p))) =
        ∫ ρ in Ioi (0 : ℝ), ρ ^ n * A₀.density x (ρ • D p) :=
      setIntegral_congr_fun measurableSet_Ioi fun ρ _ => congrArg (ρ ^ n * ·)
        (density_eq_of_norm_eq A₀ (hs x) hgr (by
          simp only [map_smul, norm_smul]; rw [hnorm]))
    set δ := (D : PointVector n →ₗ[ℝ] PointVector n).det
    set det := (stdBasis (n + 1)).det
    have hdet : ∀ v η' : _, det (Fin.cons (D v) fun i => D (η' i)) =
        δ * det (Fin.cons v η') := fun v η' => by
      rw [show (Fin.cons (D v) fun i => D (η' i)) =
          (D : PointVector n →ₗ[ℝ] PointVector n) ∘ Fin.cons v η' from
          funext fun i => Fin.cases rfl (fun _ => rfl) i, Basis.det_comp]
    have hsign : det (Fin.cons p fun i => -ι (EuclideanSpace.single i 1)) = (-1) ^ n ∧
        det (Fin.cons (mirror p) fun i => -ι (EuclideanSpace.single i 1)) = (-1) ^ (n + 1) := by
      constructor
      · have hc : (Fin.cons p fun i => -ι (EuclideanSpace.single i 1)) = fun i =>
            (Fin.cons 1 fun _ => -1 : Fin (n + 1) → ℝ) i •
              (Fin.cons p fun i => ι (EuclideanSpace.single i 1) :
                Fin (n + 1) → PointVector n) i :=
          funext fun i => Fin.cases (by simp) (fun _ => by simp) i
        rw [hc, AlternatingMap.map_smul_univ, det_polarPoint_seamFrame, Fin.prod_univ_succ]
        simp
      · have hc : (Fin.cons (mirror p) fun i => -ι (EuclideanSpace.single i 1)) = fun i =>
            (-1 : ℝ) • (Fin.cons (polarPoint 1 (-b)) fun i => ι (EuclideanSpace.single i 1) :
              Fin (n + 1) → PointVector n) i :=
          funext fun i => Fin.cases (by
            ext k; refine Fin.cases ?_ (fun l => ?_) k <;> simp [p, polarPoint])
            (fun _ => by simp) i
        rw [hc, AlternatingMap.map_smul_univ, det_polarPoint_seamFrame, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        simp
    simp only [hT', w, ← map_neg D, hdet, hdens, hsign]
    rw [det_polarPoint_seamFrame]
    ring
  simp only [key, integral_const_mul]
  rw [integral_polar_hemisphere A₀ (hs x) hgr T' fun b => hnorm b]
  show σ * (2 * (-1) ^ n) * (A₀.chartSign x * (D.toLinearMap.det / |D.toLinearMap.det|) * 2⁻¹) = _
  ring

end QuantisationTheory.BVBFV

end
