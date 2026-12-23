/-
Fibre charts over a round disc of a fibre chart.
-/
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Skein.Fibred.LocalFamily
import Canon.Lemmas.Skein.Fibred.StandardChart
import Canon.Lemmas.Skein.Fibred.UnivBall

/-!
# Shrinking a fibre chart to a round disc

Let `ψ` be a fibre chart of `p : M → F` over the chart `e` of the base, and let `ρ > 1`.  The
part of `M` over the open disc of radius `ρ` of the coordinates `e` is again the image of a fibre
chart: the chart `ψ` composed with the map `(x, y, z) ↦ (K (x, y), z)` of `ℝ³`, where `K` is the
radial diffeomorphism `w ↦ (ρ / √(ρ² - 1 + ‖w‖²)) • w` of the plane onto the disc.  The chart of
the base is `e` on the disc followed by the inverse of `K`; as `K` maps the closed unit disc onto
itself, the closed unit discs of the two charts of the base are the same subset of the base, so
that a family of band germs which moves only over the one moves only over the other.

## Main results

* `Skein.Fibred.exists_ballChart`: the radial diffeomorphism onto the ball of radius `ρ > 1`.
* `Skein.Fibred.IsFibreChart.comp_fibreShift_openPartialHomeomorph`: a fibre chart composed with
  the map of `ℝ³` over a diffeomorphism of the plane onto an open subset is a fibre chart.
* `Skein.Fibred.IsFibreChart.exists_shrink`: the fibre chart over the disc of radius `ρ`.
* `Skein.Fibred.IsLocalFamily.of_symm_image_eq`: families which move only over a disc, in another
  chart of the base with the same disc.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

/-! ### The radial map of an inner product space onto a ball -/

section Radial

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- For `ρ > 1` there is a diffeomorphism of an inner product space onto the open ball of radius
`ρ` about the origin which maps the closed unit ball onto itself and whose differential at the
origin is a homothety of positive ratio: the radial map `w ↦ (ρ / √(ρ² - 1 + ‖w‖²)) • w`. -/
theorem exists_ballChart {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ K : OpenPartialHomeomorph V V, K.source = univ ∧ K.target = Metric.ball 0 ρ ∧
      ContDiff ℝ ∞ K ∧ ContDiffOn ℝ ∞ K.symm (Metric.ball 0 ρ) ∧
      K '' Metric.closedBall 0 1 = Metric.closedBall 0 1 ∧
      ∃ r : ℝ, 0 < r ∧ HasFDerivAt K (r • ContinuousLinearMap.id ℝ V) 0 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hc2 : 0 < ρ ^ 2 - 1 := by nlinarith
  set c : ℝ := √(ρ ^ 2 - 1)
  have hc : 0 < c := Real.sqrt_pos.2 hc2
  have hcsq : c ^ 2 = ρ ^ 2 - 1 := Real.sq_sqrt hc2.le
  let S : V ≃ₜ V := Homeomorph.smulOfNeZero c⁻¹ (inv_ne_zero hc.ne')
  let K : OpenPartialHomeomorph V V :=
    S.transOpenPartialHomeomorph (OpenPartialHomeomorph.univBall (0 : V) ρ)
  have hKapp : ∀ w : V, K w = OpenPartialHomeomorph.univBall (0 : V) ρ (c⁻¹ • w) := fun w => rfl
  have hKsymm : ∀ y : V, K.symm y = c • (OpenPartialHomeomorph.univBall (0 : V) ρ).symm y := by
    intro y
    change S.symm ((OpenPartialHomeomorph.univBall (0 : V) ρ).symm y) = _
    simp [S]
  have htgt : K.target = Metric.ball 0 ρ := OpenPartialHomeomorph.univBall_target 0 hρ0
  have hsrc : K.source = univ := by
    simp [K]
  -- the norm of the image
  have hnorm : ∀ w : V, ‖K w‖ ≤ 1 ↔ ‖w‖ ≤ 1 := by
    intro w
    have hcw : ‖c⁻¹ • w‖ = c⁻¹ * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc)]
    have hs : 0 < 1 + (c⁻¹ * ‖w‖) ^ 2 := by positivity
    have hKn : ‖K w‖ = ρ * (c⁻¹ * ‖w‖) / √(1 + (c⁻¹ * ‖w‖) ^ 2) := by
      rw [hKapp, univBall_zero_apply hρ0, norm_smul, hcw, Real.norm_eq_abs,
        abs_of_pos (mul_pos hρ0 (inv_pos.2 (Real.sqrt_pos.2 hs)))]
      ring
    have hw := norm_nonneg w
    rw [hKn, div_le_one (Real.sqrt_pos.2 hs), Real.le_sqrt (by positivity) hs.le]
    have e1 : (ρ * (c⁻¹ * ‖w‖)) ^ 2 = ρ ^ 2 * ‖w‖ ^ 2 / c ^ 2 := by
      field_simp
    have e2 : 1 + (c⁻¹ * ‖w‖) ^ 2 = (c ^ 2 + ‖w‖ ^ 2) / c ^ 2 := by
      field_simp
    rw [e1, e2, div_le_div_iff_of_pos_right (by positivity), hcsq]
    constructor
    · intro h
      have h2 : (ρ ^ 2 - 1) * ‖w‖ ^ 2 ≤ (ρ ^ 2 - 1) * 1 := by linarith
      exact (pow_le_one_iff_of_nonneg hw two_ne_zero).1 (le_of_mul_le_mul_left h2 hc2)
    · intro h
      have h2 : (ρ ^ 2 - 1) * ‖w‖ ^ 2 ≤ (ρ ^ 2 - 1) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hw h) hc2.le
      linarith
  refine ⟨K, hsrc, htgt, ?_, ?_, ?_, ρ * c⁻¹, mul_pos hρ0 (inv_pos.2 hc), ?_⟩
  · exact OpenPartialHomeomorph.contDiff_univBall.comp (contDiff_const_smul c⁻¹)
  · have h : ContDiffOn ℝ ∞ (fun y : V => c • (OpenPartialHomeomorph.univBall (0 : V) ρ).symm y)
        (Metric.ball 0 ρ) :=
      (contDiff_const_smul c).comp_contDiffOn OpenPartialHomeomorph.contDiffOn_univBall_symm
    exact h.congr fun y _ => hKsymm y
  · ext y
    simp only [mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hnorm w).2 hw
    · intro hy
      have hyt : y ∈ K.target := by
        rw [htgt, Metric.mem_ball, dist_zero_right]
        exact hy.trans_lt hρ
      refine ⟨K.symm y, ?_, K.right_inv hyt⟩
      rw [← hnorm, K.right_inv hyt]
      exact hy
  · have h1 : HasFDerivAt (fun w : V => c⁻¹ • w) (c⁻¹ • ContinuousLinearMap.id ℝ V) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) (0 : V)).const_smul c⁻¹
    have h2 : HasFDerivAt (OpenPartialHomeomorph.univBall (0 : V) ρ)
        (ρ • ContinuousLinearMap.id ℝ V) (c⁻¹ • (0 : V)) := by
      rw [smul_zero]
      exact hasFDerivAt_univBall_zero hρ0
    have h3 := h2.comp (0 : V) h1
    refine h3.congr_fderiv ?_
    ext v
    simp [smul_smul, mul_comm]

end Radial

/-! ### Maps of `ℝ³` over a diffeomorphism of the plane onto an open subset -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- A map of `ℝ³` over a map of the plane is smooth at the points over which its data are. -/
theorem contDiffAt_fibreShift {k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {α : EuclideanSpace ℝ (Fin 2) → ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hk : ContDiffAt ℝ ∞ k !₂[q 0, q 1]) (hα : ContDiffAt ℝ ∞ α !₂[q 0, q 1]) (β : ℝ) :
    ContDiffAt ℝ ∞ (fibreShift k α β) q := by
  have hk' := contDiffAt_euclidean.1 (hk.comp q contDiff_vertical.contDiffAt)
  have h2 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => q 2) q :=
    contDiffAt_euclidean.1 contDiffAt_id 2
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · simpa [fibreShift] using hk' 0
  · simpa [fibreShift] using hk' 1
  · simpa [fibreShift] using (hα.comp q contDiff_vertical.contDiffAt).add (contDiffAt_const.mul h2)

/-- The map of `ℝ³` over a map `k` of the plane whose differential at the origin is a homothety
of positive ratio preserves the orientation at the origin. -/
theorem preservesAt_fibreShift_zero {k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} (hr : 0 < r)
    (hk : HasFDerivAt k (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fibreShift k (fun _ => 0) 1) 0 := by
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    planeLift ∘L (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ∘L planeCoordinates +
      heightLift ∘L (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  have hfun : fibreShift k (fun _ => 0) 1 = fun q : EuclideanSpace ℝ (Fin 3) =>
      planeLift (k (planeCoordinates q)) +
        heightLift ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q) := by
    funext q
    ext i
    fin_cases i <;>
      simp [fibreShift, planeLift, heightLift, planeCoordinates_apply,
        ContinuousLinearMap.toSpanSingleton_apply]
  have hk0 : HasFDerivAt k (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (planeCoordinates (0 : EuclideanSpace ℝ (Fin 3))) := by
    rw [map_zero]
    exact hk
  have hD : HasFDerivAt (fibreShift k (fun _ => 0) 1) D 0 := by
    rw [hfun]
    exact (planeLift.hasFDerivAt.comp _ (hk0.comp _ planeCoordinates.hasFDerivAt)).add
      (heightLift.hasFDerivAt.comp _ (ContinuousLinearMap.hasFDerivAt _))
  refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl (D := D) ?_ ?_
  · rw [mfderiv_eq_fderiv, hD.fderiv]
  · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simpa [LinearMap.toMatrix_apply, D, planeLift, heightLift, planeCoordinates_apply]
      using hr.ne'

section Chart

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- **Restriction of a fibre chart.**  Let `ψ` be a fibre chart over the chart `e` of the base
and let `K` be a diffeomorphism of the plane onto an open subset `U`, whose differential at the
origin is a homothety of positive ratio.  Then `(x, y, z) ↦ ψ (K (x, y), z)` is a fibre chart
over the chart `K⁻¹ ∘ e` of the base, whose domain is the part of the domain of `e` over `U`. -/
theorem IsFibreChart.comp_fibreShift_openPartialHomeomorph (h : IsFibreChart o p e ψ)
    (K : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (hsrc : K.source = univ) (hK : ContDiff ℝ ∞ K) (hK' : ContDiffOn ℝ ∞ K.symm K.target)
    {r : ℝ} (hr : 0 < r)
    (hder : HasFDerivAt K (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0) :
    IsFibreChart o p (e.trans K.symm) fun q => ψ (fibreShift K (fun _ => 0) 1 q) := by
  have : FiniteDimensional ℝ E := h.finiteDimensional
  have hleft : ∀ z, K.symm (K z) = z := fun z => K.left_inv (by rw [hsrc]; exact mem_univ z)
  have hinv : ∀ q, fibreShift K.symm (fun z => -(fun _ => (0 : ℝ)) (K.symm z) / 1) 1⁻¹
      (fibreShift K (fun _ => 0) 1 q) = q :=
    fibreShift_leftInverse (α := fun _ => 0) hleft one_ne_zero
  have hΘ : ContDiff ℝ ∞ (fibreShift K (fun _ => 0) 1) := contDiff_fibreShift hK contDiff_const 1
  -- the map of `ℝ³` preserves the orientation
  have hpres : ∀ q, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) (fibreShift K (fun _ => 0) 1) q := by
    intro q
    refine (preservesAt_fibreShift_zero hr hder).of_isPreconnected isPreconnected_univ
      (fun x _ => (hΘ.of_le (by simp)).contMDiff.contMDiffAt) (fun x _ => ?_) (mem_univ _)
      (mem_univ q)
    have hx : (!₂[fibreShift K (fun _ => 0) 1 x 0, fibreShift K (fun _ => 0) 1 x 1] :
        EuclideanSpace ℝ (Fin 2)) ∈ K.target := by
      rw [shadow_fibreShift]
      exact K.map_source (by rw [hsrc]; exact mem_univ _)
    have hsm : ContDiffAt ℝ ∞ (fibreShift K.symm (fun z => -(fun _ => (0 : ℝ)) (K.symm z) / 1) 1⁻¹)
        (fibreShift K (fun _ => 0) 1 x) :=
      contDiffAt_fibreShift (hK'.contDiffAt (K.open_target.mem_nhds hx)) contDiffAt_const 1⁻¹
    exact Manifold.bijective_mfderiv_of_leftInverse
      (hΘ.contMDiff.mdifferentiableAt (by simp))
      (hsm.contMDiffAt.mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall hinv) rfl
  refine
    { target_eq := by simp [h.target_eq, hsrc]
      contMDiff := h.contMDiff.comp hΘ.contMDiff
      preserves := fun q => Manifold.Orientation.PreservesAt.comp (h.preserves _) (hpres q)
        (h.contMDiff.mdifferentiableAt (by simp)) (hΘ.contMDiff.mdifferentiableAt (by simp))
      injective := h.injective.comp (Function.LeftInverse.injective hinv)
      isInteriorPoint := fun q => h.isInteriorPoint _
      proj := fun q => ?_
      mem_range := fun x hx hpx => ?_ }
  · rw [h.proj, shadow_fibreShift]
    simp
  · obtain ⟨q, rfl⟩ := h.mem_range x hx hpx.1
    have hq : (!₂[q 0, q 1] : EuclideanSpace ℝ (Fin 2)) ∈ K.target := by
      have h2 : e (p (ψ q)) ∈ K.target := hpx.2
      rwa [h.proj, e.right_inv (by rw [h.target_eq]; exact mem_univ _)] at h2
    refine ⟨fibreShift K.symm (fun _ => 0) 1 q, congrArg ψ ?_⟩
    ext i
    fin_cases i <;> simp [fibreShift, vec_eta, K.right_inv hq]

/-- **Shrinking a fibre chart to a round disc.**  Let `ψ` be a fibre chart over the chart `e` of
the base and let `ρ > 1`.  Then the part of the manifold over the open disc of radius `ρ` of the
coordinates `e` is the image of a fibre chart, over a chart `e₁` of the base whose domain is this
disc and in which the closed unit disc is the closed unit disc of `e`. -/
theorem IsFibreChart.exists_shrink (hψ : IsFibreChart o p e ψ) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ e₁ ψ₁, IsFibreChart o p e₁ ψ₁ ∧ e₁.source = e.symm '' Metric.ball 0 ρ ∧
      e₁.symm '' Metric.closedBall 0 1 = e.symm '' Metric.closedBall 0 1 := by
  obtain ⟨K, hsrc, htgt, hK, hK', himg, r, hr, hder⟩ :=
    exists_ballChart (V := EuclideanSpace ℝ (Fin 2)) hρ
  refine ⟨e.trans K.symm, _,
    hψ.comp_fibreShift_openPartialHomeomorph K hsrc hK (htgt ▸ hK') hr hder, ?_, ?_⟩
  · ext x
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, htgt]
    constructor
    · rintro ⟨hx, hxb⟩
      exact ⟨e x, hxb, e.left_inv hx⟩
    · rintro ⟨w, hw, rfl⟩
      have hwt : w ∈ e.target := by
        rw [hψ.target_eq]
        exact mem_univ w
      refine ⟨e.map_target hwt, ?_⟩
      rw [mem_preimage, e.right_inv hwt]
      exact hw
  · have hfun : ((e.trans K.symm).symm : EuclideanSpace ℝ (Fin 2) → F) = e.symm ∘ K := by
      funext w
      simp
    rw [hfun, image_comp, himg]

omit [TopologicalSpace M] in
/-- A family which moves only over a disc of a chart of the base moves only over a disc of any
chart of the base in which this disc is a round disc. -/
theorem IsLocalFamily.of_symm_image_eq {e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {r r₁ : ℝ} {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M} (h : IsLocalFamily p e r G)
    (he : e₁.symm '' Metric.closedBall 0 r₁ = e.symm '' Metric.closedBall 0 r) :
    IsLocalFamily p e₁ r₁ G := by
  unfold IsLocalFamily
  rw [he]
  exact h

end Chart

end Skein.Fibred
