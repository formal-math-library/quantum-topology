/-
A fibre chart in which a band is a sloped strip.
-/
import Canon.Lemmas.Skein.Fibred.StandardChart
import Canon.Lemmas.Skein.SignedHeight.Transition
import Canon.Lemmas.Skein.MarkedReidemeister.Unique

/-!
# Band charts

Let `p : M → F` be a fibred map from an oriented three-manifold and let `g` be a smooth map of the
plane of the parameters `(s, r)` into `M`, a band, whose shadow is immersed at the point
`(s₀, 0)`.  This file constructs fibre charts `ψ` in which the band is a sloped strip near this
point: `g (s₀ + a t, a r) = ψ (t, r, t)` for `|t| < 2` and `|r| < 2`, for a scale `a > 0` which
can be taken arbitrarily small.  In such a chart the shadow of the band is the coordinate square
and the height of the core `r = 0` is the first coordinate, so that plane curves drawn in the
chart over the core lift to curves in `M` without any computation.

Nothing is moved: a fibre chart at the point is composed with a map
`(x, y, z) ↦ (k (a x, a y), α (x, y) ± z)` of `ℝ³`, where `k` is a diffeomorphism of the plane
which agrees near the origin with the shadow of the band read in the chart, and where the
translation `α` of the vertical lines puts the band at the height of its first parameter.

## Main results

* `Skein.Fibred.exists_diffeomorph_eq_of_norm_le`: a local diffeomorphism at the origin of a
  finite-dimensional space agrees near the origin with a diffeomorphism of the space.
* `Skein.Fibred.IsFibreChart.exists_bandChart`: the band charts of a band with immersed shadow,
  with their scales, their sizes in the base and the shadow of the core in them.
* `Skein.FramedKink.exists_bandChart`: the band chart of a family of bands realising a marked
  diagram at a parameter which is not a vertex: over the square of the chart the cores consist
  of one arc only.
-/

open scoped Manifold ContDiff Topology

open Set Diagram Reidemeister

noncomputable section

namespace Skein.Fibred

/-! ### Extending germs of maps -/

/-- A map which is smooth on an open set containing the origin agrees on a closed ball about the
origin, inside the open set, with a smooth map of the whole space. -/
theorem exists_contDiff_eq_of_norm_le {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [HasContDiffBump X] [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → V} {U : Set X}
    (hU : IsOpen U) (h0 : (0 : X) ∈ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ (g : X → V) (r : ℝ), 0 < r ∧ ContDiff ℝ ∞ g ∧ ∀ x, ‖x‖ ≤ r → x ∈ U ∧ g x = f x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
  let χ : ContDiffBump (0 : X) := ⟨ε / 3, 2 * (ε / 3), by positivity, by linarith⟩
  have hsub : ∀ x : X, ‖x‖ ≤ 2 * (ε / 3) → x ∈ U := fun x hx =>
    hball (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  refine ⟨fun x => χ x • f x, ε / 3, by positivity, contDiff_iff_contDiffAt.2 fun x => ?_,
    fun x hx => ⟨hsub x (by linarith), ?_⟩⟩
  · by_cases hx : x ∈ U
    · exact χ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · have hxs : x ∉ tsupport χ := by
        rw [χ.tsupport_eq, Metric.mem_closedBall, dist_zero_right]
        exact fun h => hx (hsub x h)
      have h0 : (fun x => χ x • f x) =ᶠ[𝓝 x] fun _ => (0 : V) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxs] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · have h1 : χ x = 1 := χ.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx)
    simp [h1]

/-- **A local diffeomorphism is a diffeomorphism near a point.**  A map of a finite-dimensional
space which is smooth on an open set containing the origin, with injective differential at the
origin, agrees on a closed ball about the origin, inside the open set, with a diffeomorphism of
the whole space. -/
theorem exists_diffeomorph_eq_of_norm_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {f : X → X} {U : Set X} (hU : IsOpen U) (h0 : (0 : X) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hd : Function.Injective (fderiv ℝ f 0)) :
    ∃ (k k' : X → X) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ k ∧ ContDiff ℝ ∞ k' ∧ (∀ z, k' (k z) = z) ∧
      (∀ w, k (k' w) = w) ∧ ∀ z, ‖z‖ ≤ δ → z ∈ U ∧ k z = f z := by
  obtain ⟨g, r, hr, hg, hgf⟩ := exists_contDiff_eq_of_norm_le hU h0 hf
  -- the differential at the origin
  have hev : g =ᶠ[𝓝 0] f := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : X) hr] with x hx
    exact (hgf x (by simpa using hx)).2
  have hdg : Function.Injective (fderiv ℝ g 0) := by
    rw [hev.fderiv_eq]
    exact hd
  let Λ : X ≃L[ℝ] X :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ g 0 : X →ₗ[ℝ] X) hdg).toContinuousLinearEquiv
  have hΛ : ∀ x, Λ x = fderiv ℝ g 0 x := fun x => rfl
  -- the map normalised at the origin
  have hN : ContDiff ℝ ∞ fun z => Λ.symm (g z - g 0) :=
    Λ.symm.contDiff.comp (hg.sub contDiff_const)
  have hN0 : (fun z => Λ.symm (g z - g 0)) 0 = 0 := by simp
  have hNd : fderiv ℝ (fun z => Λ.symm (g z - g 0)) 0 = ContinuousLinearMap.id ℝ X := by
    have h1 : HasFDerivAt (fun z => Λ.symm (g z - g 0))
        ((Λ.symm : X →L[ℝ] X).comp (fderiv ℝ g 0)) 0 :=
      (Λ.symm : X →L[ℝ] X).hasFDerivAt.comp 0
        ((hg.differentiable (by simp) 0).hasFDerivAt.sub_const (g 0))
    rw [h1.fderiv]
    ext x
    simp [← hΛ]
  obtain ⟨δ, hδ, ψ, -, -, hψ⟩ :=
    SmoothPerturbation.exists_diffeomorph_family_eq_near hN hN0 hNd
  refine ⟨fun z => g 0 + Λ ((ψ 1).symm z), fun w => ψ 1 (Λ.symm (w - g 0)), min δ r,
    lt_min hδ hr, contDiff_const.add (Λ.contDiff.comp (ψ 1).symm.contDiff),
    (ψ 1).contDiff.comp (Λ.symm.contDiff.comp (contDiff_id.sub contDiff_const)),
    fun z => by simp, fun w => by simp, fun z hz => ⟨(hgf z (hz.trans (min_le_right _ _))).1, ?_⟩⟩
  have h1 : ψ 1 (Λ.symm (g z - g 0)) = z :=
    hψ z (by rw [dist_zero_right]; exact hz.trans (min_le_left _ _))
  have h2 : (ψ 1).symm z = Λ.symm (g z - g 0) := by
    rw [← h1, Diffeomorph.symm_apply_apply, h1]
  show g 0 + Λ ((ψ 1).symm z) = f z
  rw [h2, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel,
    (hgf z (hz.trans (min_le_right _ _))).2]

/-! ### The band chart -/

/-- The norm of a point of the plane is at most the sum of the absolute values of its
coordinates. -/
theorem norm_vec_le (x y : ℝ) : ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ ≤ |x| + |y| := by
  have h : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) = !₂[x, 0] + !₂[0, y] := by
    ext i
    fin_cases i <;> simp
  rw [h]
  exact (norm_add_le _ _).trans_eq (by rw [norm_vec_zero_right, norm_vec_zero_left])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ₁ : EuclideanSpace ℝ (Fin 3) → M}

/-- **Band charts.**  Let `(e₁, ψ₁)` be a fibre chart and `g` a smooth band, a map of the plane
of the parameters into `M`, with `g (s₀, 0)` in the image of the chart, whose shadow is immersed
at `(s₀, 0)`: read in the chart, the horizontal parts of the two partial derivatives of `g` are
linearly independent.  Then there is `η > 0` such that for every neighbourhood `O` of the shadow
of `g (s₀, 0)`, every `R` and every `ε > 0` there are a scale `a` with `0 < a < ε` and a fibre
chart `(e, ψ)` in which the band is a sloped strip, `g (s₀ + a t, a r) = ψ (t, r, t)` for
`|t| < 2` and `|r| < 2`; the disc of radius `R` of the chart `e` lies in `O`; and the shadow of
the core `t ↦ g (t, 0)` at the parameters with `|t - s₀| < η` is the point `((t - s₀) / a, 0)` of
the chart `e`. -/
theorem IsFibreChart.exists_bandChart (h : IsFibreChart o p e₁ ψ₁) {g : ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) {s₀ : ℝ} (hs₀ : g (s₀, 0) ∈ range ψ₁)
    (htw : planeDet (shadowL (fderiv ℝ (fun y => fibreInv ψ₁ (g y)) (s₀, 0) (1, 0)))
        (shadowL (fderiv ℝ (fun y => fibreInv ψ₁ (g y)) (s₀, 0) (0, 1))) ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ O ∈ 𝓝 (p (g (s₀, 0))), ∀ R ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ a < ε ∧
      ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
        (ψ : EuclideanSpace ℝ (Fin 3) → M), IsFibreChart o p e ψ ∧
        (∀ t r, |t| < 2 → |r| < 2 → g (s₀ + a * t, a * r) = ψ !₂[t, r, t]) ∧
        (∀ v, ‖v‖ ≤ R → e.symm v ∈ O) ∧
        ∀ t, |t - s₀| < η → p (g (t, 0)) ∈ e.source ∧
          e (p (g (t, 0))) = !₂[(t - s₀) / a, 0] := by
  have : FiniteDimensional ℝ E := h.finiteDimensional
  -- the band read in the chart
  set β₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun y => fibreInv ψ₁ (g y) with hβ₁
  set ι : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun w => (s₀ + w 0, w 1) with hι
  have hιsm : ContDiff ℝ ∞ ι :=
    (contDiff_const.add (contDiff_euclidean.1 contDiff_id 0)).prodMk
      (contDiff_euclidean.1 contDiff_id 1)
  have hι0 : ι 0 = (s₀, 0) := by simp [hι]
  set U₀ : Set (EuclideanSpace ℝ (Fin 2)) := (fun w => g (ι w)) ⁻¹' range ψ₁ with hU₀
  have hU₀o : IsOpen U₀ := h.isOpen_range.preimage (hg.continuous.comp hιsm.continuous)
  have h0U : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U₀ := by
    show g (ι 0) ∈ range ψ₁
    rw [hι0]
    exact hs₀
  have hβat : ∀ w ∈ U₀, ContDiffAt ℝ ∞ β₁ (ι w) := fun w hw =>
    contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt_fibreInv hw).comp (ι w) (hg (ι w)))
  have hB : ContDiffOn ℝ ∞ (fun w => β₁ (ι w)) U₀ := fun w hw =>
    ((hβat w hw).comp w hιsm.contDiffAt).contDiffWithinAt
  set Hs : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w => shadowL (β₁ (ι w)) with hHs
  have hHsm : ContDiffOn ℝ ∞ Hs U₀ := shadowL.contDiff.comp_contDiffOn hB
  set ζ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => β₁ (ι w) 2 with hζ
  have hζsm : ContDiffOn ℝ ∞ ζ U₀ :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn hB
  -- the differential of the shadow of the band at the point
  have hinj : Function.Injective (fderiv ℝ Hs 0) := by
    set A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ β₁ (s₀, 0) with hA
    set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) with hL
    have hdι : HasFDerivAt ι L 0 := by
      have h1 : ι = fun w => ((s₀, 0) : ℝ × ℝ) + L w := by
        funext w
        simp [hι, hL]
      rw [h1]
      exact L.hasFDerivAt.const_add _
    have hdβ : HasFDerivAt β₁ A (ι 0) := by
      rw [hι0]
      have := hβat 0 h0U
      rw [hι0] at this
      exact (this.differentiableAt (by simp)).hasFDerivAt
    have hd : HasFDerivAt Hs (shadowL.comp (A.comp L)) 0 :=
      shadowL.hasFDerivAt.comp 0 (hdβ.comp 0 hdι)
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h1 : L w = w 0 • ((1 : ℝ), (0 : ℝ)) + w 1 • ((0 : ℝ), (1 : ℝ)) := by
      simp [hL]
    have h2 : w 0 • shadowL (A (1, 0)) + w 1 • shadowL (A (0, 1)) = 0 := by
      rw [← hw]
      show _ = shadowL (A (L w))
      rw [h1, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    obtain ⟨h3, h4⟩ := eq_zero_of_planeDet_ne_zero htw h2
    ext i
    fin_cases i
    · simpa using h3
    · simpa using h4
  obtain ⟨k, k', δ, hδ, hk, hk', hkk', hk'k, hkH⟩ :=
    exists_diffeomorph_eq_of_norm_le hU₀o h0U hHsm hinj
  obtain ⟨ζ', r₂, hr₂, hζ', hζζ'⟩ := exists_contDiff_eq_of_norm_le hU₀o h0U hζsm
  -- the shadow of the point
  have hsrc : ∀ w ∈ U₀, p (g (ι w)) ∈ e₁.source ∧ e₁ (p (g (ι w))) = Hs w := by
    intro w hw
    obtain ⟨q, hq⟩ := hw
    have hq' : ψ₁ q = g (ι w) := hq
    exact ⟨by rw [← hq']; exact h.proj_mem_source q, h.chart_proj_fibreInv ⟨q, hq'⟩⟩
  refine ⟨δ, hδ, fun O hO R ε hε => ?_⟩
  -- the scale
  have hφ : Continuous fun w => e₁.symm (k w) := h.continuous_symm.comp hk.continuous
  have hφ0 : e₁.symm (k 0) = p (g (s₀, 0)) := by
    have h1 := hsrc 0 h0U
    rw [hι0] at h1
    rw [(hkH 0 (by simpa using hδ.le)).2, ← h1.2, e₁.left_inv h1.1]
  have hpre : (fun w => e₁.symm (k w)) ⁻¹' O ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) :=
    hφ.continuousAt.preimage_mem_nhds (by rw [hφ0]; exact hO)
  obtain ⟨ρ, hρ, hρO⟩ := Metric.mem_nhds_iff.1 hpre
  set a : ℝ := min (min (min (δ / 4) (r₂ / 4)) (ρ / (2 * (|R| + 1)))) (ε / 2) with ha
  have ha0 : 0 < a :=
    lt_min (lt_min (lt_min (by positivity) (by positivity)) (by positivity)) (by positivity)
  have haε : a < ε := (min_le_right _ _).trans_lt (by linarith)
  have haδ : 4 * a ≤ δ := by
    have : a ≤ δ / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
    linarith
  have har : 4 * a ≤ r₂ := by
    have : a ≤ r₂ / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
    linarith
  have haρ : a * (|R| + 1) < ρ := by
    have h1 : a ≤ ρ / (2 * (|R| + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : 0 < |R| + 1 := by positivity
    calc a * (|R| + 1) ≤ ρ / (2 * (|R| + 1)) * (|R| + 1) := by gcongr
      _ = ρ / 2 := by field_simp
      _ < ρ := by linarith
  -- the maps of the plane
  set ka : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w => k (a • w) with hka
  set ka' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v => a⁻¹ • k' v
    with hka'
  have hkasm : ContDiff ℝ ∞ ka := hk.comp (contDiff_id.const_smul a)
  have hka'sm : ContDiff ℝ ∞ ka' := hk'.const_smul a⁻¹
  have hkk'a : ∀ z, ka' (ka z) = z := fun z => by
    show a⁻¹ • k' (k (a • z)) = z
    rw [hkk', smul_smul, inv_mul_cancel₀ ha0.ne', one_smul]
  have hk'ka : ∀ w, ka (ka' w) = w := fun w => by
    show k (a • a⁻¹ • k' w) = w
    rw [smul_smul, mul_inv_cancel₀ ha0.ne', one_smul, hk'k]
  -- the differential of the map of the plane at the origin
  set Bk : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fderiv ℝ ka 0 with hBk
  have hBkd : HasFDerivAt ka Bk 0 := (hkasm.differentiable (by simp) 0).hasFDerivAt
  have hdet : Bk.det ≠ 0 := by
    have h1 : DifferentiableAt ℝ ka' (ka 0) := hka'sm.differentiable (by simp) _
    have h2 : DifferentiableAt ℝ ka 0 := hkasm.differentiable (by simp) 0
    have h3 : ka' ∘ ka = id := funext hkk'a
    have h4 := fderiv_comp 0 h1 h2
    rw [h3, fderiv_id] at h4
    have h5 := congrArg ContinuousLinearMap.det h4
    rw [show (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).det = 1 from
      LinearMap.det_id] at h5
    intro h0
    have h6 : (fderiv ℝ ka' (ka 0)).det * Bk.det = 1 := by
      rw [h5]
      exact (LinearMap.det_comp _ _).symm
    rw [h0, mul_zero] at h6
    exact zero_ne_one h6
  set β : ℝ := Real.sign Bk.det with hβ
  have hβ0 : β ≠ 0 := by
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · rw [hβ, Real.sign_of_neg hneg]; norm_num
    · rw [hβ, Real.sign_of_pos hpos]; norm_num
  have hβpos : 0 < Bk.det * β := by
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · rw [hβ, Real.sign_of_neg hneg]; linarith
    · rw [hβ, Real.sign_of_pos hpos]; linarith
  set α : EuclideanSpace ℝ (Fin 2) → ℝ := fun w => ζ' (a • w) - β * w 0 with hα
  have hαsm : ContDiff ℝ ∞ α :=
    (hζ'.comp (contDiff_id.const_smul a)).sub
      (contDiff_const.mul (contDiff_euclidean.1 contDiff_id 0))
  -- the orientation
  have hpres : (Manifold.Orientation.euclidean 3).Preserves o
      fun q => ψ₁ (fibreShift ka α β q) := by
    set T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fibreShift ka α β with hT
    have hTeq : T = fun q => planeLift (ka (shadowL q)) + heightLift (α (shadowL q) + β * q 2) := by
      funext q
      rw [← SignedHeight.planeLift_shadowL_add_heightLift (T q)]
      congr 2
      exact shadow_fibreShift ka α β q
    set Lα : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fderiv ℝ α 0 with hLα
    set A' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      planeLift.comp (Bk.comp shadowL) + heightLift.comp (Lα.comp shadowL +
        β • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) with hA'
    have hTd : HasFDerivAt T A' 0 := by
      rw [hTeq]
      have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => ka (shadowL q))
          (Bk.comp shadowL) 0 := by
        have : HasFDerivAt ka Bk (shadowL 0) := by rw [map_zero]; exact hBkd
        exact this.comp 0 shadowL.hasFDerivAt
      have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => α (shadowL q))
          (Lα.comp shadowL) 0 := by
        have : HasFDerivAt α Lα (shadowL 0) := by
          rw [map_zero]
          exact (hαsm.differentiable (by simp) 0).hasFDerivAt
        exact this.comp 0 shadowL.hasFDerivAt
      have h3 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => β * q 2)
          (β • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 :=
        ((EuclideanSpace.proj (2 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).const_mul β
      exact (planeLift.hasFDerivAt.comp 0 h1).add (heightLift.hasFDerivAt.comp 0 (h2.add h3))
    have hA'u : ∀ u, A' u =
        planeLift (Bk (shadowL u)) + heightLift (Lα (shadowL u) + β * u 2) := fun u => rfl
    have hdetT : 0 < (fderiv ℝ T 0).det := by
      rw [hTd.fderiv]
      have h1 : A'.det = Bk.det * A' (heightLift 1) 2 :=
        SignedHeight.det_eq_det_mul_of_shadowL_comp A' Bk fun u => by
          rw [hA'u, SignedHeight.shadowL_planeLift_add_heightLift]
      have h2 : A' (heightLift 1) 2 = β := by
        have h3 : (heightLift (1 : ℝ)) 2 = 1 := by
          have := SignedHeight.planeLift_add_heightLift_apply_two 0 1
          rwa [map_zero, zero_add] at this
        have h4 : shadowL (heightLift (1 : ℝ)) = 0 := by
          have := SignedHeight.shadowL_planeLift_add_heightLift 0 1
          rwa [map_zero, zero_add] at this
        rw [hA'u, SignedHeight.planeLift_add_heightLift_apply_two, h3, h4, map_zero, zero_add,
          mul_one]
      rw [h1, h2]
      exact hβpos
    have hTpres : (Manifold.Orientation.euclidean 3).PreservesAt
        (Manifold.Orientation.euclidean 3) T 0 :=
      Manifold.Orientation.preservesAt_ofModel_of_det_pos
        (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) hdetT
    have h0 : (Manifold.Orientation.euclidean 3).PreservesAt o (ψ₁ ∘ T) 0 :=
      Manifold.Orientation.PreservesAt.comp (h.preserves (T 0)) hTpres
        (h.contMDiff.mdifferentiable (by simp) (T 0)) hTd.differentiableAt.mdifferentiableAt
    have hloc : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ (ψ₁ ∘ T) q :=
      fun q => (isLocalDiffeomorph_fibreShift hkasm hka'sm hkk'a hk'ka hαsm hβ0 q).comp I M
        (h.isLocalDiffeomorph _)
    exact fun q => h0.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun x _ => hloc x) (mem_univ _) (mem_univ q)
  have hfc := h.comp_fibreShift hkasm hka'sm hkk'a hk'ka hαsm hβ0 hpres
  refine ⟨a, ha0, haε, _, _, hfc, fun t r ht hr => ?_, fun v hv => ?_, fun t ht => ?_⟩
  · -- the normal form of the band
    set w : EuclideanSpace ℝ (Fin 2) := a • !₂[t, r] with hw
    have hwn : ‖w‖ ≤ 4 * a := by
      rw [hw, norm_smul, Real.norm_of_nonneg ha0.le, mul_comm]
      have := norm_vec_le t r
      nlinarith
    have hwU := hkH w (hwn.trans haδ)
    have hιw : ι w = (s₀ + a * t, a * r) := by
      simp [hι, hw]
    have hrange : g (ι w) ∈ range ψ₁ := hwU.1
    have hfs : fibreShift ka α β !₂[t, r, t] = β₁ (ι w) := by
      have h1 : ka !₂[t, r] = shadowL (β₁ (ι w)) := hwU.2
      have h2 : ζ' w = β₁ (ι w) 2 := (hζζ' w (hwn.trans har)).2
      ext i
      fin_cases i
      · simp [fibreShift, h1]
      · simp [fibreShift, h1]
      · simp [fibreShift, hα, ← hw, h2]
    show g (s₀ + a * t, a * r) = ψ₁ (fibreShift ka α β !₂[t, r, t])
    rw [hfs, ← hιw]
    exact (h.apply_fibreInv hrange).symm
  · -- the chart is small
    show e₁.symm (k (a • v)) ∈ O
    refine hρO ?_
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ha0.le]
    have : ‖v‖ ≤ |R| := hv.trans (le_abs_self R)
    nlinarith
  · -- the shadow of the core is straight
    set w : EuclideanSpace ℝ (Fin 2) := !₂[t - s₀, 0] with hw
    have hwn : ‖w‖ ≤ δ := by
      rw [hw, norm_vec_zero_right]
      exact ht.le
    have hwU := hkH w hwn
    have hιw : ι w = (t, 0) := by
      simp [hι, hw]
    have h1 := hsrc w hwU.1
    rw [hιw] at h1
    refine ⟨by simpa using h1.1, ?_⟩
    show a⁻¹ • k' (e₁ (p (g (t, 0)))) = !₂[(t - s₀) / a, 0]
    rw [h1.2, ← hwU.2, hkk', hw]
    ext i
    fin_cases i
    · simp [div_eq_inv_mul]
    · simp

end Skein.Fibred

namespace Skein.FramedKink

open Diagram.MarkedDiagram

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H' F] [IsManifold J ∞ F] {n : ℕ}

/-- **The band chart at a parameter which is not a vertex.**  Let `b` be a family of bands
realising the marked diagram `D` and let `s₀` be a parameter of the `i`-th curve of `D` whose
point is not a vertex.  Then inside every open set `U` of the surface containing the point, and
with a scale `a` below any given bound `δ`, there is a fibre chart `ψ` in which the `i`-th band
is the sloped strip, `b i (s₀ + a t, a r) = ψ (t, τ r, t)` for `|t| < 2` and `|r| < 2`, whose
square `|x| < 2`, `|y| < 2` lies over `U`, and over whose square the cores of the bands consist
of the arc `|s - s₀| < 2 a` of the `i`-th core only. -/
theorem exists_bandChart (hE : Module.finrank ℝ E = 3) (hE' : Module.finrank ℝ E' = 2)
    (o : Manifold.Orientation I M) {p : M → F} {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p s) {D : MarkedDiagram J F n}
    {b : Fin n → ℝ × ℝ → M} (hb : IsRealizationBand D o p b) (i : Fin n) {s₀ : ℝ}
    (hs₀ : ∀ j t, D j t = D i s₀ → SameParam j i t s₀) {U : Set F} (hU : IsOpen U)
    (hsU : D i s₀ ∈ U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → M) (a τ : ℝ),
      Fibred.IsFibreChart o p e ψ ∧ 0 < a ∧ a < δ ∧ (τ = 1 ∨ τ = -1) ∧
      (∀ t r, |t| < 2 → |r| < 2 → b i (s₀ + a * t, a * r) = ψ !₂[t, τ * r, t]) ∧
      (∀ q, |q 0| < 2 → |q 1| < 2 → p (ψ q) ∈ U) ∧
      ∀ j s q, |q 0| < 2 → |q 1| < 2 → p (b j (s, 0)) = p (ψ q) →
        j = i ∧ ∃ m : ℤ, |s - s₀ - m * (2 * Real.pi)| < 2 * a := by
  have hp : Fibred.IsFibred o p := Fibred.isFibred_of_isIBundleWithZeroSection hE hE' hps o
  have hcore : ∀ j t, p (b j (t, 0)) = D j t := hb.2.1
  have hint : I.IsInteriorPoint (b i (s₀, 0)) := hb.1.2.2.2.2 i s₀ 0 (by simp)
  obtain ⟨e₁, ψ₁, h₁, hx₁⟩ := hp _ hint
  have hr₁ : b i (s₀, 0) ∈ range ψ₁ := h₁.mem_range _ hint hx₁
  have htw : planeDet
      (shadowL (fderiv ℝ (fun y => Fibred.fibreInv ψ₁ (b i y)) (s₀, 0) (1, 0)))
      (shadowL (fderiv ℝ (fun y => Fibred.fibreInv ψ₁ (b i y)) (s₀, 0) (0, 1))) ≠ 0 := by
    rw [← h₁.twistDet_eq hb.1.1 i hr₁]
    exact twistDet_ne_zero_of_isRealizationBand hps.isSectioned hb h₁ i
      (by rw [← hcore]; exact hx₁)
  obtain ⟨η, hη, hchart⟩ := h₁.exists_bandChart (hb.1.1 i) hr₁ htw
  -- the points of the curves at the other parameters stay away from the point
  set K : Set (Fin n × ℝ) := {x | x.2 ∈ Icc (s₀ - Real.pi) (s₀ + Real.pi) ∧
    ¬ (x.1 = i ∧ |x.2 - s₀| < η)} with hK
  have hKc : IsCompact K := by
    have h1 : IsCompact ((univ : Set (Fin n)) ×ˢ Icc (s₀ - Real.pi) (s₀ + Real.pi)) :=
      isCompact_univ.prod isCompact_Icc
    have h2 : IsClosed {x : Fin n × ℝ | ¬ (x.1 = i ∧ |x.2 - s₀| < η)} := by
      have h3 : IsOpen {x : Fin n × ℝ | x.1 = i ∧ |x.2 - s₀| < η} :=
        ((isOpen_discrete {i}).preimage continuous_fst).inter
          (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const))
            continuous_const)
      exact h3.isClosed_compl
    have h4 : K = ((univ : Set (Fin n)) ×ˢ Icc (s₀ - Real.pi) (s₀ + Real.pi)) ∩
        {x : Fin n × ℝ | ¬ (x.1 = i ∧ |x.2 - s₀| < η)} := by
      ext x
      simp [hK]
    rw [h4]
    exact h1.inter_right h2
  have hDc : Continuous fun x : Fin n × ℝ => D x.1 x.2 :=
    continuous_prod_of_discrete_left.2 fun j => (D.contMDiff j).continuous
  have hDK : IsClosed ((fun x : Fin n × ℝ => D x.1 x.2) '' K) := (hKc.image hDc).isClosed
  have hnot : D i s₀ ∉ (fun x : Fin n × ℝ => D x.1 x.2) '' K := by
    rintro ⟨⟨j, t⟩, ⟨ht, hjt⟩, hD⟩
    obtain ⟨rfl, k, hk⟩ := hs₀ j t hD
    have hk0 : k = 0 := by
      have h1 : |t - s₀| ≤ Real.pi := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at h1
      have h2 : |(k : ℝ)| < 1 := by
        by_contra h3
        have h4 : (1 : ℝ) ≤ |(k : ℝ)| := not_lt.1 h3
        nlinarith [Real.pi_pos]
      have h5 : |k| < 1 := by exact_mod_cast h2
      exact Int.abs_lt_one_iff.1 h5
    refine hjt ⟨rfl, ?_⟩
    show |t - s₀| < η
    rw [hk, hk0, Int.cast_zero, zero_mul, abs_zero]
    exact hη
  have hO : ((fun x : Fin n × ℝ => D x.1 x.2) '' K)ᶜ ∩ U ∈ 𝓝 (p (b i (s₀, 0))) := by
    rw [hcore]
    exact Filter.inter_mem (hDK.isOpen_compl.mem_nhds hnot) (hU.mem_nhds hsU)
  obtain ⟨a, ha0, haδ, e, ψ, hfc, hband, hsmall, harc⟩ := hchart _ hO 4 δ hδ
  have hsq : ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| < 2 → |q 1| < 2 →
      p (ψ q) ∈ ((fun x : Fin n × ℝ => D x.1 x.2) '' K)ᶜ ∩ U := by
    intro q h0 h1
    rw [hfc.proj q]
    exact hsmall _ ((Fibred.norm_vec_le _ _).trans (by linarith))
  refine ⟨e, ψ, a, 1, hfc, ha0, haδ, Or.inl rfl, fun t r ht hr => ?_,
    fun q h0 h1 => (hsq q h0 h1).2, fun j s' q h0 h1 hq => ?_⟩
  · rw [one_mul]
    exact hband t r ht hr
  · -- the parameter modulo the period
    set m : ℤ := ⌊(s' - s₀ + Real.pi) / (2 * Real.pi)⌋ with hm
    set t : ℝ := s' - m * (2 * Real.pi) with ht
    have h2π : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have hm1 : (m : ℝ) * (2 * Real.pi) ≤ s' - s₀ + Real.pi := by
      have := Int.floor_le ((s' - s₀ + Real.pi) / (2 * Real.pi))
      rwa [le_div_iff₀ h2π] at this
    have hm2 : s' - s₀ + Real.pi < ((m : ℝ) + 1) * (2 * Real.pi) := by
      have := Int.lt_floor_add_one ((s' - s₀ + Real.pi) / (2 * Real.pi))
      rwa [div_lt_iff₀ h2π] at this
    have htI : t ∈ Icc (s₀ - Real.pi) (s₀ + Real.pi) := by
      constructor
      · rw [ht]; linarith
      · rw [ht]; linarith
    have hDt : D j t = D j s' := (D.periodic j).sub_int_mul_eq m
    have hDs : D j s' = p (ψ q) := by rw [← hcore, hq]
    have hnK : (j, t) ∉ K := fun hK' =>
      (hsq q h0 h1).1 ⟨(j, t), hK', by rw [← hDs, ← hDt]⟩
    have hji : j = i ∧ |t - s₀| < η := by
      by_contra hc
      exact hnK ⟨htI, hc⟩
    obtain ⟨rfl, htη⟩ := hji
    refine ⟨rfl, m, ?_⟩
    -- the shadow of the core in the chart
    obtain ⟨-, h4⟩ := harc t htη
    have h5 : p (b j (t, 0)) = e.symm !₂[q 0, q 1] := by
      rw [hcore, hDt, hDs, hfc.proj q]
    have h6 : e (p (b j (t, 0))) = !₂[q 0, q 1] := by
      rw [h5, e.right_inv (by rw [hfc.target_eq]; exact mem_univ _)]
    have h7 : (t - s₀) / a = q 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (h4.symm.trans h6)
      simpa using this
    have h8 : s' - s₀ - m * (2 * Real.pi) = a * q 0 := by
      rw [← h7]
      field_simp
      rw [ht]
      ring
    rw [h8, abs_mul, abs_of_pos ha0, mul_comm]
    exact mul_lt_mul_of_pos_right h0 ha0

end Skein.FramedKink
