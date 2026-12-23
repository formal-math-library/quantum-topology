import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Blend
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.Skeleton
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Regions
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension

/-!
# The branches into a saddle of index one as one line

The linear chart at a saddle of index one extends along the flow to coordinates near the whole of
its two branches: the first axis goes onto the branches, the flow multiplies its coordinate by
`exp (-t)`, and the coordinates are positive all along it.

## Main definitions

* `IsSaddleChart`: a positive linear chart at a saddle, with a box in its target;
* `arcMap`: the extended coordinates.

## Main results

* `exists_positive_chart`: linear zeros have positive linear charts;
* `lowGraph_eq`: the lower graph is made of the sources and the axes of the saddles;
* `exists_branchVector`: a branch reaches its source along a ray of the linear chart there.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.GraphSplitting

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}

/-- Space with the last coordinate reversed. -/
def reflectLast : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrRight 2
    (![LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.neg ℝ] :
      Fin 3 → ℝ ≃ₗᵢ[ℝ] ℝ)).toContinuousLinearEquiv

/-- The coordinates of a reflected vector. -/
theorem reflectLast_apply (y : EuclideanSpace ℝ (Fin 3)) (l : Fin 3) :
    reflectLast y l = if l = 2 then -y l else y l := by
  fin_cases l <;> simp [reflectLast]

/-- Reversing the last coordinate commutes with the rates. -/
theorem reflectLast_rateMap (i : ℕ) (y : EuclideanSpace ℝ (Fin 3)) :
    reflectLast (rateMap i y) = rateMap i (reflectLast y) := by
  ext l
  simp [reflectLast_apply, rateMap]

/-- A linear chart followed by a linear map commuting with the rates is a linear chart. -/
theorem isLinearChart_transHomeomorph {n i : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    {X : N → EuclideanSpace ℝ (Fin n)} {p : N}
    {φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))} (hc : IsLinearChart X p i φ)
    {L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hL : ∀ y, L (rateMap i y) = rateMap i (L y)) :
    IsLinearChart X p i (φ.transHomeomorph L.toHomeomorph) where
  mem_atlas := (φ.transHomeomorph L.toHomeomorph).mem_maximalAtlas_of_contMDiffOn
    (L.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hc.mem_atlas))
    ((contMDiffOn_symm_of_mem_maximalAtlas hc.mem_atlas).comp L.symm.contDiff.contMDiff.contMDiffOn
      fun _ hy => hy)
  mem_source := hc.mem_source
  map_center := by simp [hc.map_center]
  differential_apply x hx l := by
    have hx' : MDifferentiableAt (𝓡 n) (𝓡 n) φ x :=
      (contMDiffAt_of_mem_maximalAtlas hc.mem_atlas hx).mdifferentiableAt (by simp)
    have h : differential (𝓡 n) (𝓡 n) (φ.transHomeomorph L.toHomeomorph) x (X x) =
        L (differential (𝓡 n) (𝓡 n) φ x (X x)) := by
      show mfderiv (𝓡 n) (𝓡 n) (L ∘ φ) x (X x) = _
      rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt hx', mfderiv_eq_fderiv, L.fderiv]
      rfl
    have e : differential (𝓡 n) (𝓡 n) φ x (X x) = rateMap i (φ x) := by
      ext k
      rw [hc.differential_apply x hx k]
      rfl
    rw [h, e, hL]
    rfl

/-- A linear chart or its reflection has an inverse that is positive at the origin. -/
theorem exists_positive_of_isLinearChart {o : ManifoldOrientation (𝓡 3) M.carrier}
    {X : M.carrier → EuclideanSpace ℝ (Fin 3)} {i : ℕ} {p : M.carrier}
    {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (hφ : IsLinearChart X p i φ) :
    ∃ χ, IsLinearChart X p i χ ∧ PreservesOrientationAt (standardOrientation 3) o χ.symm 0 ∧
      (∃ r, 0 < r ∧ coordBox r ⊆ χ.target) ∧
      ∀ x, |χ x 2| = |φ x 2| ∧ (x ∈ χ.source ↔ x ∈ φ.source) := by
  have hfin : ∀ {χ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))},
      IsLinearChart X p i χ → ∃ r, 0 < r ∧ coordBox r ⊆ χ.target := fun {χ} hχ =>
    exists_coordBox_subset (χ.open_target.mem_nhds (hχ.map_center ▸ χ.map_source hχ.mem_source))
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ φ.target :=
    hφ.map_center ▸ φ.map_source hφ.mem_source
  rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o)
    (bijective_differential (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hφ.mem_atlas h0)
      (by simp)) with h | h
  · exact ⟨φ, hφ, h, hfin hφ, fun _ => ⟨rfl, Iff.rfl⟩⟩
  have hχ := isLinearChart_transHomeomorph hφ (reflectLast_rateMap i)
  refine ⟨_, hχ, ?_, hfin hχ, fun x => ⟨by simp [reflectLast_apply], Iff.rfl⟩⟩
  show PreservesOrientationAt (standardOrientation 3) o (φ.symm ∘ reflectLast.symm) 0
  have hz : reflectLast.symm 0 = 0 := map_zero _
  have hg : PreservesOrientationAt (-standardOrientation 3) o φ.symm (reflectLast.symm 0) := by
    rw [hz]; exact preservesOrientationAt_neg_left_iff.2 h
  have hgd : MDifferentiableAt (𝓡 3) (𝓡 3) φ.symm (reflectLast.symm 0) := by
    rw [hz]
    exact (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hφ.mem_atlas h0).mdifferentiableAt
      (by simp)
  refine PreservesOrientationAt.comp hg ?_ hgd reflectLast.symm.differentiableAt.mdifferentiableAt
  have hb : Bijective (differential (𝓡 3) (𝓡 3) (⇑reflectLast.symm) 0) := by
    rw [Skein.Closure.differential_eq_fderiv, ContinuousLinearEquiv.fderiv]
    exact reflectLast.symm.bijective
  refine (preservesOrientationAt_or_neg hb).resolve_left fun hpos => ?_
  rw [preservesOrientationAt_iff_det_pos, ContinuousLinearEquiv.fderiv,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three] at hpos
  have hs : ∀ v, reflectLast.symm v = reflectLast v := fun v => by
    rw [reflectLast.symm_apply_eq]
    ext l
    by_cases hl : l = 2 <;> simp [reflectLast_apply, hl]
  simp [LinearMap.toMatrix_apply, hs, reflectLast_apply] at hpos
  linarith

/-- A linear zero has a linear chart whose inverse is positive at the origin. -/
theorem exists_positive_chart (H : LinearZeroFlow M) (o : ManifoldOrientation (𝓡 3) M.carrier)
    {i : ℕ} {p : M.carrier} (hp : p ∈ H.zeros i) :
    ∃ φ, IsLinearChart H.field p i φ ∧
      PreservesOrientationAt (standardOrientation 3) o φ.symm 0 ∧
      ∃ r, 0 < r ∧ coordBox r ⊆ φ.target := by
  obtain ⟨φ, hφ⟩ := (H.isLinearZero i p hp).exists_chart
  obtain ⟨χ, h1, h2, h3, -⟩ := exists_positive_of_isLinearChart (o := o) hφ
  exact ⟨χ, h1, h2, h3⟩

/-- A positive linear chart at a saddle of index one, with a box of half width `2 a` inside. -/
structure IsSaddleChart (H : LinearZeroFlow M) (o : ManifoldOrientation (𝓡 3) M.carrier)
    (p : M.carrier) (ψ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))) (a : ℝ) :
    Prop where
  chart : IsLinearChart H.field p 1 ψ
  pos : 0 < a
  subset_target : coordBox (2 * a) ⊆ ψ.target
  positive : PreservesOrientationAt (standardOrientation 3) o ψ.symm 0

/-- Saddles of index one have such charts. -/
theorem exists_isSaddleChart (H : LinearZeroFlow M) (o : ManifoldOrientation (𝓡 3) M.carrier)
    {p : M.carrier} (hp : p ∈ H.zeros 1) : ∃ ψ a, IsSaddleChart H o p ψ a := by
  obtain ⟨φ, hφ, hpos, r, hr, hsub⟩ := exists_positive_chart H o hp
  exact ⟨φ, r / 2, hφ, half_pos hr, by rwa [mul_div_cancel₀ r two_ne_zero], hpos⟩

/-- The time after which the linear flow has brought the first coordinate within `a` of zero. -/
def arcTime (a : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ := log (max 1 (|y 0| / a))

/-- The chart at a saddle extended along the flow. -/
def arcMap (H : LinearZeroFlow M) (ψ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3)))
    (a : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : M.carrier :=
  H.flow (-arcTime a y) (ψ.symm (linFlow 1 (arcTime a y) y))

/-- The points that enter the open box of half width `2 a` within that time. -/
def arcDomain (a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ∀ l, |linFlow 1 (arcTime a y) y l| < 2 * a}

/-- The time is continuous in the point. -/
theorem continuous_arcTime (a : ℝ) : Continuous (arcTime a) :=
  ((continuous_const (y := (1 : ℝ))).max
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs).div_const a)).log fun _ =>
    (lt_of_lt_of_le one_pos (le_max_left 1 _)).ne'

/-- The domain is open. -/
theorem isOpen_arcDomain (a : ℝ) : IsOpen (arcDomain a) := by
  have h : Continuous fun y : EuclideanSpace ℝ (Fin 3) => linFlow 1 (arcTime a y) y :=
    (contDiff_linFlow (i := 1)).continuous.comp ((continuous_arcTime a).prodMk continuous_id)
  simp only [arcDomain, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun l =>
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp h).abs continuous_const

/-- The linear flow moves a point of the axis along it. -/
theorem linFlow_axisPoint (s σ : ℝ) : linFlow 1 s (axisPoint σ) = axisPoint (exp (-s) * σ) := by
  ext l
  fin_cases l <;> simp [axisPoint, morseSign]

/-- A point of the axis near enough zero lies in a box. -/
theorem axisPoint_mem_coordBox {r σ : ℝ} (h : |σ| ≤ r) : axisPoint σ ∈ coordBox r := fun l => by
  fin_cases l <;> simp [axisPoint, h, (abs_nonneg σ).trans h]

/-- The time is long enough. -/
theorem abs_exp_arcTime_le {a : ℝ} (ha : 0 < a) (σ : ℝ) :
    |exp (-arcTime a (axisPoint σ)) * σ| ≤ a := by
  have h : |σ| / a ≤ max 1 (|σ| / a) := le_max_right _ _
  simp only [arcTime, axisPoint, Matrix.cons_val_zero, abs_mul, exp_neg, abs_inv, abs_exp]
  rw [exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), inv_mul_le_iff₀
    (lt_of_lt_of_le one_pos (le_max_left _ _))]
  rw [div_le_iff₀ ha] at h
  exact h

/-- The axis lies in the domain. -/
theorem axisPoint_mem_arcDomain {a : ℝ} (ha : 0 < a) (σ : ℝ) : axisPoint σ ∈ arcDomain a :=
  fun l => by
    rw [linFlow_axisPoint]
    exact (axisPoint_mem_coordBox (abs_exp_arcTime_le ha σ) l).trans_lt (by linarith)

namespace IsSaddleChart

variable {o : ManifoldOrientation (𝓡 3) M.carrier} {p : M.carrier}
  {ψ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))} {a : ℝ}

/-- The extended chart is computed by any time that brings the point into the box. -/
theorem arcMap_eq (h : IsSaddleChart H o p ψ a) {y : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (hy : y ∈ arcDomain a) (hs : linFlow 1 s y ∈ coordBox (2 * a)) :
    arcMap H ψ a y = H.flow (-s) (ψ.symm (linFlow 1 s y)) := by
  set u := arcTime a y
  have e : linFlow 1 (s - u) (linFlow 1 u y) = linFlow 1 s y := by
    rw [← linFlow_add, sub_add_cancel]
  have := h.chart.flow_symm H.isFlow H.contMDiff_field (t := s - u) h.subset_target
    (fun l => (hy l).le) (e ▸ hs)
  rw [e] at this
  rw [← this, ← H.isFlow.map_add]
  show H.flow (-u) _ = _
  congr 1
  ring

/-- On the axis any long enough time will do. -/
theorem arcMap_axisPoint (h : IsSaddleChart H o p ψ a) {σ s : ℝ}
    (hs : |exp (-s) * σ| ≤ 2 * a) :
    arcMap H ψ a (axisPoint σ) = H.flow (-s) (ψ.symm (axisPoint (exp (-s) * σ))) := by
  rw [h.arcMap_eq (axisPoint_mem_arcDomain h.pos σ) (s := s)
    (by rw [linFlow_axisPoint]; exact axisPoint_mem_coordBox hs), linFlow_axisPoint]

/-- The extended chart is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_arcMap (h : IsSaddleChart H o p ψ a) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ arcDomain a) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (arcMap H ψ a) y := by
  set u := arcTime a y
  let Λ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := linFlow 1 u
      invFun := linFlow 1 (-u)
      left_inv := fun z => by rw [← linFlow_add, neg_add_cancel, linFlow_zero]
      right_inv := fun z => by rw [← linFlow_add, add_neg_cancel, linFlow_zero]
      contMDiff_toFun :=
        (contDiff_linFlow.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun :=
        (contDiff_linFlow.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  have hm : linFlow 1 u y ∈ ψ.target := h.subset_target fun l => (hy l).le
  have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ.symm ∘ linFlow 1 u) y :=
    IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := M.carrier) (Λ.isLocalDiffeomorph y)
      (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas h.chart.mem_atlas hm)
  refine (IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := M.carrier) h1
    (H.isFlow.isLocalDiffeomorph_time (-u) _)).congr_of_eventuallyEq ?_
  have hc : Continuous (linFlow (n := 3) 1 u) :=
    contDiff_linFlow.continuous.comp (continuous_const.prodMk continuous_id)
  filter_upwards [(isOpen_arcDomain a).mem_nhds hy,
    (isOpen_iInter_of_finite fun l => isOpen_lt
      ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.comp hc).abs continuous_const).mem_nhds
      (mem_iInter.2 fun l => hy l)] with z hz hzb
  exact h.arcMap_eq hz fun l => (mem_iInter.1 hzb l : |linFlow 1 u z l| < 2 * a).le

/-- The extended chart is positive along the axis. -/
theorem preservesOrientationAt_arcMap (h : IsSaddleChart H o p ψ a) (σ : ℝ) :
    PreservesOrientationAt (standardOrientation 3) o (arcMap H ψ a) (axisPoint σ) := by
  have hd : ∀ y ∈ range axisPoint,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (arcMap H ψ a) y := by
    rintro _ ⟨τ, rfl⟩
    exact h.isLocalDiffeomorphAt_arcMap (axisPoint_mem_arcDomain h.pos τ)
  refine PreservesOrientationAt.of_isPreconnected
    (isPreconnected_range contDiff_axisPoint.continuous)
    (fun y hy => (hd y hy).contMDiffAt.of_le (by simp))
    (fun y hy => bijective_differential (hd y hy) (by simp)) (x := axisPoint 0) ⟨0, rfl⟩ ?_
    ⟨σ, rfl⟩
  have h0 : axisPoint 0 = 0 := by ext l; fin_cases l <;> simp [axisPoint]
  rw [h0]
  refine h.positive.congr ?_
  have hb : coordBox (n := 3) a ∈ 𝓝 0 := coordBox_mem_nhds h.pos
  filter_upwards [hb] with y hy
  have e : arcTime a y = 0 := by
    rw [arcTime, max_eq_left ((div_le_one h.pos).2 (hy 0)), log_one]
  simp [arcMap, e, H.isFlow.map_zero]

/-- The flow moves the points of the axis along it. -/
theorem flow_arcMap (h : IsSaddleChart H o p ψ a) (t σ : ℝ) :
    H.flow t (arcMap H ψ a (axisPoint σ)) = arcMap H ψ a (axisPoint (exp (-t) * σ)) := by
  set v := arcTime a (axisPoint (exp (-t) * σ))
  have hv : |exp (-v) * (exp (-t) * σ)| ≤ 2 * a :=
    (abs_exp_arcTime_le h.pos _).trans (by linarith [h.pos])
  have e : exp (-(v + t)) * σ = exp (-v) * (exp (-t) * σ) := by
    rw [neg_add, exp_add, mul_assoc]
  rw [h.arcMap_axisPoint (s := v) hv, h.arcMap_axisPoint (s := v + t) (e ▸ hv),
    ← H.isFlow.map_add, e]
  congr 1
  ring

/-- The middle of the axis is the saddle. -/
theorem arcMap_zero (h : IsSaddleChart H o p ψ a) : arcMap H ψ a (axisPoint 0) = p := by
  have e : axisPoint 0 = 0 := by ext l; fin_cases l <;> simp [axisPoint]
  rw [h.arcMap_axisPoint (s := 0) (by simp [h.pos.le]), neg_zero, mul_zero, H.isFlow.map_zero, e,
    ← h.chart.map_center, ψ.left_inv h.chart.mem_source]

/-- The axis is mapped injectively. -/
theorem injective_arcMap (h : IsSaddleChart H o p ψ a) :
    Injective fun σ => arcMap H ψ a (axisPoint σ) := fun σ τ he => by
  set s := max (arcTime a (axisPoint σ)) (arcTime a (axisPoint τ))
  have hs : ∀ x, arcTime a (axisPoint x) ≤ s → |exp (-s) * x| ≤ 2 * a := fun x hx => by
    have := abs_exp_arcTime_le h.pos x
    rw [abs_mul, abs_exp] at this ⊢
    refine (le_trans ?_ this).trans (by linarith [h.pos])
    gcongr
  have hσ := hs σ (le_max_left _ _)
  have hτ := hs τ (le_max_right _ _)
  simp only [h.arcMap_axisPoint hσ, h.arcMap_axisPoint hτ] at he
  have h1 := congrArg (H.flow s) he
  rw [H.isFlow.apply_neg, H.isFlow.apply_neg] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (ψ.symm.injOn
    (h.subset_target (axisPoint_mem_coordBox hσ)) (h.subset_target (axisPoint_mem_coordBox hτ)) h1)
  simpa [axisPoint] using h2

/-- The axis tends to the saddle. -/
theorem tendsto_arcMap (h : IsSaddleChart H o p ψ a) (σ : ℝ) :
    Tendsto (fun t => H.flow t (arcMap H ψ a (axisPoint σ))) atTop (𝓝 p) := by
  refine (h.chart.tendsto_atTop_iff H.isFlow H.contMDiff_field (mul_pos two_pos h.pos)
    h.subset_target).2 ⟨arcTime a (axisPoint σ), ?_⟩
  set v := arcTime a (axisPoint σ)
  have hv : |exp (-v) * σ| ≤ 2 * a := (abs_exp_arcTime_le h.pos σ).trans (by linarith [h.pos])
  have hm := h.subset_target (axisPoint_mem_coordBox hv)
  rw [h.arcMap_axisPoint hv, H.isFlow.apply_neg, ψ.right_inv hm]
  refine ⟨ψ.map_target hm, axisPoint_mem_coordBox hv, fun l hl => ?_⟩
  fin_cases l <;> simp_all [axisPoint, morseSign]
  norm_num at hl

/-- Only the axis tends to the saddle. -/
theorem exists_eq_arcMap (h : IsSaddleChart H o p ψ a) {x : M.carrier}
    (hx : Tendsto (fun t => H.flow t x) atTop (𝓝 p)) :
    ∃ σ, arcMap H ψ a (axisPoint σ) = x := by
  obtain ⟨t, hsrc, hbox, h0⟩ := (h.chart.tendsto_atTop_iff H.isFlow H.contMDiff_field
    (mul_pos two_pos h.pos) h.subset_target).1 hx
  set σ := ψ (H.flow t x) 0
  have e : ψ (H.flow t x) = axisPoint σ := by
    ext l
    fin_cases l
    · simp [axisPoint, σ]
    · simpa [axisPoint] using h0 1 (by simp [morseSign])
    · simpa [axisPoint] using h0 2 (by simp [morseSign])
  have hσ : |exp (-0) * σ| ≤ 2 * a := by simpa using hbox 0
  refine ⟨exp t * σ, ?_⟩
  rw [← H.isFlow.neg_apply t x, ← ψ.left_inv hsrc, e]
  have := h.flow_arcMap (-t) σ
  rw [neg_neg] at this
  rw [← this, h.arcMap_axisPoint (s := 0) hσ]
  simp [H.isFlow.map_zero]

/-- The axis lies in the lower graph. -/
theorem arcMap_mem_lowGraph (h : IsSaddleChart H o p ψ a) (hp : p ∈ H.zeros 1) (σ : ℝ) :
    arcMap H ψ a (axisPoint σ) ∈ H.lowGraph :=
  .inr ⟨p, hp, h.tendsto_arcMap σ⟩

end IsSaddleChart

/-- The lower graph is made of the sources and of the axes of the saddles of index one. -/
theorem lowGraph_eq {o : ManifoldOrientation (𝓡 3) M.carrier}
    {ψ : M.carrier → OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    {a : M.carrier → ℝ} (h : ∀ p ∈ H.zeros 1, IsSaddleChart H o p (ψ p) (a p)) :
    H.lowGraph = ↑(H.zeros 0) ∪
      ⋃ p ∈ H.zeros 1, range fun σ => arcMap H (ψ p) (a p) (axisPoint σ) := by
  refine subset_antisymm (union_subset subset_union_left ?_) (union_subset subset_union_left ?_)
  · rintro x ⟨p, hp, hx⟩
    exact .inr (mem_biUnion hp ((h p hp).exists_eq_arcMap hx))
  · simp only [iUnion_subset_iff, range_subset_iff]
    exact fun p hp σ => (h p hp).arcMap_mem_lowGraph hp σ

/-- Near a source an orbit is a ray of the chart. -/
theorem flow_eq_ray {q x : M.carrier} {φ : OpenPartialHomeomorph M.carrier
    (EuclideanSpace ℝ (Fin 3))}
    (hc : IsLinearChart H.field q 0 φ) {r : ℝ} (hr : coordBox r ⊆ φ.target)
    (hx : x ∈ φ.source) (hbox : φ x ∈ coordBox r) {t : ℝ}
    (ht : exp t • φ x ∈ coordBox r) : H.flow t x = φ.symm (exp t • φ x) := by
  have e : linFlow 0 t (φ x) = exp t • φ x := by ext l; simp [morseSign]
  rw [hc.flow_eq H.isFlow H.contMDiff_field hr hx hbox (e ▸ ht), e]

/-- A point in the box of a source comes from it. -/
theorem tendsto_atBot_of_mem_box {q x : M.carrier}
    {φ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (hc : IsLinearChart H.field q 0 φ) {r : ℝ} (hr0 : 0 < r) (hr : coordBox r ⊆ φ.target)
    (hx : x ∈ φ.symm '' coordBox r) : Tendsto (fun t => H.flow t x) atBot (𝓝 q) := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine (hc.tendsto_atBot_iff H.isFlow H.contMDiff_field hr0 hr).2 ⟨0, ?_⟩
  rw [H.isFlow.map_zero, φ.right_inv (hr hy)]
  refine ⟨φ.map_target (hr hy), hy, fun l hl => ?_⟩
  simp [morseSign] at hl
  norm_num at hl

/-- **Ends of the axis.** Each half of the axis comes from a source, and in the linear chart there
it is a ray; it meets the box of that source exactly in that ray and no box of another source. -/
theorem exists_branchVector (hH : H.HasBranchesToExtrema)
    {o : ManifoldOrientation (𝓡 3) M.carrier} {p : M.carrier} (hp : p ∈ H.zeros 1)
    {ψ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))} {a : ℝ}
    (h : IsSaddleChart H o p ψ a)
    {φ : M.carrier → OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    {r : M.carrier → ℝ}
    (hφ : ∀ q ∈ H.zeros 0, IsLinearChart H.field q 0 (φ q) ∧ 0 < r q ∧
      coordBox (r q) ⊆ (φ q).target) {ε : ℝ} (hε : ε ≠ 0) :
    ∃ q ∈ H.zeros 0, ∃ W : EuclideanSpace ℝ (Fin 3), W ≠ 0 ∧
      (∀ s, 0 < s → s⁻¹ • W ∈ coordBox (r q) →
        arcMap H ψ a (axisPoint (s * ε)) = (φ q).symm (s⁻¹ • W)) ∧
      ∀ q' ∈ H.zeros 0, ∀ s, 0 < s →
        arcMap H ψ a (axisPoint (s * ε)) ∈ (φ q').symm '' coordBox (r q') →
        q' = q ∧ s⁻¹ • W ∈ coordBox (r q) := by
  set x₀ := arcMap H ψ a (axisPoint ε) with hx₀
  have hne : x₀ ≠ p := fun e => hε (h.injective_arcMap (e.trans h.arcMap_zero.symm))
  obtain ⟨q, hq, hlim⟩ := hH.1 x₀ p hp hne (h.tendsto_arcMap ε)
  obtain ⟨hc, hr0, hr⟩ := hφ q hq
  obtain ⟨T, hsrc, hbox, -⟩ := (hc.tendsto_atBot_iff H.isFlow H.contMDiff_field hr0 hr).1 hlim
  set y := φ q (H.flow T x₀) with hy
  have hflow : ∀ s, 0 < s → arcMap H ψ a (axisPoint (s * ε)) = H.flow (-log s - T) (H.flow T x₀) :=
    fun s hs => by
      rw [← H.isFlow.map_add, sub_add_cancel, hx₀, h.flow_arcMap, neg_neg, exp_log hs]
  have hexp : ∀ s, 0 < s → exp (-log s - T) • y = s⁻¹ • (exp (-T) • y) := fun s hs => by
    rw [smul_smul, sub_eq_add_neg, exp_add, exp_neg, exp_log hs]
  have hray : ∀ s, 0 < s → s⁻¹ • (exp (-T) • y) ∈ coordBox (r q) →
      arcMap H ψ a (axisPoint (s * ε)) = (φ q).symm (s⁻¹ • (exp (-T) • y)) := fun s hs hb => by
    rw [hflow s hs, flow_eq_ray hc hr hsrc hbox (hexp s hs ▸ hb), hexp s hs]
  refine ⟨q, hq, exp (-T) • y, smul_ne_zero (exp_ne_zero _) fun hy0 => ?_, hray,
    fun q' hq' s hs hm => ?_⟩
  · have hTq : H.flow T x₀ = q :=
      (φ q).injOn hsrc hc.mem_source (by rw [← hy, hy0, hc.map_center])
    have := h.tendsto_arcMap ε
    rw [← H.tendsto_atTop_flow_iff T, hTq] at this
    refine LinearZeroFlow.notMem_zeros_zero_of_mem_zeros_one ?_ hq
    have hconst : Tendsto (fun t => H.flow t q) atTop (𝓝 q) := by
      simp only [H.flow_zero_eq hq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hconst this ▸ hp
  · obtain ⟨hc', hr0', hr'⟩ := hφ q' hq'
    have hqq : q' = q := by
      have := tendsto_atBot_of_mem_box hc' hr0' hr' hm
      rw [hflow s hs, H.tendsto_atBot_flow_iff, H.tendsto_atBot_flow_iff] at this
      exact tendsto_nhds_unique this hlim
    subst hqq
    refine ⟨rfl, ?_⟩
    obtain ⟨z, hz, hzy⟩ := hm
    rw [hflow s hs] at hzy
    -- read the orbit segment backwards from the point in the box
    have hback : exp (-(-log s - T)) • z = y ∨ s⁻¹ • (exp (-T) • y) ∈ coordBox (r q') := by
      by_cases hle : -log s - T ≤ 0
      · refine .inr fun l => ?_
        rw [← hexp s hs]
        refine le_trans ?_ (hbox l)
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_exp]
        exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 hle)
      · refine .inl ?_
        have hzb : exp (-(-log s - T)) • z ∈ coordBox (r q') := fun l => by
          simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_exp]
          exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 (by linarith))).trans
            (hz l)
        have h2 := flow_eq_ray hc hr ((φ q').map_target (hr hz))
          (by rw [(φ q').right_inv (hr hz)]; exact hz) (t := -(-log s - T))
          (by rw [(φ q').right_inv (hr hz)]; exact hzb)
        rw [(φ q').right_inv (hr hz), hzy, H.isFlow.neg_apply] at h2
        rw [hy, h2, (φ q').right_inv (hr hzb)]
    rcases hback with e | e
    · rw [← hexp s hs, ← e, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
      exact hz
    · exact e

end Canon.GraphSplitting
