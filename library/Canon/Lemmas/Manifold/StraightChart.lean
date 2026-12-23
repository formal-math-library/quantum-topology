/-
Flat charts in which a trajectory between two zeros of a field is straight.
-/
import Canon.Lemmas.Manifold.FlatPush
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Straight charts about trajectories

A flat chart is diagonal at a point when the field there reads as a diagonal linear field with
entries `1` and `-1`.  An integral curve that tends to such a point ends in a straight segment, and
in every other flat chart the field has there a derivative whose determinant is the product of the
entries.  A trajectory between two such zeros on a compact manifold of any model has, inside any
neighbourhood of its closure in the interior, a flat chart in which it is a straight segment: a
flow along the trajectory carries the chart of the first zero over all but the end of it, and a
push inside the chart of the second zero pulls this end back into it.

## Main definitions and results

* `Manifold.IsDiagonalAt`: diagonal charts.
* `Manifold.IsDiagonalAt.exists_hasFDerivAt_read`: the derivative in any flat chart.
* `Manifold.closure_range_subset_insert`: the closure of a curve with limits.
* `Manifold.exists_straight_chart`: the straight chart.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Filter Metric

noncomputable section

namespace Manifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {w : ∀ q : M, TangentSpace I q}
  {Φ : PartialDiffeomorph I (𝓡 3) M E3 ∞} {p : M} {ε : Fin 3 → ℝ}

/-- The field reads in the chart as a diagonal linear field about the point, with entries `1` and
`-1`. -/
structure IsDiagonalAt (w : ∀ q : M, TangentSpace I q)
    (Φ : PartialDiffeomorph I (𝓡 3) M E3 ∞) (p : M) (ε : Fin 3 → ℝ) : Prop where
  /-- The entries are signs. -/
  sign : ∀ i, ε i = 1 ∨ ε i = -1
  /-- The point is in the chart. -/
  mem_source : p ∈ Φ.source
  /-- The field is diagonal. -/
  read : ∀ q ∈ Φ.source, (show E3 from mfderiv I (𝓡 3) Φ q (w q)) =
    WithLp.toLp 2 fun i => ε i * ((Φ q) i - (Φ p) i)

omit [IsManifold I ∞ M] in
/-- Restrictions stay diagonal. -/
theorem IsDiagonalAt.restrict (h : IsDiagonalAt w Φ p ε) {U : Set M} (hU : IsOpen U)
    (hp : p ∈ U) : IsDiagonalAt w (flatRestrict Φ hU) p ε :=
  ⟨h.sign, ⟨h.mem_source, hp⟩, fun q hq => h.read q hq.1⟩

/-- A solution of `y' = ± y` that tends to zero in the past is a multiple of `exp`. -/
private theorem eq_exp_mul {y : ℝ → ℝ} {ε T : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hd : ∀ t ≤ T, HasDerivAt y (ε * y t) t) (hlim : Tendsto y atBot (𝓝 0)) {t : ℝ} (ht : t ≤ T) :
    y t = Real.exp (t - T) * y T := by
  have hconst : ∀ s ≤ T, Real.exp (-ε * s) * y s = Real.exp (-ε * T) * y T := by
    intro s hs
    have hd' : ∀ r ≤ T, HasDerivAt (fun r => Real.exp (-ε * r) * y r) 0 r := fun r hr => by
      refine ((((hasDerivAt_id r).const_mul (-ε)).exp).mul (hd r hr)).congr_deriv ?_
      simp only [id]
      ring
    exact (constant_of_has_deriv_right_zero
      (fun r hr => (hd' r hr.2).continuousAt.continuousWithinAt)
      (fun r hr => (hd' r hr.2.le).hasDerivWithinAt) T ⟨hs, le_rfl⟩).symm
  rcases hε with rfl | rfl
  · have h := hconst t ht
    rw [neg_one_mul, neg_one_mul, Real.exp_neg, Real.exp_neg] at h
    rw [Real.exp_sub]
    field_simp at h ⊢
    linarith
  · have hT : y T = 0 := by
      have h0 : Tendsto (fun s => Real.exp s * y s) atBot (𝓝 0) := by
        simpa using Real.tendsto_exp_atBot.mul hlim
      have h1 := tendsto_nhds_unique h0 (tendsto_const_nhds.congr'
        ((eventually_le_atBot T).mono fun s hs => by simpa using (hconst s hs).symm))
      simpa [Real.exp_ne_zero, (Real.exp_pos T).ne] using h1
    have h := hconst t ht
    rw [hT, mul_zero] at h ⊢
    exact (mul_eq_zero.1 h).resolve_left (Real.exp_ne_zero _)

omit [IsManifold I ∞ M] in
/-- The coordinates of an integral curve in a diagonal chart satisfy a diagonal equation. -/
private theorem hasDerivAt_coord (hΦ : IsDiagonalAt w Φ p ε)
    {c : ℝ → M} (hc : IsMIntegralCurve c w) {t : ℝ} (ht : c t ∈ Φ.source) (i : Fin 3) :
    HasDerivAt (fun s => (Φ (c s)) i - (Φ p) i) (ε i * ((Φ (c t)) i - (Φ p) i)) t := by
  have h := (Φ.mdifferentiableAt (by simp) ht).hasMFDerivAt.comp t (hc t)
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  have h' : HasDerivAt (fun s => Φ (c s))
      (WithLp.toLp 2 fun i => ε i * ((Φ (c t)) i - (Φ p) i)) t := by
    refine hasDerivAt_iff_hasFDerivAt.2 (h.congr_fderiv (ContinuousLinearMap.ext_ring ?_))
    show mfderiv I (𝓡 3) Φ (c t) ((1 : ℝ) • w (c t)) = _
    rw [one_smul]
    exact (hΦ.read _ ht).trans (one_smul ℝ _).symm
  exact ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h').sub_const _

omit [IsManifold I ∞ M] in
/-- An integral curve that tends to a diagonal point in the past ends in a straight segment. -/
theorem IsDiagonalAt.eventually_eq_exp_smul_atBot (hΦ : IsDiagonalAt w Φ p ε)
    {c : ℝ → M} (hc : IsMIntegralCurve c w) (hlim : Tendsto c atBot (𝓝 p)) :
    ∀ᶠ T in atBot, ∀ t ≤ T,
      c t ∈ Φ.source ∧ Φ (c t) = Φ p + Real.exp (t - T) • (Φ (c T) - Φ p) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.1 (hlim.eventually (Φ.open_source.mem_nhds hΦ.mem_source))
  filter_upwards [eventually_le_atBot T₀] with T hT t ht
  refine ⟨hT₀ t (ht.trans hT), PiLp.ext fun i => ?_⟩
  have h := eq_exp_mul (hΦ.sign i)
    (fun s hs => hasDerivAt_coord hΦ hc (hT₀ s (hs.trans hT)) i) ?_ ht
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linarith
  · have h1 : Tendsto (fun s => Φ (c s)) atBot (𝓝 (Φ p)) :=
      (Φ.contMDiffOn.continuousOn.continuousAt (Φ.open_source.mem_nhds hΦ.mem_source)).tendsto.comp hlim
    simpa using ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.tendsto _).comp h1 |>.sub_const
      ((Φ p) i)

omit [IsManifold I ∞ M] in
/-- An integral curve that tends to a diagonal point in the future ends in a straight segment. -/
theorem IsDiagonalAt.eventually_eq_exp_smul_atTop (hΦ : IsDiagonalAt w Φ p ε)
    {c : ℝ → M} (hc : IsMIntegralCurve c w) (hlim : Tendsto c atTop (𝓝 p)) :
    ∀ᶠ T in atTop, ∀ t, T ≤ t →
      c t ∈ Φ.source ∧ Φ (c t) = Φ p + Real.exp (T - t) • (Φ (c T) - Φ p) := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hlim.eventually (Φ.open_source.mem_nhds hΦ.mem_source))
  filter_upwards [eventually_ge_atTop T₀] with T hT t ht
  refine ⟨hT₀ t (hT.trans ht), PiLp.ext fun i => ?_⟩
  have h := eq_exp_mul (y := fun s => (Φ (c (-s))) i - (Φ p) i) (ε := -ε i) (T := -T)
    (by rcases hΦ.sign i with h | h <;> simp [h])
    (fun s hs => ?_) ?_ (neg_le_neg ht)
  · simp only [neg_neg, neg_sub_neg] at h
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    linarith
  · have h1 := (hasDerivAt_coord hΦ hc (hT₀ (-s) (by linarith)) i).scomp s (hasDerivAt_neg s)
    exact h1.congr_deriv (by simp)
  · have h1 : Tendsto (fun s => Φ (c (-s))) atBot (𝓝 (Φ p)) :=
      ((Φ.contMDiffOn.continuousOn.continuousAt (Φ.open_source.mem_nhds hΦ.mem_source)).tendsto.comp
        hlim).comp tendsto_neg_atBot_atTop
    simpa using ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.tendsto _).comp h1 |>.sub_const
      ((Φ p) i)


omit [IsManifold I ∞ M] in
/-- The derivative of the inverse of a flat chart undoes that of the chart. -/
private theorem mfderiv_symm_comp {q : M} (hq : q ∈ Φ.source) (v : TangentSpace I q) :
    mfderiv (𝓡 3) I Φ.symm (Φ q) (mfderiv I (𝓡 3) Φ q v) = v := by
  have hc := mfderiv_comp q (g := Φ.symm) (f := Φ)
    (Φ.symm.mdifferentiableAt (by simp) (Φ.map_source' hq)) (Φ.mdifferentiableAt (by simp) hq)
  have he : (Φ.symm ∘ Φ : M → M) =ᶠ[𝓝 q] id := by
    filter_upwards [Φ.open_source.mem_nhds hq] with y hy using Φ.left_inv' hy
  rw [he.mfderiv_eq, mfderiv_id] at hc
  exact (DFunLike.congr_fun hc v).symm

omit [IsManifold I ∞ M] in
/-- In every flat chart about a diagonal point the field has a derivative there whose determinant
is the product of the entries. -/
theorem IsDiagonalAt.exists_hasFDerivAt_read (hΦ : IsDiagonalAt w Φ p ε)
    (Ψ : PartialDiffeomorph I (𝓡 3) M E3 ∞) (hp : p ∈ Ψ.source) :
    ∃ G : E3 →L[ℝ] E3,
      HasFDerivAt (fun z => (show E3 from mfderiv I (𝓡 3) Ψ (Ψ.symm z) (w (Ψ.symm z)))) G (Ψ p) ∧
        G.det = ∏ i, ε i := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ε
  let L : E3 →L[ℝ] E3 := (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hL : ∀ v : E3, L v = WithLp.toLp 2 fun i => ε i * v i := fun v => by
    refine PiLp.ext fun i => ?_
    simp [L, A, Matrix.toEuclideanLin, Matrix.mulVec_diagonal]
  have hLdet : L.det = ∏ i, ε i := by
    show LinearMap.det (Matrix.toEuclideanLin A) = _
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_diagonal]
  set z₀ := Ψ p
  set χ : E3 → E3 := fun x => Ψ (Φ.symm x)
  set χ' : E3 → E3 := fun z => Φ (Ψ.symm z)
  have hχ'0 : χ' z₀ = Φ p := congrArg Φ (Ψ.left_inv' hp)
  have hsymm : Φ.symm (Φ p) = p := Φ.left_inv' hΦ.mem_source
  -- the changes of charts are smooth
  have hSo : IsOpen (Φ.target ∩ Φ.symm ⁻¹' Ψ.source) :=
    Φ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage Φ.open_target Ψ.open_source
  have hS'o : IsOpen (Ψ.target ∩ Ψ.symm ⁻¹' Φ.source) :=
    Ψ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage Ψ.open_target Φ.open_source
  have hz₀ : z₀ ∈ Ψ.target ∩ Ψ.symm ⁻¹' Φ.source :=
    ⟨Ψ.map_source' hp, by
      show Ψ.symm (Ψ p) ∈ Φ.source
      rw [show Ψ.symm (Ψ p) = p from Ψ.left_inv' hp]
      exact hΦ.mem_source⟩
  have hx₀ : Φ p ∈ Φ.target ∩ Φ.symm ⁻¹' Ψ.source :=
    ⟨Φ.map_source' hΦ.mem_source, show Φ.symm (Φ p) ∈ Ψ.source by rwa [hsymm]⟩
  have hχ : ContDiffOn ℝ ∞ χ (Φ.target ∩ Φ.symm ⁻¹' Ψ.source) := contMDiffOn_iff_contDiffOn.1
    (Ψ.contMDiffOn.comp (Φ.symm.contMDiffOn.mono inter_subset_left) fun x hx => hx.2)
  have hχ' : ContDiffOn ℝ ∞ χ' (Ψ.target ∩ Ψ.symm ⁻¹' Φ.source) := contMDiffOn_iff_contDiffOn.1
    (Φ.contMDiffOn.comp (Ψ.symm.contMDiffOn.mono inter_subset_left) fun x hx => hx.2)
  -- the field in `Ψ` is that in `Φ`, carried over
  have hread : ∀ z ∈ Ψ.target ∩ Ψ.symm ⁻¹' Φ.source,
      (show E3 from mfderiv I (𝓡 3) Ψ (Ψ.symm z) (w (Ψ.symm z))) =
        fderiv ℝ χ (χ' z) (L (χ' z - Φ p)) := by
    intro z hz
    have hq : Ψ.symm z ∈ Φ.source := hz.2
    have hqs : Φ.symm (χ' z) = Ψ.symm z := Φ.left_inv' hq
    have hx : χ' z ∈ Φ.target := Φ.map_source' hq
    have hxΨ : Φ.symm (χ' z) ∈ Ψ.source := by rw [hqs]; exact Ψ.map_target' hz.1
    have hc := mfderiv_comp (χ' z) (g := Ψ) (f := Φ.symm) (Ψ.mdifferentiableAt (by simp) hxΨ)
      (Φ.symm.mdifferentiableAt (by simp) hx)
    rw [mfderiv_eq_fderiv] at hc
    rw [show fderiv ℝ χ (χ' z) = _ from hc]
    show _ = mfderiv I (𝓡 3) Ψ (Φ.symm (χ' z))
      (mfderiv (𝓡 3) I Φ.symm (χ' z) (L (χ' z - Φ p)))
    have hw : L (χ' z - Φ p) = (show E3 from mfderiv I (𝓡 3) Φ (Ψ.symm z) (w (Ψ.symm z))) := by
      rw [hΦ.read _ hq, hL]
      rfl
    rw [hw]
    show mfderiv I (𝓡 3) Ψ (Ψ.symm z) (w (Ψ.symm z)) = _
    rw [show mfderiv (𝓡 3) I Φ.symm (χ' z)
        (mfderiv I (𝓡 3) Φ (Ψ.symm z) (w (Ψ.symm z))) = w (Ψ.symm z) from
      mfderiv_symm_comp hq _]
    exact (congrArg (fun q => (show E →L[ℝ] E3 from mfderiv I (𝓡 3) Ψ q)
      (show E from w (Ψ.symm z))) hqs).symm
  have hA : DifferentiableAt ℝ (fun z => fderiv ℝ χ (χ' z)) z₀ := by
    refine DifferentiableAt.comp z₀ ?_ ((hχ'.contDiffAt (hS'o.mem_nhds hz₀)).differentiableAt
      (by simp))
    rw [hχ'0]
    exact (((hχ.contDiffAt (hSo.mem_nhds hx₀)).fderiv_right (m := 1)
      (WithTop.coe_le_coe.2 le_top))).differentiableAt
      one_ne_zero
  have hu : HasFDerivAt (fun z => L (χ' z - Φ p)) (L.comp (fderiv ℝ χ' z₀)) z₀ :=
    L.hasFDerivAt.comp z₀
      (((hχ'.contDiffAt (hS'o.mem_nhds hz₀)).differentiableAt (by simp)).hasFDerivAt.sub_const _)
  have hG := hA.hasFDerivAt.clm_apply hu
  refine ⟨_, hG.congr_of_eventuallyEq (Filter.eventually_of_mem (hS'o.mem_nhds hz₀) hread), ?_⟩
  have hzero : L (χ' z₀ - Φ p) = 0 := by rw [hχ'0, sub_self, map_zero]
  have hinv : (fderiv ℝ χ (χ' z₀)).comp (fderiv ℝ χ' z₀) = ContinuousLinearMap.id ℝ E3 := by
    have h1 : HasFDerivAt χ (fderiv ℝ χ (χ' z₀)) (χ' z₀) := by
      rw [hχ'0]
      exact ((hχ.contDiffAt (hSo.mem_nhds hx₀)).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hχ'.contDiffAt (hS'o.mem_nhds hz₀)).differentiableAt (by simp)).hasFDerivAt
    refine (h1.comp z₀ h2).unique ((hasFDerivAt_id z₀).congr_of_eventuallyEq ?_)
    filter_upwards [hS'o.mem_nhds hz₀] with z hz
    show Ψ (Φ.symm (Φ (Ψ.symm z))) = z
    rw [show Φ.symm (Φ (Ψ.symm z)) = Ψ.symm z from Φ.left_inv' hz.2]
    exact Ψ.right_inv' hz.1
  show LinearMap.det (_ : E3 →ₗ[ℝ] E3) = _
  rw [hzero]
  simp only [map_zero, add_zero]
  rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, LinearMap.det_comp]
  have hd := congrArg (fun T : E3 →L[ℝ] E3 => LinearMap.det (T : E3 →ₗ[ℝ] E3)) hinv
  simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ContinuousLinearMap.coe_id,
    LinearMap.det_id] at hd
  rw [show LinearMap.det (L : E3 →ₗ[ℝ] E3) = ∏ i, ε i from hLdet, mul_left_comm, hd, mul_one]

/-- The closure of a trajectory adds at most its two ends. -/
theorem closure_range_subset_insert {X : Type*} [TopologicalSpace X] [T2Space X] [RegularSpace X]
    {c : ℝ → X} {a b : X} (hc : Continuous c)
    (ha : Tendsto c atBot (𝓝 a)) (hb : Tendsto c atTop (𝓝 b)) :
    closure (range c) ⊆ insert a (insert b (range c)) := by
  intro x hx
  by_contra hxn
  simp only [mem_insert_iff, not_or] at hxn
  obtain ⟨Ua, hUa, hUac, hxa⟩ : ∃ U ∈ 𝓝 a, IsClosed U ∧ x ∉ U := by
    obtain ⟨U, ⟨hU, hUc⟩, hsub⟩ := (closed_nhds_basis a).mem_iff.1
      (isOpen_compl_singleton.mem_nhds (Ne.symm hxn.1 : a ≠ x))
    exact ⟨U, hU, hUc, fun h => hsub h rfl⟩
  obtain ⟨Ub, hUb, hUbc, hxb⟩ : ∃ U ∈ 𝓝 b, IsClosed U ∧ x ∉ U := by
    obtain ⟨U, ⟨hU, hUc⟩, hsub⟩ := (closed_nhds_basis b).mem_iff.1
      (isOpen_compl_singleton.mem_nhds (Ne.symm hxn.2.1 : b ≠ x))
    exact ⟨U, hU, hUc, fun h => hsub h rfl⟩
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.1 (ha.eventually hUa)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (hb.eventually hUb)
  have hsub : range c ⊆ Ua ∪ c '' Icc T₁ T₂ ∪ Ub := by
    rintro _ ⟨t, rfl⟩
    rcases le_total t T₁ with h | h
    · exact Or.inl (Or.inl (hT₁ t h))
    rcases le_total t T₂ with h' | h'
    · exact Or.inl (Or.inr ⟨t, ⟨h, h'⟩, rfl⟩)
    · exact Or.inr (hT₂ t h')
  rcases closure_minimal hsub ((hUac.union (isCompact_Icc.image hc).isClosed).union hUbc) hx with
    (h | ⟨t, -, h⟩) | h
  exacts [hxa h, hxn.2.2 ⟨t, h⟩, hxb h]

/-- The flow along a curve: a diffeomorphism, the identity outside the open set `N` of interior
points, that moves every point of an integral curve inside `N` back by the time `τ` and fixes the
zeros near it. -/
private theorem exists_flow_along [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
    (hw : ContMDiff I I.tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle I M)) {N A : Set M}
    (hNo : IsOpen N) (hNi : N ⊆ I.interior M) (hA : IsClosed A) (hAN : A ⊆ N) (τ : ℝ) :
    ∃ ψ : M ≃ₘ⟮I, I⟯ M, (∀ q ∉ N, ψ q = q) ∧
      ∀ c : ℝ → M, IsMIntegralCurve c w → (∀ t, c t ∈ A) → ∀ t, ψ (c t) = c (t - τ) := by
  obtain ⟨V, hVo, hAV, hVN⟩ := normal_exists_closure_subset hA hNo hAN
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) I
    hVo.isClosed_compl hA (disjoint_left.2 fun x hx hxA => hx (hAV hxA))
  let v : ∀ q : M, TangentSpace I q := (χ : M → ℝ) • w
  have hv : ContMDiff I I.tangent ∞
      fun q => (⟨q, v q⟩ : TangentBundle I M) :=
    χ.contMDiff.smul_section hw
  obtain ⟨Θ, hΘ, hΘ0, -, hΘadd, hΘout, hΘin, hΘu⟩ := exists_contMDiff_flow hv
    isClosed_closure.isCompact (K := closure V) (fun x hx => hNi (hVN hx)) fun x hx => by
      show χ x • w x = 0
      rw [hχ0.self_of_nhdsSet x fun h => hx (subset_closure h), zero_smul]
  have hinv : ∀ s x, Θ s (Θ (-s) x) = x := fun s x => by rw [← hΘadd, add_neg_cancel, hΘ0]
  refine ⟨{ toFun := Θ (-τ), invFun := Θ τ, left_inv := hinv τ,
            right_inv := fun x => by simpa using hinv (-τ) x,
            contMDiff_toFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id),
            contMDiff_invFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id) },
    fun q hq => hΘout _ q fun h => hq (hVN h), fun c hc hcA t => ?_⟩
  have hcurve : IsMIntegralCurve (fun s => c (s + t)) v := fun s => by
    show HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => c (s + t)) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (c (s + t))))
    rw [show v (c (s + t)) = w (c (s + t)) by
      show χ (c (s + t)) • w (c (s + t)) = _
      rw [hχ1.self_of_nhdsSet _ (hcA _), one_smul]]
    exact hc.comp_add t s
  have h := hΘu _ (-(|τ| + 1)) (|τ| + 1)
    ⟨by linarith [abs_nonneg τ], by linarith [abs_nonneg τ]⟩ (hcurve.isMIntegralCurveOn _) (-τ)
    ⟨by linarith [le_abs_self τ], by linarith [neg_abs_le τ]⟩
  show Θ (-τ) (c t) = c (t - τ)
  simp only [zero_add] at h
  rw [← h, neg_add_eq_sub]

/-- **A chart about a trajectory.**  Inside every open set of interior points containing the
closure of a trajectory between two different diagonal zeros there is a flat chart in which the two
zeros are `m - n` and `m + n` and which contains the closed ball of radius `3 ‖n‖` about `m`, the
trajectory being in the open one. -/
theorem exists_straight_chart [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
    (hw : ContMDiff I I.tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle I M)) {c : ℝ → M} {a b : M}
    (hc : IsMIntegralCurve c w) (ha : Tendsto c atBot (𝓝 a)) (hb : Tendsto c atTop (𝓝 b))
    (hne : ∀ t, w (c t) ≠ 0) (hab : a ≠ b) (hwa : w a = 0) (hwb : w b = 0)
    {Φa₀ Φb₀ : PartialDiffeomorph I (𝓡 3) M E3 ∞} {εa εb : Fin 3 → ℝ}
    (hΦa : IsDiagonalAt w Φa₀ a εa) (hΦb : IsDiagonalAt w Φb₀ b εb) {N : Set M}
    (hNo : IsOpen N) (hNi : N ⊆ I.interior M) (hN : closure (range c) ⊆ N) :
    ∃ (Φ : PartialDiffeomorph I (𝓡 3) M E3 ∞) (m n : E3), n ≠ 0 ∧
      closedBall m (3 * ‖n‖) ⊆ Φ.target ∧ Φ.source ⊆ N ∧ a ∈ Φ.source ∧ b ∈ Φ.source ∧
      Φ a = m - n ∧ Φ b = m + n ∧ closure (range c) ⊆ Φ.symm '' ball m (3 * ‖n‖) := by
  classical
  have haN : a ∈ N := hN (mem_closure_of_tendsto ha (Eventually.of_forall mem_range_self))
  have hbN : b ∈ N := hN (mem_closure_of_tendsto hb (Eventually.of_forall mem_range_self))
  have hcN : ∀ t, c t ∈ N := fun t => hN (subset_closure (mem_range_self t))
  -- the two ends
  let Φa := flatRestrict Φa₀ hNo
  let Φb := flatRestrict Φb₀ hNo
  have haΦ : a ∈ Φa.source := ⟨hΦa.mem_source, haN⟩
  have hbΦ : b ∈ Φb.source := ⟨hΦb.mem_source, hbN⟩
  obtain ⟨R, hR, hRt⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Φa.open_target.mem_nhds (Φa.map_source' haΦ))
  obtain ⟨R', hR', hRt'⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Φb.open_target.mem_nhds (Φb.map_source' hbΦ))
  have hlima : Tendsto (fun t => Φa (c t)) atBot (𝓝 (Φa a)) :=
    (Φa.contMDiffOn.continuousOn.continuousAt (Φa.open_source.mem_nhds haΦ)).tendsto.comp ha
  have hlimb : Tendsto (fun t => Φb (c t)) atTop (𝓝 (Φb b)) :=
    (Φb.contMDiffOn.continuousOn.continuousAt (Φb.open_source.mem_nhds hbΦ)).tendsto.comp hb
  obtain ⟨Ta, hTa, hTaR⟩ := (((hΦa.restrict hNo haN).eventually_eq_exp_smul_atBot hc ha).and
      (hlima.eventually (ball_mem_nhds _ (half_pos hR)))).exists
  obtain ⟨Tb, ⟨hTb, hTbR⟩, hTab⟩ := ((((hΦb.restrict hNo hbN).eventually_eq_exp_smul_atTop hc
    hb).and (hlimb.eventually (ball_mem_nhds _ hR'))).and
      (eventually_ge_atTop Ta)).exists
  set xa := Φa a
  set xb := Φb b
  set ξa := Φa (c Ta) - xa
  set ξb := Φb (c Tb) - xb
  rw [dist_eq_norm] at hTaR hTbR
  have hcTa : c Ta ∈ Φa.source := (hTa Ta le_rfl).1
  have hξa : ξa ≠ 0 := fun h => hne Ta <| by
    rw [Φa.injOn hcTa haΦ (sub_eq_zero.1 h)]; exact hwa
  have hinA : ∀ s ∈ Icc (0 : ℝ) 1, xa + s • ξa ∈ Φa.target := fun s hs => hRt <| by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    nlinarith [norm_nonneg ξa, hs.2]
  have hinB : ∀ s ∈ Icc (0 : ℝ) 1, xb + s • ξb ∈ Φb.target := fun s hs => hRt' <| by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    nlinarith [norm_nonneg ξb, hs.2]
  have hsymA : ∀ t ≤ Ta, Φa.symm (xa + Real.exp (t - Ta) • ξa) = c t := fun t ht => by
    rw [← (hTa t ht).2]; exact Φa.left_inv' (hTa t ht).1
  have hsymB : ∀ t, Tb ≤ t → Φb.symm (xb + Real.exp (Tb - t) • ξb) = c t := fun t ht => by
    rw [← (hTb t ht).2]; exact Φb.left_inv' (hTb t ht).1
  have hexp : ∀ s ∈ Ioc (0 : ℝ) 1, Tb ≤ Tb - Real.log s ∧
      Real.exp (Tb - (Tb - Real.log s)) = s := fun s hs =>
    ⟨by linarith [Real.log_nonpos hs.1.le hs.2], by rw [sub_sub_cancel, Real.exp_log hs.1]⟩
  -- the first part of the trajectory is compact and misses the second zero
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun t => (hc t).continuousAt
  let Early : Set M := c '' Icc Ta Tb ∪ (fun s : ℝ => Φa.symm (xa + s • ξa)) '' Icc 0 1
  have hEarlyC : IsCompact Early := (isCompact_Icc.image hcc).union
    (isCompact_Icc.image_of_continuousOn (Φa.symm.contMDiffOn.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hinA))
  have haEarly : a ∈ Early := Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by
    simpa [xa] using Φa.left_inv' haΦ⟩
  have hcEarly : ∀ t ≤ Tb, c t ∈ Early := fun t ht => by
    rcases le_total Ta t with h | h
    · exact Or.inl ⟨t, ⟨h, ht⟩, rfl⟩
    · exact Or.inr ⟨Real.exp (t - Ta), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩,
        hsymA t h⟩
  have hEarlyA : Early ⊆ insert a (range c) := by
    rintro q (⟨t, -, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact Or.inr ⟨t, rfl⟩
    · rcases hs.1.eq_or_lt with rfl | hs0
      · exact Or.inl (by simpa [xa] using Φa.left_inv' haΦ)
      · refine Or.inr ⟨Ta + Real.log s, ?_⟩
        rw [← hsymA _ (by linarith [Real.log_nonpos hs.1 hs.2]), add_sub_cancel_left,
          Real.exp_log hs0]
  have hbEarly : b ∉ Early := fun h => by
    rcases hEarlyA h with h | ⟨t, ht⟩
    · exact hab h.symm
    · exact hne t (ht.symm ▸ hwb)
  -- the whole trajectory with its ends
  let A : Set M := Early ∪ (fun s : ℝ => Φb.symm (xb + s • ξb)) '' Icc 0 1
  have hAc : IsCompact A := hEarlyC.union (isCompact_Icc.image_of_continuousOn
    (Φb.symm.contMDiffOn.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hinB))
  have hcA : ∀ t, c t ∈ A := fun t => by
    rcases le_total t Tb with h | h
    · exact Or.inl (hcEarly t h)
    · exact Or.inr ⟨Real.exp (Tb - t), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩,
        hsymB t h⟩
  have hAN : A ⊆ N := by
    rintro q (hq | ⟨s, hs, rfl⟩)
    · rcases hEarlyA hq with rfl | ⟨t, rfl⟩
      exacts [haN, hcN t]
    · exact (Φb.map_target' (hinB s hs)).2
  -- the push at the second zero
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((Φb.symm.contMDiffOn.continuousOn.isOpen_inter_preimage Φb.open_target
      hEarlyC.isClosed.isOpen_compl).mem_nhds (show xb ∈ _ from ⟨Φb.map_source' hbΦ, by
        show Φb.symm (Φb b) ∉ Early
        rw [show Φb.symm (Φb b) = b from Φb.left_inv' hbΦ]; exact hbEarly⟩))
  let β : ContDiffBump xb := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  have hβd : ContDiff ℝ ∞ (β : E3 → ℝ) := β.contDiff
  obtain ⟨L, hL⟩ := hβd.lipschitzWith_of_hasCompactSupport β.hasCompactSupport (by simp)
  set lam : ℝ := 1 / (L * ‖ξb‖ + 2)
  have hden : 0 < (L : ℝ) * ‖ξb‖ + 2 := by positivity
  have hlam : 0 < lam ∧ lam < 1 ∧ lam * L * ‖ξb‖ < 1 := by
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_lt_one hden]; linarith [mul_nonneg L.coe_nonneg (norm_nonneg ξb)]
    · rw [mul_assoc, div_mul_eq_mul_div, one_mul, div_lt_one hden]; linarith
  let g : E3 → E3 := fun x => (lam * β x) • ξb
  have hgd : ContDiff ℝ ∞ g := (contDiff_const.mul hβd).smul contDiff_const
  have hgL : LipschitzWith (lam * L * ‖ξb‖).toNNReal g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, ← sub_smul, norm_smul, ← mul_sub,
      Real.norm_eq_abs, abs_mul, abs_of_pos hlam.1]
    have h1 := hL.dist_le_mul x y
    rw [Real.dist_eq] at h1
    calc lam * |β x - β y| * ‖ξb‖ ≤ lam * (L * dist x y) * ‖ξb‖ := by gcongr
      _ = lam * L * ‖ξb‖ * dist x y := by ring
  have hg0 : ∀ z ∉ closedBall xb ρ, g z = 0 := fun z hz => by
    have : β z = 0 := β.zero_of_le_dist (by simpa [mem_closedBall] using (not_le.1 hz).le)
    simp [g, this]
  obtain ⟨φ, hφb, hφfix⟩ := exists_diffeomorph_flatPush Φb (isCompact_closedBall xb ρ)
    (hρsub.trans inter_subset_left) hgd hgL (Real.toNNReal_lt_one.2 hlam.2.2) hg0
  have hφEarly : ∀ q ∈ Early, φ q = q := fun q hq => hφfix q fun ⟨z, hz, hzq⟩ =>
    (hρsub hz).2 (show Φb.symm z ∈ Early from hzq ▸ hq)
  -- along the segment the push moves the parameter into `[lam, 1]`
  let k : ℝ → ℝ := fun s => s + lam * β (xb + s • ξb)
  have hk : StrictMono k := fun s t hst => by
    have h1 := hL.dist_le_mul (xb + s • ξb) (xb + t • ξb)
    rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs, abs_sub_comm s t, abs_of_pos (sub_pos.2 hst)] at h1
    have h2 : lam * (β (xb + s • ξb) - β (xb + t • ξb)) ≤ lam * L * ‖ξb‖ * (t - s) :=
      calc lam * (β (xb + s • ξb) - β (xb + t • ξb)) ≤ lam * (L * ((t - s) * ‖ξb‖)) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) hlam.1.le
        _ = lam * L * ‖ξb‖ * (t - s) := by ring
    show s + _ < t + _
    nlinarith [hlam.2.2]
  have hk0 : k 0 = lam := by
    simp [k, β.one_of_mem_closedBall (x := xb) (mem_closedBall_self β.rIn_pos.le)]
  have hk1 : k 1 = 1 := by
    have h1 : β (xb + ξb) = 0 := β.zero_of_le_dist <| le_of_not_gt fun h =>
      (hρsub (mem_closedBall.2 h.le)).2 (by
        show Φb.symm (xb + ξb) ∈ Early
        rw [show xb + ξb = Φb (c Tb) from add_sub_cancel _ _,
          show Φb.symm (Φb (c Tb)) = c Tb from Φb.left_inv' (hTb Tb le_rfl).1]
        exact hcEarly Tb le_rfl)
    simp [k, h1]
  have hkI : ∀ s ∈ Icc (0 : ℝ) 1, k s ∈ Icc lam 1 := fun s hs =>
    ⟨hk0 ▸ hk.monotone hs.1, hk1 ▸ hk.monotone hs.2⟩
  set T₁ : ℝ := Tb - Real.log lam
  have hpush : ∀ s ∈ Icc (0 : ℝ) 1, ∃ t ≤ T₁, φ (Φb.symm (xb + s • ξb)) = c t ∧
      t = Tb - Real.log (k s) := fun s hs => by
    have hks := hkI s hs
    have hks0 : 0 < k s := hlam.1.trans_le hks.1
    refine ⟨_, sub_le_sub_left (Real.log_le_log hlam.1 hks.1) _, ?_, rfl⟩
    obtain ⟨hsrc, heq⟩ := hφb (Φb.symm (xb + s • ξb)) (Φb.map_target' (hinB s hs))
    obtain ⟨hTle, hTexp⟩ := hexp (k s) ⟨hks0, hks.2⟩
    refine Φb.injOn hsrc (hTb _ hTle).1 (heq.trans ?_)
    rw [show Φb (Φb.symm (xb + s • ξb)) = xb + s • ξb from Φb.right_inv' (hinB s hs),
      (hTb _ hTle).2, hTexp]
    simp only [g, k]
    rw [add_smul, add_assoc]
  -- the flow back to the first chart
  obtain ⟨ψ, hψfix, hψ⟩ := exists_flow_along hw hNo hNi hAc.isClosed hAN (T₁ - Ta)
  have hψa : ψ a = a := by
    have hlim : Tendsto (fun t => ψ (c t)) atBot (𝓝 (ψ a)) :=
      (ψ.contMDiff.continuous.tendsto a).comp ha
    refine tendsto_nhds_unique hlim ((ha.comp (tendsto_atBot_add_const_right atBot (-(T₁ - Ta))
      tendsto_id)).congr fun t => ?_)
    simp [hψ c hc hcA t, sub_eq_add_neg]
  let Φ := flatComp (flatComp Φa ψ) φ
  -- the whole trajectory is on the segment
  have hearly : ∀ t ≤ T₁, ∃ s ∈ Ioc (0 : ℝ) 1,
      ψ (c t) ∈ Φa.source ∧ Φa (ψ (c t)) = xa + s • ξa := fun t ht => by
    rw [hψ c hc hcA t]
    exact ⟨_, ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩, hTa _ (by linarith)⟩
  have honseg : ∀ t, c t ∈ Φ.source ∧ ∃ s ∈ Icc (0 : ℝ) 1, Φ (c t) = xa + s • ξa := fun t => by
    obtain ⟨t', ht', heq⟩ : ∃ t' ≤ T₁, φ (c t) = c t' := by
      rcases le_total t Tb with h | h
      · exact ⟨t, h.trans (by linarith [Real.log_nonpos hlam.1.le hlam.2.1.le]),
          hφEarly _ (hcEarly t h)⟩
      · obtain ⟨t', ht', heq, -⟩ := hpush (Real.exp (Tb - t))
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
        exact ⟨t', ht', by rw [← hsymB t h]; exact heq⟩
    obtain ⟨s, hs, hsrc, hval⟩ := hearly t' ht'
    refine ⟨show ψ (φ (c t)) ∈ Φa.source by rw [heq]; exact hsrc, s, Ioc_subset_Icc_self hs, ?_⟩
    show Φa (ψ (φ (c t))) = _
    rw [heq]; exact hval
  have hΦa0 : a ∈ Φ.source ∧ Φ a = xa := by
    refine ⟨show ψ (φ a) ∈ Φa.source by rw [hφEarly a haEarly, hψa]; exact haΦ, ?_⟩
    show Φa (ψ (φ a)) = _
    rw [hφEarly a haEarly, hψa]
  have hΦb1 : b ∈ Φ.source ∧ Φ b = xa + ξa := by
    obtain ⟨t, -, heq, hteq⟩ := hpush 0 ⟨le_rfl, zero_le_one⟩
    rw [zero_smul, add_zero, show Φb.symm xb = b from Φb.left_inv' hbΦ] at heq
    rw [hk0] at hteq
    have hψb : ψ (φ b) = c Ta := by
      rw [heq, hψ c hc hcA t, hteq, sub_sub_cancel]
    exact ⟨show ψ (φ b) ∈ Φa.source by rw [hψb]; exact hcTa,
      show Φa (ψ (φ b)) = _ by rw [hψb]; exact (add_sub_cancel _ _).symm⟩
  refine ⟨Φ, xa + (1 / 2 : ℝ) • ξa, (1 / 2 : ℝ) • ξa, smul_ne_zero (by norm_num) hξa, ?_, ?_,
    hΦa0.1, hΦb1.1, by rw [hΦa0.2, add_sub_cancel_right], by
      rw [hΦb1.2, add_assoc, ← add_smul]; norm_num, ?_⟩
  · intro z hz
    show z ∈ Φa.target
    refine hRt (mem_closedBall.2 ?_)
    rw [mem_closedBall, norm_smul] at hz
    have h1 : dist (xa + (1 / 2 : ℝ) • ξa) xa = 1 / 2 * ‖ξa‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul]; norm_num
    norm_num at hz
    linarith [dist_triangle z (xa + (1 / 2 : ℝ) • ξa) xa]
  · intro q hq
    by_contra hqN
    have hφq : φ q = q := hφfix q fun ⟨z, hz, hzq⟩ =>
      hqN (show q ∈ Φb.source from hzq ▸ (show Φb.symm z ∈ Φb.source from
        Φb.map_target' (hρsub hz).1)).2
    have hq' : ψ (φ q) ∈ N := hq.2
    rw [hφq, hψfix q fun h => hqN h] at hq'
    exact hqN hq'
  · have hseg : ∀ s ∈ Icc (0 : ℝ) 1, xa + s • ξa ∈ ball (xa + (1 / 2 : ℝ) • ξa)
        (3 * ‖(1 / 2 : ℝ) • ξa‖) := fun s hs => by
      rw [mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, norm_smul,
        Real.norm_eq_abs]
      have h1 : |s - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h2 : 0 < ‖ξa‖ := norm_pos_iff.2 hξa
      norm_num
      nlinarith
    have hK : IsCompact ((fun s : ℝ => Φ.symm (xa + s • ξa)) '' Icc 0 1) :=
      isCompact_Icc.image_of_continuousOn
        (Φ.symm.contMDiffOn.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hinA)
    refine (closure_minimal ?_ hK.isClosed).trans ?_
    · rintro _ ⟨t, rfl⟩
      obtain ⟨hsrc, s, hs, hval⟩ := honseg t
      exact ⟨s, hs, by
        show Φ.symm (xa + s • ξa) = c t
        rw [← hval]; exact Φ.left_inv' hsrc⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨_, hseg s hs, rfl⟩

end Manifold
