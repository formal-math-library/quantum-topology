import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.SaddleArc
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BasinChart
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SourceBasin

/-!
# A source and the saddles fed by it

A flow with a linear source and linear saddles of index one whose branches all come from the
source, on a manifold of any dimension. The points coming from the source fill a copy of space on
which the flow is dilation.

## Main definitions

* `Canon.IsLowSystem`: a source and saddles of index one fed by it.
* `Canon.lowBasin`: the points coming from them.
* `Canon.IsPositiveBasinMap`: an identification of space with the basin of a source.

## Main results

* `Canon.IsLowSystem.exists_isPositiveBasinMap`
-/

noncomputable section

open Set Function Filter Metric Module Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ}

/-- Space with one coordinate reversed. -/
def reverseAxis (k : Fin n) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun l =>
    if l = k then LinearIsometryEquiv.neg ℝ else
      LinearIsometryEquiv.refl ℝ ℝ).toContinuousLinearEquiv

/-- The coordinates of a reversed vector. -/
theorem reverseAxis_apply (k l : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    reverseAxis k y l = if l = k then -y l else y l := by
  by_cases h : l = k <;> simp [reverseAxis, h]

/-- Reversing an axis is an involution. -/
theorem reverseAxis_reverseAxis (k : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    reverseAxis k (reverseAxis k y) = y := by
  ext l; by_cases h : l = k <;> simp [reverseAxis_apply, h]

/-- Reversing one axis has determinant minus one. -/
theorem det_reverseAxis (k : Fin n) :
    LinearMap.det (reverseAxis k : EuclideanSpace ℝ (Fin n) →L[ℝ] _).toLinearMap = -1 := by
  classical
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h : LinearMap.toMatrix b b (reverseAxis k : EuclideanSpace ℝ (Fin n) →L[ℝ] _).toLinearMap =
      Matrix.diagonal fun l => if l = k then (-1 : ℝ) else 1 := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe, reverseAxis_apply,
      Matrix.diagonal_apply, PiLp.single_apply]
    by_cases hij : i = j <;> by_cases hik : i = k <;> simp_all
  rw [← LinearMap.det_toMatrix b, h, Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ k]
  simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A smooth field with its flow, a linear source `p` and distinct linear saddles `v u` of index
one, every branch into which comes from `p`. -/
structure IsLowSystem (X : M → EuclideanSpace ℝ (Fin n)) (φ : ℝ → M → M) (p : M) {κ : Type*}
    (v : κ → M) : Prop where
  /-- The flow of the field. -/
  isFlow : IsFlowOf φ X
  /-- The field is smooth. -/
  contMDiff_field : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
    fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)
  /-- The source is linear. -/
  source : IsLinearZero X p 0
  /-- The saddles are linear of index one. -/
  saddle : ∀ u, IsLinearZero X (v u) 1
  /-- The saddles are distinct. -/
  injective : Injective v
  /-- The branches come from the source. -/
  branch : ∀ u x, x ≠ v u → Tendsto (fun t => φ t x) atTop (𝓝 (v u)) →
    Tendsto (fun t => φ t x) atBot (𝓝 p)

/-- The points that come from the source or from one of the saddles. -/
def lowBasin (φ : ℝ → M → M) (p : M) {κ : Type*} (v : κ → M) : Set M :=
  {x | Tendsto (fun t => φ t x) atBot (𝓝 p) ∨ ∃ u, Tendsto (fun t => φ t x) atBot (𝓝 (v u))}

/-- An identification of space with the basin of a source, turning dilations into the flow, that
is positive at every point. -/
structure IsPositiveBasinMap (o : ManifoldOrientation (𝓡 n) M) (φ : ℝ → M → M) (p : M)
    (E : EuclideanSpace ℝ (Fin n) → M) : Prop extends IsBasinMap φ p E where
  positive : ∀ y, PreservesOrientationAt (standardOrientation n) o E y

namespace IsPositiveBasinMap

variable {o : ManifoldOrientation (𝓡 n) M} {φ : ℝ → M → M} {p : M}
  {E : EuclideanSpace ℝ (Fin n) → M} (hE : IsPositiveBasinMap o φ p E)
include hE

/-- The inverse preserves orientations. -/
theorem preservesOrientationAt_invFun {x : M} (hx : x ∈ range E) :
    PreservesOrientationAt o (standardOrientation n) (invFun E) x := by
  obtain ⟨y, rfl⟩ := hx
  exact (hE.positive y).of_comp_right
    ((preservesOrientationAt_id y).congr
      (.of_forall fun z => leftInverse_invFun hE.injective z))
    ((hE.isLocalDiffeomorphAt_invFun (mem_range_self y)).mdifferentiableAt (by simp))
    ((hE.isLocalDiffeomorph y).mdifferentiableAt (by simp))

end IsPositiveBasinMap

/-- A linear zero of index less than the dimension has a linear chart with positive inverse and a
box in its target. -/
theorem exists_positive_linearChart (o : ManifoldOrientation (𝓡 n) M)
    {X : M → EuclideanSpace ℝ (Fin n)} {p : M} {i : ℕ} (hp : IsLinearZero X p i) (hn : 0 < n) :
    ∃ c, IsLinearChart X p i c ∧ PreservesOrientationAt (standardOrientation n) o c.symm 0 ∧
      ∃ r, 0 < r ∧ coordBox r ⊆ c.target := by
  have hfin : ∀ {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))},
      IsLinearChart X p i c → ∃ r, 0 < r ∧ coordBox r ⊆ c.target := fun {c} hc =>
    exists_coordBox_subset (c.open_target.mem_nhds (hc.map_center ▸ c.map_source hc.mem_source))
  obtain ⟨c, hc⟩ := hp.exists_chart
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ c.target := hc.map_center ▸ c.map_source hc.mem_source
  rcases preservesOrientationAt_or_neg (o := standardOrientation n) (o' := o)
    (bijective_differential (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hc.mem_atlas h0)
      (by simp)) with h | h
  · exact ⟨c, hc, h, hfin hc⟩
  set R := reverseAxis (⟨n - 1, by omega⟩ : Fin n)
  have hR : ∀ y, R (rateMap i y) = rateMap i (R y) := fun y => by
    ext l; simp [R, rateMap, reverseAxis_apply]
  have hχ := GraphSplitting.isLinearChart_transHomeomorph hc hR
  refine ⟨_, hχ, ?_, hfin hχ⟩
  show PreservesOrientationAt (standardOrientation n) o (c.symm ∘ R.symm) 0
  have hz : R.symm 0 = 0 := map_zero _
  have hg : PreservesOrientationAt (-standardOrientation n) o c.symm (R.symm 0) := by
    rw [hz]; exact preservesOrientationAt_neg_left_iff.2 h
  have hgd : MDifferentiableAt (𝓡 n) (𝓡 n) c.symm (R.symm 0) := by
    rw [hz]
    exact (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hc.mem_atlas h0).mdifferentiableAt
      (by simp)
  refine PreservesOrientationAt.comp hg ?_ hgd R.symm.differentiableAt.mdifferentiableAt
  have hd : differential (𝓡 n) (𝓡 n) R.symm 0 = (R.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) := by
    show mfderiv (𝓡 n) (𝓡 n) R.symm 0 = _
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
  have hb : Bijective (differential (𝓡 n) (𝓡 n) (⇑R.symm) 0) := by
    rw [hd]; exact R.symm.bijective
  refine (preservesOrientationAt_or_neg hb).resolve_left fun hpos => ?_
  have hpos' : PreservesOrientation (R.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _).toLinearMap
      (euclideanOrientation n) (euclideanOrientation n) := by
    rw [← hd]; exact hpos
  have hs : R.symm = R := ContinuousLinearEquiv.ext (funext fun y => by
    rw [R.symm_apply_eq]; exact (reverseAxis_reverseAxis _ y).symm)
  rw [preservesOrientation_self_iff_det_pos, hs, det_reverseAxis] at hpos'
  linarith

namespace IsLowSystem

variable [T2Space M] {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M} {p : M} {κ : Type*}
  {v : κ → M}

/-- The source is fixed. -/
theorem flow_source (h : IsLowSystem X φ p v) (t : ℝ) : φ t p = p := by
  obtain ⟨c, hc⟩ := h.source.exists_chart
  exact hc.flow_center h.isFlow h.contMDiff_field t

/-- The saddles are fixed. -/
theorem flow_saddle (h : IsLowSystem X φ p v) (u : κ) (t : ℝ) : φ t (v u) = v u := by
  obtain ⟨c, hc⟩ := (h.saddle u).exists_chart
  exact hc.flow_center h.isFlow h.contMDiff_field t

/-- Only the source tends to the source in the future. -/
theorem eq_source_of_tendsto_atTop (h : IsLowSystem X φ p v) {x : M}
    (hx : Tendsto (fun t => φ t x) atTop (𝓝 p)) : x = p := by
  obtain ⟨c, hc⟩ := h.source.exists_chart
  obtain ⟨r, hr, hsub⟩ :=
    exists_coordBox_subset (c.open_target.mem_nhds (hc.map_center ▸ c.map_source hc.mem_source))
  obtain ⟨t, ht, -, h0⟩ := (hc.tendsto_atTop_iff h.isFlow h.contMDiff_field hr hsub).1 hx
  have e : φ t x = p := by
    rw [← c.left_inv ht, ← c.left_inv hc.mem_source, hc.map_center]
    congr 1
    ext l
    simpa using h0 l (morseSign_eq_one_iff.2 (Nat.zero_le _))
  rw [← h.isFlow.neg_apply t x, e, h.flow_source]

/-- The saddles differ from the source, provided that there is a first axis. -/
theorem saddle_ne_source (h : IsLowSystem X φ p v) (u : κ) : v u ≠ p := fun e => by
  obtain ⟨hn, -⟩ := h.saddle u
  obtain ⟨c, hc⟩ := (h.saddle u).exists_chart
  obtain ⟨r, hr, hsub⟩ :=
    exists_coordBox_subset (c.open_target.mem_nhds (hc.map_center ▸ c.map_source hc.mem_source))
  set y : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ r
  have hy : y ∈ coordBox r := fun l => by
    by_cases hl : l = ⟨0, by omega⟩ <;> simp [y, hl, abs_of_pos hr, hr.le]
  have hlim : Tendsto (fun t => φ t (c.symm y)) atTop (𝓝 (v u)) := by
    refine (hc.tendsto_atTop_iff h.isFlow h.contMDiff_field hr hsub).2 ⟨0, ?_⟩
    rw [h.isFlow.map_zero, c.right_inv (hsub hy)]
    refine ⟨c.map_target (hsub hy), hy, fun l hl => ?_⟩
    rw [morseSign_eq_one_iff] at hl
    simp [y, show l ≠ ⟨0, by omega⟩ from fun e' => by simp [e'] at hl]
  have := h.eq_source_of_tendsto_atTop (e ▸ hlim)
  have hyv : y = 0 := by
    rw [← c.right_inv (hsub hy), this, ← e, hc.map_center]
  simpa [y, hr.ne'] using congrArg (fun z : EuclideanSpace ℝ (Fin n) => z ⟨0, by omega⟩) hyv

/-- The source comes from itself. -/
theorem tendsto_source (h : IsLowSystem X φ p v) :
    Tendsto (fun t => φ t p) atBot (𝓝 p) := by
  simp only [h.flow_source]; exact tendsto_const_nhds

/-- The basin of the source is a positively oriented copy of space. -/
theorem exists_isPositiveBasinMap (h : IsLowSystem X φ p v) (o : ManifoldOrientation (𝓡 n) M)
    (hn : 0 < n) : ∃ E, IsPositiveBasinMap o φ p E := by
  obtain ⟨c, hc, hpos, -⟩ := exists_positive_linearChart o h.source hn
  obtain ⟨E, hE, hnear⟩ := hc.exists_isBasinMap h.isFlow h.contMDiff_field
  exact ⟨E, hE, fun y => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun z _ => (hE.isLocalDiffeomorph z).contMDiffAt.of_le (by simp))
    (fun z _ => bijective_differential (hE.isLocalDiffeomorph z) (by simp)) (mem_univ 0)
    (hpos.congr hnear) (mem_univ y)⟩

end IsLowSystem

end Canon

end
