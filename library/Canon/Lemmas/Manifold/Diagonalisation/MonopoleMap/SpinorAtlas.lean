/-
Cut-off frames of a spin-c structure, and sections read as continuous functions.
-/
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.SpinorForms
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartNorm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Cut-off frames of a spin-c structure

On a closed four-manifold finitely many smooth functions `cut k`, with squares summing to one and
each supported where a chart and a frame are both defined, turn spinor fields into functions with
values in a fixed Euclidean space without changing pointwise norms.  The functions `ext k` are one
on the supports of the `cut k` and have the same property of support.

## Main results

* `Manifold.SpincStructureFour.SpinorAtlas`: the cut-off frames.
* `Manifold.SpincStructureFour.exists_spinorAtlas`: they exist.
* `Manifold.SpincStructureFour.SpinorAtlas.plusField`, `minusField`: spinors as functions, with
  `norm_plusField`.
-/

open Bundle Matrix Module Set Function Filter SeibergWitten
open scoped Manifold ContDiff Matrix Topology RealInnerProductSpace

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth cut-off times a function that is smooth where the cut-off lives is smooth. -/
theorem contMDiff_smul_of_tsupport {χ : M → ℝ} (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) {W : Set M}
    (hW : IsOpen W) (hsub : tsupport χ ⊆ W) {f : M → F}
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, F) ∞ f W) :
    ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ fun x => χ x • f x :=
  contMDiff_of_tsupport fun _ hx =>
    hχ.contMDiffAt.smul (hf.contMDiffAt (hW.mem_nhds (hsub (tsupport_smul_subset_left χ f hx))))

namespace SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- Cut-off frames: finitely many pairs of a chart and a frame with cut-off functions whose
squares sum to one and with functions equal to one on their supports. -/
structure SpinorAtlas where
  /-- The number of frames. -/
  count : ℕ
  /-- The centres of the charts. -/
  center : Fin count → M
  /-- The frames. -/
  index : Fin count → S.Index
  /-- The cut-off functions. -/
  cut : Fin count → M → ℝ
  /-- Functions equal to one on their supports. -/
  ext : Fin count → M → ℝ
  /-- The cut-off functions are smooth. -/
  contMDiff_cut : ∀ k, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (cut k)
  /-- The functions equal to one are smooth. -/
  contMDiff_ext : ∀ k, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ext k)
  /-- They live where the chart and the frame are defined. -/
  tsupport_ext : ∀ k,
    tsupport (ext k) ⊆ (chartAt (EuclideanSpace ℝ (Fin 4)) (center k)).source ∩ S.baseSet (index k)
  /-- They are one on the supports of the cut-off functions. -/
  ext_eq_one : ∀ k, ∀ x ∈ tsupport (cut k), ext k x = 1
  /-- The squares of the cut-off functions sum to one. -/
  sum_sq_cut : ∀ x, ∑ k, cut k x ^ 2 = 1

/-- **Cut-off frames exist** on a closed manifold. -/
theorem exists_spinorAtlas [T2Space M] [CompactSpace M] : Nonempty S.SpinorAtlas := by
  set V := fun x : M => (chartAt (EuclideanSpace ℝ (Fin 4)) x).source ∩ S.baseSet (S.indexAt x)
    with hV
  have hVx : ∀ x, V x ∈ 𝓝 x := fun x =>
    ((chartAt _ x).open_source.inter (S.isOpen_baseSet _)).mem_nhds
      ⟨mem_chart_source _ x, S.mem_baseSet_at x⟩
  choose f hf using fun x => (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) x).mem_iff.1 (hVx x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M => {y | 7 / 8 < f x y})
    (fun x => isOpen_lt continuous_const (f x).continuous)
    fun x _ => mem_iUnion.2 ⟨x, by simp only [mem_ofPred_eq, (f x).eq_one]; norm_num⟩
  set e := t.equivFin
  set b : Fin t.card → M → ℝ := fun k => ⇑(f (e.symm k : M)) with hb
  have hbs : ∀ k, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (b k) := fun k => (f (e.symm k : M)).contMDiff
  set h := fun (k : Fin t.card) (y : M) => Real.smoothTransition (2 * b k y - 1) with hh
  set θ := fun (k : Fin t.card) (y : M) => Real.smoothTransition (4 * b k y - 1) with hθ
  have hsm : ∀ (c : ℝ) k, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun y => Real.smoothTransition (c * b k y - 1) :=
    fun c k => (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.comp (hbs k)
  have hpos : ∀ y, 0 < ∑ k, h k y ^ 2 := fun y => by
    obtain ⟨x, hx, hy⟩ : ∃ x ∈ t, 7 / 8 < f x y := by simpa using ht (mem_univ y)
    refine Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨e ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
    refine sq_pos_of_pos (Real.smoothTransition.pos_of_pos ?_)
    have he : b (e ⟨x, hx⟩) = ⇑(f x) :=
      congrArg (fun z : M => ⇑(f z)) (congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩))
    rw [he]
    linarith
  have hsq : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun y => ∑ k, h k y ^ 2 :=
    ContMDiff.sum fun k _ => (contDiff_id.pow 2).contMDiff.comp (hsm 2 k)
  have hinv : ∀ y, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => (Real.sqrt r)⁻¹)
      (∑ k, h k y ^ 2) := fun y =>
    ((contDiffAt_inv ℝ (Real.sqrt_ne_zero'.2 (hpos y))).comp (∑ k, h k y ^ 2)
      (Real.contDiffAt_sqrt (hpos y).ne')).contMDiffAt
  set χ := fun (k : Fin t.card) (y : M) => h k y * (Real.sqrt (∑ l, h l y ^ 2))⁻¹ with hχ
  refine ⟨⟨t.card, fun k => (e.symm k : M), fun k => S.indexAt (e.symm k : M), χ, θ, fun k => ?_,
    hsm 4, fun k => ?_, fun k y hy => ?_, fun y => ?_⟩⟩
  · exact (hsm 2 k).mul fun y => (hinv y).comp (f := fun y => ∑ k, h k y ^ 2) y hsq.contMDiffAt
  · refine subset_trans (closure_mono fun y hy => ?_) (hf (e.symm k : M)).2
    intro h0
    exact hy (Real.smoothTransition.zero_of_nonpos (by simp [hb, h0]))
  · have hsub : tsupport (χ k) ⊆ {y | 1 / 2 ≤ b k y} :=
      closure_minimal (fun y hy => le_of_not_gt (α := ℝ) fun hlt => hy (by
        simp only [hχ, hh, Real.smoothTransition.zero_of_nonpos (show 2 * b k y - 1 ≤ 0 by linarith),
          zero_mul]))
        (isClosed_le continuous_const (hbs k).continuous)
    have h2 : 1 / 2 ≤ b k y := hsub hy
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · simp only [hχ, mul_pow, ← Finset.sum_mul, inv_pow, Real.sq_sqrt (hpos y).le]
    exact mul_inv_cancel₀ (hpos y).ne'

namespace SpinorAtlas

variable {S} (𝔄 : S.SpinorAtlas)

/-- The chart of the `k`-th frame. -/
abbrev chart (k : Fin 𝔄.count) : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)) :=
  chartAt (EuclideanSpace ℝ (Fin 4)) (𝔄.center k)

/-- The set where the `k`-th chart and frame are defined. -/
abbrev domain (k : Fin 𝔄.count) : Set M := (𝔄.chart k).source ∩ S.baseSet (𝔄.index k)

/-- The domain is open. -/
theorem isOpen_domain (k : Fin 𝔄.count) : IsOpen (𝔄.domain k) :=
  (𝔄.chart k).open_source.inter (S.isOpen_baseSet _)

/-- The cut-off functions live in the domains. -/
theorem tsupport_cut (k : Fin 𝔄.count) : tsupport (𝔄.cut k) ⊆ 𝔄.domain k := fun x hx =>
  𝔄.tsupport_ext k <| subset_closure <| by simp [𝔄.ext_eq_one k x hx]

/-- Where a cut-off function is not zero the chart and the frame are defined. -/
theorem mem_domain_of_cut_ne_zero {k : Fin 𝔄.count} {x : M} (h : 𝔄.cut k x ≠ 0) :
    x ∈ 𝔄.domain k :=
  𝔄.tsupport_cut k (subset_closure h)

/-- The space of values of spinor fields read in all the frames. -/
abbrev Fields : Type := PiLp 2 fun _ : Fin 𝔄.count => Spinor

/-- The coordinates of a positive spinor field in the `k`-th frame. -/
def plusReading (k : Fin 𝔄.count) (ψ : M → Fin 2 → ℂ) (x : M) : Spinor :=
  WithLp.toLp 2 (S.plusCoord (𝔄.index k) ψ x)

/-- The coordinates of a negative spinor field in the `k`-th frame. -/
def minusReading (k : Fin 𝔄.count) (ψ : M → Fin 2 → ℂ) (x : M) : Spinor :=
  WithLp.toLp 2 (S.minusCoord (𝔄.index k) ψ x)

/-- The reading of a smooth positive spinor is smooth where the frame is defined. -/
theorem contMDiffOn_plusReading (k : Fin 𝔄.count) (ψ : S.plusSections) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Spinor) ∞ (𝔄.plusReading k ψ.1) (𝔄.domain k) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)).symm :
    (Fin 2 → ℂ) →L[ℝ] Spinor).contMDiff.comp_contMDiffOn
      ((ψ.2 (𝔄.index k)).mono inter_subset_right)

/-- The reading of a smooth negative spinor is smooth where the frame is defined. -/
theorem contMDiffOn_minusReading (k : Fin 𝔄.count) (ψ : S.minusSections) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Spinor) ∞ (𝔄.minusReading k ψ.1) (𝔄.domain k) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)).symm :
    (Fin 2 → ℂ) →L[ℝ] Spinor).contMDiff.comp_contMDiffOn
      ((ψ.2 (𝔄.index k)).mono inter_subset_right)

/-- The cut-off reading of a positive spinor is smooth. -/
theorem contMDiff_cut_smul_plusReading (k : Fin 𝔄.count) (ψ : S.plusSections) :
    ContMDiff (𝓡 4) 𝓘(ℝ, Spinor) ∞ fun x => 𝔄.cut k x • 𝔄.plusReading k ψ.1 x :=
  contMDiff_smul_of_tsupport (𝔄.contMDiff_cut k) (𝔄.isOpen_domain k) (𝔄.tsupport_cut k)
    (𝔄.contMDiffOn_plusReading k ψ)

/-- The cut-off reading of a negative spinor is smooth. -/
theorem contMDiff_cut_smul_minusReading (k : Fin 𝔄.count) (ψ : S.minusSections) :
    ContMDiff (𝓡 4) 𝓘(ℝ, Spinor) ∞ fun x => 𝔄.cut k x • 𝔄.minusReading k ψ.1 x :=
  contMDiff_smul_of_tsupport (𝔄.contMDiff_cut k) (𝔄.isOpen_domain k) (𝔄.tsupport_cut k)
    (𝔄.contMDiffOn_minusReading k ψ)

/-- **Positive spinors as functions.** -/
def plusField : S.plusSections →ₗ[ℝ] C(M, 𝔄.Fields) where
  toFun ψ := ⟨fun x => WithLp.toLp 2 fun k => 𝔄.cut k x • 𝔄.plusReading k ψ.1 x,
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => (𝔄.contMDiff_cut_smul_plusReading k ψ).continuous)⟩
  map_add' ψ φ := by
    ext x k : 3
    simp [plusReading, plusCoord, mulVec_add, smul_add]
  map_smul' c ψ := by
    ext x k : 3
    simp [plusReading, plusCoord, mulVec_smul, smul_comm c]

/-- **Negative spinors as functions.** -/
def minusField : S.minusSections →ₗ[ℝ] C(M, 𝔄.Fields) where
  toFun ψ := ⟨fun x => WithLp.toLp 2 fun k => 𝔄.cut k x • 𝔄.minusReading k ψ.1 x,
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => (𝔄.contMDiff_cut_smul_minusReading k ψ).continuous)⟩
  map_add' ψ φ := by
    ext x k : 3
    simp [minusReading, minusCoord, mulVec_add, smul_add]
  map_smul' c ψ := by
    ext x k : 3
    simp [minusReading, minusCoord, mulVec_smul, smul_comm c]

/-- The value of `plusField`. -/
theorem plusField_apply (ψ : S.plusSections) (x : M) (k : Fin 𝔄.count) :
    𝔄.plusField ψ x k = 𝔄.cut k x • 𝔄.plusReading k ψ.1 x := rfl

/-- The value of `minusField`. -/
theorem minusField_apply (ψ : S.minusSections) (x : M) (k : Fin 𝔄.count) :
    𝔄.minusField ψ x k = 𝔄.cut k x • 𝔄.minusReading k ψ.1 x := rfl

/-- A unitary change of frame does not change norms. -/
theorem norm_plusReading {k : Fin 𝔄.count} {x : M} (hx : x ∈ 𝔄.domain k) (ψ : M → Fin 2 → ℂ) :
    ‖𝔄.plusReading k ψ x‖ = ‖(WithLp.toLp 2 (ψ x) : Spinor)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_re, inner_eq_re,
    plusReading, plusCoord, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
    show (S.coordPlus (𝔄.index k) (S.indexAt x) x)ᴴ * S.coordPlus (𝔄.index k) (S.indexAt x) x = 1
      from mem_unitaryGroup_iff'.1
        (S.coordPlus_mem_unitaryGroup _ _ x ⟨hx.2, S.mem_baseSet_at x⟩),
    one_mulVec]

/-- **The reading keeps the pointwise norm.** -/
theorem norm_plusField (ψ : S.plusSections) (x : M) :
    ‖𝔄.plusField ψ x‖ = ‖(WithLp.toLp 2 (ψ.1 x) : Spinor)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ k, ‖𝔄.plusField ψ x k‖ ^ 2
      = ∑ k, 𝔄.cut k x ^ 2 * ‖(WithLp.toLp 2 (ψ.1 x) : Spinor)‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ => by
          rw [plusField_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          by_cases h : 𝔄.cut k x = 0
          · simp [h]
          · rw [𝔄.norm_plusReading (𝔄.mem_domain_of_cut_ne_zero h)]
    _ = _ := by rw [← Finset.sum_mul, 𝔄.sum_sq_cut, one_mul]

/-- **Positive spinors are determined by their functions.** -/
theorem plusField_injective : Injective 𝔄.plusField := by
  refine (injective_iff_map_eq_zero 𝔄.plusField).2 fun ψ hψ => Subtype.ext (funext fun x => ?_)
  have h := 𝔄.norm_plusField ψ x
  rw [hψ, ContinuousMap.zero_apply, norm_zero] at h
  simpa using (norm_eq_zero.1 h.symm : (WithLp.toLp 2 (ψ.1 x) : Spinor) = 0)

end SpinorAtlas

end SpincStructureFour

end Manifold
