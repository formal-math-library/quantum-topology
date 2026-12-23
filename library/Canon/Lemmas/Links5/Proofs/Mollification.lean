import Canon.Lemmas.Analysis.DiracSystem.MollifyingCharts
import Canon.Lemmas.Published5.Mollification

/-!
# Mollifications in the proofs

The proofs mollify the elements of a space that is read in finitely many charts, each of them the
whole model space, and glued back.  The readings and the gluings are data there, with bounds in
square mean, and no manifold occurs.  If they are the readings and the gluings in the charts of a
closed manifold with cut-offs, as in `Published5.Friedrichs.CutOffCharts`, the mollification of the
proofs is the Friedrichs mollification, for all radii that are small enough for the mollified pieces
to stay in their charts.  The bump of the proofs is the one with inner radius half the outer one.

## Main definitions

* `Links5.IsReadIn A M sec`: the readings and gluings `M` of the proofs are those in the charts `A`.

## Main results

* `Links5.mollifier_eq`: the weights of the proofs.
* `Links5.IsReadIn.exists_mollified_eq`: **the mollification of the proofs is the Friedrichs
  mollification**.
-/

open MeasureTheory Set Metric Bundle
open scoped ContDiff Convolution Manifold
open Published5.Friedrichs

noncomputable section

namespace Links5

section Bump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The bump of outer radius `ε` and inner radius `ε / 2`. -/
def bump (E : Type*) [NormedAddCommGroup E] {ε : ℝ} (hε : 0 < ε) : ContDiffBump (0 : E) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

/-- The weights of the proofs are those of a bump. -/
theorem mollifier_eq (μ : Measure E) [μ.IsAddHaarMeasure] {ε : ℝ} (hε : 0 < ε) :
    DiracSystem.mollifier μ ε = (bump E hε).normed μ := by
  set φ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩ with hφ
  have h : ∀ x, bump E hε x = φ (ε⁻¹ • x) := fun x => by
    rw [ContDiffBump.apply, ContDiffBump.apply, sub_zero, sub_zero, smul_smul]
    show (someContDiffBumpBase E).toFun (ε / (ε / 2)) ((ε / 2)⁻¹ • x) =
      (someContDiffBumpBase E).toFun (1 / (1 / 2)) (((1 / 2 : ℝ)⁻¹ * ε⁻¹) • x)
    rw [show ε / (ε / 2) = 1 / (1 / 2) by field_simp, show (ε / 2)⁻¹ = (1 / 2 : ℝ)⁻¹ * ε⁻¹ by
      field_simp]
  have hi : ∫ x, bump E hε x ∂μ = ε ^ Module.finrank ℝ E * ∫ x, φ x ∂μ := by
    simp_rw [h]
    rw [Measure.integral_comp_inv_smul μ (fun x => φ x) ε, abs_of_pos (by positivity), smul_eq_mul]
  funext x
  show (ε ^ Module.finrank ℝ E)⁻¹ * (φ (ε⁻¹ • x) / ∫ x, φ x ∂μ) =
    bump E hε x / ∫ x, bump E hε x ∂μ
  rw [hi, h, inv_mul_eq_div, div_div, mul_comm]

end Bump

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {V : X → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  {ι : Type*} [Fintype ι] (A : CutOffCharts n F V ι)

/-- The places of the chart `i` at which the chart and the trivialisation are defined. -/
def region (i : ι) : Set (EuclideanSpace ℝ (Fin n)) :=
  (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet

open scoped Classical in
/-- A field in a chart, carried back to the manifold. -/
def carry (i : ι) (w : EuclideanSpace ℝ (Fin n) → F) (x : X) : V x :=
  if x ∈ (A.chart i).source then (A.triv i).symmL ℝ x (w (A.chart i x)) else 0

variable {S : Type*} [AddCommGroup S] [Module ℝ S]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {emb : S →ₗ[ℝ] H}

/-- The readings and gluings `M` of the proofs are those in the charts `A`: a section, cut off, is
read as in `A`, and a field with compact support where the chart and the trivialisation are defined
is carried back. -/
structure IsReadIn
    (M : DiracSystem.MollifyingCharts F ι (volume : Measure (EuclideanSpace ℝ (Fin n))) emb)
    (sec : S →ₗ[ℝ] ∀ x, V x) : Prop where
  cutRead_eq : ∀ i p, M.cutRead i p = A.reading (sec p) i
  glue_eq : ∀ i w, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ region A i →
    sec (M.glue i w) = carry A i w

variable {A}
  {M : DiracSystem.MollifyingCharts F ι (volume : Measure (EuclideanSpace ℝ (Fin n))) emb}
  {sec : S →ₗ[ℝ] ∀ x, V x}

/-- **The mollification of the proofs is the Friedrichs mollification**, for all small radii. -/
theorem IsReadIn.exists_mollified_eq (h : IsReadIn A M sec) :
    ∃ δ > 0, ∀ ε (hε : 0 < ε), ε ≤ δ → ∀ p,
      sec (M.mollified ε p) = A.mollify (bump (EuclideanSpace ℝ (Fin n)) hε) (sec p) := by
  have hK : ∀ i, IsCompact (A.chart i '' tsupport (A.cutOff i)) := A.isCompact_image_tsupport
  have hKr : ∀ i, A.chart i '' tsupport (A.cutOff i) ⊆ region A i := by
    rintro i _ ⟨x, hx, rfl⟩
    have hx' := A.tsupport_plateau i (A.tsupport_cutOff_subset i hx)
    refine ⟨(A.chart i).map_source hx'.1, ?_⟩
    show (A.chart i).symm (A.chart i x) ∈ (A.triv i).baseSet
    rw [(A.chart i).left_inv hx'.1]
    exact hx'.2
  have hr : ∀ i, IsOpen (region A i) := fun i =>
    (A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet
  choose δ hδ hδr using fun i => (hK i).exists_cthickening_subset_open (hr i) (hKr i)
  have h0 : ∀ i p, ∀ y ∉ A.chart i '' tsupport (A.cutOff i), M.cutRead i p y = 0 := fun i p y hy =>
    h.cutRead_eq i p ▸ Function.notMem_support.1 fun hy' => hy (A.support_reading_subset _ i hy')
  obtain ⟨δ', hδ', hp⟩ := A.exists_plateau_eq_one
  obtain ⟨r, ⟨hr0, hrδ'⟩, hrδ⟩ : ∃ r : ℝ, (0 < r ∧ r < δ') ∧ ∀ i, r ≤ δ i :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT hδ') (Filter.eventually_all.2 fun i =>
      Filter.mem_of_superset (Ioc_mem_nhdsGT (hδ i)) fun r hr => hr.2)).exists
  refine ⟨r, hr0, fun ε hε hεr p => ?_⟩
  have hw0 : ∀ i, ∀ y ∉ cthickening ε (A.chart i '' tsupport (A.cutOff i)),
      DiracSystem.mollify volume ε (M.cutRead i p) y = 0 := fun i y hy =>
    DiracSystem.mollify_eq_zero hε fun z hz => h0 i p z fun hzK =>
      hy (mem_cthickening_of_dist_le y z ε _ hzK (by rw [dist_eq_norm]; exact hz.le))
  have hglue : ∀ i, sec (M.glue i (DiracSystem.mollify volume ε (M.cutRead i p))) =
      carry A i (DiracSystem.mollify volume ε (M.cutRead i p)) := fun i =>
    h.glue_eq i _ (M.contDiff_mollify_cutRead hε i p)
      (HasCompactSupport.intro (hK i).cthickening (hw0 i))
      ((closure_minimal (Function.support_subset_iff'.2 (hw0 i)) isClosed_cthickening).trans
        ((cthickening_mono (hεr.trans (hrδ i)) _).trans (hδr i)))
  rw [DiracSystem.MollifyingCharts.mollified, map_sum, Finset.sum_congr rfl fun i _ => hglue i]
  funext x
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [carry, DiracSystem.mollify, mollifier_eq volume hε, h.cutRead_eq]
  split_ifs with hx
  · by_cases h₀ : ((bump (EuclideanSpace ℝ (Fin n)) hε).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] A.reading (sec p) i) (A.chart i x) = 0
    · rw [h₀, map_zero, smul_zero]
    · have h₁ := (hp _ (hεr.trans_lt hrδ') (sec p) i _ h₀).2
      rw [(A.chart i).left_inv hx] at h₁
      rw [h₁, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport fun hx' => hx (A.tsupport_plateau i hx').1, zero_smul]

end Links5

end
