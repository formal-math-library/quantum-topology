/-
The exterior derivative of a one-form of class `L²_1`, computed in two frames.
-/
import Canon.Lemmas.Manifold.FrameComparison.StructureFunction
import Canon.Lemmas.Manifold.FrameComparison.Sobolev
import Canon.Lemmas.Manifold.TorusComplexProduct
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Manifold.SobolevJets
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The exterior derivative of a one-form in two frames

Let `e` and `e'` be two smooth frames with `e' i = ∑ k, A i k • e k`, where `A` is the matrix of
`e'` in `e` (`Manifold.frameMatrix`).  A one-form with the components `a l` in `e` has the
components `a' j = ∑ l, A j l * a l` in `e'`.

* `Manifold.isWeakFrameDeriv_sum_frameMatrix_mul`: if the `a l` have weak derivatives along the
  fields of `e`, then the `a' j` have weak derivatives along the fields of `e'`, given by the
  product rule.
* `Manifold.frameExteriorDerivative_of_frames`: the exterior derivative
  `e i (a j) - e j (a i) - a ([e i, e j])` computed from these derivatives in `e'` is the
  combination with the coefficients `A i k * A j l` of the one computed in `e`.
* `Manifold.exists_mem_frameSobolevJets_sum_frameMatrix_mul`: on a compact Hausdorff manifold
  without boundary the components in `e'`, with these derivatives, form a jet of `e'` for every
  jet of `e`.
-/

open MeasureTheory Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e e' : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **The components of a one-form in another frame.**  Let `e` and `e'` be two smooth frames
with `e' i = ∑ k, A i k • e k`.  If the components `a l` in `e` of a one-form are locally
integrable with weak derivatives `da k l` along the fields `e k`, then the components
`a' j = ∑ l, A j l * a l` in `e'` have along `e' i` the weak derivatives
`∑ l, ((e' i (A j l)) * a l + A j l * ∑ k, A i k * da k l)`. -/
theorem isWeakFrameDeriv_sum_frameMatrix_mul [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) {a : ι → M → ℝ}
    {da : ι → ι → M → ℝ} (ha : ∀ l, LocallyIntegrable (a l) (frameVolume e))
    (hda : ∀ k l, IsWeakFrameDeriv he k (a l) (da k l)) (i j : ι) :
    IsWeakFrameDeriv he' i (fun x => ∑ l, frameMatrix he e' x j l * a l x)
      (fun x => ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * a l x
        + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * da k l x)) := by
  have hE : ∀ k, ContMDiff I I.tangent ∞ fun x => (⟨x, e k x⟩ : TangentBundle I M) :=
    fun k => contMDiffOn_univ.1 (he.contMDiffOn k)
  have h1 : ∀ k, IsWeakFrameDeriv he k (fun x => ∑ l, frameMatrix he e' x j l * a l x)
      (fun x => ∑ l, (frameMatrix he e' x j l * da k l x
        + frameDeriv e k (fun y => frameMatrix he e' y j l) x * a l x)) := fun k =>
    isWeakFrameDeriv_finsetSum Finset.univ fun l _ =>
      (hda k l).smul_left (contMDiff_frameMatrix he he' j l)
        (contMDiff_frameDeriv (hE k) (contMDiff_frameMatrix he he' j l)).continuous (ha l)
  refine (IsWeakFrameDeriv.of_frames he he' h1 i).congr (ae_of_all _ fun x => rfl)
    (ae_of_all _ fun x => ?_)
  simp only [frameDeriv_eq_sum_frameMatrix_smul he e' i, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_add_distrib, mul_add]
  rw [add_comm]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    ring

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- **The exterior derivative of a one-form does not depend on the frame.**  Let `e` and `e'` be
two smooth frames with `e' i = ∑ k, A i k • e k`.  For a one-form with the components `a l` in
`e` and the derivatives `da k l` of `a l` along `e k`, let `a' m = ∑ n, A m n * a n` be its
components in `e'` and `da' i j = ∑ l, ((e' i (A j l)) * a l + A j l * ∑ k, A i k * da k l)`
their derivatives along `e' i`.  Then the exterior derivative computed in `e'`,
`da' i j - da' j i - ∑ m, c' i j m * a' m`, is `∑ k l, A i k * A j l * (d a) (e k, e l)` with
`(d a) (e k, e l) = da k l - da l k - ∑ n, c k l n * a n` computed in `e`; here `c` and `c'` are
the structure functions of the two frames. -/
theorem frameExteriorDerivative_of_frames (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (a : ι → ℝ) (da : ι → ι → ℝ) (i j : ι) (x : M) :
    (∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * a l
          + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * da k l))
        - (∑ l, (frameDeriv e' j (fun y => frameMatrix he e' y i l) x * a l
          + frameMatrix he e' x i l * ∑ k, frameMatrix he e' x j k * da k l))
        - ∑ m, structureFunction he' i j m x * ∑ n, frameMatrix he e' x m n * a n =
      ∑ k, ∑ l, frameMatrix he e' x i k * frameMatrix he e' x j l *
        (da k l - da l k - ∑ n, structureFunction he k l n x * a n) := by
  set A := frameMatrix he e' x with hA
  set D : ι → ι → ι → ℝ := fun i j l => frameDeriv e' i (fun y => frameMatrix he e' y j l) x
    with hD
  have e1 : ∀ i j, ∑ l, (D i j l * a l + A j l * ∑ k, A i k * da k l) =
      ∑ l, D i j l * a l + ∑ k, ∑ l, A i k * A j l * da k l := by
    intro i j
    rw [Finset.sum_add_distrib]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have e2 : ∑ k, ∑ l, A j k * A i l * da k l = ∑ k, ∑ l, A i k * A j l * da l k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have e3 : ∑ m, structureFunction he' i j m x * ∑ n, A m n * a n =
      ∑ k, ∑ l, A i k * A j l * ∑ n, structureFunction he k l n x * a n
        + ∑ n, D i j n * a n - ∑ n, D j i n * a n := by
    have h1 : ∑ m, structureFunction he' i j m x * ∑ n, A m n * a n =
        ∑ n, (∑ m, structureFunction he' i j m x * A m n) * a n := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [h1]
    simp only [hA, sum_structureFunction_mul_frameMatrix he he' i j]
    simp only [← hA]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  have e4 : ∑ k, ∑ l, A i k * A j l * (da k l - da l k - ∑ n, structureFunction he k l n x * a n)
      = ∑ k, ∑ l, A i k * A j l * da k l - ∑ k, ∑ l, A i k * A j l * da l k
        - ∑ k, ∑ l, A i k * A j l * ∑ n, structureFunction he k l n x * a n := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  change ∑ l, (D i j l * a l + A j l * ∑ k, A i k * da k l)
      - ∑ l, (D j i l * a l + A i l * ∑ k, A j k * da k l)
      - ∑ m, structureFunction he' i j m x * ∑ n, A m n * a n = _
  rw [e1 i j, e1 j i, e2, e3, e4]
  ring

/-- **The jets of the components of a one-form in another frame.**  Let `e` and `e'` be two
smooth frames of a compact Hausdorff manifold without boundary, with `e' i = ∑ k, A i k • e k`.
For every jet `a` of the frame `e` with values in `ι → ℝ`, the components in `e` of a one-form
of class `L²_1` with their derivatives, there is a jet of the frame `e'` whose function has the
components `∑ n, A m n * a n`, the components of the one-form in `e'`, with the derivatives
given by the product rule. -/
theorem exists_mem_frameSobolevJets_sum_frameMatrix_mul [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ)
    {a : Lp ((ι → ℝ) × (ι → ι → ℝ)) 2 (frameVolume e)} (ha : a ∈ frameSobolevJets (ι → ℝ) he) :
    ∃ a' ∈ frameSobolevJets (ι → ℝ) he', ∀ᵐ x ∂frameVolume e',
      a' x = (fun m => ∑ n, frameMatrix he e' x m n * (a x).1 n,
        fun i j => ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * (a x).1 l
          + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * (a x).2 k l)) := by
  classical
  have := isLocallyFiniteMeasure_frameVolume he
  have hE' : ∀ k, ContMDiff I I.tangent ∞ fun x => (⟨x, e' k x⟩ : TangentBundle I M) :=
    fun k => contMDiffOn_univ.1 (he'.contMDiffOn k)
  have hmem : MemLp (fun x => a x) 2 (frameVolume e) := Lp.memLp a
  have h1 : ∀ l, MemFrameL2Sobolev he 0 fun x => (a x).1 l :=
    fun l => (memLp_pi_iff.mp hmem.fst) l
  have h2 : ∀ k l, MemFrameL2Sobolev he 0 fun x => (a x).2 k l :=
    fun k l => (memLp_pi_iff.mp ((memLp_pi_iff.mp hmem.snd) k)) l
  have hloc : ∀ l, LocallyIntegrable (fun x => (a x).1 l) (frameVolume e) :=
    fun l => MemLp.locallyIntegrable (h1 l) one_le_two
  have hda : ∀ k l, IsWeakFrameDeriv he k (fun x => (a x).1 l) (fun x => (a x).2 k l) :=
    fun k l => (ha k).clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) l)
  have hF : MemLp (fun x => ((fun m => ∑ n, frameMatrix he e' x m n * (a x).1 n,
      fun i j => ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * (a x).1 l
        + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * (a x).2 k l)) :
      (ι → ℝ) × (ι → ι → ℝ))) 2 (frameVolume e') := by
    refine memLp_prod_iff.mpr ⟨memLp_pi_iff.mpr fun m => ?_,
      memLp_pi_iff.mpr fun i => memLp_pi_iff.mpr fun j => ?_⟩
    · exact MemFrameL2Sobolev.of_frames he he' (k := 0) (MemFrameL2Sobolev.sum _ fun n _ =>
        (h1 n).smul_of_contMDiff (contMDiff_frameMatrix he he' m n))
    · refine MemFrameL2Sobolev.of_frames he he' (k := 0) (MemFrameL2Sobolev.sum _ fun l _ =>
        MemFrameL2Sobolev.add ?_ ?_)
      · exact (h1 l).smul_of_contMDiff
          (contMDiff_frameDeriv (hE' i) (contMDiff_frameMatrix he he' j l))
      · exact (MemFrameL2Sobolev.sum _ fun k _ =>
          (h2 k l).smul_of_contMDiff (contMDiff_frameMatrix he he' i k)).smul_of_contMDiff
            (contMDiff_frameMatrix he he' j l)
  have hae := hF.coeFn_toLp
  refine ⟨hF.toLp _, fun i => ?_, hae⟩
  have e1 : (fun x => (hF.toLp _ x).1) =ᵐ[frameVolume e']
      fun x m => ∑ n, frameMatrix he e' x m n * (a x).1 n := by
    filter_upwards [hae] with x hx
    rw [hx]
  have e2 : (fun x => (hF.toLp _ x).2 i) =ᵐ[frameVolume e']
      fun x j => ∑ l, (frameDeriv e' i (fun y => frameMatrix he e' y j l) x * (a x).1 l
        + frameMatrix he e' x j l * ∑ k, frameMatrix he e' x i k * (a x).2 k l) := by
    filter_upwards [hae] with x hx
    rw [hx]
  exact (isWeakFrameDeriv_pi fun j =>
    isWeakFrameDeriv_sum_frameMatrix_mul he he' hloc hda i j).congr e1.symm e2.symm

end Manifold
