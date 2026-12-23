/-
The orthonormal frame of a metric that is nearest to a given frame.
-/
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrameMetric
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedFrames
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Orthonormal frames near a given frame

A metric on a three-manifold has one orthonormal frame whose matrix in a given frame `e` is
symmetric and positive. It depends on the metric only, it is a multiple of `e` where the metric is
one of `e`, and it is joined to `e` by the positive frames of the metrics between the two.

## Main results

* `SeibergWitten.HeegaardPlug.exists_sqrt_path`: the metrics between two metrics.
* `SeibergWitten.HeegaardPlug.exists_polarFrame`: the frame.
-/

open Filter Manifold Matrix Module Set Topology
open scoped ContDiff Manifold Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Positive definite matrices with one square are equal. -/
theorem eq_of_mul_self_eq {n : Type*} [Fintype n] [DecidableEq n] {P Q : Matrix n n ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (h : P * P = Q * Q) : P = Q :=
  (CFC.sqrt_unique h hP.posSemidef.nonneg).symm.trans
    (CFC.sqrt_unique rfl hQ.posSemidef.nonneg)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {e f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The square roots** of the metrics between the one of a frame and another metric. -/
theorem exists_sqrt_path {G : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hG : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => G x i j) (hG' : ∀ x, (G x).PosDef) :
    ∃ P : ℝ × M → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => P p i j) ∧
        ∀ s x, (P (s, x)).PosDef ∧
          P (s, x) * P (s, x) = (1 - s.smoothTransition) • 1 + s.smoothTransition • G x := by
  have hφ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : ℝ × M => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have h (i j : Fin 3) : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ (fun p : ℝ × M =>
      ((1 - p.1.smoothTransition) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        p.1.smoothTransition • G p.2) i j) univ :=
    (((contMDiff_const.sub hφ).mul contMDiff_const).add
      (hφ.mul ((hG i j).comp contMDiff_snd))).contMDiffOn
  obtain ⟨P, hP, hPG⟩ := Matrix.exists_contMDiffOn_sqrt h fun p _ => by
    obtain h | h := (Real.smoothTransition.nonneg p.1).eq_or_lt
    · simpa [← h] using PosDef.one
    · exact PosDef.posSemidef_add (PosSemidef.one.smul
        (sub_nonneg.2 (Real.smoothTransition.le_one _))) ((hG' p.2).smul h)
  exact ⟨P, fun i j => contMDiffOn_univ.1 (hP i j), fun s x => hPG (s, x) (mem_univ _)⟩

/-- The frames of the metrics between those of two frames. -/
theorem IsPositiveFrame.exists_path (he : IsPositiveFrame o e) (hf : IsPositiveFrame o f) :
    ∃ P : ℝ × M → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => P p i j) ∧
        ∀ s x, (P (s, x)).PosDef ∧ P (s, x) * P (s, x) = (1 - s.smoothTransition) • 1 +
          s.smoothTransition • ((frameMatrix he.isFrame f x)ᵀ * frameMatrix he.isFrame f x) := by
  have hA (i j : Fin 3) := contMDiff_frameMatrix he.isFrame hf.isFrame i j
  refine exists_sqrt_path (fun i j => ?_) fun x => ?_
  · simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact contMDiff_finsetSum fun m _ => (hA m i).mul (hA m j)
  · simpa [conjTranspose_eq_transpose_of_trivial] using
      PosDef.conjTranspose_mul_self (frameMatrix he.isFrame f x)
        (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
          (isUnit_det_frameMatrix he.isFrame hf.isFrame x)))

/-- **The orthonormal frame of a metric near a given frame**: for the metric of each positive frame
`f` there is a positive frame `Φ f` with the same lengths that depends on the metric only. It is a
multiple of `e` where the metric is one of `e`, and it is joined to `e`. -/
theorem exists_polarFrame (he : IsPositiveFrame o e) (Z : Set M) :
    ∃ Φ : (Fin 3 → (x : M) → TangentSpace (𝓡 3) x) → Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
      ∀ f, IsPositiveFrame o f → IsPositiveFrame o (Φ f) ∧ (∀ x, HasSameLengths (Φ f) f x) ∧
        (∀ f', IsPositiveFrame o f' → ∀ x, HasSameLengths f f' x → ∀ k, Φ f k x = Φ f' k x) ∧
        (∀ r : ℝ, 0 < r → ∀ x, HasSameLengths f (fun k x => r • e k x) x →
          ∀ k, Φ f k x = r • e k x) ∧
        ((∀ z ∈ Z, ∃ r : ℝ, 0 < r ∧ ∀ᶠ x in 𝓝 z, HasSameLengths f (fun k x => r • e k x) x) →
          JoinedFrames Z e (Φ f)) := by
  have hp (f) (hf : IsPositiveFrame o f) := he.exists_path hf
  choose! P hPs hP using hp
  have hu (f) (hf : IsPositiveFrame o f) (x : M) : (frameMatrix he.isFrame f x).det ≠ 0 :=
    (isUnit_det_frameMatrix he.isFrame hf.isFrame x).ne_zero
  have h₁ (f) (hf : IsPositiveFrame o f) (x : M) : P f (1, x) * P f (1, x) =
      (frameMatrix he.isFrame f x)ᵀ * frameMatrix he.isFrame f x := by
    rw [(hP f hf 1 x).2, Real.smoothTransition.one_of_one_le le_rfl, sub_self, zero_smul, zero_add,
      one_smul]
  let Φ (f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x) (k : Fin 3) (x : M) :
    TangentSpace (𝓡 3) x := ∑ j, P f (1, x) k j • e j x
  have hM (f x) : frameMatrix he.isFrame (Φ f) x = P f (1, x) :=
    frameMatrix_eq_of_forall_eq_sum_smul he.isFrame fun _ => rfl
  have hr (r : ℝ) (x) : frameMatrix he.isFrame (fun k x => r • e k x) x = r • 1 :=
    frameMatrix_eq_of_forall_eq_sum_smul he.isFrame fun i => by simp [Matrix.one_apply]
  have h₂ {f} (hf : IsPositiveFrame o f) {r : ℝ} (h : 0 < r) {x}
      (hx : HasSameLengths f (fun k x => r • e k x) x) :
      (frameMatrix he.isFrame f x)ᵀ * frameMatrix he.isFrame f x = (r * r) • 1 := by
    rw [(hasSameLengths_iff he.isFrame (hu f hf x) (by simp [hr, h.ne'])).1 hx, hr, transpose_smul,
      transpose_one, smul_mul_smul_comm, one_mul]
  refine ⟨Φ, fun f hf => ⟨?_, fun x => ?_, fun f' hf' x h k => ?_, fun r h x hx k => ?_,
    fun hZ => ?_⟩⟩
  · have h := isLocalFrameOn_sum_smul he.isFrame (fun i j =>
      (hPs f hf i j).comp (contMDiff_const.prodMk contMDiff_id)) fun x =>
        (hP f hf 1 x).1.det_pos.ne'.isUnit
    exact ⟨h, fun x => (orientation_eq_of_det_frameMatrix_pos _ he.isFrame h
      ((hM f x).symm ▸ (hP f hf 1 x).1.det_pos)).trans (he.orientation x)⟩
  · have h : (P f (1, x))ᵀ = P f (1, x) := by simpa using (hP f hf 1 x).1.isHermitian.eq
    rw [hasSameLengths_iff he.isFrame ((hM f x).symm ▸ (hP f hf 1 x).1.det_pos.ne') (hu f hf x), hM,
      h, h₁ f hf]
  · have h' := eq_of_mul_self_eq (hP f hf 1 x).1 (hP f' hf' 1 x).1 (by
      rw [h₁ f hf, h₁ f' hf', (hasSameLengths_iff he.isFrame (hu f hf x) (hu f' hf' x)).1 h])
    simp only [Φ, h']
  · have h' := eq_of_mul_self_eq (hP f hf 1 x).1 (PosDef.one.smul h) (by
      rw [h₁ f hf, h₂ hf h hx, smul_mul_smul_comm, one_mul])
    simp [Φ, h', Matrix.one_apply]
  · refine ⟨P f, hPs f hf, fun p => (hP f hf p.1 p.2).1.det_pos, fun x => ?_, fun _ _ => rfl,
      fun z hz => ?_⟩
    · refine eq_of_mul_self_eq (hP f hf 0 x).1 PosDef.one ?_
      rw [(hP f hf 0 x).2, Real.smoothTransition.zero_of_nonpos le_rfl, sub_zero, one_smul,
        zero_smul, add_zero, one_mul]
    · obtain ⟨r, h, hr⟩ := hZ z hz
      have hc (s : ℝ) : 0 < 1 - s.smoothTransition + s.smoothTransition * (r * r) := by
        obtain h0 | h0 := (Real.smoothTransition.nonneg s).eq_or_lt
        · simp [← h0]
        · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 (Real.smoothTransition.le_one s))
            (mul_pos h0 (mul_pos h h))
      refine ⟨fun s => √(1 - s.smoothTransition + s.smoothTransition * (r * r)),
        fun s => Real.sqrt_pos.2 (hc s), hr.mono fun x hx s => ?_⟩
      refine eq_of_mul_self_eq (hP f hf s x).1 (PosDef.one.smul (Real.sqrt_pos.2 (hc s))) ?_
      rw [(hP f hf s x).2, h₂ hf h hx, smul_mul_smul_comm, Real.mul_self_sqrt (hc s).le, one_mul,
        smul_smul, ← add_smul]

end SeibergWitten.HeegaardPlug
