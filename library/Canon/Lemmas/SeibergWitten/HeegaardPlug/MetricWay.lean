/-
The way from one metric of a three-manifold to another one over a metric between them.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PolarFrame

/-!
# From one metric to another in two steps

We change a metric to another one in two steps. In the first step nothing moves near a given set,
and in the second step nothing moves near another one. The frames are the positive square roots of
the metrics in a fixed frame.

## Main results

* `SeibergWitten.HeegaardPlug.IsPositiveFrame.exists_between`: the metrics between that of a frame
  and those of a smooth family of frames.
* `SeibergWitten.HeegaardPlug.IsPositiveFrame.exists_way`: the way.
-/

open Manifold Matrix Set
open scoped ContDiff Manifold MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {e f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

private theorem posDef_transpose_mul_frameMatrix
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (x : M) :
    ((frameMatrix he f x)ᵀ * frameMatrix he f x).PosDef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    PosDef.conjTranspose_mul_self (frameMatrix he f x) (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 (isUnit_det_frameMatrix he hf x)))

/-- A frame whose matrix `Q` in the frame `e` is positive has the lengths of the frame `f` if and
only if `Q` is the root of the matrix of scalar products of `f`. -/
theorem hasSameLengths_sum_smul_iff
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    {Q : M → Matrix (Fin 3) (Fin 3) ℝ} {x : M} (hQ : (Q x).PosDef) :
    HasSameLengths (fun k x => ∑ i, Q x k i • e i x) f x ↔
      Q x * Q x = (frameMatrix he f x)ᵀ * frameMatrix he f x := by
  have h : frameMatrix he (fun k x => ∑ i, Q x k i • e i x) x = Q x :=
    frameMatrix_eq_of_forall_eq_sum_smul he fun _ => rfl
  have h' : (Q x)ᵀ = Q x := by simpa using hQ.isHermitian.eq
  rw [hasSameLengths_iff he (h.symm ▸ hQ.det_pos.ne') (isUnit_det_frameMatrix he hf x).ne_zero, h,
    h']

/-- **Metrics between that of a frame and those of a smooth family of frames**: the part `l` of the
other metric. -/
theorem IsPositiveFrame.exists_between {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (he : IsPositiveFrame o e) {f : V → Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : ∀ p, IsPositiveFrame o (f p)) (hfs : ∀ i j, ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : V × M => frameMatrix he.isFrame (f p.1) p.2 i j) {l : V × M → ℝ}
    (hl : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞ l) (hl1 : ∀ p, l p ∈ Icc (0 : ℝ) 1) :
    ∃ Q : V × M → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => Q p i j) ∧ ∀ p x,
        (Q (p, x)).PosDef ∧ (l (p, x) = 0 ∨ HasSameLengths e (f p) x → Q (p, x) = 1) ∧
          (l (p, x) = 1 → HasSameLengths (fun k x => ∑ i, Q (p, x) k i • e i x) (f p) x) ∧
            Q (p, x) * Q (p, x) = 1 + l (p, x) •
              ((frameMatrix he.isFrame (f p) x)ᵀ * frameMatrix he.isFrame (f p) x - 1) := by
  let S (p : V × M) := (frameMatrix he.isFrame (f p.1) p.2)ᵀ * frameMatrix he.isFrame (f p.1) p.2
  have hS (i j : Fin 3) : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => S p i j := by
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply]
    exact contMDiff_finsetSum fun m _ => (hfs m i).mul (hfs m j)
  obtain ⟨Q, hQ, hQS⟩ := Matrix.exists_contMDiffOn_sqrt (s := univ)
    (G := fun p => (1 - l p) • 1 + l p • S p) (fun i j =>
      (((contMDiff_const.sub hl).mul contMDiff_const).add (hl.mul (hS i j))).contMDiffOn)
    fun p _ => by
      obtain h | h := (hl1 p).1.eq_or_lt
      · simpa [← h] using PosDef.one
      · exact PosDef.posSemidef_add (PosSemidef.one.smul (sub_nonneg.2 (hl1 p).2))
          ((posDef_transpose_mul_frameMatrix he.isFrame (hf p.1).isFrame p.2).smul h)
  replace hQS (p : V × M) := hQS p (mem_univ p)
  refine ⟨Q, fun i j => contMDiffOn_univ.1 (hQ i j), fun p x => ⟨(hQS _).1, fun h =>
    eq_of_mul_self_eq (hQS _).1 PosDef.one ?_, fun h =>
      (hasSameLengths_sum_smul_iff he.isFrame (hf p).isFrame (hQS (p, x)).1).2 ?_, ?_⟩⟩
  · obtain h | h := h
    · simp [(hQS _).2, h]
    · have h1 : HasSameLengths (fun k x => ∑ i, (1 : Matrix (Fin 3) (Fin 3) ℝ) k i • e i x) (f p)
          x := by
        simpa [Matrix.one_apply] using h
      rw [(hQS _).2, show S (p, x) = 1 * 1 from ((hasSameLengths_sum_smul_iff he.isFrame
        (hf p).isFrame (Q := fun _ => 1) PosDef.one).1 h1).symm, one_mul, ← add_smul]
      simp
  · simp [(hQS _).2, h, S]
  · rw [(hQS _).2, sub_smul, smul_sub, one_smul]
    exact (sub_add_eq_add_sub _ _ _).trans (add_sub_assoc _ _ _)

/-- **The way from the metric of `e` to that of `f`**, over a metric which is that of `e` where `θ`
is zero and that of `f` where `θ` is one: it is reached at the time one. -/
theorem IsPositiveFrame.exists_way (he : IsPositiveFrame o e) (hf : IsPositiveFrame o f) {θ : M → ℝ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ) (hθ1 : ∀ x, θ x ∈ Icc 0 1) :
    ∃ P : ℝ × M → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => P p i j) ∧
        ∀ s x, (P (s, x)).PosDef ∧ (s ≤ 0 → P (s, x) = 1) ∧
          (2 ≤ s → P (s, x) * P (s, x) =
            (frameMatrix he.isFrame f x)ᵀ * frameMatrix he.isFrame f x) ∧
          (HasSameLengths e f x → P (s, x) = 1) ∧ (s ≤ 1 → θ x = 0 → P (s, x) = 1) ∧
          (1 ≤ s → θ x = 1 → P (s, x) = P (2, x)) := by
  -- the part of the second metric
  let φ (p : ℝ × M) : ℝ :=
    θ p.2 * p.1.smoothTransition + (1 - θ p.2) * (p.1 - 1).smoothTransition
  have hφ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ φ :=
    ((hθ.comp contMDiff_snd).mul (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst)).add
      ((contMDiff_const.sub (hθ.comp contMDiff_snd)).mul
        (Real.smoothTransition.contDiff.contMDiff.comp (contMDiff_fst.sub contMDiff_const)))
  have hφ1 (p : ℝ × M) : φ p ∈ Icc 0 1 := by
    have h := hθ1 p.2
    exact convex_Icc (0 : ℝ) 1 ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ h.1 (sub_nonneg.2 h.2)
      (by ring)
  obtain ⟨P, hP, hPf⟩ := he.exists_between (fun _ : ℝ => hf) (fun i j =>
    (contMDiff_frameMatrix he.isFrame hf.isFrame i j).comp contMDiff_snd) hφ hφ1
  have h2 {s : ℝ} {x : M} (h : φ (s, x) = 1) :=
    (hasSameLengths_sum_smul_iff he.isFrame hf.isFrame (Q := fun x => P (s, x)) (hPf s x).1).1
      ((hPf s x).2.2.1 h)
  have hσ {s : ℝ} (h : 2 ≤ s) : s.smoothTransition = 1 ∧ (s - 1).smoothTransition = 1 :=
    ⟨Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)⟩
  refine ⟨P, hP, fun s x => ⟨(hPf s x).1, fun h => (hPf s x).2.1 (.inl ?_), fun h => h2 ?_,
    fun h => (hPf s x).2.1 (.inr h), fun h hx => (hPf s x).2.1 (.inl ?_), fun h hx => ?_⟩⟩
  · simp [φ, Real.smoothTransition.zero_of_nonpos h,
      Real.smoothTransition.zero_of_nonpos (show s - 1 ≤ 0 by linarith)]
  · simp [φ, hσ h]
  · simp [φ, hx, Real.smoothTransition.zero_of_nonpos (show s - 1 ≤ 0 by linarith)]
  · refine eq_of_mul_self_eq (hPf s x).1 (hPf 2 x).1 ?_
    rw [h2 (by simp [φ, hx, Real.smoothTransition.one_of_one_le h]),
      h2 (by simp [φ, hx, hσ le_rfl])]

end SeibergWitten.HeegaardPlug
