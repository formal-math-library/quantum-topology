import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Index
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The centre of a Morse chart

At the centre of a Morse chart the function has a non-degenerate critical point, and this is the
only critical point in the domain of the chart.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {f : M → ℝ} {p : M} {i : ℕ} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

theorem morseSign_mul_self (i : ℕ) (l : Fin n) : morseSign i l * morseSign i l = 1 := by
  unfold morseSign; split_ifs <;> norm_num

/-- The derivative of the diagonal form of index `i`. -/
theorem hasFDerivAt_morseForm (i : ℕ) (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun v => c + morseForm i v) (∑ l, (2 * morseSign i l * y l) •
      (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) y := by
  have := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun l _ =>
    HasFDerivAt.const_mul
      (((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt (x := y)).mul
        ((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt (x := y)))
      (morseSign i l)
  refine ((this.congr_fderiv (g' := ∑ l, (2 * morseSign i l * y l) •
      (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (Finset.sum_congr rfl fun l _ => by ext v; simp; ring)).const_add c).congr_of_eventuallyEq
      (Eventually.of_forall fun v => ?_)
  simp [morseForm, sq]

/-- The second derivative of the diagonal form. -/
theorem fderiv_fderiv_morseForm (i : ℕ) (c : ℝ) (y u : EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    fderiv ℝ (fderiv ℝ fun v => c + morseForm i v) y u (EuclideanSpace.single l 1) =
      2 * morseSign i l * u l := by
  have e : fderiv ℝ (fun v => c + morseForm i v) = fun v : EuclideanSpace ℝ (Fin n) =>
      ∑ m, ((2 * morseSign i m) • (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) v •
        (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    funext v
    rw [(hasFDerivAt_morseForm i c v).fderiv]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [smul_apply, PiLp.proj_apply, smul_eq_mul]
  rw [e, (HasFDerivAt.fun_sum fun m _ => (((2 * morseSign i m) •
    (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).hasFDerivAt).smul_const
      (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).fderiv]
  simp

omit [IsManifold (𝓡 n) ∞ M] in
/-- The function read in a Morse chart is the normal form near the centre. -/
theorem IsMorseChart.eventuallyEq (h : IsMorseChart f p i φ) :
    f ∘ (φ.extend (𝓡 n)).symm =ᶠ[𝓝 0] fun v => f p + morseForm i v := by
  obtain ⟨-, hp, h0, hf⟩ := h
  filter_upwards [φ.open_target.mem_nhds (h0 ▸ φ.map_source hp)] with v hv
  have := hf _ (φ.map_target hv)
  rw [φ.right_inv hv] at this
  simpa [morseForm] using this

/-- At the centre of a Morse chart the function has a non-degenerate critical point. -/
theorem IsMorseChart.isNondegenerateCriticalPoint (h : IsMorseChart f p i φ)
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 f p) : IsNondegenerateCriticalPoint (𝓡 n) f p := by
  obtain ⟨hφ, hp, h0, -⟩ := id h
  rw [isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas hφ hp
    BoundarylessManifold.isInteriorPoint hf]
  have e0 : φ.extend (𝓡 n) p = 0 := by simpa using h0
  have e := h.eventuallyEq
  rw [e0, e.fderiv_eq, e.fderiv.fderiv_eq, (hasFDerivAt_morseForm i (f p) 0).fderiv]
  refine ⟨by simp, fun u hu => PiLp.ext fun l => ?_⟩
  have hl := hu (EuclideanSpace.single l 1)
  rw [fderiv_fderiv_morseForm] at hl
  have hs : morseSign i l ≠ 0 := fun h => by simpa [h] using morseSign_mul_self i l
  simpa [hs] using hl

end Canon

end
