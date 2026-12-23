import Canon.Other.Proofs.Lemmas.Manifold.Morse.Index
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Morse indices of rescaled and reversed functions

A Morse chart followed by a linear change of coordinates carrying one diagonal form to a multiple
of another is a Morse chart of the rescaled function. So a positive multiple keeps the index and
the negative of a function exchanges the index `i` with `n - i`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {f : M → ℝ} {p : M} {i i' : ℕ} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- A Morse chart of `f` followed by a linear equivalence that carries the form of index `i'` to
`c` times the form of index `i` is a Morse chart of `a + c * f`. -/
theorem IsMorseChart.transLinear (h : IsMorseChart f p i φ) (a c : ℝ)
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : ∀ v, morseForm i' (L v) = c * morseForm i v) :
    IsMorseChart (fun x => a + c * f x) p i' (φ.transHomeomorph L.toHomeomorph) := by
  obtain ⟨hφ, hp, h0, hf⟩ := h
  refine ⟨?_, hp, ?_, fun x hx => ?_⟩
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact L.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hφ)
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hφ).comp
        (L.symm.contDiff.contMDiff.contMDiffOn) fun y hy => hy
  · show L (φ p) = 0
    rw [h0, map_zero]
  · have e := hL (φ x)
    simp only [morseForm] at e
    show a + c * f x = a + c * f p + ∑ l, morseSign i' l * L (φ x) l ^ 2
    rw [e, hf x hx]
    ring

/-- The index is unchanged when the function is multiplied by a positive number and raised. -/
theorem HasMorseIndex.affine (h : HasMorseIndex n f p i) (a : ℝ) {c : ℝ} (hc : 0 < c) :
    HasMorseIndex n (fun x => a + c * f x) p i := by
  obtain ⟨hi, φ, hφ⟩ := h
  refine ⟨hi, _, hφ.transLinear (i' := i) a c
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (√c) (Real.sqrt_ne_zero'.2 hc))) fun v => ?_⟩
  show morseForm i (√c • v) = c * morseForm i v
  rw [morseForm_smul, Real.sq_sqrt hc.le]

/-- Reversing the order of the coordinates negates the sign of index `n - i`. -/
theorem morseSign_sub_rev (hi : i ≤ n) (l : Fin n) :
    morseSign (n - i) l.rev = -morseSign i l := by
  have := l.isLt
  simp only [morseSign, Fin.val_rev]
  split_ifs <;> first | omega | norm_num

/-- The negative of a function exchanges the index `i` with `n - i`. -/
theorem HasMorseIndex.neg (h : HasMorseIndex n f p i) :
    HasMorseIndex n (fun x => -f x) p (n - i) := by
  obtain ⟨hi, φ, hφ⟩ := h
  have := hφ.transLinear (i' := n - i) 0 (-1)
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Fin.revPerm).toContinuousLinearEquiv fun v => by
      simp only [morseForm, Finset.mul_sum]
      refine (Fintype.sum_equiv Fin.revPerm _ _ fun l => ?_).symm
      simp [morseSign_sub_rev hi]
  exact ⟨Nat.sub_le n i, _, by simpa using this⟩

end Canon

end
