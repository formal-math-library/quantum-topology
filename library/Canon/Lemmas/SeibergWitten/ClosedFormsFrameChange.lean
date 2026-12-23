/-
The closed two-forms of a Sobolev class under a constant change of frame.
-/
import Canon.Lemmas.Manifold.FrameChange
import Canon.SeibergWitten.Count

/-!
# Closed two-forms and constant changes of frame

Let `e` be a frame of a three-manifold and `A` an invertible constant matrix.  The frame with the
fields `∑ j, A i j • e j` is orthonormal for another metric, but the closed two-forms of Sobolev
class `L²_k` (`SeibergWitten.closedTwoForms`) of the two frames are the same: the components of
a two-form in the new frame are combinations with constant coefficients of its components in
the old one, and the pairing `(d w ∧ η) (e 0, e 1, e 2)` with a test function is multiplied by
`det A` while the volume is divided by `|det A|`.

## Main results

* `SeibergWitten.apply_sum_smul_sum_smul`: a two-form on combinations of vectors.
* `SeibergWitten.sum_frameDeriv_mul_matrix_smul`: the pairing with a test function in the new
  frame.
* `SeibergWitten.closedTwoForms_subset_matrix_smul`: the closed two-forms of class `L²_k` of a
  frame are closed two-forms of class `L²_k` of the new frame.
-/

open Set Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeibergWitten

/-- A two-form on two combinations of a family of vectors: the sum of its values on the pairs
of vectors, with the products of the coefficients. -/
theorem apply_sum_smul_sum_smul {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {κ : Type*} [Fintype κ] (β : W [⋀^Fin 2]→L[ℝ] ℝ) (v : κ → W) (a b : κ → ℝ) :
    β ![∑ k, a k • v k, ∑ l, b l • v l] = ∑ k, ∑ l, a k * b l * β ![v k, v l] := by
  classical
  have hadd : ∀ x y w : W, β ![x + y, w] = β ![x, w] + β ![y, w] := fun x y w =>
    β.toAlternatingMap.map_vecCons_add ![w] x y
  have hsmul : ∀ (c : ℝ) (x w : W), β ![c • x, w] = c * β ![x, w] := fun c x w =>
    β.toAlternatingMap.map_vecCons_smul ![w] c x
  have hswap : ∀ x w : W, β ![x, w] = -β ![w, x] := by
    intro x w
    have h := β.map_swap ![w, x] (i := 0) (j := 1) (by decide)
    have h2 : ![w, x] ∘ (Equiv.swap (0 : Fin 2) 1) = ![x, w] := by
      funext i
      fin_cases i <;> simp
    rw [h2] at h
    exact h
  have hzero : ∀ w : W, β ![0, w] = 0 := fun w => by
    have h := hsmul 0 0 w
    rwa [zero_smul, zero_mul] at h
  have h1 : ∀ (s : Finset κ) (c : κ → ℝ) (w : W),
      β ![∑ k ∈ s, c k • v k, w] = ∑ k ∈ s, c k * β ![v k, w] := by
    intro s c w
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hadd, hsmul, ih]
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hswap, h1, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hswap (v k) (v l)]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] in
/-- **The pairing of a two-form with a test function under a constant change of frame.**  For
a matrix `A`, the sum over `i` of `(e' i w) * η (e' (i + 1), e' (i + 2))`, for the fields
`e' i = ∑ j, A i j • e j`, is `det A` times the sum for the fields `e`: both are the values of
the three-form `d w ∧ η` on the three fields. -/
theorem sum_frameDeriv_mul_matrix_smul (e : Fin 3 → (x : M) → TangentSpace I x)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (w : M → ℝ) (x : M) :
    ∑ i : Fin 3, frameDeriv (fun i x => ∑ j, A i j • e j x) i w x *
        η x ![∑ j, A (i + 1) j • e j x, ∑ j, A (i + 2) j • e j x] =
      A.det * ∑ i : Fin 3, frameDeriv e i w x * η x ![e (i + 1) x, e (i + 2) x] := by
  have hswap : ∀ a b : TangentSpace I x, η x ![a, b] = -η x ![b, a] := by
    intro a b
    have h := (η x).map_swap ![b, a] (i := 0) (j := 1) (by decide)
    have h2 : ![b, a] ∘ (Equiv.swap (0 : Fin 2) 1) = ![a, b] := by
      funext i
      fin_cases i <;> simp
    rw [h2] at h
    exact h
  have hself : ∀ a : TangentSpace I x, η x ![a, a] = 0 := by
    intro a
    have h := hswap a a
    linarith
  have h10 : η x ![e 1 x, e 0 x] = -η x ![e 0 x, e 1 x] := hswap _ _
  have h21 : η x ![e 2 x, e 1 x] = -η x ![e 1 x, e 2 x] := hswap _ _
  have h02 : η x ![e 0 x, e 2 x] = -η x ![e 2 x, e 0 x] := hswap _ _
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  have hc : ∀ i j : Fin 3, η x ![∑ l, A i l • e l x, ∑ l, A j l • e l x] =
      ∑ l, ∑ m, A i l * A j m * η x ![e l x, e m x] := fun i j =>
    apply_sum_smul_sum_smul (η x) (fun l => e l x) (A i) (A j)
  simp only [frameDeriv_matrix_smul, hc]
  simp only [Fin.sum_univ_three, smul_eq_mul, e01, e02, e11, e12, e21, e22, hself, h10, h21, h02,
    Matrix.det_fin_three]
  ring

/-- The closed two-forms of a Sobolev class only depend on the frame, not on the proof that it
is one. -/
theorem closedTwoForms_congr_frame {e' : Fin 3 → (x : M) → TangentSpace I x} (h : e = e')
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) (k : ℕ) :
    closedTwoForms he k = closedTwoForms he' k := by
  subst h
  rfl

/-- A closed two-form of class `L²_k` for a frame is one for the frame changed by an invertible
constant matrix. -/
theorem closedTwoForms_subset_matrix_smul (he : IsLocalFrameOn I E ∞ e univ)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det) (k : ℕ) :
    closedTwoForms he k ⊆ closedTwoForms (isLocalFrameOn_matrix_smul he hA) k := by
  have h0 : (ENNReal.ofReal |A.det|)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have htop : (ENNReal.ofReal |A.det|)⁻¹ ≠ ⊤ := by
    rw [ne_eq, ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero, not_le]
    exact abs_pos.mpr hA.ne_zero
  rintro η ⟨hS, hcl⟩
  refine ⟨fun i j => ?_, fun w hw hcs => ?_⟩
  · have h1 : (fun x => η x ![∑ l, A i l • e l x, ∑ l, A j l • e l x]) =
        fun x => ∑ l, ∑ m, (A i l * A j m) • η x ![e l x, e m x] := by
      funext x
      rw [apply_sum_smul_sum_smul]
      rfl
    have h2 : MemFrameL2Sobolev he k
        (fun x => ∑ l, ∑ m, (A i l * A j m) • η x ![e l x, e m x]) :=
      MemFrameL2Sobolev.sum Finset.univ fun l _ =>
        MemFrameL2Sobolev.sum Finset.univ fun m _ => (hS l m).const_smul (A i l * A j m)
    show MemFrameL2Sobolev (isLocalFrameOn_matrix_smul he hA) k
      (fun x => η x ![∑ l, A i l • e l x, ∑ l, A j l • e l x])
    rw [h1]
    exact h2.matrix_smul hA
  · obtain ⟨hint, hzero⟩ := hcl w hw hcs
    have h1 : (fun x => ∑ i : Fin 3, frameDeriv (fun i x => ∑ j, A i j • e j x) i w x *
          η x ![∑ j, A (i + 1) j • e j x, ∑ j, A (i + 2) j • e j x]) =
        fun x => A.det * ∑ i : Fin 3, frameDeriv e i w x * η x ![e (i + 1) x, e (i + 2) x] :=
      funext fun x => sum_frameDeriv_mul_matrix_smul e A η w x
    show Integrable (fun x => ∑ i : Fin 3, frameDeriv (fun i x => ∑ j, A i j • e j x) i w x *
          η x ![∑ j, A (i + 1) j • e j x, ∑ j, A (i + 2) j • e j x])
        (frameVolume fun i x => ∑ j, A i j • e j x) ∧
      ∫ x, ∑ i : Fin 3, frameDeriv (fun i x => ∑ j, A i j • e j x) i w x *
          η x ![∑ j, A (i + 1) j • e j x, ∑ j, A (i + 2) j • e j x]
        ∂(frameVolume fun i x => ∑ j, A i j • e j x) = 0
    rw [h1, frameVolume_matrix_smul he hA, integrable_smul_measure h0 htop,
      integral_smul_measure, integral_const_mul, hzero, mul_zero, smul_zero]
    exact ⟨hint.const_mul _, rfl⟩

end SeibergWitten
