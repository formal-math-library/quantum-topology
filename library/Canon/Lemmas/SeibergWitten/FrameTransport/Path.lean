/-
A path of frames between a frame and one with positive definite matrix in it.
-/
import Canon.Lemmas.SeibergWitten.ChernFormClosed
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth path of frames

If the matrix of `e'` in `e` is positive definite, then so are the matrices on the segment from
the identity to it, so they define frames for all real parameters once the segment is run through
with a smooth step function.  The fields with the coordinates of the direction of `u` in these
frames have that direction in each of them.

## Main results

* `SeibergWitten.direction_sum_smul`: the direction of a field with given unit coordinates.
* `SeibergWitten.exists_framePath`: the path.
-/

open Set Module Manifold
open scoped Manifold ContDiff Matrix

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- The field with given unit coordinates in a frame has these coordinates as direction. -/
theorem direction_sum_smul (he : IsLocalFrameOn I E ∞ e univ) {n : M → Fin 3 → ℝ} {x : M}
    (hn : ∑ j, n x j ^ 2 = 1) :
    direction he (fun y => ∑ j, n y j • e j y) x = n x := by
  have hc : ∀ i, he.coeff i x (∑ j, n x j • e j x) = n x i := fun i => by
    simp [map_sum, map_smul, he.coeff_self (mem_univ x)]
  simp [direction, hc, hn]

/-- **The path of frames** from `e` to a frame with positive definite matrix in it, constant
outside the unit interval, with fields of one direction. -/
theorem exists_framePath [FiniteDimensional ℝ E] (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hpos : ∀ x, (frameMatrix he e' x).PosDef)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) :
    ∃ (f : ℝ → Fin 3 → (x : M) → TangentSpace I x)
      (hf : ∀ t, IsLocalFrameOn I E ∞ (f t) univ) (v : ℝ → (x : M) → TangentSpace I x),
      (∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        fun p : ℝ × M => frameMatrix he (f p.1) p.2 i j) ∧
      (∀ t x, (frameMatrix he (f t) x).PosDef) ∧
      (∀ t, ContMDiff I I.tangent ∞ (fun x => (⟨x, v t x⟩ : TangentBundle I M)) ∧
        (∀ x, v t x ≠ 0) ∧ direction (hf t) (v t) = direction he u) ∧
      f 0 = e ∧ f 1 = e' := by
  set P : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ := fun t x =>
    (1 - Real.smoothTransition t) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      Real.smoothTransition t • frameMatrix he e' x with hP
  have hP1 : ∀ t x, (P t x).PosDef := fun t x => by
    rcases (Real.smoothTransition.nonneg t).eq_or_lt with h | h
    · simp [hP, ← h, Matrix.PosDef.one]
    · exact Matrix.PosDef.posSemidef_add (Matrix.PosSemidef.one.smul
        (sub_nonneg.2 (Real.smoothTransition.le_one t))) ((hpos x).smul h)
  have hs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × M => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
  have hPs : ∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun p : ℝ × M => P p.1 p.2 i j :=
    fun i j => ((contMDiff_const.sub hs).mul contMDiff_const).add
      (hs.mul ((contMDiff_frameMatrix he he' i j).comp contMDiff_snd))
  have hf : ∀ t, IsLocalFrameOn I E ∞ (fun i x => ∑ j, P t x i j • e j x) univ := fun t =>
    isLocalFrameOn_sum_smul he
      (fun i j => (hPs i j).comp (contMDiff_const.prodMk contMDiff_id))
      fun x => (hP1 t x).det_pos.ne'.isUnit
  have hM : ∀ t x, frameMatrix he (fun i y => ∑ j, P t y i j • e j y) x = P t x := fun t x =>
    frameMatrix_eq_of_forall_eq_sum_smul he fun _ => rfl
  have hn := fun {x} (h : u x ≠ 0) => sum_direction_sq he u h
  refine ⟨fun t i x => ∑ j, P t x i j • e j x, hf,
    fun t x => ∑ k, direction he u x k • ∑ j, P t x k j • e j x,
    fun i j => (hPs i j).congr fun p => by rw [hM], fun t x => by rw [hM]; exact hP1 t x,
    fun t => ⟨?_, fun x h0 => ?_, ?_⟩, ?_, ?_⟩
  · exact contMDiffOn_univ.1 (ContMDiffOn.sum_section fun k _ =>
      (contMDiff_pi_space.1 (contMDiff_direction he u hu hu0) k).contMDiffOn.smul_section
        ((hf t).contMDiffOn k))
  · have h1 := Fintype.linearIndependent_iff.1 ((hf t).linearIndependent (mem_univ x))
      (direction he u x) h0
    simpa [h1] using hn (hu0 x)
  · funext x
    exact direction_sum_smul (hf t) (n := direction he u) (hn (hu0 x))
  · funext i x
    simp [hP, Real.smoothTransition.zero, Matrix.one_apply]
  · funext i x
    simp [hP, Real.smoothTransition.one, sum_frameMatrix_smul]

end SeibergWitten
