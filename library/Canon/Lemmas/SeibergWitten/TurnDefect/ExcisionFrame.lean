/-
A global frame which near a compact set is a rotation of a given local one.
-/
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Frames rotated near a compact set

A frame of an orientation on an open set need not extend, but its metric does: blended with that
of a global frame by a cut-off, it has a symmetric positive square root.  So some global frame of
the orientation is a rotation of the given one near any compact subset of the open set.

## Main results

* `SeibergWitten.exists_frame_rotation_near`: **the global frame**.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter Manifold

noncomputable section

namespace SeibergWitten

/-- The convex combinations of `Aᵀ A` and the identity are positive definite. -/
private theorem posDef_blend {A : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1)
    (hA : 0 < c → IsUnit A.det) :
    (c • (Aᵀ * A) + (1 - c) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
  rcases h0.eq_or_lt with h | hc
  · subst h
    rw [zero_smul, zero_add, sub_zero, one_smul]
    exact Matrix.PosDef.one
  · have hB : (Aᵀ * A).PosDef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.PosDef.conjTranspose_mul_self A
        (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det A).2 (hA hc)))
    exact (hB.smul hc).add_posSemidef ((Matrix.PosSemidef.one).smul (sub_nonneg.2 h1))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {e g : Fin 3 → (x : M) → TangentSpace I x}

/-- **A global frame which is a rotation of a local one near a compact set**, of the orientation
of a given global frame. -/
theorem exists_frame_rotation_near (he : IsLocalFrameOn I E ∞ e univ) {V : Set M} (hV : IsOpen V)
    (hg : IsLocalFrameOn I E ∞ g V) (hpos : ∀ x ∈ V, 0 < (frameMatrix he g x).det) {C : Set M}
    (hC : IsCompact C) (hCV : C ⊆ V) :
    ∃ e' : Fin 3 → (x : M) → TangentSpace I x, IsLocalFrameOn I E ∞ e' univ ∧
      (∀ x, (frameMatrix he e' x).PosDef) ∧
      ∃ W : Set M, IsOpen W ∧ C ⊆ W ∧ W ⊆ V ∧ ∀ x ∈ W, ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
        R * Rᵀ = 1 ∧ R.det = 1 ∧ ∀ i, e' i x = ∑ j, R i j • g j x := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨K, hK, hCK, hKV⟩ := exists_compact_between hC hV hCV
  obtain ⟨χ, hχ1, hχ0, hχb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) I
    hC.isClosed hCK
  set A : M → Matrix (Fin 3) (Fin 3) ℝ := fun x => frameMatrix he g x
  have hA : ∀ i j, ContMDiffOn I 𝓘(ℝ) ∞ (fun x => A x i j) V := fun i j => by
    have h1 : ContMDiffOn I 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun x => fun k => he.coeff k x (g i x)) V :=
      ContMDiff.comp_contMDiffOn (g := fun p : TangentBundle I M => fun k => he.coeff k p.1 p.2)
        (f := fun x => (⟨x, g i x⟩ : TangentBundle I M)) (contMDiff_frame_coeff_totalSpace he)
        (hg.contMDiffOn i)
    exact contMDiffOn_pi_space.1 h1 j
  have hts : tsupport χ ⊆ V := (closure_minimal (fun x (hx : χ x ≠ 0) => by_contra fun h => hx (hχ0 x h))
    hK.isClosed).trans hKV
  set G : M → Matrix (Fin 3) (Fin 3) ℝ := fun x => χ x • ((A x)ᵀ * A x) + (1 - χ x) • 1
  have hG : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => G x i j := fun i j x => by
    by_cases hx : x ∈ V
    · have h1 : ContMDiffOn I 𝓘(ℝ) ∞ (fun y => ∑ m, A y m i * A y m j) V :=
        contMDiffOn_finsetSum fun m _ => (hA m i).mul (hA m j)
      have h2 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => χ y * ∑ m, A y m i * A y m j +
          (1 - χ y) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) x :=
        (χ.contMDiff.contMDiffAt.mul (h1.contMDiffAt (hV.mem_nhds hx))).add
          ((contMDiffAt_const.sub χ.contMDiff.contMDiffAt).mul contMDiffAt_const)
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp [G, Matrix.mul_apply]
    · refine (contMDiffAt_const (c := (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hx (hts h)] with y hy
      simp [G, image_eq_zero_of_notMem_tsupport hy]
  have hdetA : ∀ x, 0 < χ x → 0 < (A x).det := fun x hx =>
    hpos x (hts (subset_tsupport _ hx.ne'))
  obtain ⟨P, hP, hPG⟩ := Matrix.exists_contMDiffOn_sqrt (s := univ)
    (fun i j => (hG i j).contMDiffOn)
    fun x _ => posDef_blend (hχb x).1 (hχb x).2 fun hx => (hdetA x hx).ne'.isUnit
  refine ⟨fun i x => ∑ j, P x i j • e j x,
    isLocalFrameOn_sum_smul he (fun i j => contMDiffOn_univ.1 (hP i j))
      (fun x => (hPG x (mem_univ x)).1.det_pos.ne'.isUnit),
    fun x => ?_, ?_⟩
  · rw [frameMatrix_eq_of_forall_eq_sum_smul he fun _ => rfl]
    exact (hPG x (mem_univ x)).1
  obtain ⟨W, hW, hCW, hW1⟩ : ∃ W, IsOpen W ∧ C ⊆ W ∧ ∀ x ∈ W, χ x = 1 := by
    obtain ⟨W, hW, hCW, hW1⟩ := eventually_nhdsSet_iff_exists.1 hχ1
    exact ⟨W, hW, hCW, hW1⟩
  refine ⟨W, hW, hCW, fun x hx => hts (subset_tsupport _ (by simp [hW1 x hx])), fun x hx => ?_⟩
  obtain ⟨hPx, hPP⟩ := hPG x (mem_univ x)
  have hAx : 0 < (A x).det := hdetA x (by rw [hW1 x hx]; exact one_pos)
  have hu : IsUnit (A x).det := hAx.ne'.isUnit
  have hPu : IsUnit (P x).det := hPx.det_pos.ne'.isUnit
  have hPT : (P x)ᵀ = P x := by simpa using hPx.isHermitian.eq
  have hPP' : P x * P x = (A x)ᵀ * A x := by rw [hPP]; simp [G, hW1 x hx]
  have horth : P x * (A x)⁻¹ * (P x * (A x)⁻¹)ᵀ = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hPT]
    calc P x * (A x)⁻¹ * ((A x)ᵀ⁻¹ * P x)
        = P x * ((A x)ᵀ * A x)⁻¹ * P x := by
          rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
      _ = P x * (P x * P x)⁻¹ * P x := by rw [hPP']
      _ = (P x * (P x)⁻¹) * ((P x)⁻¹ * P x) := by
          rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hPu, Matrix.nonsing_inv_mul _ hPu, Matrix.mul_one]
  refine ⟨P x * (A x)⁻¹, horth, ?_, fun i => ?_⟩
  · have h1 := congrArg Matrix.det horth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    have h2 : 0 < (P x * (A x)⁻¹).det := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact mul_pos hPx.det_pos (inv_pos.2 hAx)
    nlinarith
  · simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    conv_lhs => rw [← sum_inv_smul_sum_smul e hu j x]
    simp only [A, sum_frameMatrix_smul]

end SeibergWitten

end
