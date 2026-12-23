/-
Mild paths of exact fields in other frames.
-/
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildSegment
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReframedField

/-!
# Mild paths in other frames

We show that the frames of a mild path of exact fields do not matter: the one-forms of the path form
a mild path in all smooth families of frames.

## Main result

* `SeibergWitten.HeegaardPlug.IsMildPath.of_form_eq`
-/

open Manifold MeasureTheory Set
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The matrices of three frames in each other. -/
theorem frameMatrix_mul {e f g : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (x : M) :
    frameMatrix hf g x * frameMatrix he f x = frameMatrix he g x := by
  refine (frameMatrix_eq_of_forall_eq_sum_smul he fun i => ?_).symm
  conv_lhs => rw [← sum_frameMatrix_smul hf g i x]
  simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.smul_sum, sum_frameMatrix_smul]

/-- The matrices of two smooth families of frames in each other are smooth. -/
private theorem isSmoothFunctionFamily_frameMatrix
    {e f : ℝ → Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (hE : IsFrameFamily e)
    (he : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e s) univ)
    (hF : IsFrameFamily f) (i j : Fin 3) :
    IsSmoothFunctionFamily fun s x => frameMatrix (he s) (f s) x i j := by
  obtain ⟨e₀, he₀, hE⟩ := hE
  obtain ⟨f₀, hf₀, hF⟩ := hF
  have h1 (p : ℝ × M) : frameMatrix (he p.1) (f p.1) p.2 i j =
      ∑ k, frameMatrix hf₀ (f p.1) p.2 i k *
        ∑ l, frameMatrix he₀ f₀ p.2 k l * (frameMatrix he₀ (e p.1) p.2)⁻¹ l j := by
    have h2 : (frameMatrix he₀ (e p.1) p.2)⁻¹ = frameMatrix (he p.1) e₀ p.2 :=
      Matrix.inv_eq_left_inv ((frameMatrix_mul he₀ (he p.1) p.2).trans
        (frameMatrix_eq_of_forall_eq_sum_smul he₀ fun i => by simp [Matrix.one_apply]))
    rw [h2, ← frameMatrix_mul (he p.1) hf₀, ← frameMatrix_mul (he p.1) he₀]
    rfl
  exact ContMDiff.congr (contMDiff_finsetSum fun k _ => (hF i k).mul (contMDiff_finsetSum fun l _ =>
    ((contMDiff_frameMatrix he₀ hf₀ k l).comp contMDiff_snd).mul
      (contMDiff_inv_frameMatrix_family he₀ he hE l j))) h1

variable {G K : ℝ → ExactField o}

/-- The lengths of two smooth families of frames are comparable. -/
private theorem exists_sqrt_le [CompactSpace M] (hG : IsFrameFamily fun s => (G s).frame)
    (hK : IsFrameFamily fun s => (K s).frame) : ∃ C : ℝ, 1 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, ∀ u v,
      (G s).vector u x = (K s).vector v x → √(u ⬝ᵥ u) ≤ C * √(v ⬝ᵥ v) := by
  have h1 : Continuous fun p : ℝ × M =>
      ∑ j, ∑ k, frameMatrix (G p.1).isFrame (K p.1).frame p.2 k j ^ 2 :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
      (isSmoothFunctionFamily_frameMatrix hG (fun s => (G s).isFrame) hK k j).continuous.pow 2
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := M))).bddAbove_image h1.continuousOn
  refine ⟨max 1 √C, le_max_left _ _, fun s hs x u v huv => ?_⟩
  set A := frameMatrix (G s).isFrame (K s).frame x with hA
  have h2 : u = Aᵀ *ᵥ v := by
    rw [← (G s).coord_vector x u, huv, ← (G s).coord_vector x (Aᵀ *ᵥ v)]
    exact congrArg _ (sum_smul_eq (G s).isFrame v)
  have h3 : u ⬝ᵥ u ≤ (∑ j, ∑ k, A k j ^ 2) * (v ⬝ᵥ v) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A k j) v
    simpa [h2, dotProduct, Matrix.mulVec, sq] using h4
  have h4 : ∑ j, ∑ k, A k j ^ 2 ≤ C := hC ⟨(s, x), ⟨hs, mem_univ x⟩, rfl⟩
  have h5 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  refine (Real.sqrt_le_sqrt (h3.trans (mul_le_mul_of_nonneg_right h4 h5))).trans ?_
  rw [Real.sqrt_mul' _ h5]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

/-- **Mild paths in other frames**: the frames do not matter. -/
theorem IsMildPath.of_form_eq [CompactSpace M] (hG : IsMildPath G)
    (hK : IsFrameFamily fun s => (K s).frame) (h : ∀ s, (K s).form = (G s).form) :
    IsMildPath K := by
  obtain ⟨C, hC1, hC⟩ := exists_sqrt_le hG.isFrameFamily hK
  obtain ⟨C', hC1', hC'⟩ := exists_sqrt_le hK hG.isFrameFamily
  have hC0 : 0 < C := one_pos.trans_le hC1
  have hC0' : 0 < C' := one_pos.trans_le hC1'
  set κ : ℝ → M → ℝ := fun s x => (frameMatrix (G s).isFrame (K s).frame x).det
  have hκ0 (s x) : 0 < κ s x := (G s).isPositiveFrame.det_frameMatrix_pos (K s).isPositiveFrame x
  obtain ⟨D, hD1, hD⟩ : ∃ D : ℝ, 1 ≤ D ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, κ s x ≤ D ∧ (κ s x)⁻¹ ≤ D := by
    have h1 : Continuous fun p : ℝ × M => κ p.1 p.2 := Continuous.matrix_det (continuous_matrix
      fun i j => (isSmoothFunctionFamily_frameMatrix hG.isFrameFamily (fun s => (G s).isFrame) hK
        i j).continuous)
    obtain ⟨D, hD⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_univ (X := M))).bddAbove_image
        (h1.add (h1.inv₀ fun p => (hκ0 _ _).ne')).continuousOn
    refine ⟨max 1 D, le_max_left _ _, fun s hs x => ?_⟩
    have h2 := (hD ⟨(s, x), ⟨hs, mem_univ x⟩, rfl⟩).trans (le_max_right 1 D)
    have h3 := hκ0 s x
    have h4 := inv_pos.2 h3
    exact ⟨(le_add_of_nonneg_right h4.le).trans h2, (le_add_of_nonneg_left h3.le).trans h2⟩
  have hD0 : 0 < D := one_pos.trans_le hD1
  -- the lengths of the fields
  have hv (s x) : (K s).vector ((K s).field x) x = (G s).vector (κ s x • (G s).field x) x := by
    rw [ExactField.vector_eq_det_smul_vector (F := G s) (by rw [h]), ← (G s).coord_symm_apply,
      ← (G s).coord_symm_apply, map_smul]
  have hn (s x) : √((κ s x • (G s).field x) ⬝ᵥ (κ s x • (G s).field x)) =
      κ s x * √((G s).field x ⬝ᵥ (G s).field x) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (hκ0 s x).le]
  have h1 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x) : κ s x * √((G s).field x ⬝ᵥ (G s).field x) ≤
      C * √((K s).field x ⬝ᵥ (K s).field x) := (hn s x).symm.trans_le (hC s hs x _ _ (hv s x).symm)
  have h2 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x) : √((K s).field x ⬝ᵥ (K s).field x) ≤
      C' * (κ s x * √((G s).field x ⬝ᵥ (G s).field x)) := (hC' s hs x _ _ (hv s x)).trans_eq
        (by rw [hn])
  -- the one-forms on multiples of vectors
  have hβ (s x) (c : ℝ) (u : TangentSpace (𝓡 3) x) :
      ((G s).form x fun _ => c • u) = c * (G s).form x fun _ => u :=
    form_smul (E := EuclideanSpace ℝ (Fin 3)) ((G s).form x) c u
  have hform : IsSmoothFunctionFamily fun s x k => (K s).form x fun _ => (K s).frame k x := by
    have h3 (p : ℝ × M) (k : Fin 3) : ((K p.1).form p.2 fun _ => (K p.1).frame k p.2) =
        ∑ j, frameMatrix (G p.1).isFrame (K p.1).frame p.2 k j *
          (G p.1).form p.2 fun _ => (G p.1).frame j p.2 := by
      rw [h, ← sum_frameMatrix_smul (G p.1).isFrame (K p.1).frame k p.2]
      exact oneForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) ((G p.1).form p.2) _ _
    refine contMDiff_pi_space.2 fun k => ContMDiff.congr (contMDiff_finsetSum fun j _ =>
      (isSmoothFunctionFamily_frameMatrix hG.isFrameFamily (fun s => (G s).isFrame) hK k j).mul
        (contMDiff_pi_space.1 hG.isSmoothFunctionFamily_form j)) fun p => h3 p k
  have hvol : letI : MeasurableSpace M := borel M
      haveI : BorelSpace M := ⟨rfl⟩
      ∃ C p : ℝ, 2 < p ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε > 0, (frameVolume (K s).frame).real
        {x | √((K s).field x ⬝ᵥ (K s).field x) ≤ ε} ≤ C * ε ^ p := by
    borelize M
    obtain ⟨C₀, p, hp, hC₀⟩ := hG.exists_volume_le
    refine ⟨D * (C₀ * (C * D) ^ p), p, hp, fun s hs ε hε => ?_⟩
    have := isFiniteMeasure_frameVolume (G s).isFrame
    have h3 : frameVolume (K s).frame ≤ ENNReal.ofReal D • frameVolume (G s).frame := by
      rw [frameVolume_eq_withDensity_frameRatio (G s).isFrame (K s).isFrame, ← withDensity_const]
      refine withDensity_mono (.of_forall fun x => ENNReal.ofReal_le_ofReal ?_)
      rw [frameRatio, abs_of_pos (hκ0 s x)]
      exact (hD s hs x).2
    have h4 : {x | √((K s).field x ⬝ᵥ (K s).field x) ≤ ε} ⊆
        {x | √((G s).field x ⬝ᵥ (G s).field x) ≤ C * D * ε} := fun x (hx : _ ≤ ε) => by
      have h5 : 1 ≤ D * κ s x := (inv_le_iff_one_le_mul₀ (hκ0 s x)).1 (hD s hs x).2
      refine (le_mul_of_one_le_left (Real.sqrt_nonneg _) h5).trans ?_
      rw [mul_assoc, mul_comm C, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((h1 hs x).trans (mul_le_mul_of_nonneg_left hx hC0.le)) hD0.le
    have h5 := (measureReal_mono h4).trans (hC₀ s hs (C * D * ε) (by positivity))
    rw [Real.mul_rpow (by positivity) hε.le, ← mul_assoc] at h5
    rw [mul_assoc]
    refine (ENNReal.toReal_mono ?_ (h3 _)).trans ?_
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD0.le]
      exact mul_le_mul_of_nonneg_left h5 hD0.le
  have hen : ∃ L k : ℝ, 0 < k ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ f : M → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x, ∀ v : Fin 3 → ℝ, v ⬝ᵥ v ≤ 1 →
        let l (v : Fin 3 → ℝ) : ℝ := (K s).form x (fun _ => (K s).vector v x) +
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ((K s).vector v x))
        |l v| ≤ L ∧ k * √((K s).field x ⬝ᵥ (K s).field x) - ε ≤ l ((K s).field x) := by
    obtain ⟨L, k, hk, hL⟩ := hG.exists_energy
    refine ⟨C * L, k / C', by positivity, fun s hs ε hε => ?_⟩
    obtain ⟨f, hf, h3⟩ := hL s hs (ε / D) (by positivity)
    refine ⟨f, hf, fun x v hv1 => ?_⟩
    let β (u : TangentSpace (𝓡 3) x) : ℝ := (G s).form x (fun _ => u) +
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x u)
    have h4 (c : ℝ) (u : Fin 3 → ℝ) : β ((G s).vector (c • u) x) = c * β ((G s).vector u x) := by
      rw [← (G s).coord_symm_apply, map_smul, (G s).coord_symm_apply]
      exact (congrArg₂ (· + ·) (hβ s x c _) (map_smul _ _ _)).trans (mul_add _ _ _).symm
    rw [h]
    obtain ⟨u, hu⟩ : ∃ u, (G s).vector u x = (K s).vector v x := ⟨_, (G s).vector_coord x _⟩
    have h5 := (hC s hs x u v hu).trans (mul_le_of_le_one_right hC0.le (Real.sqrt_le_one.2 hv1))
    have h6 : (C⁻¹ • u) ⬝ᵥ (C⁻¹ • u) ≤ 1 := by
      have h6 := (Real.sqrt_le_left hC0.le).1 h5
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, ← sq,
        inv_mul_le_one₀ (by positivity)]
      exact h6
    obtain ⟨h7, h8⟩ := h3 x _ h6
    change |β _| ≤ L at h7
    change _ ≤ β _ at h8
    change |β _| ≤ _ ∧ _ ≤ β _
    rw [h4, abs_mul, abs_of_pos (inv_pos.2 hC0), inv_mul_le_iff₀ hC0] at h7
    refine ⟨hu ▸ h7, ?_⟩
    rw [hv, h4]
    have h9 := mul_le_mul_of_nonneg_left h8 (hκ0 s x).le
    refine le_trans ?_ h9
    have h10 := h2 hs x
    have h11 : κ s x * (ε / D) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hD0, mul_comm]
      exact mul_le_mul_of_nonneg_left (hD s hs x).1 hε.le
    have h12 : k / C' * √((K s).field x ⬝ᵥ (K s).field x) ≤
        κ s x * (k * √((G s).field x ⬝ᵥ (G s).field x)) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hC0']
      nlinarith
    rw [mul_sub]
    linarith
  refine ⟨hK, hform, ?_, fun s hs => ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩, hvol, hen⟩
  · exact (hK.frameCurl (he := fun s => (K s).isFrame) hform).congr fun p =>
      (congrFun (K p.1).exactForm_eq p.2).symm
  · rw [ExactField.density, h, hv, ← (G s).coord_symm_apply, map_smul, hβ, (G s).coord_symm_apply]
    exact mul_pos (hκ0 s x) ((hG.hasMildZeros s hs).density_pos x
      (mt (ExactField.field_eq_zero_iff (by rw [h])).2 hx))
  · rw [h, (hG.hasMildZeros s hs).form_eq_zero x ((ExactField.field_eq_zero_iff (by rw [h])).1 hx)]
  · obtain ⟨C, p, hp, hC⟩ := hvol
    exact ⟨C, p, hp, hC s hs⟩
  · obtain ⟨L, k, hk, hL⟩ := hen
    exact ⟨L, k, hk, hL s hs⟩

end SeibergWitten.HeegaardPlug
