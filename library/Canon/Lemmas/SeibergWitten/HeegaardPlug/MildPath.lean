/-
Paths of exact fields whose zeros are mild with the same constants.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildCopy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildSegment

/-!
# Mild paths of exact fields

We show that growing paths are mild, and that isometric copies of the fields of a mild path form a
mild path if they depend smoothly on the parameter.

## Main results

* `SeibergWitten.HeegaardPlug.IsGrowing.isMildPath`
* `SeibergWitten.HeegaardPlug.IsMildPath.of_isCopy`
-/

open Manifold MeasureTheory Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

variable [CompactSpace M]

/-- **Growing paths are mild.** -/
theorem IsGrowing.isMildPath {G : ℝ → ExactField o} {m : ℝ → ℝ} (hG : IsGrowing G m) :
    IsMildPath G where
  isFrameFamily := ⟨_, (G 0).isFrame, hG.contMDiff_frame⟩
  isSmoothFunctionFamily_form := hG.isSmoothFunctionFamily_form
  isSmoothFunctionFamily_field := hG.isSmoothFunctionFamily_field
  hasMildZeros s _ := hG.hasMildZeros_apply s
  exists_volume_le := by
    let : MeasurableSpace M := borel M
    have : BorelSpace M := ⟨rfl⟩
    exact hG.exists_volume_le isCompact_Icc
  exists_energy := by
    obtain ⟨K, c, hc, -, h⟩ := hG.exists_energy (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    refine ⟨3 * K, c, hc, fun s hs ε hε => ?_⟩
    obtain ⟨f, hf, h1⟩ := h ε hε
    refine ⟨f, hf, fun x v hv => ?_⟩
    obtain ⟨h2, h3⟩ := h1 s hs x
    have h4 (v : Fin 3 → ℝ) : (G s).form x (fun _ => (G s).vector v x) +
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ((G s).vector v x)) =
          (fun i => (G s).form x (fun _ => (G s).frame i x) +
            Manifold.frameDeriv (G s).frame i f x) ⬝ᵥ v := by
      have h4 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ((G s).vector v x)) =
          ∑ i, v i * Manifold.frameDeriv (G s).frame i f x :=
        (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
      have h5 := form_sum (E := EuclideanSpace ℝ (Fin 3)) ((G s).form x) v fun i => (G s).frame i x
      rw [h4]
      refine (congrArg (· + _) h5).trans ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => (mul_add _ _ _).symm.trans (mul_comm _ _)
    refine ⟨?_, h3.trans_eq (h4 _).symm⟩
    refine (congrArg abs (h4 v)).trans_le ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ K fun i _ => ?_).trans_eq (by simp)))
    have h5 : |v i| ≤ 1 := abs_le_one_iff_mul_self_le_one.2
      ((Finset.single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ i)).trans hv)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h5).trans ((norm_le_pi_norm _ i).trans h2)

/-- **Isometric copies** of the fields of a mild path form a mild path. -/
theorem IsMildPath.of_isCopy {G K : ℝ → ExactField o} (hG : IsMildPath G)
    {Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hGK : ∀ s, (G s).IsCopy (K s) (Φ s))
    (hK : IsFrameFamily fun s => (K s).frame)
    (h : IsSmoothFunctionFamily fun s x k => (K s).form x fun _ => (K s).frame k x) :
    IsMildPath K := by
  refine ⟨hK, h, (hK.frameCurl (he := fun s => (K s).isFrame) h).congr fun p =>
    (congrFun (K p.1).exactForm_eq p.2).symm,
    fun s hs => (hGK s).hasMildZeros (hG.hasMildZeros s hs), ?_, ?_⟩
  · borelize M
    obtain ⟨C, p, hp, hC⟩ := hG.exists_volume_le
    exact ⟨C, p, hp, fun s hs ε hε => ((hGK s).frameVolume_eq ε).trans_le (hC s hs ε hε)⟩
  · obtain ⟨L, k, hk, hL⟩ := hG.exists_energy
    refine ⟨L, k, hk, fun s hs ε hε => ?_⟩
    obtain ⟨f, hf, hfG⟩ := hL s hs ε hε
    refine ⟨f ∘ (Φ s).symm, hf.comp (Φ s).symm.contMDiff, fun y v hv => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, Φ s x = y := (Φ s).surjective y
    obtain ⟨u, hu⟩ := ExactField.exists_mfderiv_eq (G s) (K s) (Φ s) x v
    intro l
    simp only [l, (hGK s).form_add_mfderiv hf hu,
      (hGK s).form_add_mfderiv hf ((hGK s).mfderiv_field x), (hGK s).dotProduct_field]
    exact hfG x u (by rwa [(hGK s).dotProduct_eq x u v hu])

omit [CompactSpace M] in
/-- An exact field with mild zeros is a mild path. -/
theorem ExactField.HasMildZeros.isMildPath_const {F : ExactField o} (hF : F.HasMildZeros) :
    IsMildPath fun _ => F where
  isFrameFamily := isFrameFamily_const F.isFrame
  isSmoothFunctionFamily_form := F.contMDiff_form.comp contMDiff_snd
  isSmoothFunctionFamily_field := F.contMDiff.comp contMDiff_snd
  hasMildZeros _ _ := hF
  exists_volume_le := by
    borelize M
    obtain ⟨C, p, hp, hC⟩ := hF.exists_volume_le
    exact ⟨C, p, hp, fun _ _ => hC⟩
  exists_energy := by
    obtain ⟨K, k, hk, h⟩ := hF.exists_energy
    exact ⟨K, k, hk, fun _ _ => h⟩

/-- Isometric copies of an exact field with mild zeros form a mild path. -/
theorem ExactField.HasMildZeros.isMildPath {F : ExactField o} (hF : F.HasMildZeros)
    {K : ℝ → ExactField o} {Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hK : ∀ s, F.IsCopy (K s) (Φ s))
    {P : ℝ × M → Matrix (Fin 3) (Fin 3) ℝ}
    (hP : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p => P p i j)
    (hKP : ∀ s k x, (K s).frame k x = ∑ i, P (s, x) k i • F.frame i x)
    (hKF : ∀ i, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M =>
      (K p.1).form p.2 fun _ => F.frame i p.2) : IsMildPath K := by
  have h1 (s x k) : (K s).form x (fun _ => (K s).frame k x) =
      ∑ i, P (s, x) k i * (K s).form x fun _ => F.frame i x := by
    rw [hKP]
    exact oneForm_sum_smul (E := EuclideanSpace ℝ (Fin 3)) ((K s).form x) _ _
  refine hF.isMildPath_const.of_isCopy hK ⟨_, F.isFrame, fun i j => (hP i j).congr fun p =>
    congrFun₂ (frameMatrix_eq_of_forall_eq_sum_smul F.isFrame fun i => hKP p.1 i p.2) i j⟩ ?_
  simp only [h1]
  exact contMDiff_pi_space.2 fun k => contMDiff_finsetSum fun i _ => (hP k i).mul (hKF i)

end SeibergWitten.HeegaardPlug
