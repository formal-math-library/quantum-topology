/-
Uniform norms of pairs at different times of a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Transfer
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SupSize

/-!
# Uniform norms at different times

The uniform norms of functions on a closed manifold for two frames bound each other.  So do the
norms of a pair at one time of a path of data and of the pair to which it is carried at another
time.

## Main results

* `FurtherProofs.MonopoleKnot.exists_supSize_le_of_frame`: functions.
* `FurtherProofs.MonopoleKnot.DataPath.exists_supSize_transfer_le`: pairs.
-/

open scoped Manifold ContDiff ENNReal NNReal Matrix Quaternion
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {e e' : ι → (x : M) → TangentSpace I x} {K : Set M}

/-- **Uniform norms for two frames** bound each other. -/
theorem exists_supSize_le_of_frame (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (hK : IsCompact K) (k : ℕ) : ∃ C : ℝ≥0, ∀ f : M → V,
      ContMDiff I 𝓘(ℝ, V) ∞ f → supSize e' K k f ≤ C * supSize e K k f := by
  induction k with
  | zero => exact ⟨1, fun f _ => by simp [supSize]⟩
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    let B : (ι → ℝ) →L[ℝ] (ι → V) →L[ℝ] V :=
      ∑ j, (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).bilinearComp (.proj j) (.proj j)
    have ha (i : ι) : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ fun x => frameMatrix he e' x i :=
      contMDiff_pi_space.2 fun j => contMDiff_frameMatrix he he' i j
    obtain ⟨A, hA⟩ : ∃ A : ι → ℝ≥0, ∀ i, supSize e K k (fun x => frameMatrix he e' x i) = A i :=
      ⟨_, fun i => (ENNReal.coe_toNNReal (supSize_lt_top he hK (ha i)).ne).symm⟩
    refine ⟨C * (1 + ∑ i, ‖B‖₊ * A i), fun f hf => ?_⟩
    have hd {e : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ) (i : ι) :=
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf
    have h1 : ContMDiff I 𝓘(ℝ, ι → V) ∞ fun x j => frameDeriv e j f x :=
      contMDiff_pi_space.2 fun j => hd he j
    have h2 : supSize e K k (fun x j => frameDeriv e j f x) ≤ supSize e K (k + 1) f :=
      (supSize_pi_le he h1).trans le_add_self
    have h3 (i : ι) : supSize e K k (frameDeriv e' i f) ≤
        ‖B‖₊ * A i * supSize e K (k + 1) f := by
      have h4 : frameDeriv e' i f =
          fun x => B (frameMatrix he e' x i) fun j => frameDeriv e j f x :=
        funext fun x => (frameDeriv_eq_sum_frameMatrix_smul he e' i f x).trans (by simp [B])
      rw [h4, mul_assoc, ← hA]
      exact (supSize_bilin_le he B (ha i) h1).trans (mul_le_mul_right (mul_le_mul_right h2 _) _)
    rw [supSize_succ]
    refine (add_le_add (hC f hf) (Finset.sum_le_sum fun i _ => (hC _ (hd he' i)).trans
      (mul_le_mul_right (h3 i) _))).trans ?_
    push_cast
    rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc, add_mul, one_mul, mul_add]
    exact add_le_add_left (mul_le_mul_right supSize_le_succ _) _

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]

set_option maxSynthPendingDepth 3 in
/-- **The uniform norms of a pair** at one time bound those at another time. -/
theorem DataPath.exists_supSize_transfer_le (P : DataPath Y) (s t : ℝ) (k : ℕ) : ∃ C : ℝ≥0,
    ∀ x : MonopoleFloer.Field Y, IsSmoothField x →
      supSize (P.frame t) univ k (fun y => ((P.transfer s t x).1 y, (P.transfer s t x).2 y)) ≤
        C * supSize (P.frame s) univ k fun y => (x.1 y, x.2 y) := by
  have he := P.isLocalFrameOn s
  obtain ⟨C, hC⟩ := exists_supSize_le_of_frame (V := (Fin 3 → ℝ) × ℍ[ℝ]) he (P.isLocalFrameOn t)
    isCompact_univ k
  let B : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) × ℍ[ℝ] →ₗ[ℝ] (Fin 3 → ℝ) × ℍ[ℝ] :=
    ((Matrix.mulVecBilin ℝ ℝ).compr₂ (.inl ℝ _ _)).compl₂ (.fst ℝ _ _)
  let L : (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ] := .inr ℝ _ _ ∘L .snd ℝ _ _
  let M (y : Y) : Fin 3 → Fin 3 → ℝ := frameMatrix he (P.frame t) y
  have hM : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ M :=
    contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j =>
      Manifold.contMDiff_frameMatrix he (P.isLocalFrameOn t) i j
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, supSize (P.frame s) univ k M = A :=
    ⟨_, (ENNReal.coe_toNNReal (supSize_lt_top he isCompact_univ hM).ne).symm⟩
  refine ⟨C * (‖B.toContinuousBilinearMap‖₊ * A + ‖L‖₊), fun x hx => ?_⟩
  have hx' := isSmoothField_transfer (P := P) (s := s) (t := t) hx
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ) × ℍ[ℝ]) ∞ fun y => (x.1 y, x.2 y) :=
    hx.1.prodMk_space hx.2
  have h1 : (fun y => ((P.transfer s t x).1 y, (P.transfer s t x).2 y)) = fun y =>
      B.toContinuousBilinearMap (M y) (x.1 y, x.2 y) + L (x.1 y, x.2 y) :=
    funext fun y => Prod.ext (add_zero _).symm (zero_add _).symm
  refine (hC _ (hx'.1.prodMk_space hx'.2)).trans ?_
  rw [h1, ENNReal.coe_mul, mul_assoc, ENNReal.coe_add, ENNReal.coe_mul, add_mul, mul_assoc, ← hA]
  exact mul_le_mul_right ((supSize_add_le he (contMDiff_bilin _ hM h0) (L.contMDiff.comp h0)).trans
    (add_le_add (supSize_bilin_le he _ hM h0) (supSize_clm_le he L h0))) _

end FurtherProofs.MonopoleKnot
