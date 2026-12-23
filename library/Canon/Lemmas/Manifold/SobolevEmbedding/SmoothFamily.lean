/-
Smooth families of coefficients give smooth curves of operators.
-/
import Canon.Lemmas.Manifold.SmoothFamilyCurve
import Canon.Lemmas.Manifold.SobolevEmbedding.CoefficientFamily
import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
# Smooth curves of operators with variable coefficients

A family of linear or bilinear maps between finite-dimensional spaces, smooth on vectors in the
parameter and the point of a closed manifold jointly, gives a smooth curve of operators from `L²`
to `L²`, or of bilinear operators from jets of class `L²_1` to `L²`.

## Main results

* `Manifold.SobolevEmbedding.exists_contDiff_coefficientLp`: linear families.
* `Manifold.SobolevEmbedding.exists_contDiff_bilinLp`: bilinear families.
-/

open MeasureTheory Set Module Filter
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace Manifold.SobolevEmbedding

section Abstract

variable {C D D' Y : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup D]
  [NormedSpace ℝ D] [NormedAddCommGroup D'] [NormedSpace ℝ D'] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- A smooth curve followed by a bounded family of bilinear maps is jointly smooth. -/
theorem contDiff_apply_apply (S : C →L[ℝ] D →L[ℝ] D' →L[ℝ] Y) {G : ℝ → C}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ fun p : ℝ × D × D' => S (G p.1) p.2.1 p.2.2 :=
  ((S.contDiff.comp (hG.comp contDiff_fst)).clm_apply
    (contDiff_fst.comp contDiff_snd)).clm_apply (contDiff_snd.comp contDiff_snd)

/-- A bounded family of bilinear maps has a bound. -/
theorem exists_nnreal_bound (S : C →L[ℝ] D →L[ℝ] D' →L[ℝ] Y) :
    ∃ c : ℝ≥0, ∀ z, ‖S z‖ ≤ c * ‖z‖ := by
  obtain ⟨K, -, hK⟩ := ContinuousLinearMap.bound (𝕜 := ℝ) (𝕜₂ := ℝ) (E := C)
    (F := D →L[ℝ] D' →L[ℝ] Y) (σ₁₂ := RingHom.id ℝ) S
  exact ⟨K.toNNReal, fun z =>
    (hK z).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (norm_nonneg z))⟩

end Abstract

section Values

variable (κ : Type*) [Fintype κ] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Linear maps from their values on a basis. -/
def ofBasisValues (b : Basis κ ℝ V) : (κ → W) →L[ℝ] V →L[ℝ] W :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (b.constr ℝ).toLinearMap)

theorem ofBasisValues_apply (b : Basis κ ℝ V) (f : V →ₗ[ℝ] W) (v : V) :
    ofBasisValues κ b (fun k => f (b k)) v = f v := by
  show b.constr ℝ (fun k => f (b k)) v = f v
  rw [b.constr_self]

end Values

section Bilinear

variable (κ κ' : Type*) [Fintype κ] [Fintype κ'] {V V' W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [FiniteDimensional ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Bilinear maps from their values on two bases. -/
def ofBasesValues (b : Basis κ ℝ V) (b' : Basis κ' ℝ V') :
    (κ → κ' → W) →L[ℝ] V →L[ℝ] V' →L[ℝ] W :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      ((b.constr ℝ).toLinearMap.comp
        (LinearMap.pi fun k => LinearMap.toContinuousLinearMap.toLinearMap.comp
          ((b'.constr ℝ).toLinearMap.comp (LinearMap.proj k)))))

theorem ofBasesValues_apply (b : Basis κ ℝ V) (b' : Basis κ' ℝ V') (f : V →ₗ[ℝ] V' →ₗ[ℝ] W)
    (v : V) (v' : V') :
    ofBasesValues κ κ' b b' (fun k k' => f (b k) (b' k')) v v' = f v v' := by
  show b.constr ℝ (fun k => LinearMap.toContinuousLinearMap
    (b'.constr ℝ fun k' => f (b k) (b' k'))) v v' = f v v'
  have h : ∀ k, (b'.constr ℝ fun k' => f (b k) (b' k')) = f (b k) := fun k => b'.constr_self ℝ (f (b k))
  simp only [h]
  exact congrArg (· v') (DFunLike.congr_fun
    (b.constr_self ℝ (LinearMap.toContinuousLinearMap.toLinearMap.comp f)) v)

end Bilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **A smooth family of linear maps gives a smooth curve of operators.** -/
theorem exists_contDiff_coefficientLp (ν : Measure M) (A : ℝ → M → V →ₗ[ℝ] W)
    (hA : ∀ v, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, W) ∞ fun p : ℝ × M => A p.1 p.2 v) :
    ∃ T : ℝ → Lp V 2 ν →L[ℝ] Lp W 2 ν,
      ContDiff ℝ ∞ T ∧ ∀ t f, ⇑(T t f) =ᵐ[ν] fun x => A t x (f x) := by
  set b := finBasis ℝ V
  obtain ⟨G, hG, hGv⟩ := exists_contDiff_of_contMDiff (I := I)
    (F := fun t x k => A t x (b k)) (contMDiff_pi_space.2 fun k => hA (b k))
  obtain ⟨T, hT⟩ := exists_coefficientLpCLM ν (ofBasisValues _ (W := W) b)
  refine ⟨fun t => T (G t), T.contDiff.comp hG, fun t f => ?_⟩
  filter_upwards [hT (G t) f] with x hx
  rw [hx, show G t x = fun k => A t x (b k) from hGv t x, ofBasisValues_apply]

variable [BoundarylessManifold I M] [T2Space M] {ι : Type*} [Fintype ι]
  {e : ι → (x : M) → TangentSpace I x}

/-- **A smooth family of bilinear maps gives a smooth curve of bilinear operators.** -/
theorem exists_contDiff_bilinLp (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
    (B : ℝ → M → V →ₗ[ℝ] V' →ₗ[ℝ] W)
    (hB : ∀ v v', ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, W) ∞ fun p : ℝ × M => B p.1 p.2 v v') :
    ∃ T : ℝ → ↥(frameSobolevJets V he) →L[ℝ] ↥(frameSobolevJets V' he) →L[ℝ]
        Lp W 2 (frameVolume e),
      (ContDiff ℝ ∞ fun p : ℝ × ↥(frameSobolevJets V he) × ↥(frameSobolevJets V' he) =>
        T p.1 p.2.1 p.2.2) ∧ ∀ t J K, ⇑(T t J K) =ᵐ[frameVolume e]
        fun x => B t x (J.1 x).1 (K.1 x).1 := by
  set b := finBasis ℝ V
  set b' := finBasis ℝ V'
  obtain ⟨G, hG, hGv⟩ := exists_contDiff_of_contMDiff (I := I)
    (F := fun t x k k' => B t x (b k) (b' k'))
    (contMDiff_pi_space.2 fun k => contMDiff_pi_space.2 fun k' => hB (b k) (b' k'))
  obtain ⟨c, hc⟩ := exists_nnreal_bound (ofBasesValues _ _ (W := W) b b')
  obtain ⟨T, hT⟩ := exists_bilinLpCLM hE he (ofBasesValues _ _ (W := W) b b') (c := c) hc
  refine ⟨fun t => T (G t), contDiff_apply_apply T hG, fun t J K => ?_⟩
  filter_upwards [hT (G t) J K] with x hx
  rw [hx, show G t x = fun k k' => B t x (b k) (b' k') from hGv t x, ofBasesValues_apply]

end Manifold.SobolevEmbedding
