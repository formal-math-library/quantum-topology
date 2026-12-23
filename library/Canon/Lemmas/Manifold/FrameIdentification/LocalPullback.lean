/-
Frames pulled back along local diffeomorphisms, with their fields scaled.
-/
import Canon.Lemmas.Manifold.FrameComparison.Volume
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Frames pulled back along local diffeomorphisms

Along a local diffeomorphism a frame pulls back, after scaling its fields by functions without
zeros, to a frame.  If the map preserves orientation, the product of the functions is positive and
the frame is positive, so is the pulled back frame.

## Main results

* `Manifold.exists_scaledPullbackFrame`: the frame.
* `Manifold.orientation_of_scaledPullback`: its orientation.
* `Manifold.orientation_eq_of_det_frameMatrix_pos`: frames of one orientation.
-/

open scoped Manifold ContDiff Matrix
open Set Module

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- **A frame pulls back** along a local diffeomorphism, with its fields scaled. -/
theorem exists_scaledPullbackFrame {f : N → M} (hf : IsLocalDiffeomorph I' I ∞ f)
    (he : IsLocalFrameOn I E ∞ e univ) {a : ι → N → ℝ} (ha : ∀ i, ContMDiff I' 𝓘(ℝ) ∞ (a i))
    (ha0 : ∀ i x, a i x ≠ 0) :
    ∃ e' : ι → (x : N) → TangentSpace I' x, IsLocalFrameOn I' E ∞ e' univ ∧
      ∀ x i, mfderiv I' I f x (e' i x) = a i x • e i (f x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd : ∀ x, (mfderiv I' I f x).IsInvertible := fun x =>
    ⟨(hf x).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  let e' : ι → (x : N) → TangentSpace I' x := fun i x =>
    a i x • VectorField.mpullback I' I f (e i) x
  have happly : ∀ x i, mfderiv I' I f x (e' i x) = a i x • e i (f x) := fun x i => by
    simp only [e', VectorField.mpullback_apply, map_smul]
    rw [(hd x).self_apply_inverse]
  refine ⟨e', ⟨fun {x} _ => ?_, fun {x} _ => ?_, fun i => ?_⟩, happly⟩
  · refine LinearIndependent.of_comp (mfderiv I' I f x).toLinearMap ?_
    convert (he.linearIndependent (mem_univ (f x))).units_smul
      (fun i => Units.mk0 _ (ha0 i x)) using 1
    exact funext (happly x)
  · rintro v -
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1
      (he.generating (mem_univ (f x)) (Submodule.mem_top (x := mfderiv I' I f x v)))
    refine Submodule.mem_span_range_iff_exists_fun ℝ |>.2 ⟨fun i => c i * (a i x)⁻¹, ?_⟩
    refine (hd x).injective ?_
    rw [map_sum, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, happly, smul_smul, mul_assoc, inv_mul_cancel₀ (ha0 i x), mul_one]
  · exact ((ha i).contMDiffOn).smul_section (contMDiffOn_univ.2
      (ContMDiff.mpullback_vectorField (contMDiffOn_univ.1 (he.contMDiffOn i)) hf.contMDiff hd
        le_rfl))

section Orientation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {e' : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}

/-- **The pulled back frame is positive**, if the map preserves orientation and the product of
the scalars is positive. -/
theorem orientation_of_scaledPullback {o : Orientation (𝓡 3) N} {o' : Orientation (𝓡 3) M}
    {f : N → M} (hf : o.Preserves o' f)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hpos : ∀ y, ((he.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o'.toFun y)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) {x : N} {a : Fin 3 → ℝ}
    (ha : 0 < ∏ i, a i) (h : ∀ i, mfderiv (𝓡 3) (𝓡 3) f x (e' i x) = a i • e i (f x)) :
    ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x := by
  obtain ⟨A, hA, hAo⟩ := hf x
  let A₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (he'.toBasisAt (mem_univ x)).reindex (finCongr finrank_euclideanSpace_fin.symm)
  let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (he.toBasisAt (mem_univ (f x))).reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hb : ∀ j, b j = e' (Fin.cast finrank_euclideanSpace_fin j) x := fun j =>
    (Basis.reindex_apply (he'.toBasisAt (mem_univ x)) _ j).trans
      (IsLocalFrameOn.toBasisAt_coe he' (mem_univ x) _)
  have hc : ∀ j, c j = e (Fin.cast finrank_euclideanSpace_fin j) (f x) := fun j =>
    (Basis.reindex_apply (he.toBasisAt (mem_univ (f x))) _ j).trans
      (IsLocalFrameOn.toBasisAt_coe he (mem_univ _) _)
  have hbc : ((b.map A₀).reindex (finCongr A₀.finrank_eq)).orientation = c.orientation := by
    rw [eq_comm, Basis.orientation_eq_iff_det_pos]
    have hfun : ⇑((b.map A₀).reindex (finCongr A₀.finrank_eq)) =
        fun i => a (Fin.cast finrank_euclideanSpace_fin i) • c i := funext fun i => by
      rw [Basis.reindex_apply, Basis.map_apply, hb, hc]
      exact (hA _).trans (h _)
    rw [hfun, AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one]
    rwa [Fintype.prod_equiv (finCongr finrank_euclideanSpace_fin)
      (fun i => a (Fin.cast finrank_euclideanSpace_fin i)) a fun _ => rfl]
  have key : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A₀.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A₀ b.orientation) =
        c.orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex, hbc]
  refine (_root_.Orientation.map _ A₀).injective ((_root_.Orientation.reindex ℝ
    (EuclideanSpace ℝ (Fin 3)) (finCongr A₀.finrank_eq)).injective (key.trans ?_))
  exact (hpos (f x)).trans hAo.symm

/-- Frames whose matrix has positive determinant have one orientation. -/
theorem orientation_eq_of_det_frameMatrix_pos {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (σ : Fin 3 ≃ ι') (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {e'' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he'' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e'' univ) {y : M}
    (h : 0 < (frameMatrix he e'' y).det) :
    ((he''.toBasisAt (mem_univ y)).reindex σ).orientation =
      ((he.toBasisAt (mem_univ y)).reindex σ).orientation := by
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
  have h2 : (⇑((he''.toBasisAt (mem_univ y)).reindex σ) ∘ ⇑σ) = fun i => e'' i y := by
    funext i
    simp [IsLocalFrameOn.toBasisAt_coe]
  have h3 : frameMatrix he e'' y =
      ((he.toBasisAt (mem_univ y)).toMatrix fun i => e'' i y)ᵀ := by
    ext i j
    rw [Matrix.transpose_apply, Basis.toMatrix_apply]
    exact he.coeff_apply_of_mem (mem_univ y) (e'' i) j
  rw [h2, Basis.det_apply, ← Matrix.det_transpose, ← h3]
  exact h

end Orientation

end Manifold

end
