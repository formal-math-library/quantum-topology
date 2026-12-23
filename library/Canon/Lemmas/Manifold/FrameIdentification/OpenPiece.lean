/-
Frames on an open piece of a manifold and their identification with frames of the manifold.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Frames on an open piece

A frame of a manifold restricts to an open subset `S`, and may be rescaled there by smooth
functions without zeros, as when the arclength is made infinite towards the boundary of `S`.  On
an open set where the rescaled frame agrees with a frame of the manifold the inclusion is an
identification of framed manifolds.

## Main results

* `Manifold.isLocalFrameOn_opens`: the restricted rescaled frame.
* `Manifold.exists_identification_opens`: the inclusion as an identification.
-/

open scoped Manifold ContDiff Topology
open Set TopologicalSpace Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {S : Opens M}

/-- A vector field read on an open subset is smooth. -/
theorem contMDiff_opens_vectorField [FiniteDimensional ℝ E]
    {v : (x : M) → TangentSpace I x} (hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M))) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x : S => (⟨x, v x⟩ : TangentBundle I S)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hinv : ∀ x : S, (mfderiv I I (Subtype.val : S → M) x).IsInvertible := fun x => by
    rw [mfderiv_opens_subtype_val]
    exact ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩
  intro x
  have h := ContMDiffAt.mpullback_vectorField_preimage (I := I) (I' := I) (n := ∞) (m := ∞)
    (f := (Subtype.val : S → M)) (x₀ := x) (hv x) (contMDiff_subtype_val x) (hinv x) (by simp)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  have hy : VectorField.mpullback I I (Subtype.val : S → M) v y = v y := by
    rw [VectorField.mpullback_apply, mfderiv_opens_subtype_val]
    exact congrFun (congrArg DFunLike.coe ContinuousLinearMap.inverse_id) (v y)
  simp only [hy]

/-- **A frame restricted to an open subset and rescaled.** -/
theorem isLocalFrameOn_opens [FiniteDimensional ℝ E] {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {a : ι → S → ℝ} (ha : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (a i))
    (ha0 : ∀ i x, a i x ≠ 0) :
    IsLocalFrameOn (V := fun x : S => TangentSpace I x) I E ∞
      (fun i (x : S) => (a i x • e i (x : M) : E)) univ where
  linearIndependent {x} _ :=
    (he.linearIndependent (mem_univ (x : M))).units_smul fun i => Units.mk0 _ (ha0 i x)
  generating {x} _ := by
    refine le_trans (he.generating (mem_univ (x : M))) (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    have h : (a i x)⁻¹ • (a i x • e i (x : M) : E) = e i (x : M) :=
      inv_smul_smul₀ (ha0 i x) (e i (x : M) : E)
    show (e i (x : M) : E) ∈ Submodule.span ℝ (range fun k => (a k x • e k (x : M) : E))
    rw [← h]
    exact Submodule.smul_mem (M := E) _ _ (Submodule.subset_span (M := E) ⟨i, rfl⟩)
  contMDiffOn i := ((ha i).contMDiffOn).smul_section
    (contMDiff_opens_vectorField fun x => (he.contMDiffOn i).contMDiffAt univ_mem).contMDiffOn

omit [IsManifold I ∞ M] in
/-- **The inclusion as an identification** where the frames agree. -/
theorem exists_identification_opens [Nonempty S] {e : ι → (x : M) → TangentSpace I x}
    {e' : ι → (x : S) → TangentSpace I x} {V : Set M} (hV : IsOpen V) (hVS : V ⊆ S)
    (hagree : ∀ (x : S), (x : M) ∈ V → ∀ i, (e' i x : E) = e i (x : M)) :
    ∃ j : OpenPartialHomeomorph S M, ⇑j = Subtype.val ∧ j.source = Subtype.val ⁻¹' V ∧
      j.target = V ∧ IsFrameIdentification e' e j := by
  set j₀ := S.openPartialHomeomorphSubtypeCoe inferInstance
  set j := j₀.restrOpen (Subtype.val ⁻¹' V) (hV.preimage continuous_subtype_val)
  have hsrc : j.source = Subtype.val ⁻¹' V := by simp [j, j₀]
  have htgt : j.target = V := by
    rw [← j.image_source_eq_target, hsrc]
    show Subtype.val '' (Subtype.val ⁻¹' V) = V
    rw [image_preimage_eq_inter_range, Subtype.range_coe_subtype]
    exact inter_eq_left.2 hVS
  refine ⟨j, rfl, hsrc, htgt, ?_, ?_, fun x hx i => ?_⟩
  · exact contMDiff_subtype_val.contMDiffOn
  · intro y hy
    have h : ((j.symm y : S) : M) = y := j.right_inv hy
    refine (ContMDiffWithinAt.congr_of_mem ?_ (fun z hz => rfl) hy)
    refine ((contMDiffAt_iff_target.2 ?_).contMDiffWithinAt)
    refine ⟨j.continuousAt_symm hy, ?_⟩
    have hev : extChartAt I (j.symm y) ∘ j.symm =ᶠ[𝓝 y] extChartAt I ((j.symm y : S) : M) := by
      filter_upwards [j.open_target.mem_nhds hy] with z hz
      show extChartAt I ((j.symm y : S) : M) ((j.symm z : S) : M) = _
      rw [show ((j.symm z : S) : M) = z from j.right_inv hz]
    refine (contMDiffAt_extChartAt.congr_of_eventuallyEq ?_)
    simpa [h] using hev
  · show mfderiv I I (Subtype.val : S → M) x (e' i x) = e i (x : M)
    rw [mfderiv_opens_subtype_val]
    exact hagree x (by rwa [hsrc] at hx) i

end Manifold
