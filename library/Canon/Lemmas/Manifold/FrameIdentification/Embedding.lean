/-
Frames pulled back along open embeddings, and integrals cut along their ranges.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Cut
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.TangentPullback
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Frames along open embeddings

A smooth open embedding `φ : N → M` with bijective differentials carries the pulled back frame to
the frame, so it identifies `N` with its range, and the pulled back frame is positive if `φ`
preserves orientations.  An integral over `M` of a function which vanishes outside finitely many
disjoint ranges is then the sum of the integrals over the sources.

## Main results

* `Manifold.isLocalFrameOn_mpullback_of_bijective`: the pulled back frame.
* `Manifold.exists_identification_of_isOpenEmbedding`: the identification.
* `Manifold.orientation_mpullback_eq`: positivity.
* `Manifold.integral_eq_sum_of_isOpenEmbedding`: the integral cut along the ranges.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function MeasureTheory Module VectorField

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  {k : Type*} {e : k → (x : M) → TangentSpace 𝓘(ℝ, E) x} {φ : N → M}

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- The differential carries the pulled back frame to the frame. -/
theorem mfderiv_mpullback_of_bijective {x : N}
    (h : Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x)) (v : (y : M) → TangentSpace 𝓘(ℝ, E) y) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) φ v x) = v (φ x) := by
  rw [mpullback_apply]
  exact (isInvertible_mfderiv_of_bijective h).self_apply_inverse _

/-- **The pulled back frame is a frame.** -/
theorem isLocalFrameOn_mpullback_of_bijective (he : IsLocalFrameOn 𝓘(ℝ, E) E ∞ e univ)
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ)
    (hbij : ∀ x, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x)) :
    IsLocalFrameOn 𝓘(ℝ, E) E ∞ (fun i => mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) φ (e i)) univ := by
  have hinv : ∀ x, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x).IsInvertible := fun x =>
    isInvertible_mfderiv_of_bijective (hbij x)
  have hsum : ∀ x, ∃ L : TangentSpace 𝓘(ℝ, E) (φ x) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x,
      ∀ i, mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) φ (e i) x = L (e i (φ x)) := fun x =>
    ⟨(LinearEquiv.ofBijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x).toLinearMap (hbij x)).symm,
      fun i => (LinearEquiv.eq_symm_apply _).2 (mfderiv_mpullback_of_bijective (hbij x) (e i))⟩
  refine ⟨fun {x} _ => ?_, fun {x} _ => ?_, fun i => ?_⟩
  · obtain ⟨L, hL⟩ := hsum x
    simp only [hL]
    exact (he.linearIndependent (mem_univ (φ x))).map' L.toLinearMap (LinearEquiv.ker _)
  · obtain ⟨L, hL⟩ := hsum x
    simp only [hL]
    rw [show (range fun i => L (e i (φ x))) = L.toLinearMap '' range (fun i => e i (φ x)) from
      range_comp _ _, Submodule.span_image, top_le_iff.1 (he.generating (mem_univ (φ x))),
      Submodule.map_top, LinearEquiv.range]
  · rw [contMDiffOn_univ]
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    exact ContMDiff.mpullback_vectorField (contMDiffOn_univ.1 (he.contMDiffOn i)) hφ hinv le_rfl

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- **An open embedding identifies its source with its range.** -/
theorem exists_identification_of_isOpenEmbedding [Nonempty N]
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ) (hφo : Topology.IsOpenEmbedding φ)
    (hbij : ∀ x, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x)) :
    ∃ j : OpenPartialHomeomorph N M, ⇑j = φ ∧ j.source = univ ∧ j.target = range φ ∧
      IsFrameIdentification (fun i => mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) φ (e i)) e j := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set j := hφo.toOpenPartialHomeomorph φ
  have htgt : j.target = range φ := hφo.toOpenPartialHomeomorph_target
  refine ⟨j, rfl, hφo.toOpenPartialHomeomorph_source, htgt, ?_, ?_, fun x _ i => ?_⟩
  · exact hφ.contMDiffOn
  · exact fun y hy =>
      (j.contMDiffAt_symm_of_bijective_mfderiv hy (by simp) (hφ _) (hbij _)).contMDiffWithinAt
  · exact mfderiv_mpullback_of_bijective (hbij x) (e i)

section Orientation

variable {n : ℕ} (hn : finrank ℝ E = n) {e : Fin n → (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {o : Orientation 𝓘(ℝ, E) M} {o' : Orientation 𝓘(ℝ, E) N}

/-- **The pulled back frame is positive** if the map preserves orientations. -/
theorem orientation_mpullback_eq {he : IsLocalFrameOn 𝓘(ℝ, E) E ∞ e univ}
    {he' : IsLocalFrameOn 𝓘(ℝ, E) E ∞ (fun i => mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) φ (e i)) univ}
    {x : N} (hφ : o'.PreservesAt o φ x)
    (ho : ((he.toBasisAt (mem_univ (φ x))).reindex (finCongr hn.symm)).orientation =
      o.toFun (φ x)) :
    ((he'.toBasisAt (mem_univ x)).reindex (finCongr hn.symm)).orientation = o'.toFun x := by
  obtain ⟨A, hA, hAo⟩ := hφ
  have hbij : Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x) := by
    rw [show ⇑(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x) = ⇑A from funext fun v => (hA v).symm]
    exact A.bijective
  have h2 : (fun i => A (he'.toBasisAt (mem_univ x) i)) = he.toBasisAt (mem_univ (φ x)) := by
    funext i
    rw [IsLocalFrameOn.toBasisAt_coe, IsLocalFrameOn.toBasisAt_coe, hA,
      mfderiv_mpullback_of_bijective hbij]
  have h3 := (reindex_map_orientation_eq_iff hn hn rfl (he'.toBasisAt (mem_univ x))
    (he.toBasisAt (mem_univ (φ x))) A).2 (by rw [h2, Basis.det_self]; exact zero_lt_one)
  rw [ho, ← hAo] at h3
  exact (_root_.Orientation.map (Fin (finrank ℝ E)) A).injective
    ((_root_.Orientation.reindex ℝ (TangentSpace 𝓘(ℝ, E) (φ x)) _).injective h3)

end Orientation

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [Fintype k]
  {ι : Type*} {P : ι → Type*} [∀ a, TopologicalSpace (P a)]
  [∀ a, ChartedSpace E (P a)] [∀ a, IsManifold 𝓘(ℝ, E) ∞ (P a)]
  [∀ a, SigmaCompactSpace (P a)] [∀ a, MeasurableSpace (P a)] [∀ a, BorelSpace (P a)]
  {ψ : ∀ a, P a → M} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **An integral cut along disjoint ranges.** -/
theorem integral_eq_sum_of_isOpenEmbedding [Fintype ι]
    (hψ : ∀ a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ψ a)) (hψo : ∀ a, Topology.IsOpenEmbedding (ψ a))
    (hbij : ∀ a x, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ a) x))
    (hdisj : Pairwise fun a b => Disjoint (range (ψ a)) (range (ψ b))) {F : M → V}
    (hF : Integrable F (frameVolume e)) (hF0 : ∀ x, (∀ a, x ∉ range (ψ a)) → F x = 0) :
    ∫ x, F x ∂frameVolume e = ∑ a, ∫ x, F (ψ a x)
      ∂frameVolume (fun i => mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ a) (e i)) := by
  have hm : ∀ a, MeasurableSet (range (ψ a)) := fun a => (hψo a).isOpen_range.measurableSet
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ a, range (ψ a))
      fun x hx => hF0 x fun a ha => hx (mem_iUnion.2 ⟨a, ha⟩),
    integral_iUnion_fintype hm hdisj fun a => hF.integrableOn]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases isEmpty_or_nonempty (P a) with h | h
  · simp [range_eq_empty (ψ a), Measure.eq_zero_of_isEmpty]
  · obtain ⟨j, hj, hsrc, htgt, hid⟩ :=
      exists_identification_of_isOpenEmbedding (e := e) (hψ a) (hψo a) (hbij a)
    rw [← htgt, ← (hid.integral_indicator_comp hF).2, hsrc, indicator_univ, hj]
    rfl

end Manifold

end
