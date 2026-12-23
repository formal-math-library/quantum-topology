/-
Flatness up to rotation under identifications of framed manifolds.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat

/-!
# Regions flat up to rotation in identified manifolds

An identification which carries one frame to another and matches the directions carries the turned
fields to the turned fields, so being flat up to rotation is local and passes to open pieces and
along such identifications.

## Main results

* `SeibergWitten.Cylinder.IsRotatedFlatRegion.of_identification`: the transport.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}
  {e' : Fin 3 → (x : N) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
  {u' : (x : N) → TangentSpace I x}

/-- **A region locally identified with one flat up to rotation is flat up to rotation.** -/
theorem IsRotatedFlatRegion.of_identification (h : IsRotatedFlatRegion he u U) {W : Set N}
    (hW : IsOpen W) (hloc : ∀ x ∈ W, ∃ j : OpenPartialHomeomorph N M,
      IsFrameIdentification e' e j ∧ x ∈ j.source ∧ j x ∈ U ∧
        ∀ y ∈ j.source, direction he' u' y = direction he u (j y)) :
    IsRotatedFlatRegion he' u' W := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hev : ∀ {x} {j : OpenPartialHomeomorph N M}, x ∈ j.source →
      (∀ y ∈ j.source, direction he' u' y = direction he u (j y)) →
      direction he' u' =ᶠ[𝓝 x] direction he u ∘ j := fun {x j} hx hd =>
    eventually_of_mem (j.open_source.mem_nhds hx) hd
  refine ⟨hW, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx i k => ?_⟩
  all_goals obtain ⟨j, hj, hxj, hxU, hd⟩ := hloc x hx
  · exact (((h.contMDiffOn_direction.contMDiffAt (h.isOpen.mem_nhds hxU)).comp x
      (hj.contMDiffOn.contMDiffAt (j.open_source.mem_nhds hxj))).congr_of_eventuallyEq
        (hev hxj hd)).contMDiffWithinAt
  · rw [hd x hxj]
    exact h.direction_two _ hxU
  · rw [hd x hxj]
    exact h.sum_direction_sq _ hxU
  · have hm : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) (j x) :=
      (h.contMDiffOn_direction.contMDiffAt (h.isOpen.mem_nhds hxU)).mdifferentiableAt (by simp)
    rw [show frameDeriv e' 2 (direction he' u') x = frameDeriv e' 2 (direction he u ∘ j) x from
        congrArg (fun L : TangentSpace I x →L[ℝ] (Fin 3 → ℝ) => L (e' 2 x))
          (hev hxj hd).mfderiv_eq, hj.frameDeriv_comp hxj 2 hm,
      h.frameDeriv_direction _ hxU]
  · have hpull : ∀ m, VectorField.mpullback I I j (flatField he u m) =ᶠ[𝓝 x]
        flatField he' u' m := fun m => by
      filter_upwards [j.open_source.mem_nhds hxj] with y hy
      have hf : mfderiv I I j y (flatField he' u' m y) = flatField he u m (j y) := by
        rw [flatField, flatField, hd y hy]
        exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans
          (congrArg (_ • ·) (hj.mfderiv_eq y hy k)))
      rw [VectorField.mpullback_apply, ← hf, (hj.isInvertible_mfderiv hy).inverse_apply_self]
    have hdf : ∀ m, MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (fun y => (⟨y, flatField he u m y⟩ : TangentBundle I M)) (j x) := fun m => by
      have hs : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
          (fun y => (⟨y, flatField he u m y⟩ : TangentBundle I M)) U :=
        ContMDiffOn.sum_section fun k _ =>
          (h.contMDiffOn_axisTurn m k).smul_section ((he.contMDiffOn k).mono (subset_univ U))
      exact (hs.contMDiffAt (h.isOpen.mem_nhds hxU)).mdifferentiableAt (by simp)
    have : IsManifold I (minSmoothness ℝ 2) N := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
    have : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
    have hb := VectorField.mpullback_mlieBracket (hdf i) (hdf k)
      (hj.contMDiffOn.contMDiffAt (j.open_source.mem_nhds hxj))
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    rw [(hpull i).mlieBracket_vectorField_eq (hpull k), VectorField.mpullback_apply,
      h.mlieBracket_flatField _ hxU] at hb
    exact hb.symm.trans (map_zero _)

end SeibergWitten.Cylinder
