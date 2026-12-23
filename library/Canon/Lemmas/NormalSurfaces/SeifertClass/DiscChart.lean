/-
One disc round finitely many points of a surface.
-/
import Canon.Lemmas.Surface.Homogeneous
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# One disc round finitely many points

Finitely many points of a connected surface lie in one chart, at the integers `0, …, n - 1`, and
what is left outside a closed disc of this chart is path connected.

## Main results

* `NormalSurfaces.SeifertClass.exists_discChart`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Topology

noncomputable section

namespace NormalSurfaces.SeifertClass

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]

/-- A point of a space charted over the plane is planar. -/
theorem isPlanarAt_of_charted (x : B) : Surface.IsPlanarAt x :=
  ⟨(chartAt ℂ x).trans
    Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, by simp⟩

/-- **One disc round finitely many points.** -/
theorem exists_discChart [T2Space B] [ConnectedSpace B] {n : ℕ} {c : Fin n → B}
    (hc : Function.Injective c) :
    ∃ J : ℂ → B, IsOpenEmbedding J ∧ (∀ k : Fin n, J ((k : ℕ) : ℂ) = c k) ∧
      ∀ R : ℝ, 0 < R → IsPathConnected (J '' closedBall 0 R)ᶜ := by
  classical
  obtain ⟨x⟩ : Nonempty B := inferInstance
  let L : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  obtain ⟨ι, hι, -⟩ := (isPlanarAt_of_charted x).exists_isOpenEmbedding
  have hinj : Function.Injective fun k : Fin n => ι (L ((k : ℕ) : ℂ)) := fun k l h =>
    Fin.ext (Nat.cast_injective (L.injective (hι.injective h)))
  obtain ⟨h, hh⟩ := Surface.exists_homeomorph_map_family (fun y : B => isPlanarAt_of_charted y)
    (ULift (Fin n)) _ _ (hinj.comp ULift.down_injective) (hc.comp ULift.down_injective)
  refine ⟨fun z => h (ι (L z)), h.isOpenEmbedding.comp (hι.comp L.isOpenEmbedding),
    fun k => hh ⟨k⟩,
    fun R hR => ?_⟩
  set J : ℂ → B := fun z => h (ι (L z))
  have hJ : IsOpenEmbedding J := h.isOpenEmbedding.comp (hι.comp L.isOpenEmbedding)
  have hbig : ∀ R' : ℝ, 0 < R' → IsConnected (J '' ball 0 R')ᶜ := fun R' hR' => by
    let D : EuclideanSpace ℝ (Fin 2) → B := fun v => J (R' • L.symm v)
    have hD : IsOpenEmbedding D := hJ.comp
      ((Homeomorph.smulOfNeZero R' hR'.ne').isOpenEmbedding.comp L.symm.isOpenEmbedding)
    have hc' := Surface.isConnected_compl_discs_union (M := B) (n := 1) (fun _ => D) (fun _ => hD)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (P := ∅) finite_empty (by simp)
      (by simp)
    have himage : D '' ball 0 1 = J '' ball 0 R' := by
      have e : (fun v => R' • L.symm v) '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
          ball (0 : ℂ) R' := by
        rw [← image_image (fun w => R' • w) L.symm,
          show (L.symm : EuclideanSpace ℝ (Fin 2) → ℂ) '' ball 0 1 = ball 0 1 by simp [L],
          image_smul, smul_unitBall hR'.ne', Real.norm_of_nonneg hR'.le]
      rw [← e, image_image]
    simpa [iUnion_const, himage] using hc'
  set V := (J '' closedBall 0 R)ᶜ with hV
  have hVo : IsOpen V :=
    ((isCompact_closedBall 0 R).image hJ.continuous).isClosed.isOpen_compl
  have hsub : ∀ R', R < R' → (J '' ball 0 R')ᶜ ⊆ V := fun R' hR' =>
    compl_subset_compl.2 (image_mono (closedBall_subset_ball hR'))
  have hconn : IsConnected V := by
    have heq : V = ⋃ m : ℕ, (J '' ball 0 (R + 1 / (m + 1)))ᶜ := by
      refine Subset.antisymm (fun b hb => mem_iUnion.2 ?_)
        (iUnion_subset fun m => hsub _ (lt_add_of_pos_right R Nat.one_div_pos_of_nat))
      by_cases hJb : b ∈ range J
      · obtain ⟨z, rfl⟩ := hJb
        have hz : R < ‖z‖ := lt_of_not_ge fun hle => hb ⟨z, mem_closedBall_zero_iff.2 hle, rfl⟩
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
        refine ⟨m, fun ⟨w, hw, e⟩ => ?_⟩
        rw [hJ.injective e, mem_ball_zero_iff] at hw
        linarith
      · exact ⟨0, fun ⟨w, _, e⟩ => hJb ⟨w, e⟩⟩
    rw [heq]
    have hpos : ∀ m : ℕ, 0 < R + 1 / ((m : ℝ) + 1) := fun m => by positivity
    obtain ⟨b, hb⟩ := (hbig _ (hpos 0)).nonempty
    refine ⟨⟨b, mem_iUnion.2 ⟨0, hb⟩⟩, isPreconnected_iUnion ⟨b, mem_iInter.2 fun m => ?_⟩
      fun m => (hbig _ (hpos m)).isPreconnected⟩
    refine compl_subset_compl.2 (image_mono (ball_subset_ball ?_)) hb
    gcongr
    simp
  have : LocallyPathConnectedSpace B := ChartedSpace.locallyPathConnectedSpace ℂ B
  exact hVo.isConnected_iff_isPathConnected.1 hconn

end NormalSurfaces.SeifertClass
