import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.TetrahedronDisc
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.Double
import Canon.Other.Proofs.Lemmas.Manifold.HeegaardSplittingManifold
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt
import Canon.Other.Proofs.Manifold.Casson.Heegaard
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Charts about the splitting surface that keep the sides

Every point of the surface of a Heegaard splitting of an oriented 3-manifold is the centre of a
positive chart in which the first handlebody is the lower and the second the upper half space.

## Main definitions

* `Canon.CassonHeegaard.IsSideChart`

## Main results

* `Canon.CassonHeegaard.exists_isSideChart`
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Canon.CassonHeegaard

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A positive chart in which `U` is the lower and `V` the upper half space. -/
structure IsSideChart [IsManifold (𝓡 3) 1 M] (o : ManifoldOrientation (𝓡 3) M) (U V : Set M)
    (φ : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  isOpenEmbedding : IsOpenEmbedding φ
  orientation : IsTopologicallyOrientationPreserving (standardOrientation 3) o φ
  preimage_left : φ ⁻¹' U = {v | v 2 ≤ 0}
  preimage_right : φ ⁻¹' V = {v | 0 ≤ v 2}

theorem coe_univBall_apply {r : ℝ} (hr : 0 < r) (v : EuclideanSpace ℝ (Fin 3)) :
    OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r v =
      (r * (√(1 + ‖v‖ ^ 2))⁻¹) • v := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hr]
  show r • OpenPartialHomeomorph.univUnitBall v +ᵥ (0 : EuclideanSpace ℝ (Fin 3)) = _
  simp [OpenPartialHomeomorph.univUnitBall_apply, smul_smul]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A point of the surface is the centre of an open embedding of space that keeps the sides. -/
theorem exists_sideEmbedding {g : ℕ} {U V : Set M} (h : IsHeegaardSplitting g U V) {x : M}
    (hx : x ∈ U ∩ V) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOpenEmbedding φ ∧ φ 0 = x ∧
      φ ⁻¹' U = {v | v 2 ≤ 0} ∧ φ ⁻¹' V = {v | 0 ≤ v 2} := by
  obtain ⟨Φ, hΦ, hside⟩ := h.exists_chart hx.1 hx.2
  have hx0 : (Φ x).1 = 0 :=
    le_antisymm ((hside x hΦ).2.1 hx.2) ((hside x hΦ).1.1 hx.1)
  let T : EuclideanSpace ℝ (Fin 3) ≃ₜ ℝ × (ℝ × ℝ) :=
    { toFun := fun v => (-v 2, v 0 + (Φ x).2.1, v 1 + (Φ x).2.2)
      invFun := fun q => !₂[q.2.1 - (Φ x).2.1, q.2.2 - (Φ x).2.2, -q.1]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i <;> simp <;> fun_prop) }
  let Ψ := T.toOpenPartialHomeomorph.trans Φ.symm
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ Ψ.source := by
    refine ⟨mem_univ _, ?_⟩
    show T 0 ∈ Φ.target
    convert Φ.map_source hΦ using 1
    exact Prod.ext (by simp [T, hx0]) (Prod.ext (by simp [T]) (by simp [T]))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ψ.open_source 0 h0
  let φ' := (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r).trans Ψ
  have hsrc : φ'.source = univ := eq_univ_of_forall fun v =>
    ⟨by simp, hball ((OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin 3))
      hr).subset
      ((OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r).map_source (by simp)))⟩
  have key : ∀ v, φ' v ∈ Φ.source ∧ (Φ (φ' v)).1 = -((r * (√(1 + ‖v‖ ^ 2))⁻¹) * v 2) := fun v => by
    have hv : v ∈ φ'.source := hsrc.symm ▸ mem_univ v
    have ht : T (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r v) ∈ Φ.target :=
      hv.2.2
    refine ⟨Φ.map_target ht, ?_⟩
    have e : φ' v = Φ.symm (T (OpenPartialHomeomorph.univBall 0 r v)) := rfl
    rw [e, Φ.right_inv ht, coe_univBall_apply hr]
    simp [T]
  refine ⟨φ', φ'.isOpenEmbedding hsrc, ?_, ?_, ?_⟩
  · show Φ.symm (T (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r 0)) = x
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    convert Φ.left_inv hΦ using 2
    exact Prod.ext (by simp [T, hx0]) (Prod.ext (by simp [T]) (by simp [T]))
  all_goals
    ext v
    obtain ⟨hm, hval⟩ := key v
    have hc : 0 < r * (√(1 + ‖v‖ ^ 2))⁻¹ :=
      mul_pos hr (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
  · rw [mem_preimage, (hside _ hm).1, hval, neg_nonneg, mem_ofPred_eq]
    exact ⟨fun h => nonpos_of_mul_nonpos_left (by rwa [mul_comm]) hc,
      fun h => mul_nonpos_of_nonneg_of_nonpos hc.le h⟩
  · rw [mem_preimage, (hside _ hm).2, hval, neg_nonpos, mem_ofPred_eq]
    exact mul_nonneg_iff_of_pos_left hc

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]

/-- Every point of the surface is the centre of a side chart. -/
theorem exists_isSideChart (o : ManifoldOrientation (𝓡 3) M) {g : ℕ} {U V : Set M}
    (h : IsHeegaardSplitting g U V) {x : M} (hx : x ∈ U ∩ V) :
    ∃ φ, IsSideChart o U V φ ∧ φ 0 = x := by
  obtain ⟨φ, hφ, hφ0, hU, hV⟩ := exists_sideEmbedding h hx
  rcases isTopologicallyOrientationPreserving_or_neg o hφ with hp | hp
  · exact ⟨φ, ⟨hφ, hp, hU, hV⟩, hφ0⟩
  -- follow the reflection of the first coordinate
  set R := coordReflection 3
  have hR : IsTopologicallyOrientationPreservingAt (standardOrientation 3) (-standardOrientation 3)
      R 0 := by
    refine ⟨R, preservesOrientation_neg_iff.1 ?_, ?_⟩
    · show PreservesOrientation _ (-euclideanOrientation 3) (- -euclideanOrientation 3)
      convert preservesOrientation_coordReflection (n := 3) using 1
      exact neg_neg (euclideanOrientation 3)
    · refine isOrientationPreservingAt_iff.2 (HasLocalClass.congr (f := id) (hasLocalClass_id _)
        (Filter.Eventually.of_forall fun v => ?_))
      simp [chartAt_self_eq]
  have hφR : IsOpenEmbedding (φ ∘ R) := hφ.comp R.toHomeomorph.isOpenEmbedding
  have h2 : ∀ v, R v 2 = v 2 := fun v => by simp [R, coordReflection_apply]
  refine ⟨φ ∘ R, ⟨hφR, isTopologicallyOrientationPreserving_of_at hφR.continuous hφR.injective
    ((isTopologicallyOrientationPreservingAt_comp_iff isOpen_univ (mem_univ 0)
      R.continuous.continuousOn R.injective.injOn isOpen_univ (mem_univ _)
      hφ.continuous.continuousOn hφ.injective.injOn hR).2 (hp.at _)), ?_, ?_⟩, by simp [hφ0]⟩
  · rw [preimage_comp, hU]
    ext v
    simp [h2]
  · rw [preimage_comp, hV]
    ext v
    simp [h2]

end Canon.CassonHeegaard
