/-
Homeomorphisms of the boundary of a simplex extend to the simplex.
-/
import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Lemmas.Topology.SimplexBall
import Canon.Lemmas.Topology.SphereCone
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Extending homeomorphisms from the boundary of a simplex

A homeomorphism of the boundary of a simplex onto the sphere of a ball is coned to one of the
simplex onto the ball.

## Main results

* `SimplexBall.exists_homeomorph_extending`: the extension.
-/

open Function Metric Module Set

namespace SimplexBall

/-- **A homeomorphism of the boundary of a simplex onto the sphere of a ball extends** to one of the
simplex onto the ball. -/
theorem exists_homeomorph_extending {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : finrank ℝ E = n + 1) {W Y : Type*}
    [TopologicalSpace W] [CompactSpace W] [TopologicalSpace Y] {κ : W → E} (hκ : Continuous κ)
    (hκi : Injective κ) (hκr : range κ = closedBall 0 1) {ι : Y → W} (hι : Continuous ι)
    (hιi : Injective ι) (hr : ∀ w, w ∈ range ι ↔ ‖κ w‖ = 1)
    (T : (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization ≃ₜ Y) :
    ∃ e : stdSimplex ℝ (Fin (n + 2)) ≃ₜ W,
      (∀ y, e ⟨y.1, (Manifold.mem_realization_simplexBoundary_iff.1 y.2).1⟩ = ι (T y)) ∧
      ∀ y, e y ∈ range ι ↔ ∃ j, y j = 0 := by
  have hκm (w : W) : κ w ∈ closedBall (0 : E) 1 := hκr.le (mem_range_self w)
  let h := Continuous.homeoOfEquivCompactToT2 (Y := closedBall (0 : E) 1) (f := Equiv.ofBijective
    (fun w => ⟨κ w, hκm w⟩) ⟨fun u v e => hκi (congrArg Subtype.val e), fun p => by
      obtain ⟨w, hw⟩ := hκr.ge p.2
      exact ⟨w, Subtype.ext hw⟩⟩) (hκ.subtype_mk _)
  replace hr : ∀ w, w ∈ range ι ↔ ‖(h w : E)‖ = 1 := hr
  obtain ⟨φ, hc, hi, hR, hb⟩ := exists_map_closedBall (n + 1)
  let L := ((stdOrthonormalBasis ℝ E).reindex (finCongr hE)).repr.symm
  let a₀ : stdSimplex ℝ (Fin (n + 2)) → closedBall (0 : E) 1 :=
    fun y => ⟨L (φ y), by
      rw [mem_closedBall_zero_iff, L.norm_map, ← mem_closedBall_zero_iff, ← hR]
      exact mem_range_self y⟩
  have ha₀ : Bijective a₀ := by
    refine ⟨fun u v e => hi (L.injective (congrArg Subtype.val e)), fun p => ?_⟩
    obtain ⟨y, hy⟩ : L.symm (p : E) ∈ range φ := by
      rw [hR, mem_closedBall_zero_iff, L.symm.norm_map]
      exact mem_closedBall_zero_iff.1 p.2
    exact ⟨y, Subtype.ext (by simp [a₀, hy])⟩
  let a := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective a₀ ha₀)
    ((L.continuous.comp hc).subtype_mk _)
  have ha : ∀ y, ‖(a y : E)‖ = 1 ↔ ∃ j, y j = 0 := fun y =>
    (show ‖(a y : E)‖ = ‖φ y‖ from L.norm_map _) ▸ hb y
  let R := (AbstractSimplicialComplex.simplexBoundaryB n).stdRealization
  let ι' : R → stdSimplex ℝ (Fin (n + 2)) := fun y =>
    ⟨y.1, (Manifold.mem_realization_simplexBoundary_iff.1 y.2).1⟩
  have hι' : Continuous ι' := continuous_subtype_val.subtype_mk _
  let b₁ : R → sphere (0 : E) 1 := fun y =>
    ⟨a (ι' y), mem_sphere_zero_iff_norm.2
      ((ha _).2 (Manifold.mem_realization_simplexBoundary_iff.1 y.2).2)⟩
  let b₂ : R → sphere (0 : E) 1 := fun y =>
    ⟨h (ι (T y)), mem_sphere_zero_iff_norm.2 ((hr _).1 (mem_range_self _))⟩
  have hb₁ : Bijective b₁ := by
    refine ⟨fun u v e => Subtype.ext (congrArg Subtype.val (a.injective (a₁ := ι' u) (a₂ := ι' v)
      (Subtype.ext (congrArg Subtype.val e :))) :), fun p => ?_⟩
    let y := a.symm ⟨p, sphere_subset_closedBall p.2⟩
    have hy : a y = ⟨p, sphere_subset_closedBall p.2⟩ := a.apply_symm_apply _
    refine ⟨⟨y.1, Manifold.mem_realization_simplexBoundary_iff.2 ⟨y.2, (ha y).1 ?_⟩⟩,
      Subtype.ext (congrArg Subtype.val hy :)⟩
    rw [hy]
    exact mem_sphere_zero_iff_norm.1 p.2
  have hb₂ : Bijective b₂ := by
    refine ⟨fun u v e => T.injective (hιi (h.injective (Subtype.ext (congrArg Subtype.val e :)))),
      fun p => ?_⟩
    obtain ⟨q, hq⟩ := (hr (h.symm ⟨p, sphere_subset_closedBall p.2⟩)).2
      (by rw [h.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 p.2)
    exact ⟨T.symm q, Subtype.ext (by
      show (h (ι (T (T.symm q))) : E) = p
      rw [T.apply_symm_apply, hq, h.apply_symm_apply])⟩
  have : CompactSpace R := isCompact_iff_compactSpace.1 <| by
    rw [show R = stdSimplex ℝ (Fin (n + 2)) ∩ ⋃ j, {y : Fin (n + 2) → ℝ | y j = 0} from
      Set.ext fun y => Manifold.mem_realization_simplexBoundary_iff.trans (by simp)]
    exact (isCompact_stdSimplex ℝ _).inter_right
      (isClosed_iUnion_of_finite fun j => isClosed_eq (continuous_apply j) continuous_const)
  let c₁ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective b₁ hb₁)
    ((continuous_subtype_val.comp (a.continuous.comp hι')).subtype_mk _)
  let c₂ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective b₂ hb₂)
    ((continuous_subtype_val.comp (h.continuous.comp (hι.comp T.continuous))).subtype_mk _)
  let cone := Homeomorph.SphereCone.coneHomeomorph (c₁.symm.trans c₂)
  refine ⟨(a.trans cone).trans h.symm, fun y => h.injective (Subtype.ext ?_), fun y => ?_⟩
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, h.apply_symm_apply,
      Homeomorph.SphereCone.coneHomeomorph_apply,
      Homeomorph.SphereCone.cone_of_norm_eq_one _
        (show ‖(a _ : E)‖ = 1 from mem_sphere_zero_iff_norm.1 (b₁ y).2)]
    show (c₂ (c₁.symm (c₁ y)) : E) = _
    rw [c₁.symm_apply_apply]
    rfl
  · rw [hr, Homeomorph.trans_apply, Homeomorph.trans_apply, h.apply_symm_apply,
      Homeomorph.SphereCone.coneHomeomorph_apply, Homeomorph.SphereCone.norm_cone, ha]

end SimplexBall
