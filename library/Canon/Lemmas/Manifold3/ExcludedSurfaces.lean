/-
Surfaces that are not spheres, projective planes or discs.
-/
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Topology.CircleLog
import Canon.Lemmas.Topology.NotHomeomorph

/-!
# Tori, spheres and noncompact surfaces among the excluded surfaces

The definition of an incompressible surface sets aside the 2-sphere, the projective plane and
certain discs.  Here the 2-sphere is the unit sphere of `ℝ³`, a projective plane is a quotient of
that sphere whose fibres are the pairs of antipodal points, and the disc is the closed unit disc
of `ℂ`.

* A torus is none of the three.
* A 2-sphere is neither a projective plane nor a disc.
* A noncompact space is none of the three.
-/

open Set Topology Metric

namespace Manifold3

variable {X : Type*} [TopologicalSpace X]

/-- On a torus the second coordinate, as a complex function without zeros, has no continuous
logarithm. -/
theorem not_exists_log_of_homeomorph_torus (e : X ≃ₜ Circle × Circle) :
    ¬ ∃ l : X → ℂ, Continuous l ∧ ∀ x, Complex.exp (l x) = ((e x).2 : ℂ) := by
  rintro ⟨l, hl, hexp⟩
  refine CircleLog.not_exists_log_sq ⟨fun z => 2 * l (e.symm (1, z)), ?_, fun z => ?_⟩
  · exact continuous_const.mul (hl.comp (e.symm.continuous.comp (by fun_prop)))
  · change Complex.exp (2 * l (e.symm (1, z))) = (z : ℂ) ^ 2
    rw [two_mul, Complex.exp_add, hexp, e.apply_symm_apply, sq]

/-- A torus is not a 2-sphere. -/
theorem not_nonempty_homeomorph_sphere_of_homeomorph_torus (h : Nonempty (X ≃ₜ Circle × Circle)) :
    ¬ Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e⟩ := h
  rintro ⟨g⟩
  have hloc : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have hs : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  obtain ⟨l, hl, hexp⟩ := CircleLog.exists_continuous_log
    (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => ((e (g.symm y)).2 : ℂ))
    (continuous_subtype_val.comp (continuous_snd.comp (e.continuous.comp g.symm.continuous)))
    (fun y => Circle.coe_ne_zero _)
  refine not_exists_log_of_homeomorph_torus e ⟨fun x => l (g x), hl.comp g.continuous,
    fun x => ?_⟩
  rw [hexp, g.symm_apply_apply]

/-- A torus is not a closed disc. -/
theorem not_nonempty_homeomorph_closedBall_of_homeomorph_torus
    (h : Nonempty (X ≃ₜ Circle × Circle)) : ¬ Nonempty (X ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨e⟩ := h
  rintro ⟨g⟩
  have hc : Continuous fun z : ℂ =>
      ((e (g.symm ⟨CircleLog.retract z, CircleLog.retract_mem z⟩)).2 : ℂ) :=
    continuous_subtype_val.comp (continuous_snd.comp (e.continuous.comp
      (g.symm.continuous.comp (CircleLog.continuous_retract.subtype_mk _))))
  obtain ⟨l, hl, hexp⟩ := CircleLog.exists_continuous_log _ hc (fun z => Circle.coe_ne_zero _)
  refine not_exists_log_of_homeomorph_torus e ⟨fun x => l (g x),
    hl.comp (continuous_subtype_val.comp g.continuous), fun x => ?_⟩
  rw [hexp]
  have hx : (⟨CircleLog.retract (g x), CircleLog.retract_mem (g x)⟩ : closedBall (0 : ℂ) 1) =
      g x := Subtype.ext (CircleLog.retract_of_mem (g x).2)
  rw [hx, g.symm_apply_apply]

/-- A 2-sphere is not a projective plane. -/
theorem not_exists_antipodal_quotient_of_homeomorph_sphere
    (h : Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ¬ ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X,
      IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w := by
  obtain ⟨e⟩ := h
  rw [Surface.exists_antipodal_quotient_congr e]
  have hs : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  exact Surface.not_exists_antipodal_quotient_of_simplyConnectedSpace

/-- A 2-sphere is not a closed disc. -/
theorem not_nonempty_homeomorph_closedBall_of_homeomorph_sphere
    (h : Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ¬ Nonempty (X ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨e⟩ := h
  rintro ⟨g⟩
  exact Metric.isEmpty_homeomorph_closedBall_sphere.false (g.symm.trans e)

/-- A noncompact space is not a 2-sphere. -/
theorem not_nonempty_homeomorph_sphere_of_not_compactSpace (h : ¬ CompactSpace X) :
    ¬ Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rintro ⟨e⟩
  exact h e.symm.compactSpace

/-- A noncompact space is not a projective plane. -/
theorem not_exists_antipodal_quotient_of_not_compactSpace (h : ¬ CompactSpace X) :
    ¬ ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X,
      IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w := by
  rintro ⟨q, hq, -⟩
  exact h (hq.surjective.compactSpace hq.continuous)

/-- A noncompact space is not a closed disc. -/
theorem not_nonempty_homeomorph_closedBall_of_not_compactSpace (h : ¬ CompactSpace X) :
    ¬ Nonempty (X ≃ₜ closedBall (0 : ℂ) 1) := by
  rintro ⟨e⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact h e.symm.compactSpace

end Manifold3
