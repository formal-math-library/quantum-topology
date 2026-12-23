/-
The path of images of one pointed curve under an isotopy.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.DiffeoPath

/-!
# Images along an isotopy

The images of one pointed curve under the stages of an isotopy form a smooth path, and the
velocity of the isotopy is a motion of it with all series zero.

## Main results

* `FarTopology.ConformalBlocks.markedEquiv_eq_of_isotopy`: the marked points do not move.
* `FarTopology.ConformalBlocks.PointedCurve.isSmoothPath_isotopy`: the path is smooth.
* `FarTopology.ConformalBlocks.PointedCurve.exists_isMotion_isotopy`: it moves with series zero.
-/

open Set Filter Topology BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S T : MarkedSurface} {m : ℕ} {F : ℝ → Morphism.MarkedDiffeo S T}

/-- The inverses of the stages of an isotopy are jointly smooth. -/
theorem contMDiff_symm_isotopy
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × S.surface.carrier => (F q.1).1 q.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × T.surface.carrier => (F q.1).1.symm q.2 :=
  Manifold.contMDiff_symm_of_family (φ := fun τ => (F τ).1) hF

/-- **During an isotopy the marked points do not move.** -/
theorem markedEquiv_eq_of_isotopy
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × S.surface.carrier => (F q.1).1 q.2) (s t : ℝ) :
    markedEquiv (F s) = markedEquiv (F t) := by
  refine Equiv.ext fun p => Subtype.ext ?_
  have hc : Continuous fun τ : ℝ => (F τ).1 (p : S.surface.carrier) :=
    hF.continuous.comp (continuous_id.prodMk continuous_const)
  exact isPreconnected_univ.constant_of_mapsTo T.points.finite_toSet.isDiscrete hc.continuousOn
    (fun τ _ => ((F τ).2.apply_mem_points_iff _).2 p.2) (mem_univ s) (mem_univ t)

/-- During an isotopy the numbering of the points does not change. -/
theorem indexEquiv_eq_of_isotopy
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × S.surface.carrier => (F q.1).1 q.2) (s t : ℝ) :
    indexEquiv (F s) m = indexEquiv (F t) m := by
  rw [indexEquiv, indexEquiv, markedEquiv_eq_of_isotopy hF s t]

namespace PointedCurve

variable (c : PointedCurve S m)
  (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
    fun q : ℝ × S.surface.carrier => (F q.1).1 q.2)

include hF in
/-- A chart of the curve, read through the stages, is a coordinate family of their images. -/
theorem isCoordinateFamilyAt_isotopy (t : ℝ) (y : T.surface.carrier) :
    IsCoordinateFamilyAt (fun τ => c.image (F τ))
      (fun τ y' => (chartAt ℂ (M := c.complexStructure.Curve) ((F t).1.symm y) :
        S.surface.carrier → ℂ) ((F τ).1.symm y')) t y :=
  isCoordinateFamilyAt_family (φ := fun τ => (F τ).1) (hor := fun τ => (F τ).2.1) hF
    (fun _ => rfl) t y

include hF in
/-- **The images of a curve along an isotopy form a smooth path.** -/
theorem isSmoothPath_isotopy : IsSmoothPath fun τ => c.image (F τ) := by
  refine ⟨fun t y => ⟨_, c.isCoordinateFamilyAt_isotopy hF t y⟩, fun t j => ?_⟩
  have hG := contMDiff_symm_isotopy hF
  set i := (indexEquiv (F t) m).symm j with hi
  have hcoord : ∀ τ, (indexEquiv (F τ) m).symm j = i := fun τ => by
    rw [indexEquiv_eq_of_isotopy hF τ t]
  refine ⟨(fun q : ℝ × T.surface.carrier => (F q.1).1.symm q.2) ⁻¹' c.coordDomain i,
    hG.continuous.continuousAt.preimage_mem_nhds ?_, fun q hq => ?_, ?_⟩
  · refine (c.insertion.coord i).open_source.mem_nhds ?_
    show (F t).1.symm ((F t).1 (c.point i)) ∈ (c.insertion.coord i).source
    rw [(F t).1.symm_apply_apply]
    exact (c.insertion.2 i).2.1
  · show (F q.1).1.symm q.2 ∈ c.coordDomain ((indexEquiv (F q.1) m).symm j)
    rw [hcoord]
    exact hq
  · refine ((c.contMDiffOn_coord i).comp hG.contMDiffOn subset_rfl).congr fun q _ => ?_
    show c.coord ((indexEquiv (F q.1) m).symm j) ((F q.1).1.symm q.2) = _
    rw [hcoord]
    rfl

include hF in
/-- **The velocity of an isotopy moves the images of a curve with all series zero.** -/
theorem exists_isMotion_isotopy (t : ℝ) :
    ∃ V, IsMotion (fun τ => c.image (F τ)) t V (0 : PointIndex T m → LaurentSeries ℂ) := by
  refine ⟨fun w => mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun τ => (F τ).1 ((F t).1.symm w)) t (1 : ℝ),
    fun y _ => exists_coordinateFamily_speed_family (φ := fun τ => (F τ).1)
      (hor := fun τ => (F τ).2.1) hF (fun _ => rfl) t y, fun j => ?_⟩
  set i := (indexEquiv (F t) m).symm j
  have hfun : (fun τ => (c.image (F τ)).coord j) =
      fun τ y => c.coord i ((F τ).1.symm y) := by
    funext τ y
    show c.coord ((indexEquiv (F τ) m).symm j) ((F τ).1.symm y) = _
    rw [indexEquiv_eq_of_isotopy hF τ t]
  obtain ⟨-, hsrc, h0⟩ := c.insertion.2 i
  have ht : (c.insertion.coord i).target ∈ 𝓝 (0 : ℂ) :=
    h0 ▸ (c.insertion.coord i).open_target.mem_nhds ((c.insertion.coord i).map_source hsrc)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht] with s hst
  have e : (c.image (F t)).coordInv j s = (F t).1 (c.coordInv i s) := rfl
  rw [hfun, flowSpeed_family (φ := fun τ => (F τ).1) hF]
  · simp
  · rw [e, (F t).1.symm_apply_apply]
    exact ((c.contMDiffOn_coord i).contMDiffAt ((c.insertion.coord i).open_source.mem_nhds
      ((c.insertion.coord i).map_target hst))).mdifferentiableAt (by simp)

end PointedCurve

end FarTopology.ConformalBlocks

end
