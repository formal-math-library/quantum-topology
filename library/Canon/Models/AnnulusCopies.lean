/-
Finitely many copies of the annulus, and families of maps on them.
-/
import Canon.Lemmas.Manifold.DiscreteCopies
import Canon.Manifold.Orientation.Pullback
import Canon.Models.ShellSweep

/-!
# Copies of the annulus

`Fin n × Ann` as a compact oriented surface with boundary, each copy charted and oriented like
the annulus, so that a family of maps of the annulus glues to one map with the same
differentials.

## Main results

* `Lasagna.AnnulusCopies.mfderiv_glue`: the differential of a glued family.
* `Lasagna.AnnulusCopies.orientation_toFun`: the orientation of a copy is that of the annulus.
-/

open scoped Manifold ContDiff Topology Canon.Models.Annulus
open Metric Module Canon.Models.Annulus Filter Set

noncomputable section

namespace Lasagna.AnnulusCopies

open SeifertSurface.Hemisphere (E2 E4)

variable (n : ℕ)

/-- `n` copies of the annulus. -/
abbrev Copies : Type := Fin n × Ann

@[local instance, instance_reducible] def charted : ChartedSpace (EuclideanHalfSpace 2) (Copies n) :=
  Manifold.copiesChartedSpace (Fin n) (EuclideanHalfSpace 2) Ann

@[local instance] theorem isManifold : IsManifold (𝓡∂ 2) ∞ (Copies n) :=
  Manifold.isManifold_copies

variable {n}

theorem chartAt_eq (p : Copies n) : chartAt (EuclideanHalfSpace 2) p =
    (chartAt (EuclideanHalfSpace 2) p.2).lift_openEmbedding
      (Manifold.isOpenEmbedding_copy p.1) := rfl

/-- The chart of a copy reads a point of it like the chart of the annulus. -/
theorem extChartAt_copy (i : Fin n) (x y : Ann) :
    extChartAt (𝓡∂ 2) ((i, x) : Copies n) (i, y) = extChartAt (𝓡∂ 2) x y := by
  simp [extChartAt, chartAt_eq, (Prod.mk_right_injective i).extend_apply]

/-- The projection to the annulus has the identity as differential. -/
theorem hasMFDerivAt_snd (p : Copies n) :
    HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (Prod.snd : Copies n → Ann) p (ContinuousLinearMap.id ℝ E2) := by
  obtain ⟨i, x⟩ := p
  refine ⟨continuous_snd.continuousAt, ?_⟩
  have hx : extChartAt (𝓡∂ 2) ((i, x) : Copies n) (i, x) = extChartAt (𝓡∂ 2) x x :=
    extChartAt_copy i x x
  set C := chartAt (EuclideanHalfSpace 2) x with hC
  have hev : ∀ᶠ y in 𝓝[range (𝓡∂ 2)] (extChartAt (𝓡∂ 2) x x),
      y ∈ (𝓡∂ 2).symm ⁻¹' C.target ∩ range (𝓡∂ 2) := by
    rw [← (𝓡∂ 2).image_eq (chartAt (EuclideanHalfSpace 2) x).target]
    exact (chartAt (EuclideanHalfSpace 2) x).extend_image_target_mem_nhds (mem_chart_source _ x)
  have key : ∀ y ∈ (𝓡∂ 2).symm ⁻¹' C.target ∩ range (𝓡∂ 2),
      writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) ((i, x) : Copies n) Prod.snd y = y := fun y hy => by
    simp [writtenInExtChartAt, extChartAt, chartAt_eq, ← hC, C.right_inv hy.1]
    exact (𝓡∂ 2).right_inv hy.2
  refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_
  · rw [hx]
    filter_upwards [hev] with y hy
    exact key y hy
  · rw [hx]
    refine key _ ⟨?_, mem_range_self _⟩
    rw [mem_preimage, show extChartAt (𝓡∂ 2) x x = (𝓡∂ 2) (C x) from rfl, (𝓡∂ 2).left_inv]
    exact C.map_source (mem_chart_source _ x)

/-- The projection to the annulus is smooth. -/
theorem contMDiff_snd : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (Prod.snd : Copies n → Ann) :=
  Manifold.contMDiff_snd_copies

theorem isOpen_copy (i : Fin n) : IsOpen {q : Copies n | q.1 = i} :=
  (isOpen_discrete {i}).preimage continuous_fst

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {M : Type*} [TopologicalSpace M] [ChartedSpace G M]

/-- A family of smooth maps of the annulus glues to a smooth map. -/
theorem contMDiff_glue {f : Fin n → Ann → M} (hf : ∀ i, ContMDiff (𝓡∂ 2) J ∞ (f i)) :
    ContMDiff (𝓡∂ 2) J ∞ fun q : Copies n => f q.1 q.2 := fun p => by
  refine ((hf p.1).comp contMDiff_snd p).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_copy p.1).mem_nhds rfl] with q hq
  show f q.1 q.2 = f p.1 q.2
  rw [show q.1 = p.1 from hq]

/-- The differential of a glued family is that of its member. -/
theorem mfderiv_glue {f : Fin n → Ann → M} (hf : ∀ i, ContMDiff (𝓡∂ 2) J ∞ (f i))
    (p : Copies n) (v : E2) :
    mfderiv (𝓡∂ 2) J (fun q : Copies n => f q.1 q.2) p v =
      mfderiv (𝓡∂ 2) J (f p.1) p.2 v := by
  have h := ((hf p.1).mdifferentiable (by simp) p.2).hasMFDerivAt.comp p (hasMFDerivAt_snd p)
  have h' : HasMFDerivAt (𝓡∂ 2) J (fun q : Copies n => f q.1 q.2) p
      ((mfderiv (𝓡∂ 2) J (f p.1) p.2).comp (ContinuousLinearMap.id ℝ E2)) := by
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_copy p.1).mem_nhds rfl] with q hq
    show f q.1 q.2 = f p.1 q.2
    rw [show q.1 = p.1 from hq]
  rw [h'.mfderiv]
  rfl

/-- Each copy oriented like the annulus. -/
def orientation : Manifold.Orientation (𝓡∂ 2) (Copies n) :=
  Ring.orientation.comap (Prod.snd : Copies n → Ann)
    ((contMDiff_snd).of_le (by simp)) fun p => by
      rw [(hasMFDerivAt_snd p).mfderiv]
      exact Function.bijective_id

/-- The orientation of a copy is that of the annulus. -/
theorem orientation_toFun (p : Copies n) :
    (orientation : Manifold.Orientation (𝓡∂ 2) (Copies n)).toFun p =
      Ring.orientation.toFun p.2 := by
  refine (Equiv.symm_apply_eq _).2 ?_
  have e : LinearEquiv.ofBijective
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Prod.snd : Copies n → Ann) p).toLinearMap
      (by rw [(hasMFDerivAt_snd p).mfderiv]; exact Function.bijective_id) =
      LinearEquiv.refl ℝ E2 := LinearEquiv.ext fun v => by
    show mfderiv (𝓡∂ 2) (𝓡∂ 2) (Prod.snd : Copies n → Ann) p v = v
    rw [(hasMFDerivAt_snd p).mfderiv]
    rfl
  show Ring.orientation.toFun p.2 = _root_.Orientation.congr
    (LinearEquiv.ofBijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Prod.snd : Copies n → Ann) p).toLinearMap _)
      (Ring.orientation.toFun p.2)
  rw [e]
  show _ = _root_.Orientation.reindex ℝ E2 (finCongr _)
    (_root_.Orientation.map _ (LinearEquiv.refl ℝ E2) (Ring.orientation.toFun p.2))
  have key : ∀ (w : _root_.Orientation ℝ E2 (Fin (finrank ℝ E2)))
      (h : finrank ℝ E2 = finrank ℝ E2), w = _root_.Orientation.reindex ℝ E2 (finCongr h)
        (_root_.Orientation.map _ (LinearEquiv.refl ℝ E2) w) := fun w h => by
    simp [_root_.Orientation.map_refl, _root_.Orientation.reindex_refl]
  exact key _ _

end Lasagna.AnnulusCopies

end
