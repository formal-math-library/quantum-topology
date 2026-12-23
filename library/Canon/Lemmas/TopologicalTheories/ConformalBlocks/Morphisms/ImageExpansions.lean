/-
The expansions of functions and one-forms on images of pointed curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.FormExpansion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.ImageForms

/-!
# Expansions on an image

A diffeomorphism of marked surfaces which carries one pointed curve to another carries functions and
one-forms with their expansions at the points.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsImage.isFormExpansion`: one-forms.
* `FarTopology.ConformalBlocks.PointedCurve.IsImage.comp_mem_expansions`: functions.
-/

open Set Filter Topology BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S T : MarkedSurface} {m : ℕ}

/-- The expansion of a one-form at a point of a pointed curve. -/
theorem isFormExpansion_iff (c : PointedCurve S m) (i : PointIndex S m)
    (η : CovectorField S.surface.carrier) (d : LaurentSeries ℂ) :
    IsFormExpansion η (c.insertion.coord i) d ↔ ∃ f : ℂ → ℂ, d.IsExpansionAtZero f ∧
      ∀ᶠ y in 𝓝[≠] c.point i, ∀ v : TangentSpace (𝓡 2) y,
        η y v = f (c.coord i y) * coordinateDifferential (c.coord i) y v := by
  rw [← show c.coordInv i 0 = c.point i from c.insertion.coord_symm_zero i]
  rfl

namespace IsImage

variable {φ : Morphism.MarkedDiffeo S T} {c : PointedCurve S m} {c' : PointedCurve T m}

/-- The inverse of the diffeomorphism at a point of an image. -/
theorem tendsto_symm (h : IsImage φ c c') (i : PointIndex S m) :
    Tendsto φ.1.symm (𝓝 (c'.point (indexEquiv φ m i))) (𝓝 (c.point i)) := by
  have ht := φ.1.symm.continuous.tendsto (φ.1 (c.point i))
  rwa [φ.1.symm_apply_apply, ← h.point_eq] at ht

/-- The coordinates of an image next to its points. -/
theorem coord_symm_eventuallyEq (h : IsImage φ c c') (i : PointIndex S m) :
    c.coord i ∘ φ.1.symm =ᶠ[𝓝 (c'.point (indexEquiv φ m i))] c'.coord (indexEquiv φ m i) := by
  filter_upwards [(h.tendsto_symm i).eventually (h.coord_eventuallyEq i)] with y hy
  exact hy.symm.trans (congrArg _ (φ.1.apply_symm_apply y))

/-- **The expansions of a carried one-form.** -/
theorem isFormExpansion (h : IsImage φ c c') {η : CovectorField S.surface.carrier}
    {i : PointIndex S m} {d : LaurentSeries ℂ}
    (hd : IsFormExpansion η (c.insertion.coord i) d) :
    IsFormExpansion (pushCovector φ η) (c'.insertion.coord (indexEquiv φ m i)) d := by
  rw [isFormExpansion_iff] at hd ⊢
  obtain ⟨f, hf, hη⟩ := hd
  have ht : Tendsto φ.1.symm (𝓝[≠] c'.point (indexEquiv φ m i)) (𝓝[≠] c.point i) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(h.tendsto_symm i).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun y hy hyi => hy ?_⟩
    rw [mem_singleton_iff] at hyi ⊢
    rw [h.point_eq, ← hyi, φ.1.apply_symm_apply]
  refine ⟨f, hf, ?_⟩
  filter_upwards [ht.eventually hη, (eventually_eventually_nhds.2
    (h.coord_symm_eventuallyEq i)).filter_mono nhdsWithin_le_nhds,
    ((h.tendsto_symm i).eventually ((c.insertion.coord i).open_source.mem_nhds
      (c.insertion.2 i).2.1)).filter_mono nhdsWithin_le_nhds] with y hy hy' hs v
  refine (hy _).trans (congrArg₂ (· * ·) (congrArg f hy'.self_of_nhds) ?_)
  refine (mfderiv_comp_apply (x := y) (((c.contMDiffOn_coord i).contMDiffAt
    ((c.insertion.coord i).open_source.mem_nhds hs)).mdifferentiableAt (by simp))
      (φ.1.symm.mdifferentiable Morphism.infty_ne_zero y) v).symm.trans ?_
  exact DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, ℂ))
    (f₁ := c.coord i ∘ φ.1.symm) (f := c'.coord (indexEquiv φ m i)) hy') v

/-- **The expansions of functions on an image**, read on the curve. -/
theorem comp_mem_expansions (h : IsImage φ c c') {f : PointIndex T m → LaurentSeries ℂ}
    (hf : f ∈ c'.insertion.expansions) : f ∘ indexEquiv φ m ∈ c.insertion.expansions := by
  obtain ⟨F, hF, he⟩ := hf
  refine ⟨F ∘ φ.1, fun p hp => ?_, fun i => ?_⟩
  · refine (hF (φ.1 p) fun ⟨j, hj⟩ => ?_).comp p (h.1 p)
    obtain ⟨i, rfl⟩ := (indexEquiv φ m).surjective j
    exact hp ⟨i, φ.1.injective ((h.point_eq i).symm.trans hj)⟩
  · obtain ⟨-, hs, h0⟩ := c'.insertion.2 (indexEquiv φ m i)
    have ht := (c'.insertion.coord _).continuousAt_symm
      ((c'.insertion.coord _).map_source hs)
    rw [ContinuousAt, (c'.insertion.coord _).left_inv hs, h0] at ht
    filter_upwards [he (indexEquiv φ m i), mem_nhdsWithin_of_mem_nhds
      ((c'.insertion.coord _).open_target.mem_nhds (h0 ▸ (c'.insertion.coord _).map_source hs)),
      (ht.eventually (h.coord_symm_eventuallyEq i)).filter_mono nhdsWithin_le_nhds,
      ((h.tendsto_symm i).comp ht |>.eventually ((c.insertion.coord i).open_source.mem_nhds
        (c.insertion.2 i).2.1)).filter_mono nhdsWithin_le_nhds] with s h1 h2 h3 h4
    have h5 : c.coord i (φ.1.symm (c'.coordInv (indexEquiv φ m i) s)) = s :=
      h3.trans ((c'.insertion.coord _).right_inv h2)
    have h6 : φ.1 (c.coordInv i s) = c'.coordInv (indexEquiv φ m i) s :=
      (congrArg φ.1 ((congrArg (c.coordInv i) h5).symm.trans ((c.insertion.coord i).left_inv h4))
        ).trans (φ.1.apply_symm_apply _)
    exact Eq.mp (congrArg (fun z => HasSum _ z) (congrArg F h6.symm)) h1

end IsImage

end FarTopology.ConformalBlocks.PointedCurve
