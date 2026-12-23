/-
Pushing a closed set with empty interior off finitely many points by an isotopy of a manifold.
-/
import Canon.Lemmas.Surface.PointPush.LocalPush
import Canon.Lemmas.Skein.BandGerm
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Pushing a thin closed set off finitely many points

Let `S` be a Hausdorff smooth manifold without boundary, of finite dimension, with an
orientation `o`, let `C` be a closed subset of `S` with empty interior and `V` a finite subset.
There is a smooth isotopy of orientation-preserving diffeomorphisms of `S`, starting at the
identity, whose end carries every point of `V` to a point outside `C`; the inverse isotopy then
carries `C` into the complement of `V`.  The points of `V` are moved one after the other by the
local pushes of `Surface.exists_localPush`: a small push keeps outside `C` the points that were
moved before, because `C` is closed, and some small push moves the next point out of `C`, because
`C` has empty interior.

The range of a smooth curve in a manifold of dimension at least two is such a set when it is
closed: read in a chart it has Hausdorff dimension at most one.

## Main results

* `Surface.exists_isotopy_forall_apply_notMem`: the isotopy, as a family of homeomorphisms.
* `Surface.exists_family_forall_apply_notMem`: the inverse isotopy, as a family of maps.
* `Manifold.interior_range_eq_empty_of_contMDiff`: the range of a smooth curve in a manifold
  without boundary of dimension at least two has empty interior.
-/

open scoped Manifold ContDiff Topology
open Set Metric

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Pushing finitely many points out of a thin closed set.**  Let `C` be a closed subset with
empty interior of the oriented manifold `S` without boundary, and `V` a finite subset.  There is
a family `G u`, `u` real, of orientation-preserving diffeomorphisms of `S`, smooth in `u` and the
point together and with smooth family of inverses, such that `G 0` is the identity and `G 1`
carries every point of `V` to a point outside `C`. -/
theorem exists_isotopy_forall_apply_notMem [BoundarylessManifold I S]
    (o : Manifold.Orientation I S) {C : Set S} (hC : IsClosed C) (hCint : interior C = ∅)
    {V : Set S} (hV : V.Finite) :
    ∃ G : ℝ → S ≃ₜ S, (∀ u, G u ∈ diffeoGroup o ∅) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × S => G p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × S => (G p.1).symm p.2) ∧
      G 0 = 1 ∧ ∀ v ∈ V, G 1 v ∉ C := by
  induction V, hV using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun _ => 1, fun _ => one_mem _, contMDiff_snd, contMDiff_snd, rfl, by simp⟩
  | @insert v₀ V _ hVfin ih =>
    obtain ⟨G, hG, hGs, hGs', hG0, hGV⟩ := ih
    obtain ⟨ε, τ, hε, -, hτG, hτs, hτs', hτa, hτ0⟩ :=
      exists_localPush o (a := G 1 v₀) BoundarylessManifold.isInteriorPoint
    -- small pushes keep the points already moved outside `C`
    have hopen : ∀ v ∈ V, ∀ᶠ w in 𝓝 (0 : E), τ w (G 1 v) ∉ C := by
      intro v hv
      have hcont : Continuous fun w : E => τ w (G 1 v) :=
        hτs.continuous.comp (continuous_id.prodMk continuous_const)
      refine (hC.isOpen_compl.preimage hcont).mem_nhds ?_
      show τ 0 (G 1 v) ∉ C
      rw [hτ0]
      exact hGV v hv
    have hall : ∀ᶠ w in 𝓝 (0 : E), ∀ v ∈ V, τ w (G 1 v) ∉ C :=
      (Filter.eventually_all_finite hVfin).2 hopen
    obtain ⟨δ, hδ, hδw⟩ := Metric.eventually_nhds_iff.1 hall
    have hr : 0 < min δ ε := lt_min hδ hε
    -- a point outside `C` near the image of the next point
    set φ := extChartAt I (G 1 v₀) with hφ
    set c := φ (G 1 v₀) with hc
    have hO : IsOpen (φ.source ∩ φ ⁻¹' ball c (min δ ε)) :=
      isOpen_extChartAt_preimage' (G 1 v₀) isOpen_ball
    have ha : G 1 v₀ ∈ φ.source ∩ φ ⁻¹' ball c (min δ ε) :=
      ⟨mem_extChartAt_source (G 1 v₀), mem_ball_self hr⟩
    obtain ⟨x, hx, hxC⟩ : ∃ x ∈ φ.source ∩ φ ⁻¹' ball c (min δ ε), x ∉ C := by
      by_contra hcon
      have hsub : φ.source ∩ φ ⁻¹' ball c (min δ ε) ⊆ C := fun x hx =>
        by_contra fun h => hcon ⟨x, hx, h⟩
      have hmem : G 1 v₀ ∈ interior C := mem_interior.2 ⟨_, hsub, hO, ha⟩
      rw [hCint] at hmem
      exact hmem
    set w : E := φ x - c with hw
    have hwr : ‖w‖ < min δ ε := by
      have h := hx.2
      rwa [mem_preimage, mem_ball, dist_eq_norm] at h
    have hτw : τ w (G 1 v₀) = x := by
      rw [hτa w (hwr.le.trans (min_le_right _ _)), hw, add_sub_cancel]
      exact φ.left_inv hx.1
    have hsmul : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ fun p : ℝ × S => p.1 • w :=
      contMDiff_fst.smul contMDiff_const
    refine ⟨fun u => τ (u • w) * G u, fun u => mul_mem (hτG _) (hG u), ?_, ?_, ?_, ?_⟩
    · exact hτs.comp (hsmul.prodMk hGs)
    · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × S => (τ (p.1 • w)).symm p.2 :=
        hτs'.comp (hsmul.prodMk contMDiff_snd)
      exact hGs'.comp (contMDiff_fst.prodMk h1)
    · show τ ((0 : ℝ) • w) * G 0 = 1
      rw [zero_smul, hG0, mul_one]
      exact Homeomorph.ext hτ0
    · intro v hv
      show τ ((1 : ℝ) • w) (G 1 v) ∉ C
      rw [one_smul]
      rcases hv with rfl | hv
      · rw [hτw]
        exact hxC
      · refine hδw ?_ v hv
        rw [dist_zero_right]
        exact hwr.trans_le (min_le_left _ _)

/-- **Pushing a thin closed set off finitely many points.**  Let `C` be a closed subset with
empty interior of the oriented manifold `S` without boundary, and `V` a finite subset.  There is
a smooth family `Φ u : S → S`, `u` real, of injective orientation-preserving maps, starting at
the identity, such that `Φ 1` carries `C` into the complement of `V`. -/
theorem exists_family_forall_apply_notMem [BoundarylessManifold I S]
    (o : Manifold.Orientation I S) {C : Set S} (hC : IsClosed C) (hCint : interior C = ∅)
    {V : Set S} (hV : V.Finite) :
    ∃ Φ : ℝ → S → S, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × S => Φ p.1 p.2) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ u, Function.Injective (Φ u)) ∧ (∀ u, o.Preserves o (Φ u)) ∧
      ∀ x ∈ C, Φ 1 x ∉ V := by
  obtain ⟨G, hG, -, hGs', hG0, hGV⟩ := exists_isotopy_forall_apply_notMem o hC hCint hV
  refine ⟨fun u => (G u).symm, hGs', fun x => ?_, fun u => (G u).symm.injective, fun u => ?_,
    fun x hx hxV => ?_⟩
  · show (G 0).symm x = x
    rw [hG0]
    rfl
  · exact (inv_mem (hG u)).1.1.2.2
  · refine hGV _ hxV ?_
    show G 1 ((G 1).symm x) ∈ C
    rw [Homeomorph.apply_symm_apply]
    exact hx

end Surface

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The range of a smooth curve in a manifold without boundary of dimension at least two has
empty interior: read in a chart it has Hausdorff dimension at most one, while every
neighbourhood of a point of the model vector space has the dimension of the space. -/
theorem interior_range_eq_empty_of_contMDiff [BoundarylessManifold I S]
    (hE : 1 < Module.finrank ℝ E) {g : ℝ → S} (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g) :
    interior (range g) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  set φ := extChartAt I x with hφ
  -- the range of the curve, read in the chart at `x`, has dimension at most one
  have himg : φ '' (range g ∩ φ.source) = (φ ∘ g) '' (g ⁻¹' φ.source) := by
    ext y
    constructor
    · rintro ⟨z, ⟨⟨q, rfl⟩, hq⟩, rfl⟩
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨g q, ⟨⟨q, rfl⟩, hq⟩, rfl⟩
  have hsm : ContDiffOn ℝ ∞ (φ ∘ g) (g ⁻¹' φ.source) := Skein.contDiffOn_extChartAt_comp hg x
  have hDo : IsOpen (g ⁻¹' φ.source) := Skein.isOpen_preimage_extChartAt_source hg.continuous x
  have hle : dimH (φ '' (range g ∩ φ.source)) ≤ 1 := by
    rw [himg]
    refine (dimH_image_le_of_locally_lipschitzOn fun q hq => ?_).trans ?_
    · have hat : ContDiffAt ℝ 1 (φ ∘ g) q :=
        ((hsm q hq).contDiffAt (hDo.mem_nhds hq)).of_le (by simp)
      obtain ⟨K, t, ht, hlip⟩ := hat.exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩
    · calc dimH (g ⁻¹' φ.source) ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ _)
        _ = Module.finrank ℝ ℝ := Real.dimH_univ_eq_finrank _
        _ = 1 := by simp
  -- a neighbourhood of the image of `x` in the model space lies in it
  have htarget : φ.target ∈ 𝓝 (φ x) := by
    have h1 : φ.target ∈ 𝓝[range I] (φ x) := extChartAt_target_mem_nhdsWithin x
    have h2 : range I ∈ 𝓝 (φ x) :=
      range_mem_nhds_isInteriorPoint (BoundarylessManifold.isInteriorPoint (x := x))
    rwa [nhdsWithin_eq_nhds.2 h2] at h1
  have hsymm : φ.symm ⁻¹' interior (range g) ∈ 𝓝 (φ x) := by
    have hcont : ContinuousAt φ.symm (φ x) := continuousAt_extChartAt_symm x
    refine hcont.preimage_mem_nhds (isOpen_interior.mem_nhds ?_)
    rw [hφ, extChartAt_to_inv]
    exact hx
  have hsub : φ.target ∩ φ.symm ⁻¹' interior (range g) ⊆ φ '' (range g ∩ φ.source) := by
    rintro y ⟨hyt, hyi⟩
    exact ⟨φ.symm y, ⟨interior_subset hyi, φ.map_target hyt⟩, φ.right_inv hyt⟩
  have hdim : dimH (φ.target ∩ φ.symm ⁻¹' interior (range g)) = Module.finrank ℝ E :=
    Real.dimH_of_mem_nhds (Filter.inter_mem htarget hsymm)
  have hfin : (Module.finrank ℝ E : ENNReal) ≤ 1 := by
    rw [← hdim]
    exact (dimH_mono hsub).trans hle
  have hfin' : Module.finrank ℝ E ≤ 1 := by exact_mod_cast hfin
  omega

end Manifold
