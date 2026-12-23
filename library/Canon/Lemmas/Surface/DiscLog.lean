/-
Continuous logarithms on surfaces of type `(0, 1, 0)`.
-/
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Topology.CircleLog
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Continuous logarithms on a disc

A surface of type `(0, 1, 0)` is what is left of the unit sphere after removing the image of the
open unit disc under an open embedding `D` of the plane.  Pushing the points of `D (ball 0 1)`
other than `D 0` radially to `D (sphere 0 1)` retracts the sphere minus the point `D 0` onto it,
and the sphere minus a point is a plane by stereographic projection.  Hence a surface of type
`(0, 1, 0)` shares with the plane the property that every continuous complex function without
zeros has a continuous logarithm.  No classification of discs is used.

* `Surface.radialRetract`: the radial retraction of the punctured plane onto the complement of
  the open unit disc.
* `Surface.IsOfType.exists_continuous_log`: continuous logarithms on a surface of type
  `(0, 1, 0)`.
-/

open Metric Topology

noncomputable section

namespace Surface

/-- The map of the plane that moves the points `u ≠ 0` of the open unit disc radially to the unit
circle and fixes the points outside the open unit disc. -/
def radialRetract (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (max 1 ‖u‖⁻¹) • u

theorem radialRetract_of_one_le {u : EuclideanSpace ℝ (Fin 2)} (h : 1 ≤ ‖u‖) :
    radialRetract u = u := by
  have h1 : ‖u‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
  rw [radialRetract, max_eq_left h1, one_smul]

theorem one_le_norm_radialRetract {u : EuclideanSpace ℝ (Fin 2)} (h : u ≠ 0) :
    1 ≤ ‖radialRetract u‖ := by
  have hu : 0 < ‖u‖ := norm_pos_iff.2 h
  have h1 : (0 : ℝ) < max 1 ‖u‖⁻¹ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [radialRetract, norm_smul, Real.norm_eq_abs, abs_of_pos h1]
  calc (1 : ℝ) = ‖u‖⁻¹ * ‖u‖ := (inv_mul_cancel₀ hu.ne').symm
    _ ≤ max 1 ‖u‖⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hu.le

theorem continuousAt_radialRetract {u : EuclideanSpace ℝ (Fin 2)} (h : u ≠ 0) :
    ContinuousAt radialRetract u := by
  have h1 : ContinuousAt (fun u : EuclideanSpace ℝ (Fin 2) => ‖u‖⁻¹) u :=
    continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 h)
  exact (continuousAt_const.max h1).smul continuousAt_id

/-- On a surface of type `(0, 1, 0)`, every continuous complex function without zeros is the
exponential of a continuous function. -/
theorem IsOfType.exists_continuous_log {S : Type*} [TopologicalSpace S] (h : IsOfType S 0 1 0)
    (f : S → ℂ) (hf : Continuous f) (h0 : ∀ s, f s ≠ 0) :
    ∃ l : S → ℂ, Continuous l ∧ ∀ s, Complex.exp (l s) = f s := by
  obtain ⟨D, P, hD, -, -, hP, ⟨e⟩⟩ := h
  have hP' : (P : Set (standard 0)) = ∅ := by
    rw [Finset.card_eq_zero.1 hP, Finset.coe_empty]
  set D₀ := D 0 with hD₀
  have hemb : IsOpenEmbedding D₀ := hD 0
  set Dh := hemb.toOpenPartialHomeomorph D₀ with hDh
  have hDh_symm : ∀ u, Dh.symm (D₀ u) = u := fun u => hemb.toOpenPartialHomeomorph_left_inv
  set X : Set (standard 0) := ((⋃ j, D j '' ball 0 1) ∪ (P : Set (standard 0)))ᶜ with hX
  have hXeq : X = (D₀ '' ball 0 1)ᶜ := by
    rw [hX, hP', Set.union_empty]
    congr 1
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨j, hj⟩ => by rwa [Subsingleton.elim j 0] at hj, fun hx => ⟨0, hx⟩⟩
  set N : standard 0 := D₀ 0 with hN
  have hNX : ∀ x ∈ X, x ≠ N := by
    intro x hx hxN
    rw [hXeq] at hx
    exact hx ⟨0, mem_ball_self one_pos, hxN.symm⟩
  -- the retraction of the sphere minus `N` onto `X`
  classical
  set ρ : standard 0 → standard 0 := fun x =>
    if x ∈ Set.range D₀ then D₀ (radialRetract (Dh.symm x)) else x with hρ
  have hρX : ∀ x, x ≠ N → ρ x ∈ X := by
    intro x hxN
    rw [hXeq]
    by_cases hx : x ∈ Set.range D₀
    · obtain ⟨u, rfl⟩ := hx
      have hu : u ≠ 0 := fun hu => hxN (by rw [hu])
      simp only [hρ, Set.mem_range_self, if_true, hDh_symm]
      rintro ⟨w, hw, hwu⟩
      rw [hemb.injective hwu, mem_ball_zero_iff] at hw
      exact absurd (one_le_norm_radialRetract hu) (not_le.2 hw)
    · simp only [hρ, hx, if_false]
      exact fun hx' => hx (Set.image_subset_range _ _ hx')
  have hρid : ∀ x, x ∉ D₀ '' ball 0 1 → ρ x = x := by
    intro x hx
    by_cases hx' : x ∈ Set.range D₀
    · obtain ⟨u, rfl⟩ := hx'
      have hu : 1 ≤ ‖u‖ := by
        by_contra hlt
        exact hx ⟨u, mem_ball_zero_iff.2 (not_le.1 hlt), rfl⟩
      simp only [hρ, Set.mem_range_self, if_true, hDh_symm, radialRetract_of_one_le hu]
    · simp only [hρ, hx', if_false]
  have hρcont : ∀ x, x ≠ N → ContinuousAt ρ x := by
    intro x hxN
    by_cases hx : x ∈ Set.range D₀
    · obtain ⟨u, rfl⟩ := hx
      have hu : u ≠ 0 := fun hu => hxN (by rw [hu])
      have hopen : Set.range D₀ ∈ 𝓝 (D₀ u) := hemb.isOpen_range.mem_nhds (Set.mem_range_self u)
      have h1 : ContinuousAt Dh.symm (D₀ u) :=
        Dh.continuousAt_symm (by rw [hDh, hemb.toOpenPartialHomeomorph_target]; exact ⟨u, rfl⟩)
      have h2 : ContinuousAt (fun x => D₀ (radialRetract (Dh.symm x))) (D₀ u) := by
        have h3 : ContinuousAt radialRetract (Dh.symm (D₀ u)) := by
          rw [hDh_symm]
          exact continuousAt_radialRetract hu
        exact hemb.continuous.continuousAt.comp (h3.comp h1)
      refine h2.congr ?_
      filter_upwards [hopen] with y hy
      simp only [hρ, hy, if_true]
    · have hK : IsClosed (D₀ '' closedBall 0 1) :=
        ((isCompact_closedBall 0 1).image hemb.continuous).isClosed
      have hopen : (D₀ '' closedBall 0 1)ᶜ ∈ 𝓝 x :=
        hK.isOpen_compl.mem_nhds fun hx' => hx (Set.image_subset_range _ _ hx')
      refine continuousAt_id.congr ?_
      filter_upwards [hopen] with y hy
      exact (hρid y fun hy' => hy (Set.image_mono ball_subset_closedBall hy')).symm
  -- the sphere minus `N` is a plane, by stereographic projection
  have hS : standard 0 = sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := standard_zero_eq_sphere
  set v : EuclideanSpace ℝ (Fin 3) := (N : EuclideanSpace ℝ (Fin 3)) with hv
  have hvn : ‖v‖ = 1 := by
    exact mem_sphere_zero_iff_norm.1 (hS.subset N.2)
  set st := stereographic hvn with hst
  set c : standard 0 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := Homeomorph.setCongr hS with hc
  have hcN : ∀ x, c x = ⟨v, by simp [hvn]⟩ → x = N := fun x hx => by
    have h1 : ((c x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) = v := by
      rw [hx]
    exact Subtype.ext h1
  set σ : (ℝ ∙ v)ᗮ → standard 0 := fun w => c.symm (st.symm w) with hσ
  have hσc : Continuous σ := by
    refine c.symm.continuous.comp (continuous_iff_continuousAt.2 fun w => ?_)
    exact st.continuousAt_symm (by rw [hst, stereographic_target]; trivial)
  have hσN : ∀ w, σ w ≠ N := by
    intro w hw
    have h1 : st.symm w ∈ st.source := st.map_target (by rw [hst, stereographic_target]; trivial)
    rw [hst, stereographic_source] at h1
    apply h1
    have h2 : c (σ w) = st.symm w := c.apply_symm_apply _
    rw [← hst, ← h2, hw]
    exact Subtype.ext rfl
  have hsrc : ∀ x, x ≠ N → c x ∈ st.source := by
    intro x hx
    rw [hst, stereographic_source]
    exact fun h => hx (hcN x h)
  have hτ : ∀ x, x ≠ N → σ (st (c x)) = x := by
    intro x hx
    simp only [hσ, st.left_inv (hsrc x hx), c.symm_apply_apply]
  have hτc : ∀ x, x ≠ N → ContinuousAt (fun x => st (c x)) x := fun x hx =>
    ContinuousAt.comp (st.continuousAt (hsrc x hx)) c.continuous.continuousAt
  -- the logarithm on the plane, pulled back
  set f' : X → ℂ := fun x => f (e.symm x) with hf'
  have hf'c : Continuous f' := hf.comp e.symm.continuous
  set H : (ℝ ∙ v)ᗮ → ℂ := fun w => f' ⟨ρ (σ w), hρX _ (hσN w)⟩ with hH
  have hHc : Continuous H := by
    refine hf'c.comp (Continuous.subtype_mk ?_ _)
    exact continuous_iff_continuousAt.2 fun w => (hρcont _ (hσN w)).comp hσc.continuousAt
  obtain ⟨l, hl, hlH⟩ := CircleLog.exists_continuous_log H hHc (fun w => h0 _)
  refine ⟨fun s => l (st (c (e s).1)), ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun s => ?_
    have hx : ((e s : X) : standard 0) ≠ N := hNX _ (e s).2
    have h3 : ContinuousAt (fun s => ((e s : X) : standard 0)) s :=
      (continuous_subtype_val.comp e.continuous).continuousAt
    have h4 : ContinuousAt (fun s => st (c (e s).1)) s :=
      ContinuousAt.comp (f := fun s => ((e s : X) : standard 0)) (hτc _ hx) h3
    exact ContinuousAt.comp (g := l) hl.continuousAt h4
  · intro s
    have hx : ((e s : X) : standard 0) ≠ N := hNX _ (e s).2
    have hx' : ((e s : X) : standard 0) ∉ D₀ '' ball 0 1 := hXeq.subset (e s).2
    have h2 : (⟨ρ (σ (st (c (e s).1))), hρX _ (hσN _)⟩ : X) = e s :=
      Subtype.ext (show ρ (σ (st (c (e s).1))) = (e s).1 by rw [hτ _ hx, hρid _ hx'])
    rw [hlH]
    simp only [hH, hf']
    rw [h2, e.symm_apply_apply]
