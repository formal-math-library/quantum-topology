import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SideOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SplittingGroup
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.Retraction
import Canon.Other.Proofs.Lemmas.Topology.DiscAvoidance

/-!
# The retraction of a stabilised surface on fundamental groups

Loops of the old surface can avoid the two feet of the handle, where the retraction is the
identity, so the retraction is onto on fundamental groups. It kills the loops of the chart of the
handle, whose images lie in a plane.

## Main results

* `Canon.CassonHeegaard.IsHandleChart.surjective_map_retraction`
* `Canon.CassonHeegaard.IsHandleChart.map_retraction_eq_one`
-/

noncomputable section

open Set Topology Function Metric
open scoped Manifold ContDiff unitInterval

namespace Canon.CassonHeegaard

open StabilisedModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {U V U' V' : Set M}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

namespace IsHandleChart

variable (hφ : IsHandleChart o U V U' V' φ)
include hφ

/-- On the old surface the handle covers the two closed feet alone. -/
theorem coe_mem_handle_iff {y : ↥(U ∩ V)} :
    (y : M) ∈ φ '' unknottedHandle ↔
      y ∈ hφ.plane '' (closedBall (2 : ℂ) (1 / 2) ∪ closedBall (-2 : ℂ) (1 / 2)) := by
  have hfeet : ∀ z : ℂ, (!₂[z.re, z.im, 0] : EuclideanSpace ℝ (Fin 3)) ∈ unknottedHandle ↔
      z ∈ closedBall (2 : ℂ) (1 / 2) ∪ closedBall (-2 : ℂ) (1 / 2) := fun z => by
    simp only [unknottedHandle, mem_ofPred_eq, mem_union, mem_closedBall, dist_eq_norm]
    rw [← sq_le_sq₀ (norm_nonneg (z - 2)) (show (0 : ℝ) ≤ 1 / 2 by norm_num),
      ← sq_le_sq₀ (norm_nonneg (z - -2)) (show (0 : ℝ) ≤ 1 / 2 by norm_num),
      Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [Real.sqrt_sq_eq_abs]
    rcases le_total 0 z.re with h | h
    · rw [abs_of_nonneg h]
      exact ⟨fun h' => .inl (by nlinarith), fun h' => by rcases h' with h' | h' <;> nlinarith⟩
    · rw [abs_of_nonpos h]
      exact ⟨fun h' => .inr (by nlinarith), fun h' => by rcases h' with h' | h' <;> nlinarith⟩
  refine ⟨fun ⟨v, hv, hvy⟩ => ?_, ?_⟩
  · have h2 : v 2 = 0 := le_antisymm (hφ.preimage_left.le (show φ v ∈ U from hvy ▸ y.2.1))
      (hφ.preimage_right.le (show φ v ∈ V from hvy ▸ y.2.2))
    have e : (!₂[v 0, v 1, 0] : EuclideanSpace ℝ (Fin 3)) = v := by
      ext i; fin_cases i <;> simp [h2]
    exact ⟨⟨v 0, v 1⟩, (hfeet _).1 (e.symm ▸ hv), Subtype.ext ((congrArg φ e).trans hvy)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, (hfeet z).2 hz, rfl⟩

variable [T2Space M] {g : ℕ} (h : IsHeegaardSplitting g U V) {r : C(↥(U' ∩ V'), ↥(U ∩ V))}
include h

/-- The retraction is onto on fundamental groups based off the handle. -/
theorem surjective_map_retraction
    (hr : ∀ x : ↥(U' ∩ V'), (x : M) ∉ φ '' unknottedHandle → (r x : M) = x) {x : ↥(U' ∩ V')}
    (hx : (x : M) ∉ φ '' unknottedHandle) : Surjective (FundamentalGroup.map r x) := by
  have := isPathConnected_iff_pathConnectedSpace.1 h.isPathConnected_inter
  set K : Set ℂ := closedBall 2 (1 / 2) ∪ closedBall (-2) (1 / 2)
  obtain ⟨-, hsurj⟩ := isPathConnected_compl_image_and_surjective hφ.isOpenEmbedding_plane
    ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)) isPathConnected_compl_two_discs
  have hoff : ∀ y : ((hφ.plane '' K)ᶜ : Set ↥(U ∩ V)),
      ((y : ↥(U ∩ V)) : M) ∉ φ '' unknottedHandle :=
    fun y hy => y.2 (hφ.coe_mem_handle_iff.1 hy)
  let ι : C(((hφ.plane '' K)ᶜ : Set ↥(U ∩ V)), ↥(U' ∩ V')) :=
    ⟨fun y => ⟨y.1, (hφ.mem_surface_iff_of_notMem h.isClosed_right (hoff y)).2 y.1.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have key : ∀ a, Surjective (FundamentalGroup.map r (ι a)) := fun a => by
    have hcomp : Surjective (FundamentalGroup.map (r.comp ι) a) := by
      rw [show r.comp ι = ⟨Subtype.val, continuous_subtype_val⟩ from
        ContinuousMap.ext fun y => Subtype.ext (hr (ι y) (hoff y))]
      exact hsurj a
    intro γ
    obtain ⟨δ, hδ⟩ := hcomp γ
    exact ⟨FundamentalGroup.map ι a δ, (fundamentalGroup_map_comp r ι δ).symm.trans hδ⟩
  have hxV := (hφ.mem_surface_iff_of_notMem h.isClosed_right hx).1 x.2
  exact key ⟨⟨x, hxV⟩, fun hy => hx (hφ.coe_mem_handle_iff.2 hy)⟩

omit [T2Space M] h in
/-- The retraction kills the loops of the chart of the handle. -/
theorem map_retraction_eq_one
    (hr : ∀ x : ↥(U' ∩ V'), (x : M) ∈ range φ →
      ∃ w : EuclideanSpace ℝ (Fin 3), w 2 = 0 ∧ (r x : M) = φ w)
    {x : ↥(U' ∩ V')} (p : Path x x) (hp : ∀ t, (p t : M) ∈ range φ) :
    FundamentalGroup.map r x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = 1 := by
  refine (fromPath_eq_one_of_range_subset hφ.isOpenEmbedding_plane.isEmbedding
    (p.map r.continuous) ?_ :)
  rintro _ ⟨t, rfl⟩
  obtain ⟨w, hw, e⟩ := hr _ (hp t)
  refine ⟨⟨w 0, w 1⟩, Subtype.ext ((congrArg φ ?_).trans e.symm)⟩
  ext i; fin_cases i <;> simp [hw]

end IsHandleChart

end Canon.CassonHeegaard

end
