/-
The complement of closed solid tori of a tube is preconnected.
-/
import Canon.Lemmas.Kirby.TraceBoundary
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.TubeCutoff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The complement of the solid tori

In a preconnected manifold the exterior of a tube is preconnected, as every solid torus meets it in
a torus, and so is the complement of the closed solid tori of a radius less than one, as it is the
exterior with collars.

## Main results

* `Knot.Tube.isPreconnected_exterior`.
* `Knot.Tube.isPreconnected_compl_tubes`.
* `Knot.Tube.eqOn_zero_of_mfderiv_eq_zero`: a function with differential zero there and on a
  set which contains the solid tori that it meets.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Knot.Tube

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Tube L)

/-- The circles of radius one are preconnected. -/
theorem isPreconnected_unit_circle : IsPreconnected (sphere (0 : ℂ) 1) :=
  (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    exact_mod_cast (by norm_num : 1 < 2)) (0 : ℂ) zero_le_one).isPreconnected

/-- **The exterior is preconnected.** -/
theorem isPreconnected_exterior [PreconnectedSpace M] : IsPreconnected T.exterior := by
  have hint : ∀ i, T.exterior ∩ T i '' (univ ×ˢ closedBall (0 : ℂ) 1) = T.boundaryTorus i := by
    intro i
    ext x
    constructor
    · rintro ⟨hx, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      have h1 : ¬ ‖w‖ < 1 := fun h => hx (mem_iUnion.2 ⟨i, (t, w), ⟨mem_univ _, mem_ball_zero_iff.2 h⟩,
        rfl⟩)
      exact ⟨(t, w), ⟨mem_univ _, mem_sphere_zero_iff_norm.2
        (le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 h1))⟩, rfl⟩
    · intro hx
      exact ⟨T.boundaryTorus_subset_exterior i hx,
        image_mono (Set.prod_mono Subset.rfl sphere_subset_closedBall) hx⟩
  refine _root_.isPreconnected_of_finite_closed_cover
    (C := fun i => T i '' (univ ×ˢ closedBall (0 : ℂ) 1)) T.isClosed_exterior
    (fun i => T.isClosed_image_closedBall i 1) (fun x => ?_) (fun i j hij => ?_) (fun i => ?_)
    fun i => ?_
  · by_cases hx : x ∈ T.exterior
    · exact Or.inl hx
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
      exact Or.inr ⟨i, q, ⟨mem_univ _, ball_subset_closedBall hq.2⟩, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, hq⟩
    exact hij (T.injective hq).1.symm
  · rw [hint]
    exact (isPreconnected_univ.prod isPreconnected_unit_circle).image _
      (T.contMDiff i).continuous.continuousOn
  · rw [hint]
    exact ⟨T i (0, 1), (0, 1), ⟨mem_univ _, by simp⟩, rfl⟩

/-- **The complement of the closed solid tori of a radius less than one is preconnected.** -/
theorem isPreconnected_compl_tubes [PreconnectedSpace M] {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (hne : T.exterior.Nonempty) :
    IsPreconnected (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) r))ᶜ := by
  obtain ⟨x₀, hx₀⟩ := hne
  set A : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioc r 1 ×ˢ univ)
  have hA : IsPreconnected A := (isPreconnected_Ioc.prod isPreconnected_univ).image _
    (Continuous.continuousOn (by fun_prop))
  have hnorm : ∀ (s θ : ℝ), 0 ≤ s → ‖(s : ℂ) * Complex.exp (θ * Complex.I)‖ = s := fun s θ hs => by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hs]
  have hAr : ∀ w ∈ A, r < ‖w‖ := by
    rintro _ ⟨⟨s, θ⟩, ⟨⟨hs, -⟩, -⟩, rfl⟩
    rw [hnorm s θ (hr0.trans hs.le)]
    exact hs
  have hext : T.exterior ⊆ (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) r))ᶜ :=
    compl_subset_compl.2 (iUnion_mono fun i =>
      image_mono (Set.prod_mono Subset.rfl (closedBall_subset_ball hr)))
  refine isPreconnected_of_forall x₀ fun y hy => ?_
  by_cases hye : y ∈ T.exterior
  · exact ⟨T.exterior, hext, hx₀, hye, T.isPreconnected_exterior⟩
  · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 (not_not.1 hye)
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    have hwr : r < ‖w‖ := not_le.1 fun h => hy (mem_iUnion.2
      ⟨i, (t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩, rfl⟩)
    have hwA : w ∈ A := ⟨(‖w‖, w.arg), ⟨⟨hwr, hw1.le⟩, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
    have h1A : (1 : ℂ) ∈ A := ⟨(1, 0), ⟨⟨hr, le_rfl⟩, mem_univ _⟩, by simp⟩
    have hmem : T i (t, 1) ∈ T.exterior :=
      T.boundaryTorus_subset_exterior i ⟨(t, 1), ⟨mem_univ _, by simp⟩, rfl⟩
    refine ⟨T.exterior ∪ T i '' (univ ×ˢ A), union_subset hext ?_, Or.inl hx₀,
      Or.inr ⟨(t, w), ⟨mem_univ _, hwA⟩, rfl⟩, ?_⟩
    · rintro _ ⟨⟨s, z⟩, ⟨-, hz⟩, rfl⟩ hc
      obtain ⟨j, q, ⟨-, hq⟩, he⟩ := mem_iUnion.1 hc
      exact (hAr z hz).not_ge ((T.injective he).2.1 ▸ mem_closedBall_zero_iff.1 hq)
    · exact T.isPreconnected_exterior.union _ hmem ⟨(t, 1), ⟨mem_univ _, h1A⟩, rfl⟩
        ((isPreconnected_univ.prod hA).image _ (T.contMDiff i).continuous.continuousOn)

/-- **A function with differential zero off the closed solid tori and on a set**, zero at a
point off the tube, is zero on the set, if this contains the solid tori which it meets. -/
theorem eqOn_zero_of_mfderiv_eq_zero [PreconnectedSpace M] [IsManifold (𝓡 3) ∞ M] {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) {x₀ : M} (hx₀ : x₀ ∉ T.closedTube) {O : Set M}
    (hTO : ∀ d, (T d '' (univ ×ˢ closedBall (0 : ℂ) r) ∩ O).Nonempty →
      T d '' (univ ×ˢ closedBall (0 : ℂ) 1) ⊆ O) {D : M → ℝ}
    (hD : ∀ y ∈ (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) r))ᶜ ∪ O,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ) D y ∧ mfderiv (𝓡 3) 𝓘(ℝ) D y = 0)
    (h0 : D x₀ = 0) : EqOn D 0 O := by
  set U : Set M := (⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) r))ᶜ
  have hU : IsOpen U :=
    (isClosed_iUnion_of_finite fun i => T.isClosed_image_closedBall i r).isOpen_compl
  have hxE : x₀ ∈ T.exterior := compl_subset_compl.2
    (iUnion_mono fun i => image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall)) hx₀
  have hx₀U : x₀ ∈ U := fun hm => hx₀ <| iUnion_mono
    (fun i => image_mono (Set.prod_mono Subset.rfl (closedBall_subset_closedBall hr.le))) hm
  have hUc : IsPreconnected U := T.isPreconnected_compl_tubes hr0 hr ⟨x₀, hxE⟩
  have hX : ∀ X : Set M, IsOpen X → IsPreconnected X → x₀ ∈ X → X ⊆ U ∪ O → ∀ y ∈ X, D y = 0 :=
    fun X hXo hXc hxX hXU y hy => (Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected hXo hXc
      (fun z hz => (hD z (hXU hz)).1) (fun z hz => (hD z (hXU hz)).2) hy hxX).trans h0
  intro y hy
  by_cases hyU : y ∈ U
  · exact hX U hU hUc hx₀U subset_union_left y hyU
  obtain ⟨d, hd⟩ := mem_iUnion.1 (not_not.1 hyU)
  obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hd
  have hw' : ‖w‖ ≤ r := mem_closedBall_zero_iff.1 hw
  set z : ℂ := (((r + 1) / 2 : ℝ) : ℂ) with hz
  have hzn : ‖z‖ = (r + 1) / 2 := by
    rw [hz, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hzU : T d (t, z) ∈ U := fun hm => by
    obtain ⟨j, q, ⟨-, hq⟩, he⟩ := mem_iUnion.1 hm
    have := mem_closedBall_zero_iff.1 hq
    rw [(T.injective he).2.1, hzn] at this
    linarith
  refine hX (U ∪ T d '' (univ ×ˢ ball (0 : ℂ) 1))
    (hU.union (T.isOpenMap d _ (isOpen_univ.prod isOpen_ball))) ?_ (Or.inl hx₀U)
    (union_subset_union_right U ((image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall)).trans
      (hTO d ⟨T d (t, w), ⟨(t, w), ⟨mem_univ _, hw⟩, rfl⟩, hy⟩)))
    _ (Or.inr ⟨(t, w), ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith)⟩, rfl⟩)
  exact hUc.union _ hzU ⟨(t, z), ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith)⟩, rfl⟩
    ((isPreconnected_univ.prod (convex_ball (0 : ℂ) 1).isPreconnected).image _
      (T.contMDiff d).continuous.continuousOn)

end Knot.Tube

end
