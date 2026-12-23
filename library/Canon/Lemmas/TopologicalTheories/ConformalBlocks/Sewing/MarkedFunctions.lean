/-
Functions with poles at marked points, with bounds on their expansions.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.ConformalBlock.Factorisation.Separation
import Canon.Lemmas.ConformalBlock.Propagation.Functions
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Estimates
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.PuncturedDiscs

/-!
# Functions with poles at marked points

The functions on a Riemann surface which are holomorphic off the marked points and have expansions
at them form a space, mapped linearly to the tuples of expansions.  With discs of radius `2 r` at
the points which are disjoint, the expansions converge on these discs and their coefficients are
bounded by the values off the open discs of radius `r`.

## Main definitions

* `FarTopology.ConformalBlocks.markedFunctions`, with `expansionHom`.
* `FarTopology.ConformalBlocks.IsDiscRadius`, with `discExterior`.

## Main results

* `FarTopology.ConformalBlocks.norm_coeff_expansionHom_le`.
* `FarTopology.ConformalBlocks.hasSum_expansionHom`.
-/

open Set Filter Metric CFT
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {κ : Type*}
  (P : InsertionData X κ)

/-- The functions holomorphic off the marked points with expansions at them. -/
def markedFunctions : Submodule ℂ (X → ℂ) where
  carrier := {f | (∀ p ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) ∧
    ∀ j, ∃ c : LaurentSeries ℂ, c.IsExpansionAtZero (f ∘ (P.coord j).symm)}
  zero_mem' := ⟨fun _ _ => mdifferentiableAt_const, fun _ => ⟨0, .of_forall fun s => by simp⟩⟩
  add_mem' {f g} hf hg := ⟨fun p hp => (hf.1 p hp).add (hg.1 p hp),
    fun j => ⟨_, (hf.2 j).choose_spec.add_series (hg.2 j).choose_spec⟩⟩
  smul_mem' a f hf := ⟨fun p hp => (hf.1 p hp).const_smul a,
    fun j => ⟨_, (hf.2 j).choose_spec.smul_series a⟩⟩

/-- The expansions of such a function. -/
def expansionHom : markedFunctions P →ₗ[ℂ] κ → LaurentSeries ℂ where
  toFun f j := (f.2.2 j).choose
  map_add' f g := funext fun j => ((f + g).2.2 j).choose_spec.eq_series
    ((f.2.2 j).choose_spec.add_series (g.2.2 j).choose_spec)
  map_smul' a f := funext fun j => ((a • f).2.2 j).choose_spec.eq_series
    ((f.2.2 j).choose_spec.smul_series a)

/-- They are its expansions. -/
theorem isExpansionAtZero_expansionHom (f : markedFunctions P) (j : κ) :
    (expansionHom P f j).IsExpansionAtZero (f.1 ∘ (P.coord j).symm) :=
  (f.2.2 j).choose_spec

/-- The tuples of expansions are those of these functions. -/
theorem mem_expansions_iff_expansionHom {c : κ → LaurentSeries ℂ} :
    c ∈ P.expansions ↔ ∃ f, expansionHom P f = c := by
  refine ⟨fun ⟨f, hf, hc⟩ => ⟨⟨f, hf, fun j => ⟨c j, hc j⟩⟩, funext fun j =>
    (isExpansionAtZero_expansionHom P _ j).eq_series (hc j)⟩, ?_⟩
  rintro ⟨f, rfl⟩
  exact ⟨f.1, f.2.1, isExpansionAtZero_expansionHom P f⟩

/-- The closed discs of radius `2 r` lie in the coordinates and are disjoint. -/
structure IsDiscRadius (r : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < r
  /-- The discs are in the coordinates. -/
  subset_target : ∀ j, closedBall 0 (2 * r) ⊆ (P.coord j).target
  /-- The discs are disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint ((P.coord i).symm '' closedBall 0 (2 * r))
    ((P.coord j).symm '' closedBall 0 (2 * r))

/-- The complement of the open discs of radius `r`. -/
def discExterior (r : ℝ) : Set X :=
  (⋃ j, (P.coord j).symm '' ball 0 r)ᶜ

/-- Small radii are disc radii. -/
theorem exists_isDiscRadius [Finite κ] : ∃ r, IsDiscRadius P r := by
  obtain ⟨U, hU, hdisj⟩ := (Set.finite_range P.point).t2_separation
  have h : ∀ j, ∃ δ, 0 < δ ∧ closedBall 0 δ ⊆ (P.coord j).target ∩
      (P.coord j).symm ⁻¹' U (P.point j) := fun j => by
    obtain ⟨-, hsrc, hzero⟩ := P.2 j
    have h0 : (0 : ℂ) ∈ (P.coord j).target := hzero ▸ (P.coord j).map_source hsrc
    refine Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem ((P.coord j).open_target.mem_nhds h0)
      (((P.coord j).continuousAt_symm h0).preimage_mem_nhds ?_))
    rw [← hzero, (P.coord j).left_inv hsrc]
    exact (hU _).2.mem_nhds (hU _).1
  choose δ hδ hsub using h
  have := Fintype.ofFinite κ
  obtain ⟨ε, hε, hεle⟩ : ∃ ε, 0 < ε ∧ ∀ j, ε ≤ δ j := by
    rcases isEmpty_or_nonempty κ with h | h
    · exact ⟨1, one_pos, isEmptyElim⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty δ, (Finset.lt_inf'_iff _).2 fun j _ => hδ j,
        fun j => Finset.inf'_le _ (Finset.mem_univ j)⟩
  have hball : ∀ j, closedBall (0 : ℂ) (2 * (ε / 2)) ⊆ closedBall 0 (δ j) := fun j =>
    closedBall_subset_closedBall (by linarith [hεle j])
  refine ⟨ε / 2, half_pos hε, fun j => (hball j).trans fun z hz => (hsub j hz).1,
    fun i j hij => ?_⟩
  refine (hdisj (mem_range_self i) (mem_range_self j) (P.point_injective.ne hij)).mono ?_ ?_ <;>
    exact image_subset_iff.2 fun z hz => (hsub _ (hball _ hz)).2

/-- The inverse coordinate at zero is the point. -/
theorem coord_symm_zero (j : κ) : (P.coord j).symm 0 = P.point j := by
  obtain ⟨-, hsrc, hzero⟩ := P.2 j
  rw [← hzero]
  exact (P.coord j).left_inv hsrc

variable {P} {r : ℝ} (hr : IsDiscRadius P r)
include hr

/-- A point of a disc other than its centre is not marked. -/
theorem coord_symm_notMem_range {j : κ} {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (2 * r))
    (hw0 : w ≠ 0) : (P.coord j).symm w ∉ range P.point := by
  rintro ⟨i, hi⟩
  rcases eq_or_ne i j with rfl | hij
  · refine hw0 ?_
    have h := congrArg (P.coord i) hi
    rwa [(P.coord i).right_inv (hr.subset_target i hw), (P.2 i).2.2, eq_comm] at h
  · refine (hr.disjoint i j hij).le_bot ⟨⟨0, ?_, coord_symm_zero P i⟩, ⟨w, hw, hi.symm⟩⟩
    simp [hr.pos.le]

/-- The marked points are not in the exterior. -/
theorem point_notMem_discExterior (j : κ) : P.point j ∉ discExterior P r := fun h =>
  h (mem_iUnion.2 ⟨j, 0, mem_ball_self hr.pos, coord_symm_zero P j⟩)

/-- The points of a disc at distance at least `r` from the centre are in the exterior. -/
theorem coord_symm_mem_discExterior {j : κ} {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (2 * r))
    (hwr : r ≤ ‖w‖) : (P.coord j).symm w ∈ discExterior P r := by
  intro h
  obtain ⟨i, v, hv, hvw⟩ := mem_iUnion.1 h
  have hv2 : v ∈ closedBall (0 : ℂ) (2 * r) :=
    ball_subset_closedBall (ball_subset_ball (by linarith [hr.pos]) hv)
  rcases eq_or_ne i j with rfl | hij
  · obtain rfl : v = w :=
      (P.coord i).symm.injOn (hr.subset_target i hv2) (hr.subset_target i hw) hvw
    exact absurd (mem_ball_zero_iff.1 hv) (not_lt.2 hwr)
  · exact (hr.disjoint i j hij).le_bot ⟨⟨v, hv2, hvw⟩, ⟨w, hw, rfl⟩⟩

/-- The exterior is compact. -/
theorem isCompact_discExterior [CompactSpace X] : IsCompact (discExterior P r) :=
  (isOpen_iUnion fun j => (P.coord j).symm.isOpen_image_of_subset_source isOpen_ball
    ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hr.pos]))).trans
      (hr.subset_target j))).isClosed_compl.isCompact

/-- Holomorphy off the marked points, read in a disc. -/
theorem differentiableAt_comp_coord_symm {f : X → ℂ}
    (hf : ∀ p ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) (j : κ) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) (2 * r)) (hw0 : w ≠ 0) :
    DifferentiableAt ℂ (f ∘ (P.coord j).symm) w :=
  mdifferentiableAt_iff_differentiableAt.1 <| (hf _ (coord_symm_notMem_range hr hw hw0)).comp w
    (((contMDiffOn_symm_of_mem_maximalAtlas (P.2 j).1).mdifferentiableOn (by simp) w
      (hr.subset_target j hw)).mdifferentiableAt
        ((P.coord j).open_target.mem_nhds (hr.subset_target j hw)))

/-- A function is bounded on the exterior. -/
theorem exists_norm_le_discExterior [CompactSpace X] (f : markedFunctions P) :
    ∃ B, 0 ≤ B ∧ ∀ y ∈ discExterior P r, ‖f.1 y‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_discExterior hr).exists_bound_of_continuousOn (f := f.1)
    fun y hy => (f.2.1 y (by
      rintro ⟨j, rfl⟩
      exact point_notMem_discExterior hr j hy)).continuousAt.continuousWithinAt
  exact ⟨max B 0, le_max_right _ _, fun y hy => (hB y hy).trans (le_max_left _ _)⟩

/-- **The coefficients are bounded by the values on the exterior.** -/
theorem norm_coeff_expansionHom_le {f : markedFunctions P} {B : ℝ}
    (hB : ∀ y ∈ discExterior P r, ‖f.1 y‖ ≤ B) {ρ : ℝ} (hρ : r ≤ ρ) (hρ2 : ρ ≤ 2 * r) (j : κ)
    (n : ℤ) : ‖(expansionHom P f j).coeff n‖ ≤ B * ρ ^ (-n) :=
  (isExpansionAtZero_expansionHom P f j).norm_coeff_le (hr.pos.trans_le hρ)
    (fun _ hz hz0 => differentiableAt_comp_coord_symm hr f.2.1 j
      (closedBall_subset_closedBall hρ2 hz) hz0)
    (fun _ hz => hB _ (coord_symm_mem_discExterior hr
      (closedBall_subset_closedBall hρ2 (sphere_subset_closedBall hz))
      (hρ.trans (mem_sphere_zero_iff_norm.1 hz).ge))) n

/-- The expansions converge on the punctured discs. -/
theorem hasSum_expansionHom (f : markedFunctions P) (j : κ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) (2 * r)) (hw0 : w ≠ 0) :
    HasSum (fun n : ℤ => (expansionHom P f j).coeff n * w ^ n) (f.1 ((P.coord j).symm w)) :=
  hasSum_expansion_of_differentiableAt (isExpansionAtZero_expansionHom P f j)
    (fun _ hz hz0 => differentiableAt_comp_coord_symm hr f.2.1 j (ball_subset_closedBall hz) hz0)
    hw hw0

omit hr in
/-- An expansion at a point where the function is holomorphic has no poles. -/
theorem coeff_expansion_eq_zero {f : X → ℂ} {j : κ} {c : LaurentSeries ℂ}
    (hc : c.IsExpansionAtZero (f ∘ (P.coord j).symm))
    (hf : ∀ᶠ y in 𝓝 (P.point j), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) {n : ℤ} (hn : n < 0) :
    c.coeff n = 0 := by
  obtain ⟨hφ, hsrc, hzero⟩ := P.2 j
  have h0 : (0 : ℂ) ∈ (P.coord j).target := hzero ▸ (P.coord j).map_source hsrc
  have han : AnalyticAt ℂ (f ∘ (P.coord j).symm) 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [((P.coord j).continuousAt_symm h0).eventually
      ((coord_symm_zero P j).symm ▸ hf), (P.coord j).open_target.mem_nhds h0] with w hw hwt
    exact mdifferentiableAt_iff_differentiableAt.1 <| hw.comp w
      (((contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp) w
        hwt).mdifferentiableAt ((P.coord j).open_target.mem_nhds hwt))
  obtain ⟨e, he, he0⟩ := LaurentSeries.exists_isExpansionAtZero_of_analyticAt han
  rw [hc.eq_series he]
  exact he0 n hn

end FarTopology.ConformalBlocks

end
