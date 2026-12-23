/-
Room beside a ribbon diagram with surgery ribbons.
-/
import Canon.Lemmas.SurgeredRibbon.Round
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Room beside a ribbon diagram with surgery ribbons

The points of a ribbon diagram form a compact set of volume zero: it is a finite union of
smooth curves and of smooth squares.  So beside every ribbon diagram with surgery ribbons there
is room, inside the open cube, for two disjoint closed cubes that contain no point of it.

## Main results

* `RibbonGraphB.Diagram.volume_support`: the set of the points of a diagram has volume zero.
* `RibbonGraphB.exists_closedBall_pair`: two disjoint closed cubes inside the open cube that
  miss a given closed set of volume zero.
* `RibbonGraphB.ESRG.Rep.exists_closedBall_pair`: two such cubes beside a ribbon diagram with
  surgery ribbons.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set MeasureTheory
open scoped ContDiff

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The plane of the points of space whose last coordinate vanishes has volume zero. -/
theorem volume_plane :
    volume ((univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  simp

/-- The image of the plane of the points of space whose last coordinate vanishes, under a
differentiable map of space into itself, has volume zero. -/
theorem volume_image_plane {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Differentiable ℝ f) :
    volume (f '' ((univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)))) = 0 :=
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  haveI : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf.differentiableOn
    volume_plane

/-- The range of a differentiable curve of space has volume zero. -/
theorem volume_range_curve {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) :
    volume (range γ) = 0 := by
  refine measure_mono_null ?_ (volume_image_plane (hγ.comp differentiable_fst))
  rintro _ ⟨s, rfl⟩
  exact ⟨(s, 0, 0), ⟨mem_univ _, mem_univ _, rfl⟩, rfl⟩

/-- The range of a differentiable map of the plane into space has volume zero. -/
theorem volume_range_square {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκ : Differentiable ℝ κ) :
    volume (range κ) = 0 := by
  refine measure_mono_null ?_ (volume_image_plane (f := fun p : ℝ × ℝ × ℝ => κ (p.1, p.2.1))
    (hκ.comp (differentiable_fst.prodMk (differentiable_fst.comp differentiable_snd))))
  rintro _ ⟨q, rfl⟩
  exact ⟨(q.1, q.2, 0), ⟨mem_univ _, mem_univ _, rfl⟩, rfl⟩

namespace Diagram

variable {A B : Boundary C}

/-- The set of the points of a diagram has volume zero. -/
theorem volume_support (D : Diagram A B) : volume D.support = 0 := by
  refine measure_union_null ((measure_iUnion_null_iff).2 fun r => ?_)
    ((measure_iUnion_null_iff).2 fun c => ?_)
  · exact measure_mono_null (image_subset_range _ _)
      (volume_range_curve ((D.strand_contDiff r).differentiable (by simp)))
  · exact measure_mono_null (image_subset_range _ _)
      (volume_range_square ((D.plaque_contDiff c).differentiable (by simp)))

end Diagram

/-- Room beside a closed set of volume zero: two closed cubes with the same half side inside
the open cube, with no point in common, that contain no point of the set. -/
theorem exists_closedBall_pair {T : Set (ℝ × ℝ × ℝ)} (hT : IsClosed T) (h0 : volume T = 0) :
    ∃ (q q' : ℝ × ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧ Metric.closedBall q ρ ⊆ openCube ∧
      Metric.closedBall q' ρ ⊆ openCube ∧
      Disjoint (Metric.closedBall q ρ) (Metric.closedBall q' ρ) ∧
      Disjoint (Metric.closedBall q ρ ∪ Metric.closedBall q' ρ) T := by
  set c : ℝ × ℝ × ℝ := ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) with hc
  -- a point of the middle cube outside `T`
  obtain ⟨p, hpc, hpT⟩ : ∃ p ∈ Metric.closedBall c (1 / 4), p ∉ T := by
    by_contra hne
    have hne : Metric.closedBall c (1 / 4) ⊆ T := fun x hx =>
      by_contra fun hxT => hne ⟨x, hx, hxT⟩
    exact (Metric.measure_closedBall_pos volume c (by norm_num : (0 : ℝ) < 1 / 4)).ne'
      (measure_mono_null hne h0)
  -- a ball around it outside `T`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hT.isOpen_compl p hpT
  set ρ : ℝ := min (ε / 2) (1 / 8) with hρ
  have hρ0 : 0 < ρ := lt_min (half_pos hε) (by norm_num)
  have hρε : ρ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hρ8 : ρ ≤ 1 / 8 := min_le_right _ _
  rw [mem_closedBall_space] at hpc
  obtain ⟨hp1, hp2, hp3⟩ := hpc
  rw [abs_le] at hp1 hp2 hp3
  simp only [hc] at hp1 hp2 hp3
  -- the cube of half side `ρ` around `p` lies in the open cube and misses `T`
  have hin : Metric.closedBall p ρ ⊆ openCube := by
    intro x hx
    rw [mem_closedBall_space] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    rw [abs_le] at h1 h2 h3
    simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
    refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩
  have hout : Disjoint (Metric.closedBall p ρ) T :=
    disjoint_left.2 fun x hx hxT =>
      hball (Metric.closedBall_subset_ball hρε hx) hxT
  -- two smaller cubes, on the left and on the right
  have hsub : ∀ σ : ℝ, |σ| ≤ ρ / 2 →
      Metric.closedBall ((p.1 + σ, p.2.1, p.2.2) : ℝ × ℝ × ℝ) (ρ / 4) ⊆ Metric.closedBall p ρ := by
    intro σ hσ x hx
    rw [mem_closedBall_space] at hx ⊢
    obtain ⟨h1, h2, h3⟩ := hx
    rw [abs_le] at h1 h2 h3 hσ
    simp only at h1 h2 h3
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hl := hsub (-(ρ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hρ0)])
  have hr := hsub (ρ / 2) (by rw [abs_of_pos (half_pos hρ0)])
  refine ⟨_, _, ρ / 4, by positivity, hl.trans hin, hr.trans hin, ?_, ?_⟩
  · refine disjoint_left.2 fun x hx hx' => ?_
    rw [mem_closedBall_space] at hx hx'
    have h1 := abs_le.1 hx.1
    have h2 := abs_le.1 hx'.1
    simp only at h1 h2
    linarith [h1.2, h2.1]
  · exact hout.mono_left (union_subset hl hr)

namespace ESRG.Rep

variable {A B : Boundary C} {P : Set C}

/-- The points of the graph and of the surgery ribbons of a ribbon diagram with surgery ribbons
form a closed set of volume zero. -/
theorem isClosed_and_volume_points (R : ESRG.Rep P A B) :
    IsClosed (R.graph.support ∪
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons) ∧
    volume (R.graph.support ∪
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons) = 0 := by
  obtain ⟨Λ, hΛ⟩ := R.exists_link
  rw [← hΛ.support_eq]
  exact ⟨(R.graph.isCompact_support.union Λ.isCompact_support).isClosed,
    measure_union_null R.graph.volume_support Λ.volume_support⟩

/-- Room beside a ribbon diagram with surgery ribbons: two closed cubes with the same half side
inside the open cube, with no point in common, that contain no point of the graph and no point
of a surgery ribbon. -/
theorem exists_closedBall_pair (R : ESRG.Rep P A B) :
    ∃ (q q' : ℝ × ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧ Metric.closedBall q ρ ⊆ openCube ∧
      Metric.closedBall q' ρ ⊆ openCube ∧
      Disjoint (Metric.closedBall q ρ) (Metric.closedBall q' ρ) ∧
      Disjoint (Metric.closedBall q ρ ∪ Metric.closedBall q' ρ) (R.graph.support ∪
        (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons) :=
  RibbonGraphB.exists_closedBall_pair R.isClosed_and_volume_points.1
    R.isClosed_and_volume_points.2

/-- Every ribbon diagram with surgery ribbons admits two more round surgery ribbons, with any
framing numbers `k` and `k'`, inside two disjoint closed cubes of the open cube that contain no
point of its graph and no point of its surgery ribbons. -/
theorem exists_adjoin_round_pair (R : ESRG.Rep P A B) (k k' : ℤ) :
    ∃ (R' : ESRG.Rep P A B) (q q' : ℝ × ℝ × ℝ) (ρ : ℝ), 0 < ρ ∧
      Metric.closedBall q ρ ⊆ openCube ∧ Metric.closedBall q' ρ ⊆ openCube ∧
      Disjoint (Metric.closedBall q ρ) (Metric.closedBall q' ρ) ∧
      Disjoint (Metric.closedBall q ρ ∪ Metric.closedBall q' ρ) (R.graph.support ∪
        (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => z.1) '' R.ribbons) ∧
      R'.graph = R.graph ∧ R'.ribbons = R.ribbons ∪ roundBand q ρ k ∪ roundBand q' ρ k' := by
  obtain ⟨q, q', ρ, hρ, hq, hq', hd, hT⟩ := R.exists_closedBall_pair
  obtain ⟨R', hg, hr⟩ := R.exists_adjoin_round₂ q q' hρ hρ hq hq'
    (fun s hs => disjoint_left.1 hT (Or.inl (roundCircle_mem_closedBall q hρ.le s)) hs)
    (fun s hs => disjoint_left.1 hT (Or.inr (roundCircle_mem_closedBall q' hρ.le s)) hs)
    (fun s s' e => disjoint_left.1 hd (roundCircle_mem_closedBall q hρ.le s)
      (e ▸ roundCircle_mem_closedBall q' hρ.le s')) k k'
  exact ⟨R', q, q', ρ, hρ, hq, hq', hd, hT, hg, hr⟩

end ESRG.Rep

end RibbonGraphB
