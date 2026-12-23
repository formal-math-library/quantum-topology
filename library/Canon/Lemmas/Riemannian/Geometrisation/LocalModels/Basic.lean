/-
Geodesic metric spaces with non-negative curvature in the comparison sense.
-/
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Non-negatively curved metric spaces

The models of a collapse are limits of Riemannian manifolds whose lower curvature bound tends to
`0`, so they are handled as metric spaces.  This file has the comparison property of such a space
and what is used of compactness: limits of curves and lines in cocompact spaces.

* `LocalModels.IsSeg`: a constant speed minimising segment.
* `LocalModels.IsNonnegCurved`: segments exist, and the squared distance from any point is, along
  each segment, at least as concave as in the plane.
* `LocalModels.IsGeodConvex`: a set containing every segment between two of its points.
* `LocalModels.exists_tendsto_of_bounded`: pointwise limits of eventually bounded curves.
* `LocalModels.exists_line_of_unbounded`: an unbounded cocompact geodesic space contains a line.
-/

open Filter Metric Set
open scoped Topology

namespace LocalModels

variable {X : Type*} [MetricSpace X]

/-- A minimising segment from `x` to `y`, parametrised by `[0,1]` proportionally to length. -/
def IsSeg (γ : ℝ → X) (x y : X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y

/-- A geodesic space of non-negative curvature in the comparison sense of Alexandrov. -/
structure IsNonnegCurved (X : Type*) [MetricSpace X] : Prop where
  /-- Any two points are joined by a segment. -/
  exists_seg : ∀ x y : X, ∃ γ, IsSeg γ x y
  /-- The comparison with the Euclidean plane. -/
  comparison : ∀ {γ : ℝ → X} {x y : X}, IsSeg γ x y → ∀ p, ∀ t ∈ Icc (0 : ℝ) 1,
    (1 - t) * dist p x ^ 2 + t * dist p y ^ 2 - t * (1 - t) * dist x y ^ 2 ≤ dist p (γ t) ^ 2

/-- A set that contains every segment whose ends it contains. -/
def IsGeodConvex (C : Set X) : Prop :=
  ∀ γ : ℝ → X, ∀ x ∈ C, ∀ y ∈ C, IsSeg γ x y → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C

/-- The distance of a point of a segment from its first end. -/
theorem IsSeg.dist_left {γ : ℝ → X} {x y : X} (h : IsSeg γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (γ t) = t * dist x y := by
  have := h.2.2 0 ⟨le_rfl, zero_le_one⟩ t ht
  rwa [h.1, zero_sub, abs_neg, abs_of_nonneg ht.1] at this

/-- The distance of a point of a segment from its second end. -/
theorem IsSeg.dist_right {γ : ℝ → X} {x y : X} (h : IsSeg γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ t) y = (1 - t) * dist x y := by
  have := h.2.2 t ht 1 ⟨zero_le_one, le_rfl⟩
  rwa [h.2.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at this

/-- A geodesically convex subset of a non-negatively curved space is non-negatively curved. -/
theorem IsNonnegCurved.subtype (hX : IsNonnegCurved X) {C : Set X} (hC : IsGeodConvex C) :
    IsNonnegCurved C where
  exists_seg x y := by
    obtain ⟨γ, hγ⟩ := hX.exists_seg (x : X) y
    classical
    refine ⟨fun t => if ht : t ∈ Icc (0 : ℝ) 1 then ⟨γ t, hC γ x x.2 y y.2 hγ t ht⟩ else x, ?_⟩
    refine ⟨?_, ?_, fun s hs t ht => ?_⟩
    · simp [hγ.1]
    · simp [hγ.2.1]
    · simp only [dif_pos hs, dif_pos ht]
      exact hγ.2.2 s hs t ht
  comparison {γ x y} hγ p t ht := by
    have h : IsSeg (fun s => (γ s : X)) x y :=
      ⟨congrArg _ hγ.1, congrArg _ hγ.2.1, fun s hs u hu => hγ.2.2 s hs u hu⟩
    exact hX.comparison h p t ht

/-- Eventually bounded curves in a proper space have a pointwise limit along an ultrafilter. -/
theorem exists_tendsto_of_bounded [ProperSpace X] {ι : Type*} (U : Ultrafilter ι)
    (f : ι → ℝ → X) (o : X) (h : ∀ t : ℝ, ∃ B, ∀ᶠ i in (U : Filter ι), dist (f i t) o ≤ B) :
    ∃ g : ℝ → X, ∀ t, Tendsto (fun i => f i t) (U : Filter ι) (𝓝 (g t)) := by
  have : ∀ t, ∃ p, Tendsto (fun i => f i t) (U : Filter ι) (𝓝 p) := fun t => by
    obtain ⟨B, hB⟩ := h t
    obtain ⟨p, -, hp⟩ := (isCompact_closedBall o B).ultrafilter_le_nhds
      (U.map fun i => f i t) (le_principal_iff.2 hB)
    exact ⟨p, hp⟩
  choose g hg using this
  exact ⟨g, hg⟩

/-- An unbounded proper geodesic space in which every point is within bounded distance of an image
of `o` under an isometry contains a line. -/
theorem exists_line_of_unbounded [ProperSpace X] (hseg : ∀ x y : X, ∃ γ, IsSeg γ x y) (o : X)
    {R : ℝ} (hR : ∀ x, ∃ f : X ≃ᵢ X, dist (f o) x ≤ R)
    (hunb : ∀ D : ℝ, ∃ x, D < dist o x) : ∃ σ : ℝ → X, Isometry σ := by
  have hc : ∀ n : ℕ, ∃ c : ℝ → X, dist (c 0) o ≤ R ∧
      ∀ s t : ℝ, |s| ≤ n → |t| ≤ n → dist (c s) (c t) = |s - t| := fun n => by
    obtain ⟨x, hx⟩ := hunb (2 * n)
    obtain ⟨γ, hγ⟩ := hseg o x
    obtain ⟨f, hf⟩ := hR (γ (1 / 2))
    have hL : 0 < dist o x := lt_of_le_of_lt (by positivity) hx
    refine ⟨fun t => f.symm (γ (1 / 2 + t / dist o x)), ?_, fun s t hs ht => ?_⟩
    · rw [← f.dist_eq, f.apply_symm_apply, dist_comm]
      simpa using hf
    have mem : ∀ u : ℝ, |u| ≤ n → 1 / 2 + u / dist o x ∈ Icc (0 : ℝ) 1 := fun u hu => by
      have : |u / dist o x| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]; linarith
      constructor <;> linarith [abs_le.1 this]
    simp only [f.symm.dist_eq, hγ.2.2 _ (mem s hs) _ (mem t ht)]
    rw [add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hL, div_mul_cancel₀ _ hL.ne']
  choose c hc0 hcd using hc
  have hU : (hyperfilter ℕ : Filter ℕ) ≤ atTop :=
    Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  obtain ⟨σ, hσ⟩ := exists_tendsto_of_bounded (hyperfilter ℕ) c o fun t => ⟨|t| + R, by
    refine Eventually.filter_mono hU ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |t|] with n hn
    have := dist_triangle (c n t) (c n 0) o
    rw [hcd n t 0 hn (by simp), sub_zero] at this
    linarith [hc0 n]⟩
  refine ⟨σ, Isometry.of_dist_eq fun s t => tendsto_nhds_unique ((hσ s).dist (hσ t)) ?_⟩
  rw [Real.dist_eq]
  refine tendsto_const_nhds.congr' (Eventually.filter_mono hU ?_)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max |s| |t|)] with n hn
  exact (hcd n s t (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn)).symm

end LocalModels
