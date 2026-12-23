/-
Tests for double covers of the 4-ball branched along surfaces.
-/
import Canon.Manifold.BranchedDoubleCoverBall
import Canon.Manifold.BranchedDoubleCoverBall.Witnesses.FlatDisc
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg

/-!
# Tests for `Manifold.IsBranchedDoubleCoverOfBall`

* **The model**: in complex notation the model map squares the normal coordinate.
* **The flat disc**: `(w, z) ↦ (√(1 + |z|²) w, z²)` makes the ball the double cover of the ball
  branched along the flat disc `z = 0`, with the standard orientation and with no other.
* **The branch set**: it lies in the ball; over it the fibres are single points and over the rest
  of the ball they are pairs, so the map determines it.
* **Degree**: no injective map is a branched double cover; in particular the inclusion of the
  ball is none, whatever the branch set.
-/

namespace Manifold

open scoped Manifold ContDiff Topology
open Set Metric

namespace BranchedDoubleCoverBallTest

/-- The model map squares the complex coordinate transverse to the plane. -/
theorem normalSquare_complex (a b : ℝ) (z : ℂ) :
    IsBranchedDoubleCoverOfBall.normalSquare !₂[a, b, z.re, z.im] =
      !₂[a, b, (z ^ 2).re, (z ^ 2).im] := by
  refine FlatDiscCover.ext_four ?_ ?_ ?_ ?_ <;>
    simp [IsBranchedDoubleCoverOfBall.normalSquare, pow_two]
  ring

/-- The ball is the double cover of the ball branched along the flat disc. -/
theorem flatDisc : IsBranchedDoubleCoverOfBall (ClosedBall.orientation 4) FlatDiscCover.cover
    FlatDiscCover.disc :=
  ⟨inferInstance, inferInstance, FlatDiscCover.contMDiff_cover, FlatDiscCover.range_cover,
    FlatDiscCover.preimage_sphere, FlatDiscCover.isEvenlyCovered, FlatDiscCover.preservesAt,
    FlatDiscCover.exists_charts⟩

/-- The cover of the flat disc takes the value `(0, 0, 1/4, 0)` at two points. -/
theorem flatDisc_values :
    FlatDiscCover.proj !₂[0, 0, 1 / 2, 0] = !₂[0, 0, 1 / 4, 0] ∧
      FlatDiscCover.proj !₂[0, 0, -(1 / 2), 0] = !₂[0, 0, 1 / 4, 0] := by
  constructor <;> refine FlatDiscCover.ext_four ?_ ?_ ?_ ?_ <;>
    simp [FlatDiscCover.proj] <;> norm_num

/-- Some oriented manifold with boundary is the double cover of the ball branched along the flat
disc; it is oriented like `ℝ⁴` at a point over `(0, 0, 1/4, 0)`. -/
theorem exists_flatDisc :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 4) M)
      (_ : IsManifold (𝓡∂ 4) 1 M) (o : Orientation (𝓡∂ 4) M)
      (π : M → EuclideanSpace ℝ (Fin 4)),
      IsBranchedDoubleCoverOfBall o π {y | ‖y‖ ≤ 1 ∧ y 2 = 0 ∧ y 3 = 0} ∧
        ∃ q, π q = !₂[0, 0, 1 / 4, 0] ∧ o.PreservesAt (Orientation.euclidean 4) π q := by
  have hn : ‖(!₂[0, 0, 1 / 2, 0] : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]
    simp [Fin.sum_univ_four]
    norm_num
  exact ⟨ClosedBall 4, inferInstance, inferInstance, inferInstance, ClosedBall.orientation 4,
    FlatDiscCover.cover, flatDisc, ClosedBall.mk _ hn, flatDisc_values.1,
    FlatDiscCover.preservesAt _ fun hd => by
      have h2 := ((FlatDiscCover.proj_two_three_eq_zero_iff _).1 hd.2).1
      simp at h2⟩

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) 1 M] {o : Orientation (𝓡∂ 4) M} {π : M → EuclideanSpace ℝ (Fin 4)}
  {F F' : Set (EuclideanSpace ℝ (Fin 4))} {x : EuclideanSpace ℝ (Fin 4)}

/-- The branch set lies in the ball. -/
theorem subset_closedBall (h : IsBranchedDoubleCoverOfBall o π F) : F ⊆ closedBall 0 1 := by
  intro x hx
  obtain ⟨φ, -, hxs, hball, hF, -⟩ := h.2.2.2.2.2.2.2 x hx
  have h0 : φ x ∈ φ.target ∩ {y | 0 ≤ y 0} :=
    ⟨φ.map_source hxs, (hF.subset ⟨x, ⟨hxs, hx⟩, rfl⟩).2.1⟩
  rw [← hball] at h0
  obtain ⟨v, ⟨hvs, hv⟩, hvx⟩ := h0
  exact φ.injOn hvs hxs hvx ▸ hv

/-- Over a point of the branch set there is a single point. -/
theorem existsUnique_of_mem (h : IsBranchedDoubleCoverOfBall o π F) (hx : x ∈ F) :
    ∃! q, π q = x := by
  obtain ⟨q₀, hq₀⟩ : x ∈ range π := h.2.2.2.1.symm ▸ subset_closedBall h hx
  obtain ⟨φ, -, hxs, -, hF, e, -, hes, -, heq⟩ := h.2.2.2.2.2.2.2 x hx
  obtain ⟨-, h2, h3⟩ := (hF.subset ⟨x, ⟨hxs, hx⟩, rfl⟩).2
  have hsrc : ∀ q, π q = x → q ∈ e.source := fun q hq => by
    rw [hes, mem_preimage, hq]
    exact hxs
  have key : ∀ q, π q = x → e.extend (𝓡∂ 4) q = φ x := fun q hq => by
    have hk := heq q (hsrc q hq)
    rw [hq] at hk
    generalize e.extend (𝓡∂ 4) q = w at hk
    rw [hk] at h2 h3
    simp [IsBranchedDoubleCoverOfBall.normalSquare] at h2 h3
    have hw2 : w 2 = 0 := by rcases h3 with h | h <;> nlinarith
    have hw3 : w 3 = 0 := by rcases h3 with h | h <;> nlinarith
    rw [hk]
    refine FlatDiscCover.ext_four ?_ ?_ ?_ ?_ <;>
      simp [IsBranchedDoubleCoverOfBall.normalSquare, hw2, hw3]
  refine ⟨q₀, hq₀, fun q hq => (e.extend (𝓡∂ 4)).injOn ?_ ?_ ((key q hq).trans (key q₀ hq₀).symm)⟩
  · rw [OpenPartialHomeomorph.extend_source]
    exact hsrc q hq
  · rw [OpenPartialHomeomorph.extend_source]
    exact hsrc q₀ hq₀

/-- Over a point of the ball off the branch set there are exactly two points. -/
theorem exists_pair_of_notMem (h : IsBranchedDoubleCoverOfBall o π F)
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) (hxF : x ∉ F) :
    ∃ p q, p ≠ q ∧ π p = x ∧ π q = x ∧ ∀ r, π r = x → r = p ∨ r = q := by
  let g := (h.2.2.2.2.2.1 ⟨x, hx⟩ hxF).fiberHomeomorph
  refine ⟨(g 0).1.1, (g 1).1.1, fun hpq => ?_, congrArg Subtype.val (g 0).2,
    congrArg Subtype.val (g 1).2, fun r hr => ?_⟩
  · exact zero_ne_one (g.injective (Subtype.ext (Subtype.ext hpq)))
  · obtain ⟨i, hi⟩ := g.surjective ⟨⟨r, by rw [mem_preimage, hr]; exact hx⟩, Subtype.ext hr⟩
    have hr' : r = (g i).1.1 := (congrArg (fun t => t.1.1) hi).symm
    fin_cases i
    · exact Or.inl hr'
    · exact Or.inr hr'

/-- The branch set consists of the points of the ball with a single point over them. -/
theorem mem_iff_existsUnique (h : IsBranchedDoubleCoverOfBall o π F) :
    x ∈ F ↔ ∃! q, π q = x := by
  refine ⟨existsUnique_of_mem h, fun hu => by_contra fun hxF => ?_⟩
  obtain ⟨q₀, hq₀, hu⟩ := hu
  obtain ⟨p, q, hpq, hp, hq, -⟩ := exists_pair_of_notMem h (h.2.2.2.1.subset ⟨q₀, hq₀⟩) hxF
  exact hpq ((hu p hp).trans (hu q hq).symm)

/-- The map determines the branch set. -/
theorem branchSet_unique (h : IsBranchedDoubleCoverOfBall o π F)
    (h' : IsBranchedDoubleCoverOfBall o π F') : F = F' :=
  Set.ext fun _ => (mem_iff_existsUnique h).trans (mem_iff_existsUnique h').symm

/-- No injective map is a branched double cover. -/
theorem not_of_injective (hπ : Function.Injective π) : ¬ IsBranchedDoubleCoverOfBall o π F := by
  intro h
  have hball : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊆ F := fun y hy => by
    by_contra hyF
    obtain ⟨p, q, hpq, hp, hq, -⟩ := exists_pair_of_notMem h hy hyF
    exact hpq (hπ (hp.trans hq.symm))
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ F := hball (mem_closedBall_self zero_le_one)
  obtain ⟨φ, -, hxs, hφb, hF, -⟩ := h.2.2.2.2.2.2.2 0 h0
  have hy := hF.subset ⟨0, ⟨hxs, h0⟩, rfl⟩
  have hc : Continuous fun t : ℝ => φ 0 + t • EuclideanSpace.single 2 (1 : ℝ) := by fun_prop
  obtain ⟨t, ht, ht0⟩ := ((hc.continuousAt (x := 0)).eventually
    (φ.open_target.mem_nhds (by simpa using hy.1))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin |>.exists
  have hw : φ 0 + t • EuclideanSpace.single 2 (1 : ℝ) ∈ φ.target ∩ {y | 0 ≤ y 0} :=
    ⟨ht, by simpa using hy.2.1⟩
  rw [← hφb] at hw
  obtain ⟨v, ⟨hvs, hv⟩, hvw⟩ := hw
  have h2 := (hF.subset ⟨v, ⟨hvs, hball hv⟩, hvw⟩).2.2.1
  simp [hy.2.2.1] at h2
  exact (ne_of_gt ht0) h2

end General

/-- The inclusion of the ball is not a branched double cover, whatever the branch set. -/
theorem not_val (F : Set (EuclideanSpace ℝ (Fin 4))) :
    ¬ IsBranchedDoubleCoverOfBall (ClosedBall.orientation 4)
      (ClosedBall.val : ClosedBall 4 → EuclideanSpace ℝ (Fin 4)) F :=
  not_of_injective fun _ _ h => ClosedBall.ext h

/-- With the reversed orientation the ball is not the double cover branched along the disc. -/
theorem not_flatDisc_neg :
    ¬ IsBranchedDoubleCoverOfBall (-ClosedBall.orientation 4) FlatDiscCover.cover
      FlatDiscCover.disc := by
  intro h
  let q : ClosedBall 4 := ClosedBall.mk !₂[0, 0, 1 / 2, 0]
    (by rw [EuclideanSpace.norm_eq, Real.sqrt_le_one]; simp [Fin.sum_univ_four]; norm_num)
  have hq : FlatDiscCover.cover q ∉ FlatDiscCover.disc := fun hd => by
    have h2 := ((FlatDiscCover.proj_two_three_eq_zero_iff q.val).1 hd.2).1
    simp [q] at h2
  have h' := h.2.2.2.2.2.2.1 q hq
  exact (FlatDiscCover.preservesAt q hq).not_neg
    (Orientation.preservesAt_neg_neg_iff.1 (by rwa [Orientation.neg_neg]))

end BranchedDoubleCoverBallTest

end Manifold
