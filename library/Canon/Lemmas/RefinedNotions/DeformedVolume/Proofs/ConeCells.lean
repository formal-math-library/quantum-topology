/-
The cells of a cone metric.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.AxisCusps
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.Cells
import Canon.Lemmas.RefinedNotions.DeformedVolume.Proofs.WeightedVolumes
import Canon.Lemmas.RefinedNotions.DeformedVolume.Shells

/-!
# The cells of a cone metric

The universal cover of the smooth part of a compact cone manifold develops to hyperbolic space, so
it is cut into small cells away from the singular set.

## Main results

* `RefinedNotions.isDevelopedSpace_lifted`: **the cover is a developed space**.
-/

noncomputable section

open MeasureTheory Measure Set Metric Topology
open UniformSpace (Completion)
open scoped MatrixGroups

namespace RefinedNotions

open Hyperbolic Hyperbolic.Branched Hyperbolic.Branched.LiftedSpace
open Hyperbolic.UpperHalfSpace (toOther)

variable {N : Type*} [MetricSpace N] {K : Set N} {S : CompleteStructure ↥Kᶜ}
  {h : IsLiftCover (coverMap S)}

/-- The covering group acts on the cover. -/
instance : MulAction S.Γ (LiftedSpace h) :=
  inferInstanceAs (MulAction S.Γ Hyperbolic.UpperHalfSpace)

/-- The covering transformations are isometries. -/
theorem dist_smul_lifted (γ : S.Γ) (p q : LiftedSpace h) : dist (γ • p) (γ • q) = dist p q :=
  (deck (h := h) γ.1.toHomeomorph fun p =>
    congrArg Subtype.val (S.proj_apply_of_mem γ.2 p)).dist_eq p q

/-- A compact set meets finitely many of its translates. -/
theorem finite_smul_mem_of_isCompact {A : Set Hyperbolic.UpperHalfSpace} (hA : IsCompact A) :
    {γ : S.Γ | ∃ p ∈ A, γ • p ∈ A}.Finite := by
  set c := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨r, hr⟩ := hA.isBounded.subset_closedBall c
  refine ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset ?_
  rintro γ ⟨p, hp, hγp⟩
  exact ⟨γ.2, γ.1 p, mem_image_of_mem _ (hr hp), hr hγp⟩

variable [CompactSpace N] (hS : ∀ y ∈ K, ∃ C : AxisChart N K y, MeridianFree C (coverMap S))
include hS

/-- Up to the group the points that are not near the singular set form a compact set. -/
theorem exists_isCompact_lifted {r : ℝ} (hr : 0 < r) : ∃ A : Set (LiftedSpace h), IsCompact A ∧
    ∀ p, r ≤ depth h p → ∃ γ : S.Γ, γ • p ∈ A := by
  have hrange := range_coverMap S
  have hloc : ∀ y : N, ∃ V ∈ 𝓝 y, ∃ A : Set (LiftedSpace h), IsCompact A ∧
      ∀ p, base p ∈ V → r ≤ depth h p → ∃ γ : S.Γ, γ • p ∈ A := fun y => by
    by_cases hy : y ∈ K
    · obtain ⟨C, hC⟩ := hS y hy
      refine ⟨ball y (min (C.radius / 4) r), ball_mem_nhds y
        (lt_min (by linarith [C.radius_pos]) hr), ∅, isCompact_empty, fun p hp hpr => ?_⟩
      obtain ⟨x, hx, hpx⟩ := exists_over_center C hrange hC p (hp.trans_le (min_le_left _ _))
      have h1 := infDist_le_dist_of_mem (x := (p : Completion (LiftedSpace h)))
        ((mem_singularSet_iff hrange).2 (hx ▸ hy))
      exact absurd (hpr.trans (h1.trans hpx)) (hp.trans_le (min_le_right _ _)).not_ge
    · obtain ⟨p₀, rfl⟩ : y ∈ range (coverMap S) := hrange ▸ hy
      refine ⟨coverMap S '' ball p₀ 1, ?_, (closedBall p₀ 1 : Set Hyperbolic.UpperHalfSpace),
        isCompact_closedBall p₀ 1, ?_⟩
      · rw [← h.isCoveringMapOn.isLocalHomeomorphOn.map_nhds_eq (x := p₀) (mem_range_self p₀)]
        exact Filter.image_mem_map (ball_mem_nhds p₀ one_pos)
      · rintro p ⟨q, hq, hqp⟩ -
        obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 (Subtype.ext hqp).symm
        have h1 : γ p ∈ (ball p₀ 1 : Set Hyperbolic.UpperHalfSpace) := hγp.symm ▸ hq
        exact ⟨⟨γ, hγ⟩, (le_of_lt h1 : dist (γ p) p₀ ≤ 1)⟩
  choose V hV A hA hVA using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover V fun y _ => hV y
  refine ⟨⋃ y ∈ t, A y, t.isCompact_biUnion fun y _ => hA y, fun p hp => ?_⟩
  obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (ht (mem_univ (base p)))
  exact (hVA y p hpy hp).imp fun γ hγ => mem_biUnion hy hγ

/-- **The universal cover of the smooth part of a cone metric is a developed space.** -/
theorem isDevelopedSpace_lifted (hne : K.Nonempty)
    {dev : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace}
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U,
      dist (dev q) (dev q') = dist (coverMap S q) (coverMap S q'))
    (hhol : ∀ γ : S.Γ, ∃ A : SL(2, ℂ), ∀ p, dev (γ.1 p) = moebius A (dev p)) :
    IsDevelopedSpace S.Γ (fun p : LiftedSpace h => toOther (dev p)) (depth h) := by
  have hrange := range_coverMap S
  have hX := isHypBall_completion (h := h) hrange hS
  have hD := isDeveloping_extension (h := h) hdev
  have hsing : (singularSet h).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨C, hC⟩ := hS y hy
    obtain ⟨v, hv, -⟩ := Metric.mem_closure_iff.1 (mem_closure_punctured
      (mem_ball_self (x := InfiniteCone.axisPt 0) (ε := C.radius / 4) (by linarith [C.radius_pos])))
        1 one_pos
    have hv' : v ∈ InfiniteCone.punctured C.radius :=
      ⟨ball_subset_ball (by linarith [C.radius_pos]) hv.1, hv.2⟩
    have h1 := C.image_fold_punctured.subset (mem_image_of_mem _ hv')
    obtain ⟨q, hq⟩ : C.fold v ∈ range (coverMap S) := hrange ▸ h1.2
    obtain ⟨x, hx, -⟩ := exists_over_center (h := h) C hrange hC q (by
      show dist (coverMap S q) y < _
      rw [hq, C.dist_fold_center hv'.1]
      exact hv.1)
    exact ⟨x, (mem_singularSet_iff hrange).2 (hx ▸ hy)⟩
  have hclosed : IsClosed (singularSet h) := isOpen_range_coe.isClosed_compl
  have hfree : ∀ p : LiftedSpace h, ∀ y ∈ singularSet h,
      depth h p ≤ dist (p : Completion (LiftedSpace h)) y := fun p y hy => infDist_le_dist_of_mem hy
  have hpos : ∀ p : LiftedSpace h, 0 < depth h p := fun p =>
    (hclosed.notMem_iff_infDist_pos hsing).1 fun hp => hp (mem_range_self p)
  refine ⟨?_, dist_smul_lifted, fun γ p hp => Subtype.ext (S.free _ γ.2 p hp), fun A hA => ?_,
    fun r hr => exists_isCompact_lifted hS hr, hpos, fun γ p => ?_, fun p q => ?_,
    fun p a ha b hb => ?_, fun p => ?_, fun γ => ?_⟩
  · exact countable_of_finite_closedBall (E := Hyperbolic.UpperHalfSpace) fun c r =>
      ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
        fun g hg => ⟨g.2, hg⟩
  · exact finite_smul_mem_of_isCompact hA
  · exact (congrArg (infDist · _) (deckAction_coverPoint γ p)).symm.trans
      (infDist_deckAction hrange (coverDeck γ) _)
  · have h1 := infDist_le_infDist_add_dist (x := (p : Completion (LiftedSpace h))) (y := q)
      (s := singularSet h)
    rwa [Completion.dist_eq] at h1
  · have h1 := hD.dist_map_of_ball hX (hfree p) (p := a) (q := b)
      (by rwa [mem_ball, Completion.dist_eq]) (by rwa [mem_ball, Completion.dist_eq])
    rw [extend_coe hdev, extend_coe hdev, Completion.dist_eq] at h1
    exact (toOther.dist_eq _ _).trans h1
  · have h1 := hD.image_ball hX (hfree p) (hpos p)
    rw [extend_coe hdev] at h1
    rw [← toOther.image_ball, ← h1, ← image_comp]
    ext q
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, by rwa [mem_ball, Completion.dist_eq],
        congrArg toOther (extend_coe hdev a)⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, rfl⟩ := notMem_compl_iff.1 fun hxs => (hfree p x hxs).not_gt (mem_ball'.1 hx)
      exact ⟨a, by rwa [mem_ball, Completion.dist_eq] at hx,
        (congrArg toOther (extend_coe hdev a)).symm⟩
  · obtain ⟨A, hA⟩ := hhol γ
    exact ⟨A, fun p => (congrArg toOther (hA p)).trans (toOther_moebius A _)⟩

end RefinedNotions
