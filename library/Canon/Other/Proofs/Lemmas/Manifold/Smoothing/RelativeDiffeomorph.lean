import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.RegularOnCompact
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A homeomorphism of three-manifolds made smooth away from a compact set

A homeomorphism of smooth three-manifolds without boundary, the first compact, which is a local
diffeomorphism at each point of a closed set agrees on that set with a diffeomorphism.

## Main results

* `Canon.Smoothing.exists_diffeomorph_eqOn`
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- About every point there is an open embedding of space which is a local diffeomorphism. -/
theorem exists_isOpenEmbedding_apply_zero (x : M) :
    ∃ ι : E3 → M, IsOpenEmbedding ι ∧ IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι ∧ ι 0 = x := by
  set φ := chartAt E3 x
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1 φ.open_target (φ x)
    (φ.map_source (mem_chart_source E3 x))
  let u := OpenPartialHomeomorph.univBall (φ x) r
  have hut : u.target = ball (φ x) r := OpenPartialHomeomorph.univBall_target _ hr
  have hsrc : (u.trans φ.symm).source = univ := by
    ext y
    have : u y ∈ u.target := u.map_source (by simp [u])
    simp [u, OpenPartialHomeomorph.trans_source, hrt (hut ▸ this)]
  refine ⟨u.trans φ.symm, (u.trans φ.symm).isOpenEmbedding hsrc, fun y => ?_, ?_⟩
  · refine ⟨{ toPartialEquiv := (u.trans φ.symm).toPartialEquiv
              open_source := (u.trans φ.symm).open_source
              open_target := (u.trans φ.symm).open_target
              contMDiffOn_toFun := (contMDiffOn_symm_of_mem_maximalAtlas
                (IsManifold.chart_mem_maximalAtlas x)).comp
                OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn fun z hz => hz.2
              contMDiffOn_invFun :=
                OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn.comp
                  ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)).mono
                    fun z hz => hz.1) fun z hz => by rw [mem_preimage, ← hut]; exact hz.2 },
      by rw [hsrc]; exact mem_univ y, fun _ _ => rfl⟩
  · simp [u, OpenPartialHomeomorph.univBall_apply_zero, φ]

variable [T2Space M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A homeomorphism regular on a closed set becomes regular on a ball of a parametrisation as
well after composition with a homeomorphism that fixes the set and is supported in a larger ball
of the parametrisation. -/
theorem exists_regular_union {ι : E3 → M} (hι : IsOpenEmbedding ι)
    (hιd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι) (F : M ≃ₜ N) {P : Set M} (hP : IsClosed P)
    (hPr : P ⊆ regularSet F) {R : ℝ} (hR : R < 1) :
    ∃ (T : M ≃ₜ M) (τ : E3 ≃ₜ E3), (∀ y, 1 ≤ ‖y‖ → τ y = y) ∧ (∀ y, T (ι y) = ι (τ y)) ∧
      (∀ p ∉ ι '' closedBall 0 1, T p = p) ∧ EqOn T id P ∧
      P ∪ ι '' closedBall 0 R ⊆ regularSet (T.trans F) := by
  let e := ((F.isOpenEmbedding.comp hι).toOpenPartialHomeomorph (F ∘ ι)).restrOpen
    (ball 0 1) isOpen_ball
  have hball : closedBall (0 : E3) R ⊆ ball 0 1 := closedBall_subset_ball hR
  have hPc : IsCompact (closedBall (0 : E3) 1 ∩ ι ⁻¹' P) :=
    (isCompact_closedBall _ _).inter_right (hP.preimage hι.continuous)
  obtain ⟨r, hr, hrP⟩ := hPc.exists_cthickening_subset_open (isOpen_regularSet e)
    fun y hy => (hιd y).comp (K := 𝓡 3) (P := N) (hPr hy.2)
  obtain ⟨τ, ⟨D, hD, hDs, hDeq⟩, -, hfix, hreg⟩ := exists_regular_near_rel handleStraightens e
    (C := closedBall 0 R) (isCompact_closedBall _ _) (fun y hy => ⟨mem_univ y, hball hy⟩)
    one_pos hr fun y hy => (closedBall_subset_cthickening hy r).trans hrP
  obtain ⟨T, hTι, hT⟩ := exists_homeomorph_extend hι τ hD fun x hx => hDeq hx
  have hD1 : D ⊆ closedBall 0 1 := fun y hy => ball_subset_closedBall (hDs hy).2
  have key : ∀ y ∈ regularSet (e ∘ τ), ι y ∈ regularSet (T.trans F) := fun y hy =>
    (hιd y).of_comp_right (J := 𝓡 3) (hy.congr_of_eventuallyEq
      (Eventually.of_forall fun z => congrArg F (hTι z)))
  refine ⟨T, τ, fun y hy => hDeq fun h => (mem_ball_zero_iff.1 (hDs h).2).not_ge hy, hTι,
    fun p hp => hT p fun h => hp (image_mono hD1 h), fun p hp => ?_,
    union_subset (fun p hp => ?_) ?_⟩
  · by_cases hpD : p ∈ ι '' D
    · obtain ⟨y, hy, rfl⟩ := hpD
      show T (ι y) = ι y
      rw [hTι, (hfix y ⟨hD1 hy, hp⟩).1]
    · exact hT p hpD
  · by_cases hpD : p ∈ ι '' D
    · obtain ⟨y, hy, rfl⟩ := hpD
      exact key y (hfix y ⟨hD1 hy, hp⟩).2
    · exact mem_regularSet_of_eqOn (hD.image hι.continuous).isClosed
        (fun z hz => congrArg F (hT z hz)) (hPr hp) hpD
  · rintro _ ⟨y, hy, rfl⟩
    exact key y (hreg hy)

/-- A homeomorphism of smooth three-manifolds, the first compact, which is a local diffeomorphism
at each point of a closed set agrees on that set with a diffeomorphism. -/
theorem exists_diffeomorph_eqOn [CompactSpace M] (F : M ≃ₜ N) {P : Set M} (hP : IsClosed P)
    (hPr : P ⊆ regularSet F) : ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, EqOn Φ F P := by
  classical
  choose ι hι hιd hι0 using fun x : M => exists_isOpenEmbedding_apply_zero x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => ι x '' ball 0 (1 / 2))
    (fun x => (hι x).isOpenMap _ isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, 0, mem_ball_self (by norm_num), hι0 x⟩
  have key : ∀ t : Finset M, ∃ G : M ≃ₜ N, EqOn G F P ∧
      P ∪ ⋃ x ∈ t, ι x '' closedBall 0 (1 / 2) ⊆ regularSet G := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨F, fun _ _ => rfl, by simpa using hPr⟩
    | @insert a t _ ih =>
      obtain ⟨G, hGF, hG⟩ := ih
      obtain ⟨T, -, -, -, -, hT, hG'⟩ := exists_regular_union (hι a) (hιd a) G
        (hP.union (t.finite_toSet.isClosed_biUnion fun x _ =>
          ((isCompact_closedBall _ _).image (hι x).continuous).isClosed)) hG
        (show (1 / 2 : ℝ) < 1 by norm_num)
      refine ⟨T.trans G, fun p hp => (congrArg G (hT (.inl hp))).trans (hGF hp), ?_⟩
      rw [Finset.set_biUnion_insert, union_comm (ι a '' _), ← union_assoc]
      exact hG'
  obtain ⟨G, hGF, hG⟩ := key t
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ G := fun p => by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_iUnion₂.1 (ht (mem_univ p))
    exact hG (.inr (mem_iUnion₂.2 ⟨x, hx, y, ball_subset_closedBall hy, rfl⟩))
  exact ⟨hloc.diffeomorphOfBijective G.bijective, hGF⟩

end Canon.Smoothing

end
