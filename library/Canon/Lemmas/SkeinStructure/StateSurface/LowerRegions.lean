/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.SkeinStructure.StateSurface.CutRegions
import Canon.Lemmas.SkeinStructure.StateSurface.FlatDiscComplement
import Canon.Lemmas.SkeinStructure.StateSurface.UpperRegion

/-!
# The regions below a state surface

Below the projection plane an all-`A` state surface consists of the interiors of its discs and of
the lower halves of its bands.  The lower halves of the bands are slits and do not separate, each
disc has two sides, and each region is simply connected.

## Main results

* `SkeinStructure.StateSurface.LowerSystem.isSimplyConnected_connectedComponentIn`
* `SkeinStructure.StateSurface.LowerSystem.exists_sides`: two points lie in one region exactly
  when they are on the same side of every disc.
* `SkeinStructure.StateSurface.LowerSystem.exists_planeSides`: near the plane a disc has its
  two sides next to different parts of the plane off its rim.
* `SkeinStructure.StateSurface.exists_lowerSystem`: the system of a state surface.
-/

open Set Topology Metric
open scoped Manifold

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

/-- The interior of a flat disc inside an open set has an open collar in that set, if the closed
disc is the middle of a chart of space. -/
theorem exists_discCollar {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)} (he : IsOpenEmbedding e)
    (hin : ∀ z ∈ ball (0 : ℂ) 1, e (z, 0) ∈ U) :
    ∃ W : ball (0 : ℂ) 1 × ℝ → EuclideanSpace ℝ (Fin 3),
      IsOpenEmbedding W ∧ range W ⊆ U ∧ ∀ z, W (z, 0) = e (z, 0) := by
  set O := e ⁻¹' U ∩ ball 0 1 ×ˢ univ with hO
  have hOo : IsOpen O := (hU.preimage he.continuous).inter (isOpen_ball.prod isOpen_univ)
  have hne : Oᶜ.Nonempty := ⟨(2, 0), fun h => by
    have := mem_ball.1 h.2.1
    norm_num at this⟩
  set δ : ℂ → ℝ := fun z => infDist (z, (0 : ℝ)) Oᶜ / 2 with hδ
  have hδc : Continuous δ := ((continuous_infDist_pt _).comp (by fun_prop)).div_const 2
  have hδpos : ∀ z ∈ ball (0 : ℂ) 1, 0 < δ z := fun z hz =>
    half_pos ((hOo.isClosed_compl.notMem_iff_infDist_pos hne).1 fun h => h ⟨hin z hz, hz, trivial⟩)
  let g : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, δ p.1 * (p.2 / (1 + |p.2|)))
  have hgc : Continuous g := continuous_fst.prodMk ((hδc.comp continuous_fst).mul
    (continuous_snd.div (by fun_prop) fun p => by positivity))
  have hgO : ∀ p ∈ ball (0 : ℂ) 1 ×ˢ (univ : Set ℝ), g p ∈ O := by
    intro p hp
    by_contra hb
    have hd := hδpos _ hp.1
    have h1 := infDist_le_dist_of_mem (x := ((p.1, 0) : ℂ × ℝ)) (show g p ∈ Oᶜ from hb)
    have h2 : dist ((p.1, 0) : ℂ × ℝ) (g p) ≤ δ p.1 := by
      simp only [g, Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg, abs_mul,
        abs_of_pos hd, abs_div]
      refine max_le hd.le (mul_le_of_le_one_right hd.le ?_)
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 + |p.2|), div_le_one (by positivity)]
      linarith
    simp only [hδ] at hd h2
    linarith
  have hginj : InjOn g (ball 0 1 ×ˢ univ) := by
    rintro ⟨z, t⟩ hp ⟨z', t'⟩ - hpq
    simp only [g, Prod.mk.injEq] at hpq
    obtain ⟨rfl, ht⟩ := hpq
    have ht' := mul_left_cancel₀ (hδpos _ hp.1).ne' ht
    rw [div_eq_div_iff (by positivity) (by positivity)] at ht'
    simp only [Prod.mk.injEq, true_and]
    rcases le_total 0 t with h1 | h1 <;> rcases le_total 0 t' with h2 | h2 <;>
      first
      | rw [abs_of_nonneg h1, abs_of_nonneg h2] at ht'
      | rw [abs_of_nonneg h1, abs_of_nonpos h2] at ht'
      | rw [abs_of_nonpos h1, abs_of_nonneg h2] at ht'
      | rw [abs_of_nonpos h1, abs_of_nonpos h2] at ht'
    all_goals nlinarith
  have hbu : IsOpen (ball (0 : ℂ) 1 ×ˢ (univ : Set ℝ)) := isOpen_ball.prod isOpen_univ
  have hinj : InjOn (e ∘ g) (ball 0 1 ×ˢ univ) := fun p hp q hq h => hginj hp hq (he.injective h)
  refine ⟨fun p => e (g (p.1, p.2)), .of_continuous_injective_isOpenMap
    (he.continuous.comp (hgc.comp (by fun_prop))) ?_ ?_, ?_, fun z => by simp [g]⟩
  · rintro ⟨z, t⟩ ⟨z', t'⟩ h
    have h' := hinj (⟨z.2, trivial⟩ : ((z : ℂ), t) ∈ ball (0 : ℂ) 1 ×ˢ univ) ⟨z'.2, trivial⟩ h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext (Subtype.ext h'.1) h'.2
  · intro V hV
    have hval : IsOpenEmbedding fun p : ball (0 : ℂ) 1 × ℝ => ((p.1 : ℂ), p.2) :=
      isOpen_ball.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
    have := Brouwer.isOpen_image_of_injOn_of_finrank_eq
      (E := ℂ × ℝ) (F := EuclideanSpace ℝ (Fin 3)) (by simp) (hval.isOpenMap V hV)
      (he.continuous.comp hgc).continuousOn
      (hinj.mono (image_subset_iff.2 fun p _ => show ((p.1 : ℂ), p.2) ∈ ball (0 : ℂ) 1 ×ˢ univ
        from ⟨p.1.2, trivial⟩))
    rwa [image_image] at this
  · rintro _ ⟨p, rfl⟩
    exact (hgO _ ⟨p.1.2, trivial⟩).1

/-- An inclusion of an open set carries components to components. -/
theorem image_connectedComponentIn_preimage_val {M : Type*} [TopologicalSpace M] {X S : Set M}
    (hS : S ⊆ X) {p : X} (hp : (p : M) ∈ S) :
    Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' S) p = connectedComponentIn S p := by
  refine Subset.antisymm
    ((continuous_subtype_val.continuousOn.image_connectedComponentIn_subset hp).trans
    (connectedComponentIn_mono _ (image_preimage_subset _ _))) fun q hq => ?_
  have hqS := connectedComponentIn_subset _ _ hq
  refine ⟨⟨q, hS hqS⟩, ?_, rfl⟩
  have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn S p : Set X) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 ((connectedComponentIn_subset _ _).trans hS)]
    exact isPreconnected_connectedComponentIn
  exact hpre.subset_connectedComponentIn (mem_connectedComponentIn hp)
    (preimage_mono (connectedComponentIn_subset _ _)) hq

/-- Boxes over the plane and flat discs below it, meeting the bands of the boxes in the plane
only: what an all-`A` state surface is made of below the projection plane. -/
structure LowerSystem (ι : Type*) (m : ℕ) where
  /-- The charts of the boxes. -/
  φ : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)
  /-- The heights of the upper edges of the bands. -/
  a : ι → ℝ → ℝ
  /-- The heights of the lower edges of the bands. -/
  b : ι → ℝ → ℝ
  /-- The discs. -/
  Δ : Fin m → closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)
  /-- The boxes are boxes. -/
  box : ∀ x, IsFinBox (φ x) (a x) (b x)
  /-- The boxes are disjoint. -/
  disjoint_box : Pairwise fun x y => Disjoint (φ x '' square) (φ y '' square)
  /-- The discs are embedded. -/
  isEmbedding : ∀ j, IsEmbedding (Δ j)
  /-- Each disc is the middle of a chart of space. -/
  flat : ∀ j, ∃ e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding e ∧
    ∀ z : closedBall (0 : ℂ) 1, e ((z : ℂ), 0) = Δ j z
  /-- The discs are disjoint. -/
  disjoint_disc : Pairwise fun j k => Disjoint (range (Δ j)) (range (Δ k))
  /-- Each disc lies below the plane and meets it in its rim only. -/
  rim : ∀ j z, Δ j z 2 ≤ 0 ∧ (Δ j z 2 = 0 ↔ ‖(z : ℂ)‖ = 1)
  /-- The discs meet the bands in the plane only. -/
  meet : ∀ j x, range (Δ j) ∩ band (φ x) (a x) (b x) ⊆ {p | p 2 = 0}

namespace LowerSystem

variable {ι : Type*} {m : ℕ} (S : LowerSystem ι m)

/-- The surface of a system: the discs and the bands. -/
def surface : Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋃ j, range (S.Δ j)) ∪ ⋃ x, band (S.φ x) (S.a x) (S.b x)

/-- **The walls below the surface.**  Below the plane, off the bands, the space is simply connected
and the interiors of the discs are closed walls with disjoint collars; what they leave is the
complement of the surface. -/
theorem exists_walls [Finite ι] :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 3))) (W : Fin m → ball (0 : ℂ) 1 × ℝ → X),
      IsOpen X ∧ IsSimplyConnected X ∧ X ⊆ {p | p 2 < 0} ∧
      (∀ j, IsOpenEmbedding (W j)) ∧
      (Pairwise fun j k => Disjoint (range (W j)) (range (W k))) ∧
      (∀ j, IsClosed (range fun z => W j (z, 0))) ∧
      (∀ j z, (W j (z, 0) : EuclideanSpace ℝ (Fin 3)) = S.Δ j ⟨z, ball_subset_closedBall z.2⟩) ∧
      {p | p 2 < 0} \ S.surface =
        Subtype.val '' (⋃ j ∈ (univ : Set (Fin m)), range fun z => W j (z, 0))ᶜ := by
  obtain ⟨φ, a, b, Δ, hfin, hdis, hemb, hflat, hΔd, hlow, hmeet⟩ := S
  set X : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | p 2 < 0} \ ⋃ x : ι, band (φ x) (a x) (b x) with hX
  have hXo : IsOpen X := (isOpen_lt (by fun_prop) continuous_const).sdiff
    (isClosed_iUnion_of_finite fun x => (hfin x).isCompact_band.isClosed)
  have hXs : IsSimplyConnected X := isSimplyConnected_neg_diff_bands hfin hdis
  have hne : ∀ j, (range (Δ j)).Nonempty := fun j => range_nonempty_iff_nonempty.2
    ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  have hcomp : ∀ j, IsCompact (range (Δ j)) := fun j => isCompact_range (hemb j).continuous
  set V : Fin m → Set (EuclideanSpace ℝ (Fin 3)) := fun j =>
    ⋂ k, {p | k ≠ j → infDist p (range (Δ j)) < infDist p (range (Δ k))} with hV
  have hVo : ∀ j, IsOpen (V j) := fun j => isOpen_iInter_of_finite fun k => by
    by_cases hk : k = j
    · simp [hk]
    · simp only [hk, ne_eq, not_false_eq_true, forall_const]
      exact isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)
  have hVd : Pairwise fun j k => Disjoint (V j) (V k) := fun j k hjk => disjoint_left.2
    fun p hpj hpk => (lt_asymm (mem_iInter.1 hpj k hjk.symm)) (mem_iInter.1 hpk j hjk)
  have hΔX : ∀ j (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 → Δ j z ∈ X := by
    intro j z hz
    have hneg : Δ j z 2 < 0 :=
      lt_of_le_of_ne (hlow j z).1 fun h => hz.ne ((hlow j z).2.1 h)
    refine ⟨hneg, fun hb => ?_⟩
    simp only [mem_iUnion] at hb
    obtain ⟨x, hx⟩ := hb
    exact hneg.ne (hmeet j x ⟨mem_range_self z, hx⟩)
  have hflat' := hflat
  choose e he heΔ using hflat'
  have hWex : ∀ j, ∃ W : ball (0 : ℂ) 1 × ℝ → EuclideanSpace ℝ (Fin 3),
      IsOpenEmbedding W ∧ range W ⊆ X ∩ V j ∧ ∀ z, W (z, 0) = e j (z, 0) := fun j => by
    refine exists_discCollar (hXo.inter (hVo j)) (he j) fun z hz => ?_
    rw [heΔ j ⟨z, ball_subset_closedBall hz⟩]
    refine ⟨hΔX j _ (mem_ball_zero_iff.1 hz), mem_iInter.2 fun k hk => ?_⟩
    rw [infDist_zero_of_mem (mem_range_self _)]
    exact ((hcomp k).isClosed.notMem_iff_infDist_pos (hne k)).1
      (disjoint_left.1 (hΔd hk.symm) (mem_range_self _))
  choose W hW hWsub hW0 using hWex
  let W' : Fin m → ball (0 : ℂ) 1 × ℝ → X := fun j p => ⟨W j p, (hWsub j ⟨p, rfl⟩).1⟩
  have hW'0 : ∀ j z, (W' j (z, 0) : EuclideanSpace ℝ (Fin 3)) =
      Δ j ⟨z, ball_subset_closedBall z.2⟩ := fun j z =>
    (hW0 j z).trans (heΔ j ⟨z, ball_subset_closedBall z.2⟩)
  have hmid : ∀ j, (range fun z => W' j (z, 0)) = Subtype.val ⁻¹' range (Δ j) := by
    intro j
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, (hW'0 j z).symm⟩
    · rintro ⟨z, hz⟩
      have hz1 : ‖(z : ℂ)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h => by
        have := (hlow j z).2.2 h
        rw [hz] at this
        exact (ne_of_lt p.2.1) this
      exact ⟨⟨z, mem_ball_zero_iff.2 hz1⟩, Subtype.ext ((hW'0 j _).trans hz)⟩
  refine ⟨X, W', hXo, hXs, sdiff_subset, fun j => ?_, fun j k hjk => ?_, fun j => ?_, hW'0, ?_⟩
  · exact IsOpenEmbedding.of_comp _ (hXo.isOpenEmbedding_subtypeVal) (hW j)
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have hq' := congrArg Subtype.val hq
    exact disjoint_left.1 (hVd hjk) (hWsub j ⟨p, rfl⟩).2 (hWsub k ⟨q, hq'⟩).2
  · rw [hmid]
    exact (hcomp j).isClosed.preimage continuous_subtype_val
  · ext p
    simp only [hmid, mem_univ, iUnion_true, mem_image, mem_compl_iff, mem_iUnion, mem_preimage,
      not_exists]
    constructor
    · rintro ⟨hp, hpF⟩
      refine ⟨⟨p, hp, fun hb => hpF (Or.inr ?_)⟩, fun j hj => hpF (Or.inl ?_), rfl⟩
      · simpa using hb
      · exact mem_iUnion.2 ⟨j, hj⟩
    · rintro ⟨⟨q, hq, hqb⟩, hqΔ, rfl⟩
      refine ⟨hq, ?_⟩
      simp only [LowerSystem.surface]
      rintro (h | h)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact hqΔ j hj
      · exact hqb (by simpa using h)

/-- **The lower regions are simply connected.** -/
theorem isSimplyConnected_connectedComponentIn [Finite ι] {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ {q | q 2 < 0} \ S.surface) :
    IsSimplyConnected (_root_.connectedComponentIn ({q | q 2 < 0} \ S.surface) p) := by
  obtain ⟨X, W, hXo, hXs, -, hW, hWd, hWc, -, heq⟩ := S.exists_walls
  rw [heq] at hp ⊢
  obtain ⟨q, hq, rfl⟩ := hp
  have := hXs.simplyConnectedSpace
  have := hXo.locallyPathConnectedSpace
  have : SimplyConnectedSpace (ball (0 : ℂ) 1) :=
    @SimplyConnectedSpace.ofContractible _ _
      ((convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩)
  set U : Set X := (⋃ j ∈ (univ : Set (Fin m)), range fun z => W j (z, 0))ᶜ with hU
  have h := image_connectedComponentIn_preimage_val (S := Subtype.val '' U)
    (p := q) (by rintro _ ⟨r, -, rfl⟩; exact r.2) (mem_image_of_mem _ hq)
  rw [preimage_image_eq _ Subtype.val_injective] at h
  rw [← h, IsEmbedding.subtypeVal.isSimplyConnected_image]
  exact isSimplyConnected_connectedComponentIn_compl_walls hW hWd hWc hq

/-- **The discs below the plane have two sides.**  For each disc there is a function with values
`±1` which is locally constant on the open lower half space off the disc, and two points off the
surface lie in one lower region exactly when they have the same values for all the discs. -/
theorem exists_sides [Finite ι] :
    ∃ f : Fin m → EuclideanSpace ℝ (Fin 3) → ℤˣ,
      (∀ j, ∀ p ∈ {q | q 2 < 0} \ range (S.Δ j), ∀ᶠ q in 𝓝 p, f j q = f j p) ∧
      (∀ j ε, ∃ p ∈ {q | q 2 < 0} \ range (S.Δ j), f j p = ε) ∧
      ∀ p ∈ {q | q 2 < 0} \ S.surface, ∀ q ∈ {q | q 2 < 0} \ S.surface,
        (q ∈ _root_.connectedComponentIn ({q | q 2 < 0} \ S.surface) p ↔
          ∀ j, f j p = f j q) := by
  classical
  obtain ⟨X, W, hXo, hXs, hXH, hW, hWd, hWc, hW0, heq⟩ := S.exists_walls
  set H : Set (EuclideanSpace ℝ (Fin 3)) := {q | q 2 < 0} with hH
  have hHo : IsOpen H := isOpen_lt (by fun_prop) continuous_const
  have hHne : H.Nonempty := ⟨!₂[0, 0, -1], by simp [hH]⟩
  have hHc : Convex ℝ H := convex_halfSpace_lt ((EuclideanSpace.proj (2 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear) 0
  have : SimplyConnectedSpace H :=
    @SimplyConnectedSpace.ofContractible _ _ (hHc.contractibleSpace hHne)
  have := hHo.locallyPathConnectedSpace
  have := hXs.simplyConnectedSpace
  have := hXo.locallyPathConnectedSpace
  have : SimplyConnectedSpace (ball (0 : ℂ) 1) :=
    @SimplyConnectedSpace.ofContractible _ _
      ((convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩)
  -- the walls in the whole lower half space
  let WH : Fin m → ball (0 : ℂ) 1 × ℝ → H := fun j => inclusion hXH ∘ W j
  have hincl : IsOpenEmbedding (inclusion hXH) :=
    IsOpenEmbedding.of_comp _ hHo.isOpenEmbedding_subtypeVal hXo.isOpenEmbedding_subtypeVal
  have hWH : ∀ j, IsOpenEmbedding (WH j) := fun j => hincl.comp (hW j)
  have hWHmid : ∀ j, (range fun z => WH j (z, 0)) = Subtype.val ⁻¹' range (S.Δ j) := by
    intro j
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, (hW0 j z).symm⟩
    · rintro ⟨z, hz⟩
      have hz1 : ‖(z : ℂ)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h => by
        have := (S.rim j z).2.2 h
        rw [hz] at this
        exact (ne_of_lt p.2) this
      exact ⟨⟨z, mem_ball_zero_iff.2 hz1⟩, Subtype.ext ((hW0 j _).trans hz)⟩
  have hWHc : ∀ j, IsClosed (range fun z => WH j (z, 0)) := fun j => by
    rw [hWHmid]
    exact (isCompact_range (S.isEmbedding j).continuous).isClosed.preimage continuous_subtype_val
  choose f hf hfside using fun j => exists_wall_sides hWH hWHc j
  let g : Fin m → EuclideanSpace ℝ (Fin 3) → ℤˣ := fun j p =>
    if h : p ∈ H then f j ⟨p, h⟩ else 1
  have hg : ∀ j (p : H), g j p = f j p := fun j p => by simp [g]
  have hfX : ∀ i (x y : X), y ∈ _root_.connectedComponentIn (range fun z => W i (z, 0))ᶜ x →
      f i (inclusion hXH y) = f i (inclusion hXH x) := fun i x y hy => by
    refine hf i _ _ ?_
    have hx : x ∈ (range fun z => W i (z, 0))ᶜ := by
      by_contra hx
      rw [connectedComponentIn_eq_empty hx] at hy
      exact hy
    refine connectedComponentIn_mono _ ?_
      (hincl.continuous.continuousOn.image_connectedComponentIn_subset hx (mem_image_of_mem _ hy))
    rintro _ ⟨v, hv, rfl⟩ ⟨z, hz⟩
    exact hv ⟨z, hincl.injective hz⟩
  refine ⟨g, fun j p hp => ?_, fun j ε => ?_, fun p hp q hq => ?_⟩
  · have hUo : IsOpen ((range fun z => WH j (z, 0))ᶜ) := (hWHc j).isOpen_compl
    have hpU : (⟨p, hp.1⟩ : H) ∈ (range fun z => WH j (z, 0))ᶜ := by
      rw [hWHmid]
      exact hp.2
    have hev : ∀ᶠ v in 𝓝 (⟨p, hp.1⟩ : H), f j v = f j ⟨p, hp.1⟩ :=
      Filter.eventually_of_mem
        (hUo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hpU)) fun v hv => hf j _ _ hv
    have key := (hHo.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨p, hp.1⟩)
    rw [← key, Filter.eventually_map]
    filter_upwards [hev] with v hv
    rwa [hg, show g j p = f j ⟨p, hp.1⟩ from hg j ⟨p, hp.1⟩]
  · obtain ⟨b, hb⟩ : ∃ b : Bool, ε = cond b 1 (-1) := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
    obtain ⟨v, hv⟩ := (isSimplyConnected_side_image (hWH j).isEmbedding b).nonempty
    have hvU := side_image_subset_compl_walls hWH
      (fun i k hik => (disjoint_image_iff hincl.injective).2 (hWd hik) |>.mono
        (range_comp (inclusion hXH) (W i)).subset (range_comp (inclusion hXH) (W k)).subset)
      univ j b hv
    refine ⟨v, ⟨v.2, fun hvΔ => hvU (mem_biUnion (mem_univ j) ?_)⟩, ?_⟩
    · rw [hWHmid]
      exact hvΔ
    · rw [hg, hfside j b v hv, hb]
  · rw [heq] at hp hq ⊢
    obtain ⟨p, hpU, rfl⟩ := hp
    obtain ⟨q, hqU, rfl⟩ := hq
    set U : Set X := (⋃ j ∈ (univ : Set (Fin m)), range fun z => W j (z, 0))ᶜ with hU
    have h := image_connectedComponentIn_preimage_val (S := Subtype.val '' U) (p := p)
      (by rintro _ ⟨r, -, rfl⟩; exact r.2) (mem_image_of_mem _ hpU)
    rw [preimage_image_eq _ Subtype.val_injective] at h
    rw [← h, Subtype.val_injective.mem_set_image]
    constructor
    · intro hqC j
      have hqj := connectedComponentIn_mono p (compl_subset_compl.2 (subset_biUnion_of_mem
        (u := fun k => range fun z => W k (z, 0)) (mem_univ j))) hqC
      exact ((hg j (inclusion hXH q)).trans (hfX j p q hqj)).trans
        (hg j (inclusion hXH p)).symm |>.symm
    · intro hall
      refine mem_connectedComponentIn_of_forall_side_eq hW hWd hWc
        (f := fun i x => f i (inclusion hXH x)) hfX (fun i b z hz => hfside i b _ ?_)
        finite_univ hpU hqU fun i _ => ?_
      · obtain ⟨r, hr, rfl⟩ := hz
        exact ⟨r, hr, rfl⟩
      · exact ((hg i (inclusion hXH p)).symm.trans (hall i)).trans (hg i (inclusion hXH q))

/-- **The two sides of a disc are seen in the plane.**  A side function of a disc is constant
near each point of the plane off the rim; its value there is locally constant in the plane and
takes both values. -/
theorem exists_planeSides (j : Fin m) {f : EuclideanSpace ℝ (Fin 3) → ℤˣ}
    (hf : ∀ p ∈ {q | q 2 < 0} \ range (S.Δ j), ∀ᶠ q in 𝓝 p, f q = f p)
    (hval : ∀ ε, ∃ p ∈ {q | q 2 < 0} \ range (S.Δ j), f p = ε) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → ℤˣ,
      (∀ q, lift q 0 ∉ range (S.Δ j) → ∀ᶠ p in 𝓝[{r | r 2 < 0}] lift q 0, f p = g q) ∧
      (∀ q, lift q 0 ∉ range (S.Δ j) → ∀ᶠ q' in 𝓝 q, g q' = g q) ∧
      ∃ q q', lift q 0 ∉ range (S.Δ j) ∧ lift q' 0 ∉ range (S.Δ j) ∧ g q ≠ g q' := by
  set K := range (S.Δ j) with hK
  set H : Set (EuclideanSpace ℝ (Fin 3)) := {r | r 2 < 0} with hH
  have hKc : IsClosed K := (isCompact_range (S.isEmbedding j).continuous).isClosed
  have hKne : K.Nonempty := range_nonempty_iff_nonempty.2 ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  let r : EuclideanSpace ℝ (Fin 2) → ℝ := fun q => infDist (lift q 0) K
  let g : EuclideanSpace ℝ (Fin 2) → ℤˣ := fun q => f (lift q (-(r q / 2)))
  have hlift : Continuous fun x : EuclideanSpace ℝ (Fin 2) × ℝ => lift x.1 x.2 := by
    unfold lift
    fun_prop
  have hr : Continuous r := (continuous_infDist_pt K).comp
    (hlift.comp (continuous_id.prodMk continuous_const))
  have hrpos : ∀ q, lift q 0 ∉ K → 0 < r q :=
    fun q hq => (hKc.notMem_iff_infDist_pos hKne).1 hq
  have hconst : ∀ q, lift q 0 ∉ K → ∀ p ∈ ball (lift q 0) (r q) ∩ H, f p = g q := by
    intro q hq p hp
    have hball : ball (lift q 0) (r q) ⊆ Kᶜ := fun x hx hxK => by
      have := infDist_le_dist_of_mem (x := lift q 0) hxK
      rw [mem_ball'] at hx
      simp only [r] at hx
      linarith
    have hrq := hrpos q hq
    have hmem : lift q (-(r q / 2)) ∈ ball (lift q 0) (r q) ∩ H := by
      refine ⟨?_, by simp [hH, lift]; linarith⟩
      rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
      simp only [lift, Fin.sum_univ_three]
      simp [Real.sqrt_sq_eq_abs]
      rw [abs_of_pos hrq, abs_of_pos (half_pos hrq)]
      linarith
    exact ((convex_ball _ _).inter (convex_halfSpace_lt ((EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear) 0)).isPreconnected.constant
      (fun w hw => (continuousAt_const.congr (Filter.EventuallyEq.symm
        (hf w ⟨hw.2, hball hw.1⟩))).continuousWithinAt) hp hmem
  have hlocal : ∀ q, lift q 0 ∉ K → ∀ᶠ q' in 𝓝 q, g q' = g q := by
    intro q hq
    have hrq := hrpos q hq
    have hd : Continuous fun q' => lift q' (-(r q' / 2)) :=
      hlift.comp (continuous_id.prodMk (hr.div_const 2).neg)
    have hmem : ∀ᶠ q' in 𝓝 q, dist (lift q' (-(r q' / 2))) (lift q 0) < r q := by
      refine ((hd.dist continuous_const).continuousAt).eventually_lt continuousAt_const ?_
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      simp only [lift, Fin.sum_univ_three]
      simp [Real.sqrt_sq_eq_abs]
      rw [abs_of_pos hrq, abs_of_pos (half_pos hrq)]
      linarith
    filter_upwards [hmem, hr.continuousAt.eventually (Ioi_mem_nhds hrq)] with q' h1 h2
    refine hconst q hq _ ⟨h1, ?_⟩
    have h3 : 0 < r q' := h2
    change lift q' (-(r q' / 2)) 2 < 0
    simp [lift]
    linarith
  refine ⟨g, fun q hq => ?_, hlocal, ?_⟩
  · filter_upwards [inter_mem_nhdsWithin H (ball_mem_nhds _ (hrpos q hq))] with p hp
    exact hconst q hq p ⟨hp.2, hp.1⟩
  by_contra hall
  push Not at hall
  obtain ⟨q₀, hq₀⟩ : ∃ q, lift q 0 ∉ K := by
    obtain ⟨z, hz⟩ := ((isCompact_range (S.isEmbedding j).continuous).image
      (EuclideanSpace.proj (0 : Fin 3)).continuous).bddAbove
    refine ⟨!₂[z + 1, 0], fun hmem => ?_⟩
    have := hz (mem_image_of_mem _ hmem)
    simp [lift] at this
    exact absurd this (not_le.2 zero_lt_one)
  obtain ⟨p₀, hp₀, hfp₀⟩ := hval (-g q₀)
  obtain ⟨e, he, heΔ⟩ := S.flat j
  have hKe : K = e '' (closedBall (0 : ℂ) 1 ×ˢ {0}) := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(z, 0), ⟨z.2, rfl⟩, heΔ z⟩
    · rintro ⟨⟨z, t⟩, ⟨hz, rfl : t = 0⟩, rfl⟩
      exact ⟨⟨z, hz⟩, (heΔ _).symm⟩
  have hconn : IsPreconnected Kᶜ := by
    rw [hKe]
    have := simplyConnectedSpace_compl_flatDisc he
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  set B := {p | p ∈ H \ K ∧ f p = -g q₀} with hB
  have hBo : IsOpen B := isOpen_iff_mem_nhds.2 fun p hp => Filter.mem_of_superset
    (Filter.inter_mem (((isOpen_lt (by fun_prop) continuous_const).sdiff hKc).mem_nhds hp.1)
      (hf p hp.1))
    fun q hq => ⟨hq.1, hq.2.trans hp.2⟩
  have hcl : closure B ∩ Kᶜ ⊆ B := by
    rintro p ⟨hp, hpK⟩
    rcases lt_trichotomy (p 2) 0 with h | h | h
    · obtain ⟨v, hv, hvB⟩ := mem_closure_iff_nhds.1 hp _ (hf p ⟨h, hpK⟩)
      exact ⟨⟨h, hpK⟩, (Eq.symm hv).trans hvB.2⟩
    · exfalso
      have hpl : p = lift !₂[p 0, p 1] 0 := by
        ext i
        fin_cases i <;> simp [lift, h]
      rw [hpl] at hpK
      obtain ⟨v, hv, hvB⟩ := mem_closure_iff_nhds.1 hp _
        (ball_mem_nhds p (hrpos _ hpK))
      rw [hpl] at hv
      have := hconst _ hpK v ⟨hv, hvB.1.1⟩
      rw [hvB.2, hall _ _ hpK hq₀] at this
      exact units_ne_neg_self _ this.symm
    · exfalso
      obtain ⟨v, hv, hvB⟩ := mem_closure_iff_nhds.1 hp {v | 0 < v 2}
        ((isOpen_lt continuous_const (by fun_prop)).mem_nhds h)
      have h1 : 0 < v 2 := hv
      have h2 : v 2 < 0 := hvB.1.1
      linarith
  have hsub := hconn.subset_left_of_subset_union hBo isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun p hp => by
      by_cases hpc : p ∈ closure B
      · exact Or.inl (hcl ⟨hpc, hp⟩)
      · exact Or.inr hpc) ⟨p₀, hp₀.2, hp₀, hfp₀⟩
  have hup : lift q₀ 1 ∈ Kᶜ := by
    rintro ⟨z, hz⟩
    have := (S.rim j z).1
    rw [hz] at this
    simp [lift] at this
    linarith
  have := (hsub hup).1.1
  simp [hH, lift] at this
  linarith

end LowerSystem

variable {n : ℕ} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- An all-`A` state surface is the surface of a system whose rims make up the state circles. -/
theorem exists_lowerSystem (hF : D.IsAllAStateSurface L F) :
    ∃ (m : ℕ) (S : LowerSystem D.crossings m), F = S.surface ∧
      (∀ x : D.crossings, IsCrossingBox L.carrier x (S.φ x) (S.a x) (S.b x)) ∧
      (⋃ j, S.Δ j '' {z | ‖(z : ℂ)‖ = 1}) =
        (fun q => lift q 0) '' (((⋃ i, range (D i)) \ ⋃ x, S.φ x '' square) ∪
          ⋃ x, S.φ x '' cornerSegments) := by
  obtain ⟨-, φ, a, b, hbox, hdis, -, m, Δ, hemb, hflat, hΔd, hlow, hcirc, hmeet, rfl⟩ := hF
  refine ⟨m, ⟨φ, a, b, Δ, fun x => ?_, hdis, hemb, hflat, hΔd, hlow, fun j x p hp => ?_⟩,
    rfl, hbox, hcirc⟩
  · obtain ⟨-, hc, hi, hd, ha, hb, h1, h2, h3, h4, hab, -⟩ := hbox x
    exact ⟨hc, hi, fun p hp => (hd p hp).ne', ha, hb, h1, h2, h3, h4, hab⟩
  · obtain ⟨q, -, rfl⟩ := hmeet j x hp
    simp [lift]

end SkeinStructure.StateSurface
