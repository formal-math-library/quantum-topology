/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.MullerBasisProof.Smoothing.Coordinate
import Canon.Lemmas.Skein.TangleBands
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Tangle.ArcInCurve
import Canon.Lemmas.Topology.TorusWinding
import Canon.Surface.RelMulticurve

/-!
# The projections of bands with connected fibres

Let a tangle have connected fibres over every point of the surface, and let its projection be a
relative multicurve.  Then no two bands project to a common point, the projection of every band
is one curve of the multicurve, the projection of a band with ends runs from one end point of
its arc to the other and that of an annulus once around its loop.  With the coordinates of
`Skein.MullerSmoothing.exists_coordinate_rect` and `exists_coordinate_strip` every band is then
`(δ ∘ x, h)` for a smooth regular simple curve `δ`.

## Main statements

* `Skein.MullerSmoothing.exists_arc_model`: the model of a band with ends.
* `Skein.MullerSmoothing.exists_loop_model`: the model of an annulus.
-/

open Set Filter Function
open scoped Topology ContDiff Manifold

noncomputable section

namespace Skein.MullerSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- A union of two disjoint closed sets which is an interval misses one of them. -/
theorem false_of_ordConnected_eq_union {A B : Set ℝ} (h : (A ∪ B).OrdConnected) (hA : IsClosed A)
    (hB : IsClosed B) (hd : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty) : False := by
  obtain ⟨x, -, hx⟩ := isPreconnected_closed_iff.1 (isPreconnected_iff_ordConnected.2 h) A B hA hB
    Subset.rfl (ha.mono fun x hx => ⟨Or.inl hx, hx⟩) (hb.mono fun x hx => ⟨Or.inr hx, hx⟩)
  exact Set.disjoint_left.1 hd hx.1 hx.2

/-- The band of index `k` of a system. -/
def bandPiece (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) :
    Fin n ⊕ Fin m → Set (S × ℝ) :=
  Sum.elim (band c) fun j => a j '' bandRect

omit [TopologicalSpace S] in
/-- The bands make up the set of the system. -/
theorem iUnion_bandPiece : ⋃ k, bandPiece c a k = bandSystemSet c a := by
  rw [iUnion_sum, bandSystemSet, bandSet_eq_iUnion]
  rfl

variable {X : Set S}

/-- A band of a tangle is compact. -/
theorem isCompact_bandPiece (hp : IsTangleParam I X c a) (k : Fin n ⊕ Fin m) :
    IsCompact (bandPiece c a k) := by
  cases k with
  | inl i => exact hp.1.1.isCompact_band i
  | inr j =>
    exact (show IsCompact bandRect from isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (hp.1.2.1 j).continuousOn

/-- A band of a tangle is connected. -/
theorem isConnected_bandPiece (hp : IsTangleParam I X c a) (k : Fin n ⊕ Fin m) :
    IsConnected (bandPiece c a k) := by
  cases k with
  | inl i => exact hp.1.1.isConnected_band i
  | inr j =>
    exact ((isConnected_Icc zero_le_one).prod (isConnected_Icc (by norm_num))).image _
      (hp.1.2.1 j).continuousOn

/-- Two bands of a tangle are disjoint. -/
theorem disjoint_bandPiece (hp : IsTangleParam I X c a) {k k' : Fin n ⊕ Fin m} (h : k ≠ k') :
    Disjoint (bandPiece c a k) (bandPiece c a k') := by
  obtain ⟨hc, -, -, ha, -, hca⟩ := hp.1
  have hl : ∀ i, band c i ⊆ bandSet c := fun i => by
    rw [bandSet_eq_iUnion]
    exact subset_iUnion _ i
  rcases k with i | j <;> rcases k' with i' | j'
  · exact hc.pairwise_disjoint_band fun e => h (congrArg _ e)
  · exact (hca.mono_left (hl i)).mono_right (subset_iUnion (fun j => a j '' bandRect) j')
  · exact ((hca.mono_left (hl i')).mono_right (subset_iUnion (fun j => a j '' bandRect) j)).symm
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp', rfl⟩ ⟨q, hq, e⟩
    exact h (congrArg _ (ha j' j q hq p hp' e).1.symm)

/-- The heights of a band over a point form a closed set. -/
theorem isClosed_fibre_bandPiece [T2Space S] (hp : IsTangleParam I X c a) (k : Fin n ⊕ Fin m)
    (z : S) : IsClosed {h : ℝ | (z, h) ∈ bandPiece c a k} :=
  (isCompact_bandPiece hp k).isClosed.preimage (Continuous.prodMk_right z)

/-- **Distinct bands project to disjoint sets** if the fibres are connected. -/
theorem disjoint_fst_bandPiece [T2Space S] (hp : IsTangleParam I X c a)
    (hf : ∀ z : S, {h : ℝ | (z, h) ∈ bandSystemSet c a}.OrdConnected) {k k' : Fin n ⊕ Fin m}
    (hk : k ≠ k') : Disjoint (Prod.fst '' bandPiece c a k) (Prod.fst '' bandPiece c a k') := by
  classical
  refine Set.disjoint_left.2 ?_
  rintro z ⟨p, hp', rfl⟩ ⟨q, hq, hqp⟩
  refine false_of_ordConnected_eq_union (A := {h | (p.1, h) ∈ bandPiece c a k})
    (B := ⋃ l ∈ {l | l ≠ k}, {h | (p.1, h) ∈ bandPiece c a l}) ?_ (isClosed_fibre_bandPiece hp k _)
    ((Set.toFinite _).isClosed_biUnion fun l _ => isClosed_fibre_bandPiece hp l _) ?_
    ⟨p.2, hp'⟩ ⟨q.2, mem_biUnion hk.symm
        (show (p.1, q.2) ∈ bandPiece c a k' by rw [← hqp]; exact hq)⟩
  · convert hf p.1 using 1
    ext h
    rw [← iUnion_bandPiece]
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro (h1 | ⟨l, -, h1⟩)
      exacts [⟨k, h1⟩, ⟨l, h1⟩]
    · rintro ⟨l, h1⟩
      by_cases e : l = k
      exacts [Or.inl (e ▸ h1), Or.inr ⟨l, e, h1⟩]
  · refine Set.disjoint_left.2 fun h h1 h2 => ?_
    obtain ⟨l, hl, h2⟩ := mem_iUnion₂.1 h2
    exact Set.disjoint_left.1 (disjoint_bandPiece hp (Ne.symm hl)) h1 h2

/-- The heights over a point of one band form an interval. -/
theorem ordConnected_fibre_bandPiece [T2Space S] (hp : IsTangleParam I X c a)
    (hf : ∀ z : S, {h : ℝ | (z, h) ∈ bandSystemSet c a}.OrdConnected) (k : Fin n ⊕ Fin m)
    (z : S) : {h : ℝ | (z, h) ∈ bandPiece c a k}.OrdConnected := by
  rcases eq_empty_or_nonempty {h : ℝ | (z, h) ∈ bandPiece c a k} with e | ⟨h₀, hh₀⟩
  · rw [e]
    exact ordConnected_empty
  convert hf z using 1
  ext h
  rw [← iUnion_bandPiece]
  refine ⟨fun h1 => mem_iUnion.2 ⟨k, h1⟩, fun h1 => ?_⟩
  obtain ⟨l, hl⟩ := mem_iUnion.1 (show (z, h) ∈ ⋃ l, bandPiece c a l from h1)
  by_cases e : l = k
  · exact e ▸ hl
  · exact absurd ⟨_, hh₀, rfl⟩
      (Set.disjoint_left.1 (disjoint_fst_bandPiece hp hf e) ⟨_, hl, rfl⟩)

/-- **The projection of a band is one curve of the multicurve.** -/
theorem exists_curve_eq_fst_bandPiece [T2Space S] (hp : IsTangleParam I X c a)
    (hf : ∀ z : S, {h : ℝ | (z, h) ∈ bandSystemSet c a}.OrdConnected) {P : Set S}
    (hD : Surface.IsRelMulticurve I P (Prod.fst '' bandSystemSet c a)) (k : Fin n ⊕ Fin m) :
    (∃ g : Circle → S, Topology.IsEmbedding g ∧ range g = Prod.fst '' bandPiece c a k ∧
        Disjoint (range g) (I.boundary S)) ∨
      ∃ g : unitInterval → S, Topology.IsEmbedding g ∧ range g = Prod.fst '' bandPiece c a k ∧
        ∀ t, g t ∈ I.boundary S ↔ t = 0 ∨ t = 1 := by
  classical
  obtain ⟨N, M, L, A, hL, hA, hLd, hAd, hLA, hcov, -⟩ := hD
  let Q : Fin N ⊕ Fin M → Set S := Sum.elim L fun j => range (A j)
  have hQ : ∀ l, IsClosed (Q l) ∧ IsPreconnected (Q l) := by
    rintro (i | j)
    · obtain ⟨g, hg, hgr⟩ := (hL i).1
      change IsClosed (L i) ∧ IsPreconnected (L i)
      rw [← hgr]
      exact ⟨(isCompact_range hg.continuous).isClosed, isPreconnected_range hg.continuous⟩
    · exact ⟨(isCompact_range (hA j).1.continuous).isClosed,
        isPreconnected_range (hA j).1.continuous⟩
  have hQd : ∀ l l', l ≠ l' → Disjoint (Q l) (Q l') := by
    rintro (i | j) (i' | j') hne
    · exact hLd fun e => hne (congrArg _ e)
    · exact hLA i j'
    · exact (hLA i' j).symm
    · exact hAd fun e => hne (congrArg _ e)
  have hQu : Prod.fst '' bandSystemSet c a = ⋃ l, Q l := by
    rw [hcov, iUnion_sum]
    rfl
  have hne : ∀ k, (Prod.fst '' bandPiece c a k).Nonempty := fun k =>
    (isConnected_bandPiece hp k).nonempty.image _
  obtain ⟨l, hl⟩ := TangleB.exists_subset_of_isPreconnected
    ((isConnected_bandPiece hp k).isPreconnected.image _ continuous_fst.continuousOn) (hne k)
    (fun l => (hQ l).1) hQd (hQu ▸ image_mono (iUnion_bandPiece (c := c) ▸ subset_iUnion _ k))
  -- conversely the curve lies in the projection of the band
  have heq : Q l = Prod.fst '' bandPiece c a k := by
    refine Subset.antisymm ?_ hl
    obtain ⟨z, hz⟩ := hne k
    obtain ⟨k', hk'⟩ := TangleB.exists_subset_of_isPreconnected
        (C := fun k' => Prod.fst '' bandPiece c a k')
      (hQ l).2 ⟨z, hl hz⟩
      (fun k' => ((isCompact_bandPiece hp k').image continuous_fst).isClosed)
      (fun k₁ k₂ hk => disjoint_fst_bandPiece hp hf hk)
      (by rw [← image_iUnion, iUnion_bandPiece, hQu]; exact subset_iUnion _ l)
    obtain rfl : k' = k := by
      by_contra e
      exact Set.disjoint_left.1 (disjoint_fst_bandPiece hp hf e) (hk' (hl hz)) hz
    exact hk'
  rcases l with i | j
  · obtain ⟨g, hg, hgr⟩ := (hL i).1
    exact Or.inl ⟨g, hg, hgr.trans heq, hgr ▸ (hL i).2.2⟩
  · exact Or.inr ⟨A j, (hA j).1, heq, (hA j).2⟩

/-- The differential of the projection of an immersed map into `S × ℝ` is not zero. -/
theorem mfderivWithin_fst_ne_zero [IsManifold I ∞ S] {f : ℝ × ℝ → S × ℝ} {K : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) K p)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f K p)
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f K p)) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (Prod.fst ∘ f) K p ≠ 0 := by
  intro h0
  have hcomp := (hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ, ℝ)) (f p)).comp_hasMFDerivWithinAt p
    hf.hasMFDerivWithinAt
  rw [hcomp.mfderivWithin hu] at h0
  set D : ℝ × ℝ →L[ℝ] E × ℝ := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) f K p
  have h1 : ∀ v, (D v).1 = 0 := fun v => DFunLike.congr_fun h0 v
  let L : ℝ × ℝ →ₗ[ℝ] ℝ :=
    (LinearMap.snd ℝ E ℝ).comp (D : ℝ × ℝ →ₗ[ℝ] E × ℝ)
  have hLinj : Function.Injective L := fun v w hvw => hinj (Prod.ext ((h1 v).trans (h1 w).symm) hvw)
  have := LinearMap.finrank_le_finrank_of_injective hLinj
  simp at this

variable [T2Space S] [IsManifold I ∞ S]

/-- **The model of a band with ends.**  Its projection is `δ ∘ x` for a smooth regular simple
arc `δ` and a smooth function `x` which is `0` and `1` exactly at the two ends and whose level
sets have intervals of heights. -/
theorem exists_arc_model (hp : IsTangleParam I (I.boundary S) c a)
    (hf : ∀ z : S, {h : ℝ | (z, h) ∈ bandSystemSet c a}.OrdConnected) {P : Set S}
    (hD : Surface.IsRelMulticurve I P (Prod.fst '' bandSystemSet c a)) (j : Fin m) :
    ∃ (δ : ℝ → S) (x : ℝ × ℝ → ℝ), ContMDiffOn 𝓘(ℝ, ℝ) I ∞ δ (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I δ (Icc 0 1) t ≠ 0) ∧
      InjOn δ (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ I.boundary S ↔ t = 0 ∨ t = 1) ∧
      δ '' Icc 0 1 = Prod.fst '' bandPiece c a (Sum.inr j) ∧
      ContDiffOn ℝ ∞ x bandRect ∧ MapsTo x bandRect (Icc 0 1) ∧
      (∀ p ∈ bandRect, x p = 0 ↔ p.1 = 0) ∧ (∀ p ∈ bandRect, x p = 1 ↔ p.1 = 1) ∧
      (∀ p ∈ bandRect, (a j p).1 = δ (x p)) ∧
      ∀ X, ((fun p => (a j p).2) '' {p ∈ bandRect | x p = X}).OrdConnected := by
  set π : ℝ × ℝ → S := fun p => (a j p).1 with hπ_def
  have hπ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ π bandRect :=
    contMDiff_fst.comp_contMDiffOn (hp.1.2.1 j)
  have hd : ∀ p ∈ bandRect, mfderivWithin 𝓘(ℝ, ℝ × ℝ) I π bandRect p ≠ 0 := fun p hpK =>
    mfderivWithin_fst_ne_zero (TangleStack.uniqueMDiffOn_bandRect p hpK)
      ((hp.1.2.1 j p hpK).mdifferentiableWithinAt (by simp)) (hp.1.2.2.1 j p hpK)
  have hb : ∀ p ∈ bandRect, π p ∈ I.boundary S ↔ p.1 = 0 ∨ p.1 = 1 := fun p hpK =>
    TangleStack.mem_boundary_prod_real_iff.symm.trans (hp.1.2.2.2.2.1 j p hpK)
  have hK0 : ∀ s ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), s) ∈ bandRect ∧ ((1 : ℝ), s) ∈ bandRect :=
    fun s hs => ⟨⟨⟨le_rfl, zero_le_one⟩, hs⟩, ⟨⟨zero_le_one, le_rfl⟩, hs⟩⟩
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hc0 : ∀ s ∈ Icc (-1 : ℝ) 1, π (0, s) = π (0, 0) :=
    fun s hs => (hp.2.1 j 0 (Or.inl rfl) s hs).2
  have hc1 : ∀ s ∈ Icc (-1 : ℝ) 1, π (1, s) = π (1, 0) :=
    fun s hs => (hp.2.1 j 1 (Or.inr rfl) s hs).2
  -- the two ends are over different points
  have hne : π (0, 0) ≠ π (1, 0) := by
    intro e
    have hfib := ordConnected_fibre_bandPiece hp hf (Sum.inr j) (π (0, 0))
    have hcompact : ∀ t ∈ ({0, 1} : Set ℝ),
        IsClosed ((fun s => (a j (t, s)).2) '' Icc (-1) 1) := fun t ht =>
      (isCompact_Icc.image_of_continuousOn ((continuous_snd.comp_continuousOn
        (hp.1.2.1 j).continuousOn).comp (by fun_prop) fun s hs => by
          rcases ht with rfl | rfl
          exacts [(hK0 s hs).1, (hK0 s hs).2])).isClosed
    refine false_of_ordConnected_eq_union (A := (fun s => (a j (0, s)).2) '' Icc (-1) 1)
      (B := (fun s => (a j (1, s)).2) '' Icc (-1) 1) ?_ (hcompact 0 (Or.inl rfl))
      (hcompact 1 (Or.inr rfl)) ?_ ⟨_, 0, h0I, rfl⟩ ⟨_, 0, h0I, rfl⟩
    · convert hfib using 1
      ext h
      constructor
      · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · exact ⟨(0, s), (hK0 s hs).1, Prod.ext (hc0 s hs) rfl⟩
        · exact ⟨(1, s), (hK0 s hs).2, Prod.ext ((hc1 s hs).trans e.symm) rfl⟩
      · rintro ⟨⟨t, s⟩, hq, hqe⟩
        have h1 : π (t, s) = π (0, 0) := by have h' := congrArg Prod.fst hqe; exact h'
        have h2 : (a j (t, s)).2 = h := congrArg Prod.snd hqe
        rcases (hb _ hq).1 (h1 ▸ (hb _ (hK0 0 h0I).1).2 (Or.inl rfl)) with rfl | rfl
        exacts [Or.inl ⟨s, hq.2, h2⟩, Or.inr ⟨s, hq.2, h2⟩]
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', e'⟩
      have h01 := (hp.1.2.2.2.1 j j _ (hK0 s' hs').2 _ (hK0 s hs).1
        (Prod.ext ((hc1 s' hs').trans (e.symm.trans (hc0 s hs).symm)) e')).2
      exact one_ne_zero (α := ℝ) (congrArg Prod.fst h01)
  -- the arc
  obtain ⟨g, hg, hgr, hgb⟩ : ∃ g : unitInterval → S, Topology.IsEmbedding g ∧
      range g = π '' bandRect ∧ (∀ t, g t ∈ I.boundary S ↔ t = 0 ∨ t = 1) ∧ g 0 = π (0, 0) := by
    have himg : Prod.fst '' bandPiece c a (Sum.inr j) = π '' bandRect := image_image _ _ _
    rcases exists_curve_eq_fst_bandPiece hp hf hD (Sum.inr j) with
      ⟨g, -, hgr, hgd⟩ | ⟨g, hg, hgr, hgb⟩
    · exact absurd ((hb _ (hK0 0 h0I).1).2 (Or.inl rfl))
        (Set.disjoint_left.1 hgd (hgr.symm ▸ himg.symm ▸ mem_image_of_mem π (hK0 0 h0I).1))
    · obtain ⟨t, ht⟩ : π (0, 0) ∈ range g :=
        hgr.symm ▸ himg.symm ▸ mem_image_of_mem π (hK0 0 h0I).1
      rcases (hgb t).1 (ht ▸ (hb _ (hK0 0 h0I).1).2 (Or.inl rfl)) with rfl | rfl
      · exact ⟨g, hg, hgr.trans himg, hgb, ht⟩
      · refine ⟨g ∘ unitInterval.symm, hg.comp unitInterval.symmHomeomorph.isEmbedding, ?_,
          fun t => ?_, by simpa using ht⟩
        · rw [(show Function.Surjective unitInterval.symm from
            unitInterval.symmHomeomorph.surjective).range_comp, hgr, himg]
        · rw [comp_apply, hgb, unitInterval.symm_eq_zero, unitInterval.symm_eq_one]
          exact or_comm
  obtain ⟨hgb, hg0⟩ := hgb
  set G : ℝ → S := IccExtend zero_le_one g with hG
  have hGc : Continuous G := hg.continuous.Icc_extend'
  have hGv : ∀ t : unitInterval, G t = g t := fun t => IccExtend_val zero_le_one g t
  have hGi : InjOn G (Icc 0 1) := fun s hs t ht e => congrArg Subtype.val (hg.injective
    ((hGv ⟨s, hs⟩).symm.trans (e.trans (hGv ⟨t, ht⟩))) : (⟨s, hs⟩ : unitInterval) = ⟨t, ht⟩)
  set e := hg.toHomeomorph with he
  have hmem : ∀ p ∈ bandRect, π p ∈ range g := fun p hpK => hgr.symm ▸ mem_image_of_mem π hpK
  obtain ⟨u, hu, humaps, hfac⟩ : ∃ u : ℝ × ℝ → ℝ, ContinuousOn u bandRect ∧
      MapsTo u bandRect (Icc 0 1) ∧ EqOn π (G ∘ u) bandRect := by
    classical
    refine ⟨fun p => if hpK : p ∈ bandRect then ((e.symm ⟨π p, hmem p hpK⟩ : unitInterval) : ℝ)
      else 0, ?_, fun p hpK => ?_, fun p hpK => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun p : bandRect => ((e.symm ⟨π p, hmem p p.2⟩ : unitInterval) : ℝ) :=
        continuous_subtype_val.comp (e.symm.continuous.comp
          ((continuousOn_iff_continuous_domRestrict.1 hπ.continuousOn).subtype_mk _))
      refine this.congr fun p => ?_
      simp [Set.domRestrict]
    · simp only [hpK, dite_true]
      exact (e.symm _).2
    · simp only [comp_apply, hpK, dite_true, hGv]
      exact (congrArg Subtype.val (e.apply_symm_apply ⟨π p, hmem p hpK⟩)).symm
  have hend : ∀ p ∈ bandRect, π p = π (0, 0) → u p = 0 := fun p hpK h1 =>
    hGi (humaps hpK) ⟨le_rfl, zero_le_one⟩ (by
      rw [← (show π p = G (u p) from hfac hpK), h1, ← hg0]
      exact (hGv 0).symm)
  have hu0 : ∀ s ∈ Icc (-1 : ℝ) 1, u (0, s) = 0 := fun s hs => hend _ (hK0 s hs).1 (hc0 s hs)
  have hu1 : ∀ s ∈ Icc (-1 : ℝ) 1, u (1, s) = 1 := by
    intro s hs
    have h1 := hfac (hK0 s hs).2
    have hub := humaps (hK0 s hs).2
    rcases (hgb ⟨u (1, s), hub⟩).1 (by
      rw [← hGv, ← show π (1, s) = G (u (1, s)) from h1]
      exact (hb _ (hK0 s hs).2).2 (Or.inr rfl)) with h | h
    · refine absurd ?_ hne
      rw [← hc1 s hs, h1, comp_apply, show u (1, s) = 0 from congrArg Subtype.val h, ← hg0]
      exact (hGv 0).symm
    · exact congrArg Subtype.val h
  obtain ⟨δ, x, hδ, hδd, hδi, hδimg, hx, hxm, hx0, hx1, hxfac⟩ :=
    exists_coordinate_rect hπ hd hGc.continuousOn hGi hu humaps hfac hu0 hu1
  have hu0' : ∀ p ∈ bandRect, u p = 0 ↔ p.1 = 0 := by
    rintro ⟨t, s⟩ hpK
    refine ⟨fun h => ?_, fun h => by subst h; exact hu0 s hpK.2⟩
    have h1 : π (t, s) = π (0, 0) := by
      rw [hfac hpK, comp_apply, h, ← hg0]
      exact hGv 0
    rcases (hb _ hpK).1 (h1 ▸ (hb _ (hK0 0 h0I).1).2 (Or.inl rfl)) with e | e
    · exact e
    · obtain rfl : t = 1 := e
      exact absurd ((hc1 s hpK.2).symm.trans h1).symm hne
  have hu1' : ∀ p ∈ bandRect, u p = 1 ↔ p.1 = 1 := by
    rintro ⟨t, s⟩ hpK
    refine ⟨fun h => ?_, fun h => by subst h; exact hu1 s hpK.2⟩
    have h1 : π (t, s) = π (1, 0) := by
      rw [hfac hpK, hfac (hK0 0 h0I).2, comp_apply, comp_apply, h, hu1 0 h0I]
    rcases (hb _ hpK).1 (h1 ▸ (hb _ (hK0 0 h0I).2).2 (Or.inr rfl)) with e | e
    · obtain rfl : t = 0 := e
      exact absurd ((hc0 s hpK.2).symm.trans h1) hne
    · exact e
  have himage : δ '' Icc 0 1 = Prod.fst '' bandPiece c a (Sum.inr j) := by
    rw [hδimg, hG, IccExtend, image_comp, projIcc_surjOn zero_le_one |>.image_eq_of_mapsTo
      (mapsTo_univ _ _), image_univ, hgr]
    exact (image_image _ _ _).symm
  refine ⟨δ, x, hδ, hδd, hδi, fun t ht => ?_, himage, hx, hxm,
    fun p hpK => (hx0 p hpK).trans (hu0' p hpK), fun p hpK => (hx1 p hpK).trans (hu1' p hpK),
    hxfac, fun X => ?_⟩
  · obtain ⟨p, hp', hpt⟩ : ∃ p ∈ bandRect, δ t = π p := by
      obtain ⟨_, ⟨p, hp', rfl⟩, hpt⟩ := himage.subset (mem_image_of_mem δ ht)
      exact ⟨p, hp', hpt.symm⟩
    obtain rfl : t = x p := hδi ht (hxm hp') (hpt.trans (hxfac hp'))
    rw [hpt, hb p hp', hx0 p hp', hx1 p hp', hu0' p hp', hu1' p hp']
  · by_cases hX : X ∈ Icc (0 : ℝ) 1
    · convert ordConnected_fibre_bandPiece hp hf (Sum.inr j) (δ X) using 1
      ext h
      constructor
      · rintro ⟨p, ⟨hpK, rfl⟩, rfl⟩
        exact ⟨p, hpK, Prod.ext (hxfac hpK) rfl⟩
      · rintro ⟨p, hpK, hpe⟩
        refine ⟨p, ⟨hpK, hδi (hxm hpK) hX ?_⟩, congrArg Prod.snd hpe⟩
        rw [← show π p = δ (x p) from hxfac hpK]
        exact congrArg Prod.fst hpe
    · convert ordConnected_empty using 1
      rw [image_eq_empty]
      exact eq_empty_of_forall_notMem fun p hp' => hX (hp'.2 ▸ hxm hp'.1)

/-- **The degree of a band with connected fibres over a loop.**  If the map `q ↦ (γ (u q), h q)`
of a strip of period `1` is injective up to the period, `u` is raised by `d` over the period, all
the values of the loop are attained and the fibres are intervals, then `d = ±1`. -/
theorem eq_one_or_eq_neg_one_of_fibres {u h : ℝ × ℝ → ℝ} {d : ℤ}
    (hu : ContinuousOn u (univ ×ˢ Icc (-1 : ℝ) 1)) (hh : ContinuousOn h (univ ×ˢ Icc (-1 : ℝ) 1))
    (hud : ∀ t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, u (t + 1, s) = u (t, s) + d)
    (hh1 : ∀ t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, h (t + 1, s) = h (t, s))
    (hsurj : ∀ X : ℝ, ∃ q ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, ∃ k : ℤ, u q = X + k)
    (hinj : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, ∀ q' ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1,
      (∃ k : ℤ, u q' = u q + k) → h q = h q' → q.2 = q'.2 ∧ ∃ k : ℤ, q'.1 = q.1 + k)
    (hfib : ∀ X : ℝ, (h '' {q ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 |
      ∃ k : ℤ, u q = X + k}).OrdConnected) :
    d = 1 ∨ d = -1 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  set B : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1
  have hBK : B ⊆ univ ×ˢ Icc (-1 : ℝ) 1 := prod_mono (subset_univ _) Subset.rfl
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hnat : ∀ (t : ℝ) (k : ℤ), ∀ s ∈ Icc (-1 : ℝ) 1, u (t + k, s) = u (t, s) + d * k := by
    intro t k s hs
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      rw [← add_assoc, hud _ s hs, ih]
      ring
    | pred k ih =>
      have := hud (t + ((-k - 1 : ℤ) : ℝ)) s hs
      push_cast at ih this ⊢
      rw [show t + (-(k : ℝ) - 1) + 1 = t + -(k : ℝ) by ring, ih] at this
      linarith
  -- a value attained together with the next one
  obtain ⟨X, ⟨q₁, hq₁, hq₁X⟩, q₂, hq₂, hq₂X⟩ : ∃ X : ℝ,
      (∃ q ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, u q = X) ∧
        ∃ q ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, u q = X + 1 := by
    have hcon : IsPreconnected ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) :=
      (convex_univ.prod (convex_Icc (-1 : ℝ) 1)).isPreconnected
    by_cases hd0 : d = 0
    · subst hd0
      obtain ⟨p, hp, hmin⟩ := hB.exists_isMinOn ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, h0⟩ (hu.mono hBK)
      obtain ⟨r, hr, hmax⟩ := hB.exists_isMaxOn ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, h0⟩ (hu.mono hBK)
      have hrange : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, u q ∈ Icc (u p) (u r) := by
        intro q hq
        have h1 := hnat (Int.fract q.1) ⌊q.1⌋ q.2 hq.2
        rw [Int.fract_add_floor, Int.cast_zero, zero_mul, add_zero] at h1
        have hm : (Int.fract q.1, q.2) ∈ B :=
          ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hq.2⟩
        exact ⟨(hmin hm).trans_eq h1.symm, h1.trans_le (hmax hm)⟩
      have hlen : u p + 1 ≤ u r := by
        by_contra hlt
        rw [not_le] at hlt
        obtain ⟨q, hq, k, hk⟩ := hsurj ((u r + (u p + 1)) / 2)
        have h1 := hrange q hq
        rcases lt_trichotomy k 0 with hk0 | rfl | hk0
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
          linarith [h1.1, h1.2]
        · push_cast at hk
          linarith [h1.1, h1.2]
        · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
          linarith [h1.1, h1.2]
      obtain ⟨q, hq, hqe⟩ := hcon.intermediate_value (hBK hp) (hBK hr) hu
        ⟨by linarith, hlen⟩
      exact ⟨u p, ⟨p, hBK hp, rfl⟩, q, hq, hqe⟩
    · obtain ⟨k, hk⟩ : ∃ k : ℤ, (1 : ℝ) ≤ d * k := by
        rcases lt_or_gt_of_ne hd0 with hd | hd
        · exact ⟨-1, by exact_mod_cast (by omega : 1 ≤ d * -1)⟩
        · exact ⟨1, by exact_mod_cast (by omega : 1 ≤ d * 1)⟩
      obtain ⟨q, hq, hqe⟩ := hcon.intermediate_value
        (show ((0 : ℝ), (0 : ℝ)) ∈ _ from ⟨mem_univ _, h0⟩)
        (show (((0 : ℝ) + (k : ℝ)), (0 : ℝ)) ∈ _ from ⟨mem_univ _, h0⟩) hu
        (show u (0, 0) + 1 ∈ Icc (u (0, 0)) (u (0 + k, 0)) from
          ⟨by linarith, by rw [hnat 0 k 0 h0]; linarith⟩)
      exact ⟨_, ⟨_, ⟨mem_univ _, h0⟩, rfl⟩, q, hq, hqe⟩
  -- the levels over one point, sorted by the residue of their number
  have hdvd : d ∣ 1 := by
    by_contra hd1
    set Z : Set ℤ → Set ℝ := fun T => (fun k : ℤ => X + k) '' T with hZ
    set A : Set ℤ → Set ℝ := fun T => h '' (B ∩ u ⁻¹' Z T) with hA
    have hclosed : ∀ T, IsClosed (A T) := by
      intro T
      have hZc : IsClosed (Z T) := by
        have h1 := (Homeomorph.addLeft X).isClosedMap _
          (Int.isClosedEmbedding_coe_real.isClosedMap T (isClosed_discrete T))
        rwa [image_image] at h1
      refine (IsCompact.image_of_continuousOn ?_ ((hh.mono hBK).mono inter_subset_left)).isClosed
      exact hB.of_isClosed_subset ((hu.mono hBK).preimage_isClosed_of_isClosed
        (hB.isClosed) hZc) inter_subset_left
    have hred : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, ∀ k : ℤ, u q = X + k →
        ∃ q' ∈ B, (∃ k' : ℤ, u q' = X + k' ∧ (d ∣ k' ↔ d ∣ k)) ∧
          ∃ j : ℤ, q'.1 = q.1 + j ∧ q'.2 = q.2 := by
      intro q hq k hk
      refine ⟨(Int.fract q.1, q.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hq.2⟩,
        ⟨k - d * ⌊q.1⌋, ?_, by rw [dvd_sub_left (dvd_mul_right d _)]⟩, -⌊q.1⌋, ?_, rfl⟩
      · have h1 := hnat (Int.fract q.1) ⌊q.1⌋ q.2 hq.2
        rw [Int.fract_add_floor, hk] at h1
        push_cast
        linarith
      · simp [Int.fract, sub_eq_add_neg]
    have hshift : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, ∀ q' ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1,
        (∃ k : ℤ, u q' = u q + k) → h q = h q' → ∃ j : ℤ, u q' = u q + d * j := by
      intro q hq q' hq' hk he
      obtain ⟨e2, j, e1⟩ := hinj q hq q' hq' hk he
      refine ⟨j, ?_⟩
      rw [show q' = (q.1 + j, q.2) from Prod.ext e1 e2.symm, hnat q.1 j q.2 hq.2]
    have hper : ∀ (t : ℝ) (k : ℤ), ∀ s ∈ Icc (-1 : ℝ) 1, h (t + k, s) = h (t, s) :=
        fun t k s hs => by
      simpa using Function.Periodic.int_mul (f := fun t => h (t, s)) (fun t => hh1 t s hs) k t
    refine false_of_ordConnected_eq_union (A := A {k | d ∣ k}) (B := A {k | ¬ d ∣ k}) ?_
      (hclosed _) (hclosed _) ?_ ?_ ?_
    · convert hfib X using 1
      ext y
      constructor
      · rintro (⟨q, ⟨hqB, k, -, hk⟩, rfl⟩ | ⟨q, ⟨hqB, k, -, hk⟩, rfl⟩) <;>
          exact ⟨q, ⟨hBK hqB, k, hk.symm⟩, rfl⟩
      · rintro ⟨q, ⟨hq, k, hk⟩, rfl⟩
        obtain ⟨q', hq', ⟨k', hk', hiff⟩, j, e1, e2⟩ := hred q hq k hk
        have he : h q' = h q := by
          rw [show q' = (q.1 + j, q.2) from Prod.ext e1 e2, hper q.1 j q.2 hq.2]
        by_cases hdk : d ∣ k
        exacts [Or.inl ⟨q', ⟨hq', k', hiff.2 hdk, hk'.symm⟩, he⟩,
          Or.inr ⟨q', ⟨hq', k', mt hiff.1 hdk, hk'.symm⟩, he⟩]
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨q, ⟨hqB, k, hk0, hk⟩, rfl⟩ ⟨q', ⟨hqB', k', hk1, hk'⟩, he⟩
      have hk : X + k = u q := hk
      have hk' : X + k' = u q' := hk'
      obtain ⟨j, hj⟩ := hshift q (hBK hqB) q' (hBK hqB')
        ⟨k' - k, by push_cast; linarith⟩ he.symm
      refine hk1 ?_
      have h2 : k' = k + d * j := by
        have h1 : (k' : ℝ) = ((k + d * j : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast h1
      rw [h2]
      exact dvd_add hk0 (dvd_mul_right d j)
    · obtain ⟨q', hq', ⟨k', hk', hiff⟩, -⟩ := hred q₁ hq₁ 0 (by simpa using hq₁X)
      exact ⟨_, q', ⟨hq', k', hiff.2 (dvd_zero d), hk'.symm⟩, rfl⟩
    · obtain ⟨q', hq', ⟨k', hk', hiff⟩, -⟩ := hred q₂ hq₂ 1 (by simpa using hq₂X)
      exact ⟨_, q', ⟨hq', k', mt hiff.1 hd1, hk'.symm⟩, rfl⟩
  exact Int.isUnit_iff.1 (isUnit_of_dvd_one hdvd)

/-- **The model of an annulus.**  Its projection is `δ ∘ x` for a smooth regular simple closed
curve `δ` of period `1` and a smooth function `x` of degree one whose level sets have intervals of
heights. -/
theorem exists_loop_model (hp : IsTangleParam I (I.boundary S) c a)
    (hf : ∀ z : S, {h : ℝ | (z, h) ∈ bandSystemSet c a}.OrdConnected) {P : Set S}
    (hD : Surface.IsRelMulticurve I P (Prod.fst '' bandSystemSet c a)) (i : Fin n) :
    ∃ (δ : ℝ → S) (x : ℝ × ℝ → ℝ), ContMDiff 𝓘(ℝ, ℝ) I ∞ δ ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) I δ t ≠ 0) ∧ Periodic δ 1 ∧
      (∀ t t', δ t = δ t' → ∃ k : ℤ, t' = t + k) ∧ (∀ t, I.IsInteriorPoint (δ t)) ∧
      range δ = Prod.fst '' bandPiece c a (Sum.inl i) ∧
      ContDiffOn ℝ ∞ x (univ ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, x (t + 1, s) = x (t, s) + 1) ∧
      (∀ p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, (c i p).1 = δ (x p)) ∧
      ∀ X, ((fun p => (c i p).2) ''
        {p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 | x p = X}).OrdConnected := by
  have hb := hp.1.1
  set K : Set (ℝ × ℝ) := univ ×ˢ Icc (-1 : ℝ) 1 with hK
  set π : ℝ × ℝ → S := fun p => (c i p).1 with hπ_def
  have hπK : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ π K := (contMDiff_fst.comp (hb.1 i)).contMDiffOn
  have huK : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) K := uniqueMDiffOn_iff_uniqueDiffOn.2
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num)))
  have hd : ∀ p ∈ K, mfderivWithin 𝓘(ℝ, ℝ × ℝ) I π K p ≠ 0 := fun p hpK =>
    mfderivWithin_fst_ne_zero (huK p hpK)
      ((hb.1 i p).mdifferentiableAt (by simp)).mdifferentiableWithinAt
      (by
        rw [mfderivWithin_eq_mfderiv (huK p hpK) ((hb.1 i p).mdifferentiableAt (by simp))]
        exact hb.2.2.1 i p.1 p.2 (abs_le.2 hpK.2))
  have hint : ∀ p ∈ K, π p ∉ I.boundary S := fun p hpK =>
    TangleStack.mem_boundary_prod_real_iff.not.1
      fun hmem => (ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left
        (hb.2.2.2.2 i p.1 p.2 (abs_le.2 hpK.2))) hmem
  have hK0 : ((0 : ℝ), (0 : ℝ)) ∈ K := ⟨mem_univ _, by norm_num⟩
  have himg : Prod.fst '' bandPiece c a (Sum.inl i) = π '' K := image_image _ _ _
  obtain ⟨g, hg, hgr⟩ : ∃ g : Circle → S, Topology.IsEmbedding g ∧ range g = π '' K := by
    rcases exists_curve_eq_fst_bandPiece hp hf hD (Sum.inl i) with
      ⟨g, hg, hgr, -⟩ | ⟨g, hg, hgr, hgb⟩
    · exact ⟨g, hg, hgr.trans himg⟩
    · obtain ⟨p, hpK, hpg⟩ := (hgr.trans himg).subset (mem_range_self (0 : unitInterval))
      exact absurd (hpg ▸ (hgb 0).2 (Or.inl rfl)) (hint p hpK)
  -- the angle of the projection
  have hmem : ∀ p : ℝ × ℝ, π (p.1, (projIcc (-1 : ℝ) 1 (by norm_num) p.2 : ℝ)) ∈ range g :=
    fun p => hgr.symm ▸ mem_image_of_mem π (show _ ∈ K from
      ⟨mem_univ _, (projIcc (-1 : ℝ) 1 (by norm_num) p.2).2⟩)
  have hπc : Continuous π := (contMDiff_fst.comp (hb.1 i)).continuous
  let f : C(ℝ × ℝ, Circle) := ⟨fun p => hg.toHomeomorph.symm ⟨_, hmem p⟩,
    hg.toHomeomorph.symm.continuous.comp ((hπc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))).subtype_mk hmem)⟩
  set L := TorusWinding.liftC f with hL
  have hLf : ∀ p, g (Circle.exp (L p)) = π (p.1, (projIcc (-1 : ℝ) 1 (by norm_num) p.2 : ℝ)) :=
    fun p => by
      rw [TorusWinding.exp_liftC f p]
      exact congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply ⟨_, hmem p⟩)
  set L' : C(ℝ × ℝ, ℝ) := ⟨fun p => L (p.1 + 1, p.2),
    L.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)⟩
  have hper : ∀ p : ℝ × ℝ, Circle.exp (L' p) = Circle.exp (L p) := fun p => hg.injective (by
    show g (Circle.exp (L (p.1 + 1, p.2))) = g (Circle.exp (L p))
    rw [hLf, hLf]
    exact congrArg Prod.fst (hb.2.1 i p.1 _))
  obtain ⟨d, hd0⟩ := Circle.exp_eq_exp.1 (hper (0, 0))
  have hdL : ∀ p : ℝ × ℝ, L (p.1 + 1, p.2) = L p + d * (2 * Real.pi) := fun p => by
    have := TorusWinding.liftC_sub_eq L' L hper p (0, 0)
    have e : L' p = L (p.1 + 1, p.2) := rfl
    linarith
  set u : ℝ × ℝ → ℝ := fun p => L p / (2 * Real.pi) with hu_def
  set γ₀ : ℝ → S := fun θ => g (Circle.exp (2 * Real.pi * θ)) with hγ₀
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hγ₀u : ∀ p ∈ K, π p = γ₀ (u p) := by
    intro p hpK
    simp only [γ₀, u]
    rw [show 2 * Real.pi * (L p / (2 * Real.pi)) = L p by field_simp, hLf,
      projIcc_of_mem _ hpK.2]
  have hγeq : ∀ θ θ', γ₀ θ = γ₀ θ' ↔ ∃ k : ℤ, θ' = θ + k := by
    intro θ θ'
    refine ⟨fun e => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hg.injective e).symm
      refine ⟨k, mul_left_cancel₀ hpi.ne' ?_⟩
      linarith
    · rintro ⟨k, rfl⟩
      exact congrArg g (Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩)
  have hu : Continuous u := L.continuous.div_const _
  have hud : ∀ t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, u (t + 1, s) = u (t, s) + d := fun t s _ => by
    simp only [u, hdL (t, s)]
    field_simp
  have hrange : range γ₀ = range g := by
    refine Subset.antisymm (range_comp_subset_range _ g) ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = z := ⟨_, Circle.exp_arg z⟩
    exact ⟨θ / (2 * Real.pi), congrArg g (congrArg Circle.exp (by field_simp))⟩
  have hfibre : ∀ X : ℝ, (fun p => (c i p).2) '' {p ∈ K | ∃ k : ℤ, u p = X + k} =
      {h : ℝ | (γ₀ X, h) ∈ bandPiece c a (Sum.inl i)} := by
    intro X
    ext h
    constructor
    · rintro ⟨p, ⟨hpK, k, hk⟩, rfl⟩
      exact ⟨p, hpK, Prod.ext ((hγ₀u p hpK).trans ((hγeq _ _).2 ⟨k, hk⟩).symm) rfl⟩
    · rintro ⟨p, hpK, hpe⟩
      exact ⟨p, ⟨hpK, (hγeq X (u p)).1 ((congrArg Prod.fst hpe).symm.trans (hγ₀u p hpK))⟩,
        congrArg Prod.snd hpe⟩
  have hdeg : d = 1 ∨ d = -1 := by
    refine eq_one_or_eq_neg_one_of_fibres hu.continuousOn
      (continuous_snd.comp (hb.continuous i)).continuousOn hud
      (fun t s _ => congrArg Prod.snd (hb.2.1 i t s)) (fun X => ?_)
      (fun q hq q' hq' hk he => ?_) fun X => ?_
    · obtain ⟨p, hpK, hpX⟩ := hgr.subset (hrange.subset (mem_range_self X))
      exact ⟨p, hpK, (hγeq X (u p)).1 (hpX.symm.trans (hγ₀u p hpK))⟩
    · obtain ⟨-, e2, hj⟩ := hb.2.2.2.1 i i q.1 q.2 q'.1 q'.2 (abs_le.2 hq.2) (abs_le.2 hq'.2)
        (Prod.ext ((hγ₀u q hq).trans (((hγeq _ _).2 hk).trans (hγ₀u q' hq').symm)) he)
      exact ⟨e2, hj⟩
    · show ((fun p => (c i p).2) '' {p ∈ K | ∃ k : ℤ, u p = X + k}).OrdConnected
      rw [hfibre X]
      exact ordConnected_fibre_bandPiece hp hf (Sum.inl i) _
  -- the loop run in the direction of the band
  set ε : ℝ := (d : ℝ) with hε_def
  have hεε : ε * ε = 1 := by rcases hdeg with rfl | rfl <;> simp [ε]
  set γ : ℝ → S := fun θ => γ₀ (ε * θ) with hγ
  have hεk : ∀ k : ℤ, ε * k = ((d * k : ℤ) : ℝ) := fun k => by simp [ε]
  obtain ⟨δ, x, hδ, hδd, hδp, hδi, hδr, hx, hx1, hxfac⟩ :=
    exists_coordinate_strip (γ := γ) (u := fun p => ε * u p) hπK hd
      ((hg.continuous.comp Circle.exp.continuous).comp (by fun_prop))
      (fun θ => ((hγeq _ _).2 ⟨d, by simp [ε]; ring⟩).symm)
      (fun θ θ' e => by
        obtain ⟨k, hk⟩ := (hγeq _ _).1 e
        refine ⟨d * k, ?_⟩
        rw [← hεk]
        linear_combination ε * hk + (θ - θ') * hεε)
      (hu.const_mul ε).continuousOn
      (fun t s hs => by rw [hud t s hs, mul_add, hεε])
      (fun p hpK => by
        show π p = γ₀ (ε * (ε * u p))
        rw [← mul_assoc, hεε, one_mul]
        exact hγ₀u p hpK)
  have hrγ : range γ = range γ₀ := by
    refine Subset.antisymm (range_subset_iff.2 fun θ => ⟨ε * θ, rfl⟩)
      (range_subset_iff.2 fun θ => ⟨ε * θ, ?_⟩)
    simp [γ, ← mul_assoc, hεε]
  have hrangeδ : range δ = π '' K := hδr.trans (hrγ.trans (hrange.trans hgr))
  refine ⟨δ, x, hδ, hδd, hδp, hδi, fun t => ?_, hrangeδ.trans himg.symm, hx, hx1, hxfac,
      fun X => ?_⟩
  · obtain ⟨p, hpK, hpt⟩ := hrangeδ.subset (mem_range_self t)
    by_contra hcon
    exact hint p hpK (hpt ▸ (I.isInteriorPoint_or_isBoundaryPoint (δ t)).resolve_left hcon)
  have hxk : ∀ (t : ℝ) (k : ℤ), ∀ s ∈ Icc (-1 : ℝ) 1, x (t + k, s) = x (t, s) + k := by
    intro t k s hs
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      rw [← add_assoc, hx1 _ s hs, ih]
      ring
    | pred k ih =>
      have := hx1 (t + ((-k - 1 : ℤ) : ℝ)) s hs
      push_cast at ih this ⊢
      rw [show t + (-(k : ℝ) - 1) + 1 = t + -(k : ℝ) by ring, ih] at this
      linarith
  convert ordConnected_fibre_bandPiece hp hf (Sum.inl i) (δ X) using 1
  ext h
  constructor
  · rintro ⟨p, ⟨hpK, rfl⟩, rfl⟩
    exact ⟨p, hpK, Prod.ext (hxfac hpK) rfl⟩
  · rintro ⟨p, hpK, hpe⟩
    obtain ⟨k, hk⟩ := hδi X (x p) ((congrArg Prod.fst hpe).symm.trans (hxfac hpK))
    refine ⟨(p.1 - k, p.2), ⟨⟨mem_univ _, hpK.2⟩, ?_⟩, ?_⟩
    · have h1 := hxk (p.1 - k) k p.2 hpK.2
      rw [sub_add_cancel] at h1
      linarith
    · have h2 := hb.apply_add_int i (p.1 - k) p.2 k
      rw [sub_add_cancel] at h2
      show (c i (p.1 - k, p.2)).2 = h
      rw [← h2]
      exact congrArg Prod.snd hpe

end Skein.MullerSmoothing
