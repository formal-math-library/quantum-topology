/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Family
import Canon.Lemmas.Skein.FaceLiftPieces

/-!
# The lifts of a cut tangle are the labellings of its wall ends

A surface `S` is cut along a wall `c` into pieces `S₀ f` with maps `χ f : S₀ f → S`, and `T` is
a stated tangle of `S` whose bands are cut by the wall into bands of the pieces.  Then the lifts
of `T` to the pieces (`Skein.StatedTangle.IsCutLift`) correspond to the labellings of the wall
ends of `T`, the points of `T` over the wall: the lift with the labelling `Λ` has, in every
piece, the preimage of the bands of `T` as its bands and the preimage of the ends of `T` and of
`Λ` as its ends.

What is used of the cut and of the tangle is gathered in the structure `Skein.IsTangleCut`; that
a tangle crossing the wall vertically and transversally has these properties is the geometric
part of the cutting, which is not in this file.

## Main definitions

* `Skein.IsTangleCut χ c T`: the maps `χ f` cut the stated tangle `T` along the wall `c`.
* `Skein.IsTangleCut.lift h hΛ`: the lift of the cut tangle with the labelling `Λ`.

## Main results

* `Skein.IsWallLabelling.mem_iff_of_isPreconnected`: a labelling is constant on connected sets.
* `Skein.IsTangleCut.isWallLabelling_wallLabels`: the states on the wall of a lift form a
  labelling of the wall ends.
* `Skein.IsTangleCut.isCutLift_lift`, `Skein.IsTangleCut.wallLabels_lift`,
  `Skein.IsTangleCut.eq_lift`, `Skein.IsTangleCut.existsUnique_isCutLift`: exactly one lift for
  every labelling, the lift with this labelling.
* `Skein.IsTangleCut.exists_isCutLift`: there is a lift.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type u} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]
  {F : Type*} {S₀ : F → Type u} [∀ f, TopologicalSpace (S₀ f)] [∀ f, ChartedSpace H (S₀ f)]
  [∀ f, IsManifold I ∞ (S₀ f)] {χ : ∀ f, S₀ f → S} {c : Set S}

/-! ### Labellings -/

omit [ChartedSpace H S] in
/-- **A labelling is constant on connected sets.**  Two points of a connected subset of a
labelled set have the same state. -/
theorem IsWallLabelling.mem_iff_of_isPreconnected {W : Set (S × ℝ)} {Λ : ℤˣ → Set (S × ℝ)}
    (hΛ : IsWallLabelling W Λ) {V : Set (S × ℝ)} (hV : IsPreconnected V) (hVW : V ⊆ W)
    {p q : S × ℝ} (hp : p ∈ V) (hq : q ∈ V) (l : ℤˣ) : p ∈ Λ l ↔ q ∈ Λ l := by
  have key : ∀ {p q : S × ℝ}, p ∈ V → q ∈ V → p ∈ Λ l → q ∈ Λ l := by
    intro p q hp hq hl
    have hcl : IsClosed (⋃ l' ∈ {l' : ℤˣ | l' ≠ l}, Λ l') :=
      (Set.toFinite _).isClosed_biUnion fun l' _ => hΛ.2.2 l'
    have hcov : V ⊆ Λ l ∪ ⋃ l' ∈ {l' : ℤˣ | l' ≠ l}, Λ l' := by
      intro x hx
      obtain ⟨l', hl', -⟩ := hΛ.2.1 x (hVW hx)
      by_cases hll : l' = l
      · exact Or.inl (hll ▸ hl')
      · exact Or.inr (mem_biUnion (show l' ∈ {l' : ℤˣ | l' ≠ l} from hll) hl')
    have hdis : V ∩ (Λ l ∩ ⋃ l' ∈ {l' : ℤˣ | l' ≠ l}, Λ l') = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro x ⟨hx, h1, h2⟩
      obtain ⟨l', hl', h3⟩ := mem_iUnion₂.1 h2
      exact hl' ((hΛ.2.1 x (hVW hx)).unique h3 h1)
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hV) _ _ (hΛ.2.2 l) hcl hcov hdis
      with h1 | h1
    · exact h1 hq
    · exfalso
      obtain ⟨l', hl', h3⟩ := mem_iUnion₂.1 (h1 hp)
      exact hl' ((hΛ.2.1 p (hVW hp)).unique h3 hl)
  exact ⟨key hp hq, key hq hp⟩

/-! ### Tangles cut by a wall -/

/-- The maps `χ f : S₀ f → S` *cut the stated tangle `T` along the wall `c`*: what the labelling
of lifts uses of a cut of the surface and of a tangle transverse to its wall.

* `c` does not meet the boundary of `S`, and a point of a piece is a boundary point exactly when
  it goes to `c` or to the boundary of `S`;
* every point of `c` has a point of a piece over it;
* the preimage of the band set of `T` in every piece is the band set of a tangle of the piece;
* the points of `T` over `c` form finitely many vertical segments. -/
structure IsTangleCut (χ : ∀ f, S₀ f → S) (c : Set S) (T : StatedSurfaceTangle I S) : Prop where
  disjoint_boundary : Disjoint c (I.boundary S)
  mem_boundary_iff : ∀ f (y : S₀ f),
    y ∈ I.boundary (S₀ f) ↔ χ f y ∈ c ∨ χ f y ∈ I.boundary S
  exists_apply_eq : ∀ x ∈ c, ∃ f, ∃ y : S₀ f, χ f y = x
  exists_param : ∀ f, ∃ (n₀ m₀ : ℕ) (C₀ : Fin n₀ → ℝ × ℝ → S₀ f × ℝ)
    (A₀ : Fin m₀ → ℝ × ℝ → S₀ f × ℝ), IsTangleParam I (I.boundary (S₀ f)) C₀ A₀ ∧
      bandSystemSet C₀ A₀ = Prod.map (χ f) id ⁻¹' T.1.1
  wallEnds_eq : ∃ (k : ℕ) (x : Fin k → S) (lo hi : Fin k → ℝ),
    wallEnds c T = ⋃ i, {x i} ×ˢ Icc (lo i) (hi i)

namespace IsTangleCut

variable {T : StatedSurfaceTangle I S}

omit [∀ f, IsManifold I ∞ (S₀ f)] in
/-- A point that carries a state of the wall lies over the wall, a point that carries a state
of the tangle lies over the boundary; so a point has at most one state of either kind. -/
theorem eq_of_mem_union (h : IsTangleCut χ c T) {Λ : ℤˣ → Set (S × ℝ)}
    (hΛ : IsWallLabelling (wallEnds c T) Λ) {q : S × ℝ} {l l' : ℤˣ}
    (hl : q ∈ Λ l ∪ T.1.2 l) (hl' : q ∈ Λ l' ∪ T.1.2 l') : l = l' := by
  have hdis := Set.disjoint_left.1 h.disjoint_boundary
  rcases hl with hl | hl <;> rcases hl' with hl' | hl'
  · exact (hΛ.2.1 q (hΛ.1 l hl)).unique hl hl'
  · exact absurd (T.fst_mem_of_mem_ends hl') (hdis (hΛ.1 l hl).2)
  · exact absurd (T.fst_mem_of_mem_ends hl) (hdis (hΛ.1 l' hl').2)
  · exact T.eq_of_mem_ends hl hl'

omit [∀ f, IsManifold I ∞ (S₀ f)] in
/-- **The piece of a cut tangle with a labelling.**  In every piece, the preimage of the bands
of the tangle, with the preimages of the states of the tangle and of a labelling of its wall
ends as states, is a stated tangle. -/
theorem isStatedTangle_preimage [T2Space S] (h : IsTangleCut χ c T) {Λ : ℤˣ → Set (S × ℝ)}
    (hΛ : IsWallLabelling (wallEnds c T) Λ) (f : F) :
    IsStatedTangle I (I.boundary (S₀ f)) ℤˣ (Prod.map (χ f) id ⁻¹' T.1.1)
      fun l => Prod.map (χ f) id ⁻¹' (Λ l ∪ T.1.2 l) := by
  obtain ⟨n₀, m₀, C₀, A₀, hp, hB⟩ := h.exists_param f
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the ends of the rectangles of the piece and their images
  set y : Fin m₀ × Bool → S₀ f := fun e => (A₀ e.1 (endParam e.2, 0)).1 with hy
  set g : Fin m₀ × Bool → ℝ → ℝ := fun e s => (A₀ e.1 (endParam e.2, s)).2 with hg
  have hend : ∀ (e : Fin m₀ × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      A₀ e.1 (endParam e.2, s) = (y e, g e s) := fun e s hs =>
    Prod.ext (hp.2.1 e.1 _ (endParam_mem e.2) s hs).2 rfl
  have hyb : ∀ e, y e ∈ I.boundary (S₀ f) := fun e =>
    (hp.2.1 e.1 _ (endParam_mem e.2) 0 h0).1
  have hmem : ∀ e s, s ∈ Icc (-1 : ℝ) 1 → (χ f (y e), g e s) ∈ T.1.1 := by
    intro e s hs
    have h1 : (y e, g e s) ∈ bandSystemSet C₀ A₀ := by
      rw [← hend e s hs]
      exact Or.inr (mem_iUnion.2 ⟨e.1, _, endParam_mem_bandRect e.2 hs, rfl⟩)
    rw [hB] at h1
    exact h1
  have hgc : ∀ e, ContinuousOn (g e) (Icc (-1 : ℝ) 1) := fun e =>
    continuous_snd.comp_continuousOn ((hp.1.2.1 e.1).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun _ hs => endParam_mem_bandRect e.2 hs)
  have hV : ∀ e, IsPreconnected ((fun s => (χ f (y e), g e s)) '' Icc (-1 : ℝ) 1) := fun e =>
    isPreconnected_Icc.image _ (continuousOn_const.prodMk (hgc e))
  -- the state of an end
  have hex : ∀ e, ∃ l, (χ f (y e), g e 0) ∈ Λ l ∪ T.1.2 l := by
    intro e
    rcases (h.mem_boundary_iff f (y e)).1 (hyb e) with hc | hb
    · obtain ⟨l, hl, -⟩ := hΛ.2.1 (χ f (y e), g e 0) ⟨hmem e 0 h0, hc⟩
      exact ⟨l, Or.inl hl⟩
    · obtain ⟨l, hl⟩ := T.exists_mem_ends (hmem e 0 h0) hb
      exact ⟨l, Or.inr hl⟩
  choose σ₀ hσ₀ using hex
  have hσ : ∀ e s, s ∈ Icc (-1 : ℝ) 1 →
      (χ f (y e), g e s) ∈ Λ (σ₀ e) ∪ T.1.2 (σ₀ e) := by
    intro e s hs
    have hs0 : (χ f (y e), g e 0) ∈ (fun s => (χ f (y e), g e s)) '' Icc (-1 : ℝ) 1 :=
      ⟨0, h0, rfl⟩
    have hss : (χ f (y e), g e s) ∈ (fun s => (χ f (y e), g e s)) '' Icc (-1 : ℝ) 1 :=
      ⟨s, hs, rfl⟩
    rcases hσ₀ e with hl | hl
    · have hc : χ f (y e) ∈ c := (hΛ.1 _ hl).2
      refine Or.inl ((hΛ.mem_iff_of_isPreconnected (hV e) ?_ hs0 hss (σ₀ e)).1 hl)
      rintro _ ⟨s', hs', rfl⟩
      exact ⟨hmem e s' hs', hc⟩
    · have hb : χ f (y e) ∈ I.boundary S := T.fst_mem_of_mem_ends hl
      refine Or.inr ((T.mem_ends_iff_of_isPreconnected (hV e) ?_ hs0 hss (σ₀ e)).1 hl)
      rintro _ ⟨s', hs', rfl⟩
      exact ⟨hmem e s' hs', TangleStack.mem_boundary_prod_real_iff.2 hb⟩
  refine ⟨n₀, m₀, C₀, A₀, fun j b => σ₀ (j, b), hp, hB.symm, ?_⟩
  funext l
  ext p
  rw [mem_bandEnds_iff]
  constructor
  · intro hpl
    have hpl' : (χ f p.1, p.2) ∈ Λ l ∪ T.1.2 l := hpl
    have hpT : (χ f p.1, p.2) ∈ T.1.1 :=
      hpl'.elim (fun h1 => (hΛ.1 l h1).1) fun h1 => (T.ends_subset_inter_boundary l h1).1
    have hpb : p.1 ∈ I.boundary (S₀ f) :=
      (h.mem_boundary_iff f p.1).2
        (hpl'.elim (fun h1 => Or.inl (hΛ.1 l h1).2) fun h1 => Or.inr (T.fst_mem_of_mem_ends h1))
    have hpB : p ∈ bandSystemSet C₀ A₀ := by
      rw [hB]
      exact hpT
    obtain ⟨j, t, ht, s, hs, hq⟩ := hp.exists_end_of_mem_boundary hpB
      (TangleStack.mem_boundary_prod_real_iff.2 hpb)
    obtain ⟨b, rfl⟩ : ∃ b, endParam b = t := by
      rcases ht with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    have hq' : p = (y (j, b), g (j, b) s) := hq.symm.trans (hend (j, b) s hs)
    have h2 := hσ (j, b) s hs
    rw [hq'] at hpl'
    exact ⟨(j, b), h.eq_of_mem_union hΛ h2 hpl', s, hs, hq⟩
  · rintro ⟨e, rfl, s, hs, rfl⟩
    change Prod.map (χ f) id (A₀ e.1 (endParam e.2, s)) ∈ Λ (σ₀ (e.1, e.2)) ∪ T.1.2 (σ₀ (e.1, e.2))
    rw [hend e s hs]
    exact hσ e s hs

variable [T2Space S] [∀ f, T2Space (S₀ f)]

/-- **The states on the wall of a lift form a labelling.**  If the family `T₀` is a lift of the
cut tangle `T`, then every point of `T` over the wall has exactly one state in `T₀`, the same in
the pieces on both sides, and the state is constant on each segment of the wall ends. -/
theorem isWallLabelling_wallLabels (h : IsTangleCut χ c T)
    {T₀ : ∀ f, StatedSurfaceTangle I (S₀ f)} (hT₀ : StatedTangle.IsCutLift χ T T₀) :
    IsWallLabelling (wallEnds c T) (wallLabels χ c T₀) := by
  obtain ⟨k, x, lo, hi, hW⟩ := h.wallEnds_eq
  have hsub : ∀ i, ({x i} ×ˢ Icc (lo i) (hi i) : Set (S × ℝ)) ⊆ wallEnds c T := fun i =>
    hW ▸ subset_iUnion (fun i => ({x i} ×ˢ Icc (lo i) (hi i) : Set (S × ℝ))) i
  have hW1 : ∀ l, wallLabels χ c T₀ l ⊆ wallEnds c T := by
    rintro l q ⟨hqc, f, y, hy, hl⟩
    have h1 : (y, q.2) ∈ (T₀ f).1.1 := ((T₀ f).ends_subset_inter_boundary l hl).1
    rw [hT₀.1 f] at h1
    have h2 : (χ f y, q.2) ∈ T.1.1 := h1
    rw [hy] at h2
    exact ⟨h2, hqc⟩
  -- a segment of the wall ends has one state
  have hall : ∀ l i, ∀ q ∈ ({x i} ×ˢ Icc (lo i) (hi i) : Set (S × ℝ)),
      q ∈ wallLabels χ c T₀ l → ({x i} ×ˢ Icc (lo i) (hi i) : Set (S × ℝ)) ⊆
        wallLabels χ c T₀ l := by
    rintro l i q hq ⟨hqc, f, y, hy, hl⟩ q' hq'
    have hqx : q.1 = x i := hq.1
    have hq'x : q'.1 = x i := hq'.1
    have hyx : χ f y = x i := hy.trans hqx
    have hxc : x i ∈ c := hqx ▸ hqc
    refine ⟨hq'x ▸ hxc, f, y, hyx.trans hq'x.symm, ?_⟩
    have hVc : IsPreconnected ((fun t : ℝ => (y, t)) '' Icc (lo i) (hi i)) :=
      isPreconnected_Icc.image _ (by fun_prop : Continuous fun t : ℝ => (y, t)).continuousOn
    have hVs : (fun t : ℝ => (y, t)) '' Icc (lo i) (hi i) ⊆
        (T₀ f).1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S₀ f × ℝ) := by
      rintro _ ⟨t, ht, rfl⟩
      constructor
      · rw [hT₀.1 f]
        change (χ f y, t) ∈ T.1.1
        rw [hyx]
        exact (hsub i (show ((x i, t) : S × ℝ) ∈ _ from ⟨rfl, ht⟩)).1
      · exact TangleStack.mem_boundary_prod_real_iff.2
          ((h.mem_boundary_iff f y).2 (Or.inl (hyx ▸ hxc)))
    exact ((T₀ f).mem_ends_iff_of_isPreconnected hVc hVs ⟨q.2, hq.2, rfl⟩ ⟨q'.2, hq'.2, rfl⟩
      l).1 hl
  refine ⟨hW1, fun q hq => ?_, fun l => ?_⟩
  · obtain ⟨f, y, hy⟩ := h.exists_apply_eq q.1 hq.2
    have h1 : (y, q.2) ∈ (T₀ f).1.1 := by
      rw [hT₀.1 f]
      change (χ f y, q.2) ∈ T.1.1
      rw [hy]
      exact hq.1
    have h2 : y ∈ I.boundary (S₀ f) := (h.mem_boundary_iff f y).2 (Or.inl (hy ▸ hq.2))
    obtain ⟨l, hl⟩ := (T₀ f).exists_mem_ends h1 h2
    refine ⟨l, ⟨hq.2, f, y, hy, hl⟩, ?_⟩
    rintro l' ⟨-, g, y', hy', hl'⟩
    have h3 : (y, q.2) ∈ (T₀ f).1.2 l' :=
      (hT₀.2.2 g f l' (y', q.2) (y, q.2) (hy'.trans hy.symm) rfl).1 hl'
    exact (T₀ f).eq_of_mem_ends h3 hl
  · have hrec : wallLabels χ c T₀ l =
        ⋃ i ∈ {i | ({x i} ×ˢ Icc (lo i) (hi i) : Set (S × ℝ)) ⊆ wallLabels χ c T₀ l},
          ({x i} ×ˢ Icc (lo i) (hi i) : Set (S × ℝ)) := by
      refine Subset.antisymm (fun q hq => ?_) (iUnion₂_subset fun i hi => hi)
      have hqW : q ∈ ⋃ i, ({x i} ×ˢ Icc (lo i) (hi i) : Set (S × ℝ)) := hW ▸ hW1 l hq
      obtain ⟨i, hqi⟩ := mem_iUnion.1 hqW
      exact mem_biUnion (show i ∈ {i | ({x i} ×ˢ Icc (lo i) (hi i) : Set (S × ℝ)) ⊆
        wallLabels χ c T₀ l} from hall l i q hqi hq) hqi
    rw [hrec]
    exact (Set.toFinite _).isClosed_biUnion fun i _ => isClosed_singleton.prod isClosed_Icc

omit [∀ f, T2Space (S₀ f)] in
/-- The *lift of the cut tangle `T` with the labelling `Λ`* of its wall ends: in the piece `f`
its bands are the preimage of the bands of `T`, and its ends with the state `l` are the preimage
of the ends of `T` with the state `l` and of the wall ends labelled `l`. -/
def lift (h : IsTangleCut χ c T) {Λ : ℤˣ → Set (S × ℝ)}
    (hΛ : IsWallLabelling (wallEnds c T) Λ) (f : F) : StatedSurfaceTangle I (S₀ f) :=
  ⟨(Prod.map (χ f) id ⁻¹' T.1.1, fun l => Prod.map (χ f) id ⁻¹' (Λ l ∪ T.1.2 l)),
    h.isStatedTangle_preimage hΛ f⟩

omit [∀ f, T2Space (S₀ f)] in
/-- The lift with a labelling is a lift. -/
theorem isCutLift_lift (h : IsTangleCut χ c T) {Λ : ℤˣ → Set (S × ℝ)}
    (hΛ : IsWallLabelling (wallEnds c T) Λ) : StatedTangle.IsCutLift χ T (h.lift hΛ) := by
  have hdis := Set.disjoint_left.1 h.disjoint_boundary
  refine ⟨fun f => rfl, ?_, ?_⟩
  · intro f l p hpb
    change (χ f p.1, p.2) ∈ Λ l ∪ T.1.2 l ↔ _
    constructor
    · rintro (h1 | h1)
      · exact absurd hpb (hdis (hΛ.1 l h1).2)
      · exact h1
    · exact fun h1 => Or.inr h1
  · intro f g l p q hpq hh
    change (χ f p.1, p.2) ∈ Λ l ∪ T.1.2 l ↔ (χ g q.1, q.2) ∈ Λ l ∪ T.1.2 l
    rw [hpq, hh]

omit [∀ f, T2Space (S₀ f)] in
/-- The states on the wall of the lift with the labelling `Λ` are `Λ`. -/
theorem wallLabels_lift (h : IsTangleCut χ c T) {Λ : ℤˣ → Set (S × ℝ)}
    (hΛ : IsWallLabelling (wallEnds c T) Λ) : wallLabels χ c (h.lift hΛ) = Λ := by
  have hdis := Set.disjoint_left.1 h.disjoint_boundary
  funext l
  ext q
  constructor
  · rintro ⟨hqc, f, y, hy, hl⟩
    have h1 : (χ f y, q.2) ∈ Λ l ∪ T.1.2 l := hl
    rw [hy] at h1
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd (T.fst_mem_of_mem_ends h1) (hdis hqc)
  · intro hq
    have hqc : q.1 ∈ c := (hΛ.1 l hq).2
    obtain ⟨f, y, hy⟩ := h.exists_apply_eq q.1 hqc
    refine ⟨hqc, f, y, hy, ?_⟩
    change (χ f y, q.2) ∈ Λ l ∪ T.1.2 l
    rw [hy]
    exact Or.inl hq

omit [∀ f, T2Space (S₀ f)] in
/-- **A lift is determined by its states on the wall**: a lift whose states on the wall form the
labelling `Λ` is the lift with the labelling `Λ`. -/
theorem eq_lift (h : IsTangleCut χ c T) {Λ : ℤˣ → Set (S × ℝ)}
    (hΛ : IsWallLabelling (wallEnds c T) Λ) {T₀ : ∀ f, StatedSurfaceTangle I (S₀ f)}
    (hT₀ : StatedTangle.IsCutLift χ T T₀) (hlab : wallLabels χ c T₀ = Λ) : T₀ = h.lift hΛ := by
  funext f
  refine Subtype.ext (Prod.ext (hT₀.1 f) (funext fun l => ?_))
  ext p
  change p ∈ (T₀ f).1.2 l ↔ (χ f p.1, p.2) ∈ Λ l ∪ T.1.2 l
  constructor
  · intro hp
    have hpb : p.1 ∈ I.boundary (S₀ f) := (T₀ f).fst_mem_of_mem_ends hp
    rcases (h.mem_boundary_iff f p.1).1 hpb with hc | hb
    · refine Or.inl ?_
      rw [← hlab]
      exact ⟨hc, f, p.1, rfl, hp⟩
    · exact Or.inr ((hT₀.2.1 f l p hb).1 hp)
  · rintro (h1 | h1)
    · rw [← hlab] at h1
      obtain ⟨-, g, y, hy, hl⟩ := h1
      exact (hT₀.2.2 g f l (y, p.2) p hy rfl).1 hl
    · exact (hT₀.2.1 f l p (T.fst_mem_of_mem_ends h1)).2 h1

omit [∀ f, T2Space (S₀ f)] in
/-- **The cutting lemma.**  A cut tangle has exactly one lift for every labelling of its wall
ends: in every piece its bands are the preimage of the bands of the tangle, and its ends with a
given state are the preimage of the ends of the tangle and of the wall ends with this state. -/
theorem existsUnique_isCutLift (h : IsTangleCut χ c T) {Λ : ℤˣ → Set (S × ℝ)}
    (hΛ : IsWallLabelling (wallEnds c T) Λ) :
    ∃! T₀ : ∀ f, StatedSurfaceTangle I (S₀ f),
      StatedTangle.IsCutLift χ T T₀ ∧ wallLabels χ c T₀ = Λ :=
  ⟨h.lift hΛ, ⟨h.isCutLift_lift hΛ, h.wallLabels_lift hΛ⟩, fun _ hT₀ => h.eq_lift hΛ hT₀.1 hT₀.2⟩

omit [∀ f, T2Space (S₀ f)] in
/-- **A cut tangle has a lift**: the one whose wall ends all carry the state `+`. -/
theorem exists_isCutLift (h : IsTangleCut χ c T) :
    ∃ T₀ : ∀ f, StatedSurfaceTangle I (S₀ f), StatedTangle.IsCutLift χ T T₀ := by
  obtain ⟨k, x, lo, hi, hW⟩ := h.wallEnds_eq
  have hcl : IsClosed (wallEnds c T) := by
    rw [hW]
    exact isClosed_iUnion_of_finite fun i => isClosed_singleton.prod isClosed_Icc
  have hΛ : IsWallLabelling (wallEnds c T) fun l => if l = 1 then wallEnds c T else ∅ := by
    refine ⟨fun l => ?_, fun p hp => ⟨1, by simpa using hp, fun l hl => ?_⟩, fun l => ?_⟩
    · by_cases hl : l = 1 <;> simp [hl]
    · by_contra hne
      simp [hne] at hl
    · by_cases hl : l = 1 <;> simp [hl, hcl]
  obtain ⟨T₀, ⟨hT₀, -⟩, -⟩ := h.existsUnique_isCutLift hΛ
  exact ⟨T₀, hT₀⟩

end IsTangleCut

end Skein
