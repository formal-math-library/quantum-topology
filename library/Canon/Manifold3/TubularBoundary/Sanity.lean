/-
Tests for the boundary of a tubular neighbourhood of a surface.
-/
import Canon.Lemmas.Manifold3.MoebiusDouble
import Canon.Lemmas.Manifold3.TubularBoundaryBicollar
import Canon.Lemmas.Manifold3.TubularBoundaryFlow
import Canon.Lemmas.Manifold3.TubularBoundaryModels
import Canon.Lemmas.Manifold3.TubularBoundaryUnique
import Canon.Lemmas.Topology.PlaneArcs
import Canon.Manifold3.TubularBoundary
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Set.Card
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UnitInterval

/-!
# Tests for `Manifold3.IsTubularBoundary`

General facts: if `D` is the boundary of a tubular neighbourhood of `S`, then `S` and `D` are
disjoint closed sets, `D` carries a continuous involution without fixed points, and `D` maps onto
`S` by a closed continuous map whose fibres have two points.  The notion is carried along by
homeomorphisms of the ambient space.

Examples:

* the origin of the real line, with `D = {1, -1}`;
* a compact two-sided surface with a bicollar neighbourhood: `D` is the two ends of the
  bicollar, two parallel copies of the surface; in particular the meridian disc of the solid
  torus, for which `D` is not connected;
* the Möbius band in the open solid torus, a one-sided surface: `D` is a connected annulus;
* a half plane in the half space, a surface that meets the boundary: `D` is two parallel half
  planes, and the segments over the edge lie in the boundary.

The boundary of a tubular neighbourhood is bicollared, by a closed embedding.  For a properly
embedded surface of a 3-manifold it is a properly embedded surface, and it is unique: the boundaries
of any two tubular neighbourhoods of the surface are carried to each other by a homeomorphism of the
3-manifold that fixes the surface.

Non-examples: a segment whose ends are approached by isolated points from outside has a frontier
without outer collar; a single point is never a tubular boundary, a point of the plane, which has
codimension two, has no tubular boundary at all, and two parallel half planes pulled off the
boundary of the half space are no tubular boundary of a half plane that meets it.
-/

namespace Manifold3.TubularBoundarySanity

open Set Function

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A surface is disjoint from the boundary of its tubular neighbourhood. -/
theorem disjoint_of_isTubularBoundary {S D : Set M} (hSD : IsTubularBoundary S D) :
    Disjoint S D := by
  obtain ⟨τ, h, -, -, -, -, h1, hinj, hS, -⟩ := hSD
  refine disjoint_left.2 fun p hpS hpD => ?_
  rw [← hS] at hpS
  obtain ⟨x, rfl⟩ := hpS
  have hx : h (x, 0) = h (⟨h (x, 0), hpD⟩, 1) := (h1 ⟨h (x, 0), hpD⟩).symm
  exact zero_ne_one ((hinj x ⟨_, hpD⟩ 0 1).1 hx).1

/-- The boundary of a tubular neighbourhood carries a continuous involution without fixed
points: the exchange of the two end points of each fibre. -/
theorem exists_involution_of_isTubularBoundary {S D : Set M} (hSD : IsTubularBoundary S D) :
    ∃ τ : D → D, Continuous τ ∧ Involutive τ ∧ ∀ x, τ x ≠ x := by
  obtain ⟨τ, h, hτ, hfix, -, -, -, hinj, -, -⟩ := hSD
  refine ⟨τ, hτ, fun x => ?_, hfix⟩
  have h1 : h (x, 0) = h (τ x, 0) := (hinj x (τ x) 0 0).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  rcases ((hinj (τ x) x 0 0).1 h1.symm).2 with h2 | ⟨-, h2⟩
  · exact absurd h2 (hfix x)
  · exact h2.symm

/-- A surface with a tubular neighbourhood is closed, and so is the boundary of the
neighbourhood. -/
theorem isClosed_of_isTubularBoundary {S D : Set M} (hSD : IsTubularBoundary S D) :
    IsClosed S ∧ IsClosed D := by
  obtain ⟨τ, h, -, -, hh, hcl, h1, -, hS, -⟩ := hSD
  have hlevel : ∀ t : unitInterval, IsClosed (h '' {p : D × unitInterval | p.2 = t}) := fun t =>
    hcl _ (isClosed_eq continuous_snd continuous_const)
  constructor
  · have : S = h '' {p : D × unitInterval | p.2 = 0} := by
      rw [← hS]
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(x, 0), rfl, rfl⟩
      · rintro ⟨⟨x, t⟩, ht, rfl⟩
        have ht' : t = 0 := ht
        exact ⟨x, by rw [ht']⟩
    rw [this]
    exact hlevel 0
  · have : D = h '' {p : D × unitInterval | p.2 = 1} := by
      ext y
      constructor
      · intro hy
        exact ⟨(⟨y, hy⟩, 1), rfl, h1 _⟩
      · rintro ⟨⟨x, t⟩, ht, rfl⟩
        have ht' : t = 1 := ht
        rw [ht', h1]
        exact x.2
    rw [this]
    exact hlevel 1

/-- The boundary of a tubular neighbourhood covers the surface twice: there is a continuous
closed map of `D` onto `S` all of whose fibres have exactly two points. -/
theorem exists_double_cover_of_isTubularBoundary {S D : Set M} (hSD : IsTubularBoundary S D) :
    ∃ p : D → S, Continuous p ∧ IsClosedMap p ∧ Surjective p ∧ ∀ s, (p ⁻¹' {s}).ncard = 2 := by
  obtain ⟨τ, h, -, hfix, hh, hcl, -, hinj, hS, -⟩ := hSD
  have hmem : ∀ x : D, h (x, 0) ∈ S := fun x => hS ▸ mem_range_self x
  have hcont : Continuous fun x : D => h (x, 0) := by fun_prop
  refine ⟨fun x => ⟨h (x, 0), hmem x⟩, hcont.subtype_mk _, ?_, ?_, ?_⟩
  · intro C hC
    have himg : (Subtype.val : S → M) '' ((fun x : D => (⟨h (x, 0), hmem x⟩ : S)) '' C) =
        h '' {p : D × unitInterval | p.1 ∈ C ∧ p.2 = 0} := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨(x, 0), ⟨hx, rfl⟩, rfl⟩
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
        have ht' : t = 0 := ht
        exact ⟨_, ⟨x, hx, rfl⟩, by rw [ht']⟩
    have hcl' : IsClosed (h '' {p : D × unitInterval | p.1 ∈ C ∧ p.2 = 0}) :=
      hcl _ ((hC.preimage continuous_fst).inter (isClosed_eq continuous_snd continuous_const))
    rw [← himg] at hcl'
    exact (Topology.IsInducing.subtypeVal.isClosed_iff).2 ⟨_, hcl', by
      rw [preimage_image_eq _ Subtype.val_injective]⟩
  · rintro ⟨s, hs⟩
    rw [← hS] at hs
    obtain ⟨x, rfl⟩ := hs
    exact ⟨x, rfl⟩
  · rintro ⟨s, hs⟩
    have hs' := hs
    rw [← hS] at hs'
    obtain ⟨x, rfl⟩ := hs'
    have hfib : (fun x : D => (⟨h (x, 0), hmem x⟩ : S)) ⁻¹' {⟨h (x, 0), hs⟩} = {x, τ x} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq, mem_insert_iff]
      constructor
      · intro hy
        rcases ((hinj x y 0 0).1 hy.symm).2 with h2 | ⟨-, h2⟩
        · exact Or.inl h2.symm
        · exact Or.inr h2
      · rintro (rfl | rfl)
        · rfl
        · exact ((hinj x (τ x) 0 0).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩).symm
    rw [hfib]
    exact ncard_pair (hfix x).symm

/-- The empty set is the boundary of a tubular neighbourhood of the empty surface. -/
theorem isTubularBoundary_empty : IsTubularBoundary (∅ : Set M) ∅ := by
  refine ⟨id, fun p => (p.1 : M), continuous_id, fun x => x.2.elim, by fun_prop, ?_,
    fun x => x.2.elim, fun x => x.2.elim, ?_, ?_, fun p => (p.1 : M), by fun_prop, ?_,
    fun p => p.1.2.elim, fun x => x.2.elim, ?_, empty_subset _⟩
  · intro C _
    have hC : (fun p : (∅ : Set M) × unitInterval => (p.1 : M)) '' C = ∅ := by
      rw [image_eq_empty]
      exact eq_empty_of_forall_notMem fun p _ => p.1.2
    rw [hC]
    exact isClosed_empty
  · exact range_eq_empty_iff.2 ⟨fun x => x.2⟩
  · rw [range_eq_empty_iff.2 ⟨fun p : (∅ : Set M) × unitInterval => p.1.2⟩, frontier_empty]
  · intro C _
    rw [image_eq_empty.2 (eq_empty_of_forall_notMem fun p _ => p.1.2)]
    exact isClosed_empty
  · rw [range_eq_empty_iff.2 ⟨fun p : (∅ : Set M) × unitInterval => p.1.2⟩, inter_self]

/-- Only the empty surface has an empty tubular boundary, and conversely. -/
theorem eq_empty_iff_of_isTubularBoundary {S D : Set M} (hSD : IsTubularBoundary S D) :
    S = ∅ ↔ D = ∅ := by
  obtain ⟨τ, h, -, -, -, -, -, -, hS, -⟩ := hSD
  constructor
  · intro hS'
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have : h (⟨x, hx⟩, 0) ∈ S := hS ▸ mem_range_self (⟨x, hx⟩ : D)
    rw [hS'] at this
    exact this
  · intro hD
    rw [← hS]
    exact range_eq_empty_iff.2 ⟨fun x => eq_empty_iff_forall_notMem.1 hD _ x.2⟩

/-- A single point is never the boundary of a tubular neighbourhood: the two ends of a fibre
are different points. -/
theorem not_isTubularBoundary_of_subsingleton {S D : Set M} (hD : D.Subsingleton)
    (hne : D.Nonempty) : ¬ IsTubularBoundary S D := by
  rintro ⟨τ, h, -, hfix, -⟩
  obtain ⟨x, hx⟩ := hne
  exact hfix ⟨x, hx⟩ (Subtype.ext (hD (τ ⟨x, hx⟩).2 hx))

/-- A collar of an end is no tubular neighbourhood of it: the point `1` is not the boundary of a
tubular neighbourhood of the end `0` of the half-line. -/
theorem not_isTubularBoundary_end_ray :
    ¬ IsTubularBoundary {x : Ici (0 : ℝ) | (x : ℝ) = 0} {x : Ici (0 : ℝ) | (x : ℝ) = 1} :=
  not_isTubularBoundary_of_subsingleton (fun _ hx _ hy => Subtype.ext (hx.trans hy.symm))
    ⟨⟨1, mem_Ici.2 zero_le_one⟩, rfl⟩

/-- Tubular boundaries are carried along by homeomorphisms of the ambient space. -/
theorem isTubularBoundary_image (e : M ≃ₜ N) {S D : Set M} (hSD : IsTubularBoundary S D) :
    IsTubularBoundary (e '' S) (e '' D) :=
  hSD.image e

/-- The simplest example: the two points `1` and `-1` bound a tubular neighbourhood of the
origin of the real line, the interval `[-1, 1]`. -/
theorem isTubularBoundary_point_line : IsTubularBoundary ({0} : Set ℝ) {1, -1} := by
  have hD : ∀ x : ({1, -1} : Set ℝ), (x : ℝ) = 1 ∨ (x : ℝ) = -1 := fun x => x.2
  have hneg : ∀ x : ({1, -1} : Set ℝ), -(x : ℝ) ∈ ({1, -1} : Set ℝ) := by
    intro x
    rcases hD x with h | h <;> simp [h]
  have hcomp : CompactSpace ({1, -1} : Set ℝ) :=
    isCompact_iff_compactSpace.1 (toFinite _).isCompact
  have hgc : Continuous fun p : ({1, -1} : Set ℝ) × unitInterval =>
      (1 + (p.2 : ℝ)) * (p.1 : ℝ) := by fun_prop
  refine ⟨fun x => ⟨-(x : ℝ), hneg x⟩, fun p => (p.2 : ℝ) * (p.1 : ℝ), by fun_prop, ?_,
    by fun_prop, ?_, ?_, ?_, ?_, ?_, fun p => (1 + (p.2 : ℝ)) * (p.1 : ℝ), hgc, hgc.isClosedMap,
    ?_, fun x => by simp, ?_, ?_⟩
  · intro x hx
    have hx' : -(x : ℝ) = x := congrArg Subtype.val hx
    rcases hD x with h | h <;> rw [h] at hx' <;> norm_num at hx'
  · exact (show Continuous fun p : ({1, -1} : Set ℝ) × unitInterval => (p.2 : ℝ) * (p.1 : ℝ) by
      fun_prop).isClosedMap
  · intro x
    simp
  · intro x y s t
    have hs := s.2.1
    have ht := t.2.1
    have hxy : x = y ↔ (x : ℝ) = y := Subtype.ext_iff
    have hst : s = t ↔ (s : ℝ) = t := Subtype.ext_iff
    have hs0 : s = 0 ↔ (s : ℝ) = 0 := by rw [Subtype.ext_iff]; rfl
    have hyx : y = ⟨-(x : ℝ), hneg x⟩ ↔ (y : ℝ) = -(x : ℝ) := Subtype.ext_iff
    show (s : ℝ) * (x : ℝ) = (t : ℝ) * (y : ℝ) ↔ _
    rw [hxy, hst, hs0, hyx]
    rcases hD x with hx | hx <;> rcases hD y with hy | hy <;> rw [hx, hy]
    · constructor
      · intro h
        exact ⟨by linarith, Or.inl rfl⟩
      · rintro ⟨h, -⟩
        linarith
    · constructor
      · intro h
        have : (s : ℝ) = 0 := by linarith
        exact ⟨by linarith, Or.inr ⟨this, rfl⟩⟩
      · rintro ⟨h, h' | ⟨h', -⟩⟩
        · norm_num at h'
        · linarith
    · constructor
      · intro h
        have : (s : ℝ) = 0 := by linarith
        exact ⟨by linarith, Or.inr ⟨this, by norm_num⟩⟩
      · rintro ⟨h, h' | ⟨h', -⟩⟩
        · norm_num at h'
        · linarith
    · constructor
      · intro h
        exact ⟨by linarith, Or.inl rfl⟩
      · rintro ⟨h, -⟩
        linarith
  · ext y
    simp only [mem_range, mem_singleton_iff, Icc.coe_zero, zero_mul]
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · rintro rfl
      exact ⟨⟨1, by simp⟩, rfl⟩
  · have hrange : (range fun p : ({1, -1} : Set ℝ) × unitInterval => (p.2 : ℝ) * (p.1 : ℝ)) =
        Icc (-1 : ℝ) 1 := by
      ext u
      constructor
      · rintro ⟨⟨x, t⟩, rfl⟩
        rcases hD x with h | h <;> constructor <;> simp only [h] <;> linarith [t.2.1, t.2.2]
      · intro hu
        rcases le_total 0 u with h0 | h0
        · exact ⟨(⟨1, by simp⟩, ⟨u, h0, hu.2⟩), by simp⟩
        · exact ⟨(⟨-1, by simp⟩, ⟨-u, by linarith, by linarith [hu.1]⟩), by simp⟩
    rw [hrange, frontier_Icc (by norm_num)]
    exact pair_comm _ _
  · rintro ⟨x, s⟩ ⟨y, t⟩ h
    have hs := s.2.1
    have ht := t.2.1
    simp only at h
    rcases hD x with hx | hx <;> rcases hD y with hy | hy <;> rw [hx, hy] at h
    · exact Prod.ext (Subtype.ext (hx.trans hy.symm)) (Subtype.ext (by linarith))
    · exact absurd h (by intro h; linarith)
    · exact absurd h (by intro h; linarith)
    · exact Prod.ext (Subtype.ext (hx.trans hy.symm)) (Subtype.ext (by linarith))
  · refine Subset.antisymm ?_ fun y hy => ⟨⟨(⟨y, hy⟩, 0), by simp⟩, ⟨(⟨y, hy⟩, 1), by simp⟩⟩
    rintro y ⟨⟨⟨x, s⟩, rfl⟩, ⟨x', t⟩, h⟩
    have hs := s.2.1
    have ht := t.2.2
    have ht0 := t.2.1
    simp only at h
    obtain rfl : s = 0 := by
      refine Subtype.ext (show (s : ℝ) = 0 from ?_)
      rcases hD x with hx | hx <;> rcases hD x' with hy | hy <;> rw [hx, hy] at h <;> linarith
    simp
  · intro y hy
    refine interior_maximal (t := Ioo (-2 : ℝ) 2) ?_ isOpen_Ioo ?_
    · intro u hu
      rcases le_total 0 u with h0 | h0
      · rcases le_total u 1 with h1 | h1
        · exact Or.inr ⟨(⟨1, by simp⟩, ⟨u, h0, h1⟩), by simp⟩
        · exact Or.inl ⟨(⟨1, by simp⟩, ⟨u - 1, by linarith, by linarith [hu.2]⟩), by simp⟩
      · rcases le_total (-1) u with h1 | h1
        · exact Or.inr ⟨(⟨-1, by simp⟩, ⟨-u, by linarith, by linarith⟩), by simp⟩
        · exact Or.inl ⟨(⟨-1, by simp⟩, ⟨-u - 1, by linarith, by linarith [hu.1]⟩), by simp⟩
    · rcases hD ⟨y, hy⟩ with h | h <;> change y = _ at h <;> rw [h] <;> norm_num

/-- The levels `±1` of a bicollar of a compact two-sided surface form the boundary of a tubular
neighbourhood of it when they are the frontier of the part between them and the whole bicollar,
drawn out to the levels `±2`, surrounds them: two parallel copies of the surface. -/
theorem isTubularBoundary_of_bicollar [T2Space M] {S : Set M} (hS : IsCompact S)
    {b : S × Icc (-1 : ℝ) 1 → M} {c : S × Icc (-2 : ℝ) 2 → M} (hc : Topology.IsEmbedding c)
    (hb : Topology.IsEmbedding b)
    (hbc : ∀ (p : S × Icc (-1 : ℝ) 1) (q : S × Icc (-2 : ℝ) 2),
      q.1 = p.1 → (q.2 : ℝ) = p.2 → b p = c q)
    (h0 : ∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → b (x, t) = x)
    (hfront : frontier (range b) = b '' {p | (p.2 : ℝ) = 1 ∨ (p.2 : ℝ) = -1})
    (hnhd : b '' {p | (p.2 : ℝ) = 1 ∨ (p.2 : ℝ) = -1} ⊆ interior (range c)) :
    IsTubularBoundary S (b '' {p | (p.2 : ℝ) = 1 ∨ (p.2 : ℝ) = -1}) := by
  have hScomp : CompactSpace S := isCompact_iff_compactSpace.1 hS
  -- the inverse of the bicollar on the two ends
  let e : S × Icc (-1 : ℝ) 1 ≃ₜ range b := hb.toHomeomorph
  have hD : ∀ d : ↥(b '' {p | (p.2 : ℝ) = 1 ∨ (p.2 : ℝ) = -1}), (d : M) ∈ range b :=
    fun d => image_subset_range _ _ d.2
  obtain ⟨g, hg, hbg⟩ : ∃ g : ↥(b '' {p | (p.2 : ℝ) = 1 ∨ (p.2 : ℝ) = -1}) → S × Icc (-1 : ℝ) 1,
      Continuous g ∧ ∀ d, b (g d) = d :=
    ⟨fun d => e.symm ⟨d, hD d⟩, e.symm.continuous.comp (continuous_subtype_val.subtype_mk _),
      fun d => congrArg Subtype.val (e.apply_symm_apply ⟨d, hD d⟩)⟩
  have hgE : ∀ d, ((g d).2 : ℝ) = 1 ∨ ((g d).2 : ℝ) = -1 := by
    intro d
    obtain ⟨p, hp, hpd⟩ := d.2
    have : p = g d := hb.injective (hpd.trans (hbg d).symm)
    rw [← this]
    exact hp
  have hginj : ∀ d d', g d = g d' → d = d' := fun d d' hdd =>
    Subtype.ext (by rw [← hbg d, ← hbg d', hdd])
  have hgb : ∀ (p : S × Icc (-1 : ℝ) 1) (hp : b p ∈ b '' {p | (p.2 : ℝ) = 1 ∨ (p.2 : ℝ) = -1}),
      g ⟨b p, hp⟩ = p := fun p hp => hb.injective (hbg ⟨b p, hp⟩)
  -- operations on the collar coordinate
  have hnegmem : ∀ u : Icc (-1 : ℝ) 1, -(u : ℝ) ∈ Icc (-1 : ℝ) 1 := fun u =>
    ⟨by linarith [u.2.2], by linarith [u.2.1]⟩
  have hmulmem : ∀ (t : unitInterval) (u : Icc (-1 : ℝ) 1), (t : ℝ) * (u : ℝ) ∈ Icc (-1 : ℝ) 1 :=
    fun t u => ⟨by nlinarith [t.2.1, t.2.2, u.2.1, u.2.2],
      by nlinarith [t.2.1, t.2.2, u.2.1, u.2.2]⟩
  have hτmem : ∀ d, b ((g d).1, ⟨-((g d).2 : ℝ), hnegmem _⟩) ∈
      b '' {p : S × Icc (-1 : ℝ) 1 | (p.2 : ℝ) = 1 ∨ (p.2 : ℝ) = -1} := by
    intro d
    refine mem_image_of_mem b ?_
    show -((g d).2 : ℝ) = 1 ∨ -((g d).2 : ℝ) = -1
    rcases hgE d with h | h <;> rw [h] <;> norm_num
  have hDcomp : CompactSpace ↥(b '' {p : S × Icc (-1 : ℝ) 1 | (p.2 : ℝ) = 1 ∨ (p.2 : ℝ) = -1}) := by
    refine isCompact_iff_compactSpace.1 (IsCompact.image ?_ hb.continuous)
    refine IsClosed.isCompact ?_
    exact (isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_eq (by fun_prop) continuous_const)
  -- the exchange of the two ends, and the segments from the ends to the surface
  obtain ⟨T, hTcont, hT⟩ : ∃ T : ↥(b '' {p : S × Icc (-1 : ℝ) 1 | (p.2 : ℝ) = 1 ∨
      (p.2 : ℝ) = -1}) → ↥(b '' {p : S × Icc (-1 : ℝ) 1 | (p.2 : ℝ) = 1 ∨ (p.2 : ℝ) = -1}),
      Continuous T ∧ ∀ d, g (T d) = ((g d).1, ⟨-((g d).2 : ℝ), hnegmem _⟩) := by
    refine ⟨fun d => ⟨b ((g d).1, ⟨-((g d).2 : ℝ), hnegmem _⟩), hτmem d⟩, ?_, fun d => hgb _ _⟩
    refine Continuous.subtype_mk (hb.continuous.comp
      (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _))) _
    fun_prop
  obtain ⟨H, hHcont, hH⟩ : ∃ H : ↥(b '' {p : S × Icc (-1 : ℝ) 1 | (p.2 : ℝ) = 1 ∨
      (p.2 : ℝ) = -1}) × unitInterval → M, Continuous H ∧
      ∀ d t, H (d, t) = b ((g d).1, ⟨(t : ℝ) * ((g d).2 : ℝ), hmulmem t (g d).2⟩) := by
    refine ⟨fun q => b ((g q.1).1, ⟨(q.2 : ℝ) * ((g q.1).2 : ℝ), hmulmem _ _⟩), ?_,
      fun d t => rfl⟩
    refine hb.continuous.comp (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _))
    fun_prop
  have hHeq : ∀ d d' s t, H (d, s) = H (d', t) ↔
      (g d).1 = (g d').1 ∧ (s : ℝ) * ((g d).2 : ℝ) = (t : ℝ) * ((g d').2 : ℝ) := by
    intro d d' s t
    rw [hH, hH]
    constructor
    · intro h
      have h' := hb.injective h
      exact ⟨(Prod.ext_iff.1 h').1, congrArg Subtype.val (Prod.ext_iff.1 h').2⟩
    · rintro ⟨h1, h2⟩
      exact congrArg b (Prod.ext h1 (Subtype.ext h2))
  have hdd : ∀ d d', d = d' ↔ (g d).1 = (g d').1 ∧ ((g d).2 : ℝ) = (g d').2 := by
    intro d d'
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      exact hginj d d' (Prod.ext h1 (Subtype.ext h2))
  have hdτ : ∀ d d', d' = T d ↔ (g d').1 = (g d).1 ∧ ((g d').2 : ℝ) = -((g d).2 : ℝ) := by
    intro d d'
    rw [hdd, hT]
  -- the outer collar, from the levels `±1` to the levels `±2`
  have houtmem : ∀ (t : unitInterval) d, (1 + (t : ℝ)) * ((g d).2 : ℝ) ∈ Icc (-2 : ℝ) 2 :=
    fun t d => by
      rcases hgE d with h | h <;> rw [h] <;> constructor <;> linarith [t.2.1, t.2.2]
  obtain ⟨O, hOcont, hO⟩ : ∃ O : ↥(b '' {p : S × Icc (-1 : ℝ) 1 | (p.2 : ℝ) = 1 ∨
      (p.2 : ℝ) = -1}) × unitInterval → M, Continuous O ∧
      ∀ d t, O (d, t) = c ((g d).1, ⟨(1 + (t : ℝ)) * ((g d).2 : ℝ), houtmem t d⟩) := by
    refine ⟨fun q => c ((g q.1).1, ⟨(1 + (q.2 : ℝ)) * ((g q.1).2 : ℝ), houtmem _ _⟩), ?_,
      fun d t => rfl⟩
    refine hc.continuous.comp (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _))
    fun_prop
  have hO0 : ∀ d, O (d, 0) = (d : M) := fun d => by
    rw [hO, ← hbc (g d) _ rfl (by simp), hbg]
  refine ⟨T, H, hTcont, ?_, hHcont, hHcont.isClosedMap, ?_, ?_, ?_, ?_, O, hOcont,
    hOcont.isClosedMap, ?_, hO0, ?_, ?_⟩
  · intro d hd
    have h2 := ((hdτ d d).1 hd.symm).2
    rcases hgE d with h | h <;> rw [h] at h2 <;> norm_num at h2
  · intro d
    rw [hH]
    have : ((g d).1, (⟨((1 : unitInterval) : ℝ) * ((g d).2 : ℝ), hmulmem _ _⟩ : Icc (-1 : ℝ) 1)) =
        g d := Prod.ext rfl (Subtype.ext (by simp))
    rw [this, hbg]
  · intro d d' s t
    have hs := s.2.1
    have ht := t.2.1
    have hst : s = t ↔ (s : ℝ) = t := Subtype.ext_iff
    have hs0 : s = 0 ↔ (s : ℝ) = 0 := by rw [Subtype.ext_iff]; rfl
    rw [hHeq, hst, hs0, hdd, hdτ]
    rcases hgE d with hu | hu <;> rcases hgE d' with hu' | hu' <;> rw [hu, hu']
    · constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, Or.inl ⟨h1, rfl⟩⟩
      · rintro ⟨h, ⟨h1, -⟩ | ⟨-, -, h'⟩⟩
        · exact ⟨h1, by linarith⟩
        · norm_num at h'
    · constructor
      · rintro ⟨h1, h2⟩
        have : (s : ℝ) = 0 := by linarith
        exact ⟨by linarith, Or.inr ⟨this, h1.symm, rfl⟩⟩
      · rintro ⟨h, ⟨-, h'⟩ | ⟨h', h1, -⟩⟩
        · norm_num at h'
        · exact ⟨h1.symm, by linarith⟩
    · constructor
      · rintro ⟨h1, h2⟩
        have : (s : ℝ) = 0 := by linarith
        exact ⟨by linarith, Or.inr ⟨this, h1.symm, by norm_num⟩⟩
      · rintro ⟨h, ⟨-, h'⟩ | ⟨h', h1, -⟩⟩
        · norm_num at h'
        · exact ⟨h1.symm, by linarith⟩
    · constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, Or.inl ⟨h1, rfl⟩⟩
      · rintro ⟨h, ⟨h1, -⟩ | ⟨-, -, h'⟩⟩
        · exact ⟨h1, by linarith⟩
        · norm_num at h'
  · ext y
    constructor
    · rintro ⟨d, rfl⟩
      show H (d, 0) ∈ S
      rw [hH, h0 _ _ (by simp)]
      exact (g d).1.2
    · intro hy
      have hmem : b ((⟨y, hy⟩ : S), (⟨1, by norm_num⟩ : Icc (-1 : ℝ) 1)) ∈
          b '' {p : S × Icc (-1 : ℝ) 1 | (p.2 : ℝ) = 1 ∨ (p.2 : ℝ) = -1} :=
        mem_image_of_mem b (Or.inl rfl)
      refine ⟨⟨_, hmem⟩, ?_⟩
      show H (⟨_, hmem⟩, 0) = y
      rw [hH, h0 _ _ (by simp), hgb]
  · refine (congrArg frontier (Subset.antisymm ?_ ?_)).trans hfront
    · rintro _ ⟨⟨d, t⟩, rfl⟩
      exact ⟨_, (hH d t).symm⟩
    rintro _ ⟨⟨x, u⟩, rfl⟩
    rcases le_total 0 (u : ℝ) with hu | hu
    · have hmem : b (x, (⟨1, by norm_num⟩ : Icc (-1 : ℝ) 1)) ∈
          b '' {p : S × Icc (-1 : ℝ) 1 | (p.2 : ℝ) = 1 ∨ (p.2 : ℝ) = -1} :=
        mem_image_of_mem b (Or.inl rfl)
      refine ⟨(⟨_, hmem⟩, ⟨u, hu, u.2.2⟩), ?_⟩
      rw [hH]
      refine congrArg b (Prod.ext ?_ (Subtype.ext ?_))
      · rw [hgb]
      · show (u : ℝ) * ((g ⟨_, hmem⟩).2 : ℝ) = u
        rw [hgb]
        simp
    · have hmem : b (x, (⟨-1, by norm_num⟩ : Icc (-1 : ℝ) 1)) ∈
          b '' {p : S × Icc (-1 : ℝ) 1 | (p.2 : ℝ) = 1 ∨ (p.2 : ℝ) = -1} :=
        mem_image_of_mem b (Or.inr rfl)
      refine ⟨(⟨_, hmem⟩, ⟨-u, by linarith, by linarith [u.2.1]⟩), ?_⟩
      rw [hH]
      refine congrArg b (Prod.ext ?_ (Subtype.ext ?_))
      · rw [hgb]
      · show (-(u : ℝ)) * ((g ⟨_, hmem⟩).2 : ℝ) = u
        rw [hgb]
        simp
  · rintro ⟨d, s⟩ ⟨d', t⟩ h
    rw [hO, hO] at h
    have h' := hc.injective h
    have h1 := (Prod.ext_iff.1 h').1
    have h2 : (1 + (s : ℝ)) * ((g d).2 : ℝ) = (1 + (t : ℝ)) * ((g d').2 : ℝ) :=
      congrArg Subtype.val (Prod.ext_iff.1 h').2
    have hs := s.2.1
    have ht := t.2.1
    rcases hgE d with hu | hu <;> rcases hgE d' with hu' | hu' <;> rw [hu, hu'] at h2
    · exact Prod.ext ((hdd d d').2 ⟨h1, hu.trans hu'.symm⟩) (Subtype.ext (by linarith))
    · exact absurd h2 (by intro h2; linarith)
    · exact absurd h2 (by intro h2; linarith)
    · exact Prod.ext ((hdd d d').2 ⟨h1, hu.trans hu'.symm⟩) (Subtype.ext (by linarith))
  · refine Subset.antisymm ?_ fun y hy => ⟨⟨(⟨y, hy⟩, 0), hO0 _⟩, ⟨(⟨y, hy⟩, 1), ?_⟩⟩
    · rintro y ⟨⟨⟨d, s⟩, rfl⟩, ⟨d', t⟩, h⟩
      have hin : (t : ℝ) * ((g d').2 : ℝ) ∈ Icc (-2 : ℝ) 2 :=
        ⟨by linarith [(hmulmem t (g d').2).1], by linarith [(hmulmem t (g d').2).2]⟩
      rw [hH, hbc ((g d').1, ⟨_, hmulmem t (g d').2⟩) ((g d').1, ⟨_, hin⟩) rfl rfl, hO] at h
      have h2 : (t : ℝ) * ((g d').2 : ℝ) = (1 + (s : ℝ)) * ((g d).2 : ℝ) :=
        congrArg Subtype.val (Prod.ext_iff.1 (hc.injective h)).2
      have hs : s = 0 := by
        refine Subtype.ext (show (s : ℝ) = 0 from ?_)
        have := s.2.1
        have := t.2.1
        have := t.2.2
        rcases hgE d with hu | hu <;> rcases hgE d' with hu' | hu' <;> rw [hu, hu'] at h2 <;>
          linarith
      rw [hs, hO0]
      exact d.2
    · have hpair : ((g ⟨y, hy⟩).1, (⟨((1 : unitInterval) : ℝ) * ((g ⟨y, hy⟩).2 : ℝ),
          hmulmem _ _⟩ : Icc (-1 : ℝ) 1)) = g ⟨y, hy⟩ := Prod.ext rfl (Subtype.ext (by simp))
      rw [hH, hpair, hbg]
  · refine hnhd.trans (interior_mono ?_)
    rintro _ ⟨⟨x, u⟩, rfl⟩
    have hend : ∀ e : ℝ, (e = 1 ∨ e = -1) → ∃ d, (g d).1 = x ∧ ((g d).2 : ℝ) = e := fun e he => by
      have hmem : b (x, (⟨e, by rcases he with h | h <;> rw [h] <;> norm_num⟩ : Icc (-1 : ℝ) 1)) ∈
          b '' {p : S × Icc (-1 : ℝ) 1 | (p.2 : ℝ) = 1 ∨ (p.2 : ℝ) = -1} :=
        mem_image_of_mem b he
      exact ⟨⟨_, hmem⟩, by rw [hgb], by rw [hgb]⟩
    obtain ⟨e, he, hue⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 ≤ (u : ℝ) * e := by
      rcases le_total 0 (u : ℝ) with h | h
      · exact ⟨1, Or.inl rfl, by linarith⟩
      · exact ⟨-1, Or.inr rfl, by linarith⟩
    obtain ⟨d, hd1, hd2⟩ := hend e he
    have hue2 : (u : ℝ) * e ≤ 2 := by rcases he with h | h <;> rw [h] <;> linarith [u.2.1, u.2.2]
    have hee : e * e = 1 := by rcases he with h | h <;> rw [h] <;> norm_num
    by_cases h1 : (u : ℝ) * e ≤ 1
    · refine Or.inr ⟨(d, ⟨(u : ℝ) * e, hue, h1⟩), ?_⟩
      rw [hH]
      refine hbc _ _ hd1.symm (show (u : ℝ) = (u : ℝ) * e * ((g d).2 : ℝ) from ?_)
      rw [hd2, mul_assoc, hee, mul_one]
    · refine Or.inl ⟨(d, ⟨(u : ℝ) * e - 1, by linarith, by linarith⟩), ?_⟩
      rw [hO]
      refine congrArg c (Prod.ext hd1 (Subtype.ext ?_))
      show (1 + ((u : ℝ) * e - 1)) * ((g d).2 : ℝ) = u
      rw [hd2, add_sub_cancel, mul_assoc, hee, mul_one]

/-- A real example with a two-sided surface: the meridian disc `{w = 1}` of the solid torus
`D² × S¹`.  The two parallel discs `{w = exp i}` and `{w = exp (-i)}` bound a tubular
neighbourhood of it. -/
theorem isTubularBoundary_meridianDisc :
    IsTubularBoundary {p : Metric.closedBall (0 : ℂ) 1 × Circle | p.2 = 1}
      {p | p.2 = Circle.exp 1 ∨ p.2 = Circle.exp (-1)} := by
  have hScomp : IsCompact {p : Metric.closedBall (0 : ℂ) 1 × Circle | p.2 = 1} :=
    (isClosed_eq continuous_snd continuous_const).isCompact
  have hScomp' : CompactSpace {p : Metric.closedBall (0 : ℂ) 1 × Circle | p.2 = 1} :=
    isCompact_iff_compactSpace.1 hScomp
  obtain ⟨b, hb⟩ : ∃ b : {p : Metric.closedBall (0 : ℂ) 1 × Circle | p.2 = 1} × Icc (-1 : ℝ) 1 →
      Metric.closedBall (0 : ℂ) 1 × Circle, ∀ q, b q = (q.1.1.1, Circle.exp q.2) :=
    ⟨fun q => (q.1.1.1, Circle.exp q.2), fun q => rfl⟩
  have hbcont : Continuous b := by
    have : b = fun q => (q.1.1.1, Circle.exp q.2) := funext hb
    rw [this]
    fun_prop
  have hbinj : Injective b := by
    rintro ⟨⟨⟨z, w⟩, hw⟩, t⟩ ⟨⟨⟨z', w'⟩, hw'⟩, t'⟩ h
    rw [hb, hb] at h
    have hw1 : w = 1 := hw
    have hw1' : w' = 1 := hw'
    have hz : z = z' := (Prod.ext_iff.1 h).1
    have hexp : Circle.exp (t : ℝ) = Circle.exp (t' : ℝ) := (Prod.ext_iff.1 h).2
    have ht : (t : ℝ) = t' := Circle.exp_injOn_Icc (a := -1) (b := 1)
      (by linarith [Real.two_le_pi]) t.2 t'.2 hexp
    subst hw1 hw1' hz
    exact Prod.ext rfl (Subtype.ext ht)
  have hemb : Topology.IsEmbedding b := (hbcont.isClosedEmbedding hbinj).isEmbedding
  have h0 : ∀ (x : {p : Metric.closedBall (0 : ℂ) 1 × Circle | p.2 = 1}) (t : Icc (-1 : ℝ) 1),
      (t : ℝ) = 0 → b (x, t) = x := by
    rintro ⟨⟨z, w⟩, hw⟩ t ht
    have hw1 : w = 1 := hw
    rw [hb]
    show (z, Circle.exp (t : ℝ)) = (z, w)
    rw [ht, Circle.exp_zero, hw1]
  have hrange : range b =
      {p : Metric.closedBall (0 : ℂ) 1 × Circle | p.2 ∈ Circle.exp '' Icc (-1 : ℝ) 1} := by
    ext ⟨z, w⟩
    constructor
    · rintro ⟨⟨x, t⟩, hxt⟩
      rw [hb] at hxt
      exact ⟨t, t.2, (Prod.ext_iff.1 hxt).2⟩
    · rintro ⟨t, ht, hw⟩
      exact ⟨(⟨(z, 1), rfl⟩, ⟨t, ht⟩), by rw [hb]; exact Prod.ext rfl hw⟩
  have hfront : frontier (range b) = b '' {p | (p.2 : ℝ) = 1 ∨ (p.2 : ℝ) = -1} := by
    have hopen : IsOpen {p : Metric.closedBall (0 : ℂ) 1 × Circle |
        p.2 ∈ Circle.exp '' Ioo (-1 : ℝ) 1} :=
      (isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo).preimage continuous_snd
    apply Subset.antisymm
    · intro p hp
      have hp' : p ∈ range b :=
        (hbcont.isClosedEmbedding hbinj).isClosed_range.frontier_subset hp
      obtain ⟨⟨x, t⟩, rfl⟩ := hp'
      refine mem_image_of_mem b ?_
      show (t : ℝ) = 1 ∨ (t : ℝ) = -1
      by_contra hne
      push Not at hne
      refine hp.2 (interior_maximal ?_ hopen ?_)
      · rintro q ⟨u, hu, hq⟩
        rw [hrange]
        exact ⟨u, Ioo_subset_Icc_self hu, hq⟩
      · rw [hb]
        exact ⟨t, ⟨lt_of_le_of_ne t.2.1 hne.2.symm, lt_of_le_of_ne t.2.2 hne.1⟩, rfl⟩
    · rintro _ ⟨⟨x, t⟩, ht, rfl⟩
      refine ⟨subset_closure (mem_range_self _), fun hint => ?_⟩
      have hc : Continuous fun u : ℝ =>
          ((x.1.1, Circle.exp u) : Metric.closedBall (0 : ℂ) 1 × Circle) := by fun_prop
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hc) (t : ℝ)
        (by show (x.1.1, Circle.exp (t : ℝ)) ∈ interior (range b); rw [← hb (x, t)]; exact hint)
      obtain ⟨ε, hε, hεδ, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε ≤ 1 :=
        ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos,
          (min_le_left _ _).trans_lt (half_lt_self hδ), min_le_right _ _⟩
      have ht' : (t : ℝ) = 1 ∨ (t : ℝ) = -1 := ht
      rcases ht' with ht' | ht'
      · have h1 := interior_subset (hball (show (t : ℝ) + ε ∈ Metric.ball (t : ℝ) δ by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]; exact hεδ))
        rw [hrange] at h1
        obtain ⟨u, hu, hexp⟩ := h1
        have := Circle.exp_injOn_Icc (a := -1) (b := 2) (by linarith [Real.two_le_pi])
          ⟨hu.1, by linarith [hu.2]⟩ ⟨by linarith, by linarith⟩ hexp
        linarith [hu.2]
      · have h1 := interior_subset (hball (show (t : ℝ) - ε ∈ Metric.ball (t : ℝ) δ by
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, sub_sub_cancel, abs_of_pos hε]
          exact hεδ))
        rw [hrange] at h1
        obtain ⟨u, hu, hexp⟩ := h1
        have := Circle.exp_injOn_Icc (a := -2) (b := 1) (by linarith [Real.two_le_pi])
          ⟨by linarith [hu.1], hu.2⟩ ⟨by linarith, by linarith⟩ hexp
        linarith [hu.1]
  obtain ⟨c, hc⟩ : ∃ c : {p : Metric.closedBall (0 : ℂ) 1 × Circle | p.2 = 1} × Icc (-2 : ℝ) 2 →
      Metric.closedBall (0 : ℂ) 1 × Circle, ∀ q, c q = (q.1.1.1, Circle.exp q.2) :=
    ⟨fun q => (q.1.1.1, Circle.exp q.2), fun q => rfl⟩
  have hcemb : Topology.IsEmbedding c := by
    have hccont : Continuous c := by
      rw [show c = fun q => (q.1.1.1, Circle.exp q.2) from funext hc]
      fun_prop
    refine (hccont.isClosedEmbedding ?_).isEmbedding
    rintro ⟨⟨⟨z, w⟩, hw⟩, t⟩ ⟨⟨⟨z', w'⟩, hw'⟩, t'⟩ h
    rw [hc, hc] at h
    have hw1 : w = 1 := hw
    have hw1' : w' = 1 := hw'
    have hz : z = z' := (Prod.ext_iff.1 h).1
    have hexp : Circle.exp (t : ℝ) = Circle.exp (t' : ℝ) := (Prod.ext_iff.1 h).2
    have ht : (t : ℝ) = t' := Circle.exp_injOn_Icc (a := -2) (b := 2)
      (by linarith [Real.pi_gt_three]) t.2 t'.2 hexp
    subst hw1 hw1' hz
    exact Prod.ext rfl (Subtype.ext ht)
  have hnhd : b '' {p | (p.2 : ℝ) = 1 ∨ (p.2 : ℝ) = -1} ⊆ interior (range c) := by
    rintro _ ⟨⟨x, t⟩, ht, rfl⟩
    refine interior_maximal (t := {p : Metric.closedBall (0 : ℂ) 1 × Circle |
      p.2 ∈ Circle.exp '' Ioo (-2 : ℝ) 2}) ?_
      ((isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo).preimage continuous_snd) ?_
    · rintro ⟨z, w⟩ ⟨v, hv, hw⟩
      exact ⟨(⟨(z, 1), rfl⟩, ⟨v, Ioo_subset_Icc_self hv⟩), by rw [hc]; exact Prod.ext rfl hw⟩
    · rw [hb]
      exact ⟨(t : ℝ), ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, rfl⟩
  have key := isTubularBoundary_of_bicollar hScomp hcemb hemb
    (fun p q h1 h2 => by rw [hb, hc, h1, h2]) h0 hfront hnhd
  have hset : b '' {p | (p.2 : ℝ) = 1 ∨ (p.2 : ℝ) = -1} =
      {p : Metric.closedBall (0 : ℂ) 1 × Circle | p.2 = Circle.exp 1 ∨ p.2 = Circle.exp (-1)} := by
    ext ⟨z, w⟩
    constructor
    · rintro ⟨⟨x, t⟩, ht, hxt⟩
      rw [hb] at hxt
      have hw : Circle.exp (t : ℝ) = w := (Prod.ext_iff.1 hxt).2
      rcases ht with ht | ht
      · left
        show w = Circle.exp 1
        rw [← hw]
        exact congrArg Circle.exp ht
      · right
        show w = Circle.exp (-1)
        rw [← hw]
        exact congrArg Circle.exp ht
    · rintro (hw | hw)
      · have hw' : w = Circle.exp 1 := hw
        exact ⟨(⟨(z, 1), rfl⟩, ⟨1, by norm_num⟩), Or.inl rfl, by rw [hb, hw']⟩
      · have hw' : w = Circle.exp (-1) := hw
        exact ⟨(⟨(z, 1), rfl⟩, ⟨-1, by norm_num⟩), Or.inr rfl, by rw [hb, hw']⟩
  rw [hset] at key
  exact key

/-- The two parallel discs bounding the tubular neighbourhood of the meridian disc do not form a
connected set: the meridian disc is two-sided. -/
theorem not_isPreconnected_parallelDiscs :
    ¬ IsPreconnected {p : Metric.closedBall (0 : ℂ) 1 × Circle |
      p.2 = Circle.exp 1 ∨ p.2 = Circle.exp (-1)} := by
  intro hpre
  have hne : Circle.exp 1 ≠ Circle.exp (-1) := by
    intro h
    have h' : (1 : ℝ) = -1 := Circle.exp_injOn_Icc (a := -1) (b := 1)
      (by linarith [Real.two_le_pi]) ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩ h
    norm_num at h'
  have hzero : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  obtain ⟨p, -, hp1, hp2⟩ := isPreconnected_closed_iff.1 hpre
    {p : Metric.closedBall (0 : ℂ) 1 × Circle | p.2 = Circle.exp 1}
    {p : Metric.closedBall (0 : ℂ) 1 × Circle | p.2 = Circle.exp (-1)}
    (isClosed_eq continuous_snd continuous_const) (isClosed_eq continuous_snd continuous_const)
    (fun p hp => hp) ⟨(⟨0, hzero⟩, Circle.exp 1), Or.inl rfl, rfl⟩
    ⟨(⟨0, hzero⟩, Circle.exp (-1)), Or.inr rfl, rfl⟩
  have h1 : p.2 = Circle.exp 1 := hp1
  have h2 : p.2 = Circle.exp (-1) := hp2
  exact hne (h1.symm.trans h2)

/-- A real example with a one-sided surface: the Möbius band `{(r u, u²)}` in the open solid
torus `ℂ × S¹`.  The surface `{((r + i) u, u²)}`, made of the points at distance `1` from the
band along its normal lines, bounds a tubular neighbourhood of it. -/
theorem isTubularBoundary_moebiusBand : IsTubularBoundary moebiusBand moebiusDouble :=
  ⟨moebiusDoubleSwap, moebiusDoubleRetract, continuous_moebiusDoubleSwap, moebiusDoubleSwap_ne,
    continuous_moebiusDoubleRetract, isClosedMap_moebiusDoubleRetract, moebiusDoubleRetract_one,
    moebiusDoubleRetract_eq_iff, range_moebiusDoubleRetract_zero,
    frontier_range_moebiusDoubleRetract, exists_outerCollar_moebiusDouble⟩

/-- The boundary of the tubular neighbourhood of the Möbius band is connected, unlike that of a
two-sided surface: the Möbius band is one-sided. -/
theorem isConnected_tubularBoundary_moebiusBand :
    IsTubularBoundary moebiusBand moebiusDouble ∧ IsConnected moebiusDouble :=
  ⟨isTubularBoundary_moebiusBand, isConnected_moebiusDouble⟩

/-- The double of the one-sided surface is orientable: the Möbius band is not, and the boundary of
its tubular neighbourhood is an open annulus `ℝ × S¹`. -/
theorem nonempty_homeomorph_annulus_moebiusDouble : Nonempty (ℝ × Circle ≃ₜ moebiusDouble) := by
  set f : ℝ × Circle → ℂ × Circle :=
    fun p => ((((p.1 : ℂ) + Complex.I) * (p.2 : ℂ)), p.2 ^ 2) with hf
  have hfc : Continuous f :=
    Continuous.prodMk (((Complex.continuous_ofReal.comp continuous_fst).add continuous_const).mul
      (continuous_subtype_val.comp continuous_snd)) (continuous_snd.pow 2)
  have hinj : Injective f := fun p q hpq => by
    obtain ⟨h1, h2⟩ := (add_I_mul_sq_eq_iff p.2 q.2).1 hpq
    exact Prod.ext h1 h2
  have hproper : IsProperMap f := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hfc, fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
    refine IsCompact.of_isClosed_subset ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ)
      (hK.isClosed.preimage hfc) fun p hp => ⟨?_, mem_univ _⟩
    have h1 : ‖((p.1 : ℂ) + Complex.I) * (p.2 : ℂ)‖ ≤ R := hR _ ⟨f p, hp, rfl⟩
    rw [norm_mul, Circle.norm_coe, mul_one] at h1
    have h2 : |p.1| ≤ R := by
      refine le_trans ?_ h1
      simpa using Complex.abs_re_le_norm ((p.1 : ℂ) + Complex.I)
    exact abs_le.1 h2
  exact ⟨((Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hfc hinj
    hproper.isClosedMap).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr rfl)⟩

/-- A point of the plane has no tubular boundary: it has codimension two, and the two arcs that
would join it to the two points of a tubular boundary do not cover a neighbourhood of it. -/
theorem not_isTubularBoundary_point_plane (D : Set ℂ) :
    ¬ IsTubularBoundary ({0} : Set ℂ) D := by
  rintro ⟨τ, h, -, hfix, hh, -, h1, hinj, hS, hfr, -⟩
  have hzero : ∀ x : D, h (x, 0) = 0 := by
    intro x
    have hx : h (x, 0) ∈ range fun x => h (x, 0) := mem_range_self x
    rw [hS] at hx
    exact hx
  have h0 : (0 : ℂ) ∈ range fun x => h (x, 0) := by
    rw [hS]
    exact mem_singleton 0
  obtain ⟨x₀, hx₀⟩ := h0
  have hall : ∀ x : D, x = x₀ ∨ x = τ x₀ := by
    intro x
    rcases ((hinj x₀ x 0 0).1 (hx₀.trans (hzero x).symm)).2 with h2 | ⟨-, h2⟩
    · exact Or.inl h2.symm
    · exact Or.inr h2
  have hrange : range h = range (fun t => h (x₀, t)) ∪ range (fun t => h (τ x₀, t)) := by
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, rfl⟩
      rcases hall x with rfl | rfl
      · exact Or.inl ⟨t, rfl⟩
      · exact Or.inr ⟨t, rfl⟩
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact mem_range_self _
  have key : (0 : ℂ) ∉ interior (range (fun t => h (x₀, t)) ∪ range (fun t => h (τ x₀, t))) := by
    refine PlaneArcs.notMem_interior_union_range (by fun_prop) (by fun_prop)
      (fun s t hst => ((hinj x₀ x₀ s t).1 hst).1) (fun s t hst => ((hinj _ _ s t).1 hst).1) ?_
    intro s t hst
    obtain ⟨-, h2 | ⟨h2, -⟩⟩ := (hinj x₀ (τ x₀) s t).1 hst
    · exact absurd h2.symm (hfix x₀)
    · show h (x₀, s) = 0
      rw [h2]
      exact hx₀
  rw [← hrange] at key
  refine key ?_
  rw [← hx₀]
  exact TubularBoundary.segment_mem_interior h1 hinj hfr x₀ zero_ne_one

/-- The surface lies in the interior of its tubular neighbourhood: all but the ends in `D` of the
segments are interior points of the neighbourhood in `M`. -/
theorem surface_subset_interior_of_isTubularBoundary {S D : Set M} (hSD : IsTubularBoundary S D) :
    ∃ N : Set M, IsClosed N ∧ frontier N = D ∧ S ⊆ interior N := by
  obtain ⟨τ, h, -, -, -, hcl, h1, hinj, hS, hfr, -⟩ := hSD
  exact ⟨range h, hcl.isClosed_range, hfr,
    hS ▸ TubularBoundary.range_foot_subset_interior h1 hinj hfr⟩

/-- The surface lies between the two sides: if the complement of `D` is preconnected and `D` is
not empty, `D` is no tubular boundary. -/
theorem not_isTubularBoundary_of_isPreconnected_compl {S D : Set M}
    (hD : IsPreconnected Dᶜ) (hne : D.Nonempty) (hS : S.Nonempty) : ¬ IsTubularBoundary S D := by
  intro hSD
  have hdis : Disjoint S D := disjoint_of_isTubularBoundary hSD
  obtain ⟨N, hNcl, hfr, hSN⟩ := surface_subset_interior_of_isTubularBoundary hSD
  have hsub : Dᶜ ⊆ interior N ∪ Nᶜ := by
    intro p hp
    by_cases hpN : p ∈ N
    · refine Or.inl ?_
      by_contra hn
      exact hp (hfr ▸ ⟨subset_closure hpN, hn⟩)
    · exact Or.inr hpN
  obtain ⟨s, hs⟩ := hS
  have hin : Dᶜ ⊆ interior N := hD.subset_left_of_subset_union isOpen_interior hNcl.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hsub
    ⟨s, disjoint_left.1 hdis hs, hSN hs⟩
  obtain ⟨d, hd⟩ := hne
  have hDN : D ⊆ N := hfr ▸ hNcl.frontier_subset
  have huniv : N = univ := eq_univ_of_forall fun p => by
    by_cases hp : p ∈ D
    · exact hDN hp
    · exact interior_subset (hin hp)
  rw [huniv, frontier_univ] at hfr
  rw [← hfr] at hd
  exact hd

/-- A surface with boundary on the boundary of the manifold: in the half space
`[0, ∞) × ℝ × ℝ` the half plane `{y = 0}` has the tubular boundary `{|y| = 1}`, two half planes
with edges on the boundary of the half space; the neighbourhood is `{|y| ≤ 1}`. -/
theorem isTubularBoundary_halfSpace :
    IsTubularBoundary {p : Ici (0 : ℝ) × ℝ × ℝ | p.2.1 = 0}
      {p : Ici (0 : ℝ) × ℝ × ℝ | |p.2.1| = 1} := by
  set D : Set (Ici (0 : ℝ) × ℝ × ℝ) := {p | |p.2.1| = 1} with hDdef
  have hy : ∀ x : D, (x : Ici (0 : ℝ) × ℝ × ℝ).2.1 = 1 ∨ (x : Ici (0 : ℝ) × ℝ × ℝ).2.1 = -1 :=
    fun x => (abs_eq zero_le_one).1 x.2
  let T : D → D := fun x => ⟨(x.1.1, -x.1.2.1, x.1.2.2), by
    show |(-(x.1.2.1))| = 1
    rw [abs_neg]; exact x.2⟩
  let H : D × unitInterval → Ici (0 : ℝ) × ℝ × ℝ := fun q =>
    (q.1.1.1, (q.2 : ℝ) * q.1.1.2.1, q.1.1.2.2)
  have hHc : Continuous H := by fun_prop
  have hrange : range H = {p | |p.2.1| ≤ 1} := by
    ext ⟨a, y, z⟩
    constructor
    · rintro ⟨⟨x, t⟩, hxt⟩
      rw [← hxt]
      show |(t : ℝ) * x.1.2.1| ≤ 1
      rw [abs_mul, show |x.1.2.1| = 1 from x.2, mul_one, abs_of_nonneg t.2.1]
      exact t.2.2
    · intro hp
      have hp' : |y| ≤ 1 := hp
      rcases le_total 0 y with h0 | h0
      · exact ⟨(⟨(a, 1, z), abs_one⟩, ⟨y, h0, (le_abs_self y).trans hp'⟩), by simp [H]⟩
      · exact ⟨(⟨(a, -1, z), by simp [hDdef]⟩, ⟨-y, by linarith, (neg_le_abs y).trans hp'⟩),
          by simp [H]⟩
  have hDcl : IsClosed D := isClosed_eq (by fun_prop) continuous_const
  have hproper : IsProperMap H := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hHc, fun K hK => ?_⟩
    have hc : IsCompact ((Subtype.val : D → Ici (0 : ℝ) × ℝ × ℝ) ⁻¹'
        ((Prod.fst '' K) ×ˢ (Icc (-1 : ℝ) 1 ×ˢ ((fun p => p.2.2) '' K)))) :=
      hDcl.isClosedEmbedding_subtypeVal.isCompact_preimage
        ((hK.image continuous_fst).prod (isCompact_Icc.prod (hK.image (by fun_prop))))
    refine IsCompact.of_isClosed_subset (hc.prod isCompact_univ)
      (hK.isClosed.preimage hHc) ?_
    rintro ⟨x, t⟩ hxt
    refine ⟨⟨⟨_, hxt, rfl⟩, ?_, ⟨_, hxt, rfl⟩⟩, mem_univ _⟩
    rcases hy x with h | h <;> rw [h] <;> norm_num
  let O : D × unitInterval → Ici (0 : ℝ) × ℝ × ℝ := fun q =>
    (q.1.1.1, (1 + (q.2 : ℝ)) * q.1.1.2.1, q.1.1.2.2)
  have hOc : Continuous O := by fun_prop
  have hOproper : IsProperMap O := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hOc, fun K hK => ?_⟩
    have hc : IsCompact ((Subtype.val : D → Ici (0 : ℝ) × ℝ × ℝ) ⁻¹'
        ((Prod.fst '' K) ×ˢ (Icc (-1 : ℝ) 1 ×ˢ ((fun p => p.2.2) '' K)))) :=
      hDcl.isClosedEmbedding_subtypeVal.isCompact_preimage
        ((hK.image continuous_fst).prod (isCompact_Icc.prod (hK.image (by fun_prop))))
    refine IsCompact.of_isClosed_subset (hc.prod isCompact_univ)
      (hK.isClosed.preimage hOc) ?_
    rintro ⟨x, t⟩ hxt
    refine ⟨⟨⟨_, hxt, rfl⟩, ?_, ⟨_, hxt, rfl⟩⟩, mem_univ _⟩
    rcases hy x with h | h <;> rw [h] <;> norm_num
  have habs : ∀ (x : D) (t : unitInterval), |(1 + (t : ℝ)) * x.1.2.1| = 1 + (t : ℝ) := fun x t => by
    rw [abs_mul, show |x.1.2.1| = 1 from x.2, mul_one, abs_of_nonneg (by linarith [t.2.1])]
  refine ⟨T, H, by fun_prop, ?_, hHc, hproper.isClosedMap, ?_, ?_, ?_, ?_, O, hOc,
    hOproper.isClosedMap, ?_, fun x => by simp [O], ?_, ?_⟩
  · intro x hx
    have h2 : -x.1.2.1 = x.1.2.1 :=
      congrArg (fun p : D => (p : Ici (0 : ℝ) × ℝ × ℝ).2.1) hx
    rcases hy x with h | h <;> rw [h] at h2 <;> norm_num at h2
  · intro x
    simp [H]
  · rintro ⟨⟨a, y, z⟩, hx⟩ ⟨⟨a', y', z'⟩, hx'⟩ ⟨s, hs⟩ ⟨t, ht⟩
    have h2 : |y| = 1 := hx
    have h2' : |y'| = 1 := hx'
    simp only [H, T, Prod.ext_iff, Subtype.ext_iff, Icc.coe_zero]
    constructor
    · rintro ⟨ha, hst, hz⟩
      rcases (abs_eq zero_le_one).1 h2 with rfl | rfl <;>
        rcases (abs_eq zero_le_one).1 h2' with rfl | rfl
      · exact ⟨by linarith, Or.inl ⟨ha, rfl, hz⟩⟩
      · exact ⟨by linarith [hs.1, ht.1], Or.inr ⟨by linarith [hs.1, ht.1], ha.symm, rfl, hz.symm⟩⟩
      · exact ⟨by linarith [hs.1, ht.1],
          Or.inr ⟨by linarith [hs.1, ht.1], ha.symm, (neg_neg 1).symm, hz.symm⟩⟩
      · exact ⟨by linarith, Or.inl ⟨ha, rfl, hz⟩⟩
    · rintro ⟨rfl, ⟨ha, hy', hz⟩ | ⟨hs0, ha, hy', hz⟩⟩
      · exact ⟨ha, by rw [hy'], hz⟩
      · exact ⟨ha.symm, by rw [hs0, zero_mul, zero_mul], hz.symm⟩
  · ext ⟨a, y, z⟩
    constructor
    · rintro ⟨x, hx⟩
      rw [← hx]
      simp [H]
    · intro hp
      have hy0 : y = 0 := hp
      exact ⟨⟨(a, 1, z), abs_one⟩, by simp [H, hy0]⟩
  · rw [hrange]
    refine Subset.antisymm (fun p hp =>
      frontier_le_subset_eq (by fun_prop) continuous_const hp) ?_
    rintro ⟨a, y, z⟩ hp
    have hp' : |y| = 1 := hp
    refine ⟨subset_closure (le_of_eq hp'), fun hint => ?_⟩
    have hc : Continuous fun c : ℝ => ((a, c * y, z) : Ici (0 : ℝ) × ℝ × ℝ) := by fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hc) 1
      (by simpa using hint)
    have h1 := interior_subset (hball (show (1 + δ / 2 : ℝ) ∈ Metric.ball 1 δ by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ))
    change |(1 + δ / 2) * y| ≤ 1 at h1
    rw [abs_mul, hp', mul_one, abs_of_pos (by linarith)] at h1
    linarith
  · rintro ⟨x, s⟩ ⟨x', t⟩ h
    have hst : (s : ℝ) = t := by
      have h2 := congrArg (fun p : Ici (0 : ℝ) × ℝ × ℝ => |p.2.1|) h
      simp only [O, habs] at h2
      linarith
    simp only [O, Prod.ext_iff] at h
    obtain ⟨ha, hy', hz⟩ := h
    rw [hst] at hy'
    have hyy : x.1.2.1 = x'.1.2.1 :=
      mul_left_cancel₀ (by linarith [t.2.1] : (1 + (t : ℝ)) ≠ 0) hy'
    exact Prod.ext (Subtype.ext (Prod.ext ha (Prod.ext hyy hz))) (Subtype.ext hst)
  · refine Subset.antisymm ?_ fun p hp => ⟨⟨(⟨p, hp⟩, 0), by simp [O]⟩, ⟨(⟨p, hp⟩, 1), by simp [H]⟩⟩
    rintro p ⟨⟨⟨x, s⟩, rfl⟩, hp⟩
    rw [hrange] at hp
    have hs : (s : ℝ) = 0 := by
      have h2 : |(1 + (s : ℝ)) * x.1.2.1| ≤ 1 := hp
      rw [habs] at h2
      linarith [s.2.1]
    show |(1 + (s : ℝ)) * x.1.2.1| = 1
    rw [habs, hs, add_zero]
  · intro p hp
    refine interior_maximal (t := {q : Ici (0 : ℝ) × ℝ × ℝ | |q.2.1| < 2}) ?_
      (isOpen_lt (by fun_prop) continuous_const) (by
        show |p.2.1| < 2
        rw [show |p.2.1| = 1 from hp]
        norm_num)
    rintro ⟨a, y, z⟩ hq
    have hq' : |y| < 2 := hq
    by_cases h1 : |y| ≤ 1
    · exact Or.inr (hrange ▸ h1)
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at h1 hq'
      exact Or.inl ⟨(⟨(a, 1, z), abs_one⟩, ⟨y - 1, by linarith, by linarith⟩), by simp [O]⟩
    · rw [abs_of_nonpos h0] at h1 hq'
      exact Or.inl ⟨(⟨(a, -1, z), by simp [hDdef]⟩, ⟨-y - 1, by linarith, by linarith⟩),
        by simp [O]⟩

/-- Two half planes pulled off the boundary of the half space, `{|y| = 1, x ≥ 1}`, are no
tubular boundary of the half plane `{y = 0}`, which meets the boundary: segments over its edge
would leave the boundary, and the neighbourhood would have more frontier than their ends. -/
theorem not_isTubularBoundary_halfSpace_pulledOff :
    ¬ IsTubularBoundary {p : Ici (0 : ℝ) × ℝ × ℝ | p.2.1 = 0}
      {p : Ici (0 : ℝ) × ℝ × ℝ | |p.2.1| = 1 ∧ 1 ≤ (p.1 : ℝ)} := by
  refine not_isTubularBoundary_of_isPreconnected_compl ?_
    ⟨(⟨1, mem_Ici.2 zero_le_one⟩, 1, 0), abs_one, le_refl (1 : ℝ)⟩
    ⟨(⟨0, self_mem_Ici⟩, 0, 0), rfl⟩
  let o : Ici (0 : ℝ) := ⟨0, self_mem_Ici⟩
  refine isPreconnected_of_forall (o, 0, 0) fun p hp => ?_
  let c₁ : unitInterval → Ici (0 : ℝ) × ℝ × ℝ := fun t =>
    (⟨(t : ℝ) * p.1, mul_nonneg t.2.1 p.1.2⟩, p.2)
  let c₂ : ℝ × ℝ → Ici (0 : ℝ) × ℝ × ℝ := fun q => (o, q)
  refine ⟨range c₁ ∪ range c₂, ?_, Or.inr ⟨(0, 0), rfl⟩, Or.inl ⟨1, by simp [c₁]⟩, ?_⟩
  · rintro _ (⟨t, rfl⟩ | ⟨q, rfl⟩)
    · rintro ⟨h1, h2⟩
      exact hp ⟨h1, h2.trans (mul_le_of_le_one_left p.1.2 t.2.2)⟩
    · rintro ⟨-, h2⟩
      have h2' : (1 : ℝ) ≤ 0 := h2
      linarith
  · refine IsPreconnected.union (o, p.2) ⟨0, ?_⟩ ⟨p.2, rfl⟩
      (isPreconnected_range (by fun_prop)) (isPreconnected_range (by fun_prop))
    exact Prod.ext (Subtype.ext (by simp [c₁, o])) rfl

/-- The bicollar of the boundary of a tubular neighbourhood is closed: the segments and the outer
collar together make up a closed embedding of `D × [-1, 1]` as a neighbourhood of `D`, so that far
parts of a collar do not pile up on `D`. -/
theorem exists_isClosedEmbedding_of_isTubularBoundary {S D : Set M} (hSD : IsTubularBoundary S D) :
    ∃ B : D × Icc (-1 : ℝ) 1 → M, Topology.IsClosedEmbedding B ∧
      (∀ (x : D) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → B (x, t) = x) ∧ D ⊆ interior (range B) := by
  obtain ⟨τ, h, -, -, hh, hcl, h1, hinj, -, -, g, hg, hgcl, hginj, hg0, hgh, hgD⟩ := hSD
  let inT : Icc (-1 : ℝ) 1 → unitInterval := fun t => projIcc 0 1 zero_le_one (1 + (t : ℝ) / 2)
  let outT : Icc (-1 : ℝ) 1 → unitInterval := fun t => projIcc 0 1 zero_le_one (t : ℝ)
  have hin : ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) ≤ 0 → (inT t : ℝ) = 1 + (t : ℝ) / 2 := fun t ht => by
    simp only [inT]
    rw [projIcc_of_mem _ ⟨by linarith [t.2.1], by linarith⟩]
  have hout : ∀ t : Icc (-1 : ℝ) 1, 0 ≤ (t : ℝ) → (outT t : ℝ) = t := fun t ht => by
    simp only [outT]
    rw [projIcc_of_mem _ ⟨ht, t.2.2⟩]
  have hone : ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) = 0 → inT t = 1 ∧ outT t = 0 := fun t ht =>
    ⟨Subtype.ext (by rw [hin t ht.le, ht]; simp), Subtype.ext (by rw [hout t ht.ge, ht]; simp)⟩
  let B : D × Icc (-1 : ℝ) 1 → M := fun p =>
    if (p.2 : ℝ) ≤ 0 then h (p.1, inT p.2) else g (p.1, outT p.2)
  have hpT : ∀ f : Icc (-1 : ℝ) 1 → ℝ, Continuous f →
      Continuous fun t => projIcc 0 1 zero_le_one (f t) := fun f hf => continuous_projIcc.comp hf
  let low : unitInterval → Icc (-1 : ℝ) 1 := fun t =>
    projIcc (-1) 1 (by norm_num) (2 * ((t : ℝ) - 1))
  let high : unitInterval → Icc (-1 : ℝ) 1 := fun t => projIcc (-1) 1 (by norm_num) (t : ℝ)
  have hlow : ∀ t : unitInterval, 1 / 2 ≤ (t : ℝ) → (low t : ℝ) = 2 * ((t : ℝ) - 1) := by
    intro t ht
    simp only [low]
    rw [projIcc_of_mem _ ⟨by linarith, by linarith [t.2.2]⟩]
  have hhigh : ∀ t : unitInterval, (high t : ℝ) = t := fun t => by
    simp only [high]
    rw [projIcc_of_mem _ ⟨by linarith [t.2.1], t.2.2⟩]
  have hclosed : IsClosedMap B := fun C hC => by
    have hB : B '' C = h '' {q | 1 / 2 ≤ (q.2 : ℝ) ∧ (q.1, low q.2) ∈ C} ∪
        g '' {q | (q.1, high q.2) ∈ C} := by
      refine Subset.antisymm ?_ (union_subset ?_ ?_)
      · rintro _ ⟨⟨x, t⟩, hx, rfl⟩
        by_cases ht : (t : ℝ) ≤ 0
        · have h2 : 1 / 2 ≤ (inT t : ℝ) := by rw [hin t ht]; linarith [t.2.1]
          have h3 : low (inT t) = t := Subtype.ext (by rw [hlow _ h2, hin t ht]; ring)
          exact Or.inl ⟨(x, inT t), ⟨h2, by rw [h3]; exact hx⟩, (if_pos ht).symm⟩
        · have h3 : high (outT t) = t := Subtype.ext (by rw [hhigh, hout t (not_le.1 ht).le])
          exact Or.inr ⟨(x, outT t), by show (x, high (outT t)) ∈ C; rw [h3]; exact hx,
            (if_neg ht).symm⟩
      · rintro _ ⟨⟨x, t⟩, ⟨ht, hx⟩, rfl⟩
        have h2 : (low t : ℝ) ≤ 0 := by rw [hlow t ht]; linarith [t.2.2]
        refine ⟨(x, low t), hx, (if_pos h2).trans (congrArg h (Prod.ext rfl (Subtype.ext ?_)))⟩
        rw [hin _ h2, hlow t ht]
        ring
      · rintro _ ⟨⟨x, t⟩, hx, rfl⟩
        refine ⟨(x, high t), hx, ?_⟩
        by_cases ht : (high t : ℝ) ≤ 0
        · have ht0 : (high t : ℝ) = 0 := le_antisymm ht (by rw [hhigh]; exact t.2.1)
          rw [show B (x, high t) = h (x, inT (high t)) from if_pos ht, (hone _ ht0).1, h1,
            show t = 0 from Subtype.ext ((hhigh t).symm.trans ht0), hg0]
        · exact (if_neg ht).trans (congrArg g (Prod.ext rfl
            (Subtype.ext ((hout _ (not_le.1 ht).le).trans (hhigh t)))))
    rw [hB]
    have hl : Continuous low := continuous_projIcc.comp (by fun_prop)
    have hh' : Continuous high := continuous_projIcc.comp (by fun_prop)
    have h2 : IsClosed {q : D × unitInterval | 1 / 2 ≤ (q.2 : ℝ)} :=
      isClosed_le continuous_const (by fun_prop)
    exact (hcl _ (h2.inter (hC.preimage (continuous_fst.prodMk (hl.comp continuous_snd))))).union
      (hgcl _ (hC.preimage (continuous_fst.prodMk (hh'.comp continuous_snd))))
  refine ⟨B, .of_continuous_injective_isClosedMap ?_ ?_ hclosed, fun x t ht => ?_, ?_⟩
  · refine Continuous.if_le
      (hh.comp (continuous_fst.prodMk
        ((hpT (fun t => 1 + (t : ℝ) / 2) (by fun_prop)).comp continuous_snd)))
      (hg.comp (continuous_fst.prodMk
        ((hpT (fun t => (t : ℝ)) (by fun_prop)).comp continuous_snd)))
      (by fun_prop) continuous_const fun p hp => ?_
    show h (p.1, inT p.2) = g (p.1, outT p.2)
    rw [(hone _ hp).1, (hone _ hp).2, h1, hg0]
  · have hmix : ∀ (x y : D) (s t : Icc (-1 : ℝ) 1), (s : ℝ) ≤ 0 → 0 < (t : ℝ) →
        h (x, inT s) ≠ g (y, outT t) := fun x y s t hs ht he => by
      have hm : g (y, outT t) ∈ range g ∩ range h := ⟨mem_range_self _, _, he⟩
      rw [hgh] at hm
      have h2 := hginj ((hg0 ⟨_, hm⟩).trans rfl : g (⟨_, hm⟩, 0) = g (y, outT t))
      have h3 : (t : ℝ) = 0 := by
        rw [← hout t ht.le]
        exact (congrArg Subtype.val (Prod.ext_iff.1 h2).2).symm
      linarith
    rintro ⟨x, s⟩ ⟨y, t⟩ he
    simp only [B] at he
    split_ifs at he with hs ht ht
    · obtain ⟨hst, hxy⟩ := (hinj _ _ _ _).1 he
      have hst' : (s : ℝ) = t := by
        have h2 := congrArg Subtype.val hst
        rw [hin s hs, hin t ht] at h2
        linarith
      rcases hxy with rfl | ⟨hz, -⟩
      · exact Prod.ext rfl (Subtype.ext hst')
      · have h2 := congrArg Subtype.val hz
        rw [hin s hs, Icc.coe_zero] at h2
        linarith [s.2.1]
    · exact absurd he (hmix x y s t hs (not_le.1 ht))
    · exact absurd he.symm (hmix y x t s ht (not_le.1 hs))
    · obtain ⟨hxy, hst⟩ := Prod.ext_iff.1 (hginj he)
      have h2 := congrArg Subtype.val hst
      rw [hout s (not_le.1 hs).le, hout t (not_le.1 ht).le] at h2
      exact Prod.ext hxy (Subtype.ext h2)
  · simp only [B, if_pos ht.le, (hone t ht).1, h1]
  · intro x hx
    have hclosed : IsClosed (h '' {q | (q.2 : ℝ) ≤ 1 / 2}) :=
      hcl _ (isClosed_le (by fun_prop) continuous_const)
    refine interior_maximal ?_ (isOpen_interior.sdiff hclosed) ⟨hgD hx, ?_⟩
    · rintro y ⟨hy, hyn⟩
      rcases interior_subset hy with ⟨⟨d, t⟩, rfl⟩ | ⟨⟨d, t⟩, rfl⟩
      · refine ⟨(d, ⟨(t : ℝ), by linarith [t.2.1], t.2.2⟩), ?_⟩
        simp only [B]
        split_ifs with ht
        · have ht0 : (t : ℝ) = 0 := le_antisymm ht t.2.1
          rw [(hone _ ht0).1, h1, show t = 0 from Subtype.ext ht0, hg0]
        · exact congrArg g (Prod.ext rfl (Subtype.ext (hout _ (not_le.1 ht).le)))
      · have ht : (1 : ℝ) / 2 < t := not_le.1 fun ht => hyn ⟨(d, t), ht, rfl⟩
        refine ⟨(d, ⟨2 * ((t : ℝ) - 1), by linarith, by linarith [t.2.2]⟩), ?_⟩
        simp only [B]
        rw [if_pos (by show 2 * ((t : ℝ) - 1) ≤ 0; linarith [t.2.2])]
        refine congrArg h (Prod.ext rfl (Subtype.ext ?_))
        rw [hin _ (by show 2 * ((t : ℝ) - 1) ≤ 0; linarith [t.2.2])]
        show 1 + 2 * ((t : ℝ) - 1) / 2 = t
        ring
    · rintro ⟨⟨d, t⟩, ht, hdt⟩
      have h2 := ((hinj d ⟨x, hx⟩ t 1).1 (hdt.trans (h1 ⟨x, hx⟩).symm)).1
      rw [h2] at ht
      exact absurd (show (1 : ℝ) ≤ 1 / 2 from ht) (by norm_num)

/-- The boundary of a tubular neighbourhood is bicollared: the segments and the outer collar
together embed `D × [-1, 1]` as a neighbourhood of `D`, with `D` in the middle. -/
theorem exists_bicollar_of_isTubularBoundary {S D : Set M} (hSD : IsTubularBoundary S D) :
    ∃ B : D × Icc (-1 : ℝ) 1 → M, Continuous B ∧ Injective B ∧
      (∀ (x : D) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → B (x, t) = x) ∧ D ⊆ interior (range B) := by
  obtain ⟨B, hB, h0, hD⟩ := exists_isClosedEmbedding_of_isTubularBoundary hSD
  exact ⟨B, hB.continuous, hB.injective, h0, hD⟩

/-- The boundary of a tubular neighbourhood of a properly embedded surface of a 3-manifold is a
properly embedded surface. -/
theorem isProperSubmanifold_of_isTubularBoundary (hM : TopManifold.IsTopologicalManifold 3 M)
    {S D : Set M} (hS : TopManifold.IsProperSubmanifold 3 2 S) (hSD : IsTubularBoundary S D) :
    TopManifold.IsProperSubmanifold 3 2 D :=
  hSD.isProperSubmanifold hM hS

/-- The boundary of a tubular neighbourhood is unique: the boundaries of any two tubular
neighbourhoods of a properly embedded surface of a 3-manifold are carried to each other by a
homeomorphism of the 3-manifold that fixes the surface. -/
theorem exists_homeomorph_of_isTubularBoundary (hM : TopManifold.IsTopologicalManifold 3 M)
    {S D D' : Set M} (hS : TopManifold.IsProperSubmanifold 3 2 S) (hSD : IsTubularBoundary S D)
    (hSD' : IsTubularBoundary S D') : ∃ e : M ≃ₜ M, e '' D = D' ∧ ∀ x ∈ S, e x = x :=
  hSD.exists_homeomorph hM hS hSD'

/-- A segment with points piling up on its ends from outside: its ends have no collar outside it,
so they are no tubular boundary of its middle, although they are its frontier. -/
theorem not_isTubularBoundary_wildEnds :
    let X : Set ℝ := {x | |x| ≤ 1 ∨ ∃ n : ℕ, |x| = 1 + 1 / (n + 1)}
    ¬ IsTubularBoundary {p : X | (p : ℝ) = 0} {p : X | |(p : ℝ)| = 1} := by
  intro X hSD
  obtain ⟨τ, h, -, -, hh, -, h1, hinj, hS, -, g, hg, -, hginj, hg0, hgh, -⟩ := hSD
  let d : {p : X | |(p : ℝ)| = 1} := ⟨⟨1, Or.inl (by norm_num)⟩, abs_one⟩
  -- the segments cover everything between the ends
  have hcov : ∀ p : X, |(p : ℝ)| ≤ 1 → p ∈ range h := by
    intro p hp
    have hseg : ∀ x : {p : X | |(p : ℝ)| = 1},
        uIcc 0 ((x : X) : ℝ) ⊆ range fun t => ((h (x, t) : X) : ℝ) := fun x => by
      have hS0 : ((h (x, 0) : X) : ℝ) = 0 := by
        have hx : h (x, 0) ∈ range fun x => h (x, 0) := mem_range_self x
        rw [hS] at hx
        exact hx
      have hsub := intermediate_value_univ (X := unitInterval) 0 1
        (f := fun t => ((h (x, t) : X) : ℝ)) (by fun_prop)
      have hsub' := intermediate_value_univ (X := unitInterval) 1 0
        (f := fun t => ((h (x, t) : X) : ℝ)) (by fun_prop)
      simp only [hS0, h1] at hsub hsub'
      rcases le_total 0 ((x : X) : ℝ) with h0 | h0
      · rw [uIcc_of_le h0]; exact hsub
      · rw [uIcc_of_ge h0]; exact hsub'
    rcases le_total 0 (p : ℝ) with h0 | h0
    · rw [abs_of_nonneg h0] at hp
      obtain ⟨t, ht⟩ := hseg d (by rw [uIcc_of_le zero_le_one]; exact ⟨h0, hp⟩)
      exact ⟨_, Subtype.ext ht⟩
    · rw [abs_of_nonpos h0] at hp
      obtain ⟨t, ht⟩ := hseg ⟨⟨-1, Or.inl (by norm_num)⟩, by simp⟩ (by
        rw [uIcc_of_ge (by simp)]; exact ⟨by simp; linarith, h0⟩)
      exact ⟨_, Subtype.ext ht⟩
  -- the collar at the end `1` never gets beyond it
  have hle : ∀ t, |((g (d, t) : X) : ℝ)| ≤ 1 := by
    intro t
    by_contra hc
    obtain ⟨n, hn⟩ := (g (d, t)).2.resolve_left hc
    have hv : 1 + 1 / ((n : ℝ) + 3 / 2) ∈ Icc (1 : ℝ) (1 + 1 / (n + 1)) :=
      ⟨by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3 / 2) by positivity],
        by gcongr; norm_num⟩
    have hsub := intermediate_value_univ (X := unitInterval) 0 t
      (f := fun s => |((g (d, s) : X) : ℝ)|) (by fun_prop)
    simp only [hg0, hn] at hsub
    rw [show |((d : X) : ℝ)| = 1 from d.2] at hsub
    obtain ⟨s, hs⟩ := hsub hv
    simp only at hs
    rcases (g (d, s)).2 with h2 | ⟨m, hm⟩
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3 / 2) := by positivity
      linarith [hs ▸ h2]
    · have h2 : (n : ℝ) + 3 / 2 = m + 1 := by
        have h3 := hs.symm.trans hm
        simp only [one_div, add_right_inj, inv_inj] at h3
        exact h3
      rcases le_or_gt m n with hmn | hmn
      · have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith
      · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hmn
        linarith
  -- so it does not leave the ends, and cannot be injective
  have hm : g (d, 1) ∈ range g ∩ range h := ⟨mem_range_self _, hcov _ (hle 1)⟩
  rw [hgh] at hm
  exact zero_ne_one (Prod.ext_iff.1 (hginj (hg0 ⟨_, hm⟩))).2

end Manifold3.TubularBoundarySanity
