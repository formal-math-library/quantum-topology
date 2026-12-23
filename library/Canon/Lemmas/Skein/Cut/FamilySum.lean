/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Basic
import Canon.Lemmas.Skein.TangleStates
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Skein.Splitting

/-!
# The lifts of the two ends of a family of tangles to a cut surface

Let `j : S₁ → S` cut the surface `S` along a wall.  The lifts of a stated tangle of `S` to the
cut surface `S₁` are the stated tangles whose bands are the preimage of its bands, whose ends
over the boundary of `S` keep their states, and in which two ends glued by `j` have the same
state.  When a smooth family of tangles of `S` is lifted as a whole to a smooth family of tangles
of `S₁`, the lifts of the tangle of any time of the family are the members of that time of the
lifted family, with the states which are constant on the ends glued to each other and agree with
the given states at the ends which lie over ends of the family downstairs.  These states do not
depend on the time, so the lifts of the first and of the last tangle of the family correspond,
and are isotopic in pairs.

## Main definitions

* `Skein.IsFamilyLift j W cl a cl₁ a₁`: the family `(cl₁, a₁)` of the cut surface is a lift of
  the family `(cl, a)`.

## Main results

* `Skein.IsFamilyLift.exists_lifts_eq_image`: the lifts of the tangle of a time of the family are
  the tangles of that time of the lifted family with the states of one set of states, the same
  for all times.
* `Skein.IsFamilyLift.finsum_lifts_eq`: every function of isotopy classes has the same sum over
  the lifts of the first and of the last tangle of the family.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Skein

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

omit [TopologicalSpace S] in
/-- A point of an end of a rectangle is an end point with the label of that end. -/
theorem mem_bandEnds_of_mem_endSegment (σ : Fin m → Bool → L) {e : Fin m × Bool} {p : S × ℝ}
    (hp : p ∈ endSegment a e) : p ∈ bandEnds a σ (σ e.1 e.2) := by
  obtain ⟨s, hs, rfl⟩ := hp
  exact mem_bandEnds_iff.2 ⟨e, rfl, s, hs, rfl⟩

/-- The label of an end point of a boundary tangle which lies on an end of a rectangle is the
label of that end. -/
theorem IsTangleParam.label_eq_of_mem_bandEnds (h : IsTangleParam I X c a)
    {σ : Fin m → Bool → L} {e : Fin m × Bool} {l : L} {p : S × ℝ} (hp : p ∈ endSegment a e)
    (hl : p ∈ bandEnds a σ l) : σ e.1 e.2 = l := by
  obtain ⟨e', hl', s, hs, hp'⟩ := mem_bandEnds_iff.1 hl
  have he : e' = e := h.eq_of_mem_endSegment ⟨s, hs, hp'⟩ hp
  rw [← he]
  exact hl'

/-- The labels of the ends of the rectangles of a boundary tangle are determined by the sets of
the end points with each label. -/
theorem IsTangleParam.bandEnds_injective (h : IsTangleParam I X c a) :
    Function.Injective (bandEnds (L := L) a) := by
  intro σ σ' heq
  funext j b
  have hp : a j (endParam b, 0) ∈ endSegment a (j, b) := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have h1 : a j (endParam b, 0) ∈ bandEnds a σ' (σ j b) := by
    rw [← heq]
    exact mem_bandEnds_of_mem_endSegment σ hp
  exact (h.label_eq_of_mem_bandEnds hp h1).symm

end Ends

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {j : S₁ → S} {W : Set S}

/-- The smooth family `cl₁ v`, `a₁ v` of band parametrisations of the cut surface `S₁` is a
*lift* of the family `cl v`, `a v` of `S` along `j`, for the times `v ∈ [0, 1]`: at every time
it is a tangle whose bands are the preimage of the bands downstairs; and every end upstairs
either lies, at all times, over one and the same end downstairs, or is glued, at all times, to
one and the same other end upstairs (so that it lies over the wall,
`Skein.IsFamilyLift.mem_wall`). -/
structure IsFamilyLift (j : S₁ → S) (W : Set S) {n m n₁ m₁ : ℕ}
    (cl : ℝ → Fin n → ℝ × ℝ → S × ℝ) (a : ℝ → Fin m → ℝ × ℝ → S × ℝ)
    (cl₁ : ℝ → Fin n₁ → ℝ × ℝ → S₁ × ℝ) (a₁ : ℝ → Fin m₁ → ℝ × ℝ → S₁ × ℝ) : Prop where
  /-- The family upstairs is smooth. -/
  smooth : IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) cl₁ a₁
  /-- The members of the family upstairs are tangles. -/
  isTangleParam : ∀ v ∈ Icc (0 : ℝ) 1,
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) (cl₁ v) (a₁ v)
  /-- The bands upstairs are the preimage of the bands downstairs. -/
  bandSystemSet_eq : ∀ v ∈ Icc (0 : ℝ) 1,
    bandSystemSet (cl₁ v) (a₁ v) = Prod.map j id ⁻¹' bandSystemSet (cl v) (a v)
  /-- Every end upstairs lies over one end downstairs, or is glued to one other end upstairs, at
  all times. -/
  ends : ∀ e₁ : Fin m₁ × Bool,
    (∃ e : Fin m × Bool, ∀ v ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      Prod.map j id (a₁ v e₁.1 (endParam e₁.2, s)) = a v e.1 (endParam e.2, s)) ∨
    ∃ e₁' : Fin m₁ × Bool, e₁' ≠ e₁ ∧ ∀ v ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      Prod.map j id (a₁ v e₁.1 (endParam e₁.2, s)) =
        Prod.map j id (a₁ v e₁'.1 (endParam e₁'.2, s))

variable {n m n₁ m₁ : ℕ} {cl : ℝ → Fin n → ℝ × ℝ → S × ℝ} {a : ℝ → Fin m → ℝ × ℝ → S × ℝ}
  {cl₁ : ℝ → Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : ℝ → Fin m₁ → ℝ × ℝ → S₁ × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- Two distinct ends of a lifted family which lie over the same points downstairs lie over the
wall: the cut map is injective off the wall. -/
theorem IsFamilyLift.mem_wall (hj : IsCutMap j W) (h : IsFamilyLift j W cl a cl₁ a₁)
    {e₁ e₁' : Fin m₁ × Bool} (hne : e₁' ≠ e₁) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1)
    (he : Prod.map j id (a₁ v e₁.1 (endParam e₁.2, s)) =
      Prod.map j id (a₁ v e₁'.1 (endParam e₁'.2, s))) :
    j (a₁ v e₁.1 (endParam e₁.2, s)).1 ∈ W := by
  refine (hj.eq_of_eq _ _ (congrArg Prod.fst he)).resolve_left fun h1 => hne ?_
  exact (h.isTangleParam v hv).eq_of_mem_endSegment ⟨s, hs, rfl⟩
    ⟨s, hs, Prod.ext h1 (Prod.ext_iff.1 he).2⟩

/-- **The lifts of the members of a lifted family.**  Let a family of tangles of `S` have a lift
to the cut surface.  There is a set of states of the lifted family, the same for all times, such
that the lifts of the tangle of every time `v` of the family with the states `σ` are the tangles
of the time `v` of the lifted family with the states of this set: the states which agree with
`σ` at the ends lying over ends of the family downstairs, and agree with each other at any two
ends which are glued to each other at all times. -/
theorem IsFamilyLift.exists_lifts_eq_image [T2Space S₁] (hj : IsCutMap j W)
    (h : IsFamilyLift j W cl a cl₁ a₁)
    (hcl : ∀ v ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (cl v) (a v))
    (σ : Fin m → Bool → ℤˣ) :
    ∃ Adm : Set (Fin m₁ → Bool → ℤˣ), ∀ v (hv : v ∈ Icc (0 : ℝ) 1)
      (T : StatedSurfaceTangle (𝓡∂ 2) S),
      T.1 = (bandSystemSet (cl v) (a v), bandEnds (a v) σ) →
      IsSplittingHom.lifts j T =
        (fun σ₁ => StatedTangle.ofParam (h.isTangleParam v hv) σ₁) '' Adm := by
  refine ⟨{σ₁ | (∀ (e₁ : Fin m₁ × Bool) (e : Fin m × Bool),
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
        Prod.map j id (a₁ v e₁.1 (endParam e₁.2, s)) = a v e.1 (endParam e.2, s)) →
      σ₁ e₁.1 e₁.2 = σ e.1 e.2) ∧
    ∀ e₁ e₁' : Fin m₁ × Bool, (∀ v ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      Prod.map j id (a₁ v e₁.1 (endParam e₁.2, s)) =
        Prod.map j id (a₁ v e₁'.1 (endParam e₁'.2, s))) → σ₁ e₁'.1 e₁'.2 = σ₁ e₁.1 e₁.2}, ?_⟩
  intro v hv T hT
  have h₁ := h.isTangleParam v hv
  have h₀ := hcl v hv
  have hT1 : T.1.1 = bandSystemSet (cl v) (a v) := congrArg Prod.fst hT
  have hT2 : T.1.2 = bandEnds (a v) σ := congrArg Prod.snd hT
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdisj := hj.disjoint_wall_boundary
  ext T₁
  constructor
  · -- a lift is the tangle of an admissible state
    rintro ⟨hB, hold, hglue⟩
    have hB' : T₁.1.1 = bandSystemSet (cl₁ v) (a₁ v) := by
      rw [h.bandSystemSet_eq v hv, ← hT1]
      exact hB ()
    obtain ⟨σ₁, hσ₁⟩ := T₁.exists_labels_of_bands_eq h₁ hB'
    refine ⟨σ₁, ⟨fun e₁ e he => ?_, fun e₁ e₁' he => ?_⟩,
      Subtype.ext (Prod.ext hB'.symm hσ₁.symm)⟩
    · -- an end over an end downstairs keeps its state
      have hpe : a₁ v e₁.1 (endParam e₁.2, 0) ∈ endSegment (a₁ v) e₁ := ⟨0, hz, rfl⟩
      have hjp : Prod.map j id (a₁ v e₁.1 (endParam e₁.2, 0)) = a v e.1 (endParam e.2, 0) :=
        he v hv 0 hz
      have hbd : j (a₁ v e₁.1 (endParam e₁.2, 0)).1 ∈ (𝓡∂ 2).boundary S := by
        have h1 := h₀.end_mem e
        rw [← hjp] at h1
        exact h1
      have h1 : a₁ v e₁.1 (endParam e₁.2, 0) ∈ T₁.1.2 (σ₁ e₁.1 e₁.2) := by
        rw [hσ₁]
        exact mem_bandEnds_of_mem_endSegment σ₁ hpe
      have h2 := (hold () (σ₁ e₁.1 e₁.2) _ hbd).1 h1
      rw [hT2] at h2
      exact (h₀.label_eq_of_mem_bandEnds ⟨0, hz, hjp.symm⟩ h2).symm
    · -- two ends glued to each other have the same state
      have hpe : a₁ v e₁.1 (endParam e₁.2, 0) ∈ endSegment (a₁ v) e₁ := ⟨0, hz, rfl⟩
      have hqe : a₁ v e₁'.1 (endParam e₁'.2, 0) ∈ endSegment (a₁ v) e₁' := ⟨0, hz, rfl⟩
      have hpq := he v hv 0 hz
      have hfst : j (a₁ v e₁.1 (endParam e₁.2, 0)).1 = j (a₁ v e₁'.1 (endParam e₁'.2, 0)).1 :=
        congrArg Prod.fst hpq
      have hsnd : (a₁ v e₁.1 (endParam e₁.2, 0)).2 = (a₁ v e₁'.1 (endParam e₁'.2, 0)).2 :=
        (Prod.ext_iff.1 hpq).2
      have h1 : a₁ v e₁.1 (endParam e₁.2, 0) ∈ T₁.1.2 (σ₁ e₁.1 e₁.2) := by
        rw [hσ₁]
        exact mem_bandEnds_of_mem_endSegment σ₁ hpe
      have h2 := (hglue () () (σ₁ e₁.1 e₁.2) _ _ hfst hsnd).1 h1
      rw [hσ₁] at h2
      exact h₁.label_eq_of_mem_bandEnds hqe h2
  · -- the tangle of an admissible state is a lift
    rintro ⟨σ₁, ⟨hold, hglue⟩, rfl⟩
    -- an end point upstairs over a point identified with another one: the other one is an end
    -- point with the same state
    have key : ∀ (l : ℤˣ) (p q : S₁ × ℝ), j p.1 = j q.1 → p.2 = q.2 →
        p ∈ bandEnds (a₁ v) σ₁ l → q ∈ bandEnds (a₁ v) σ₁ l := by
      intro l p q hpq hh hp1
      by_cases hpqe : p = q
      · rw [← hpqe]
        exact hp1
      obtain ⟨e₁, hl, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp1
      have hne1 : (a₁ v e₁.1 (endParam e₁.2, s)).1 ≠ q.1 := fun h1 => hpqe (Prod.ext h1 hh)
      have hw : j (a₁ v e₁.1 (endParam e₁.2, s)).1 ∈ W :=
        (hj.eq_of_eq _ _ hpq).resolve_left hne1
      rcases h.ends e₁ with ⟨e, he⟩ | ⟨e₁', hne, he⟩
      · have h1 : (a v e.1 (endParam e.2, s)).1 ∈ (𝓡∂ 2).boundary S :=
          (h₀.2.1 e.1 _ (endParam_mem e.2) s hs).1
        rw [← he v hv s hs] at h1
        exact absurd h1 fun hb => hdisj.le_bot ⟨hw, hb⟩
      · have h5 := he v hv s hs
        have hfst : j (a₁ v e₁.1 (endParam e₁.2, s)).1 = j (a₁ v e₁'.1 (endParam e₁'.2, s)).1 :=
          congrArg Prod.fst h5
        have hsnd : (a₁ v e₁.1 (endParam e₁.2, s)).2 = (a₁ v e₁'.1 (endParam e₁'.2, s)).2 :=
          (Prod.ext_iff.1 h5).2
        have hp'ne : (a₁ v e₁.1 (endParam e₁.2, s)).1 ≠ (a₁ v e₁'.1 (endParam e₁'.2, s)).1 := by
          intro h6
          have h7 : a₁ v e₁.1 (endParam e₁.2, s) = a₁ v e₁'.1 (endParam e₁'.2, s) :=
            Prod.ext h6 hsnd
          exact hne (h₁.eq_of_mem_endSegment ⟨s, hs, rfl⟩ ⟨s, hs, h7⟩)
        rcases hj.fibre_le_two q.1 _ _ hpq.symm hfst with h7 | h7 | h7
        · exact absurd h7.symm hne1
        · exact absurd h7 hp'ne
        · have hq : q = a₁ v e₁'.1 (endParam e₁'.2, s) :=
            Prod.ext h7 (hh.symm.trans hsnd)
          rw [hq]
          refine mem_bandEnds_iff.2 ⟨e₁', ?_, s, hs, rfl⟩
          rw [hglue e₁ e₁' he]
          exact hl
    refine ⟨fun _ => ?_, fun _ l p hp => ⟨fun hp1 => ?_, fun hp2 => ?_⟩,
      fun _ _ l p q hpq hh => ⟨key l p q hpq hh, key l q p hpq.symm hh.symm⟩⟩
    · -- the bands
      rw [hT1]
      exact h.bandSystemSet_eq v hv
    · -- an end point over the boundary downstairs lies over an end point with the same state
      obtain ⟨e₁, hl, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp1
      rcases h.ends e₁ with ⟨e, he⟩ | ⟨e₁', hne, he⟩
      · rw [hT2]
        refine mem_bandEnds_iff.2 ⟨e, ?_, s, hs, (he v hv s hs).symm⟩
        rw [← hold e₁ e he]
        exact hl
      · exact absurd hp fun hb => hdisj.le_bot ⟨h.mem_wall hj hne hv hs (he v hv s hs), hb⟩
    · -- a point over an end point downstairs is an end point with the same state
      rw [hT2] at hp2
      obtain ⟨e, hl, s, hs, hps⟩ := mem_bandEnds_iff.1 hp2
      have hpB : p ∈ bandSystemSet (cl₁ v) (a₁ v) := by
        rw [h.bandSystemSet_eq v hv]
        change (j p.1, p.2) ∈ bandSystemSet (cl v) (a v)
        rw [← hps]
        exact Or.inr (mem_iUnion.2 ⟨e.1, _, endParam_mem_bandRect e.2 hs, rfl⟩)
      have hpb : p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) :=
        Height.mem_boundary_prod_real_iff.2 (hj.mem_boundary _ hp)
      obtain ⟨e₁, s', hs', rfl⟩ := h₁.exists_mem_endSegment hpB hpb
      rcases h.ends e₁ with ⟨e', he'⟩ | ⟨e₁', hne, he'⟩
      · have hee : e' = e :=
          h₀.eq_of_mem_endSegment ⟨s', hs', (he' v hv s' hs').symm⟩ ⟨s, hs, hps⟩
        refine mem_bandEnds_iff.2 ⟨e₁, ?_, s', hs', rfl⟩
        rw [hold e₁ e' he', hee]
        exact hl
      · exact absurd hp fun hb =>
          hdisj.le_bot ⟨h.mem_wall hj hne hv hs' (he' v hv s' hs'), hb⟩

/-- **The lifts of the two ends of a lifted family.**  If a smooth family of tangles of `S` has
a lift to the cut surface (`Skein.IsFamilyLift`), then the lifts of its first and of its last
tangle correspond, isotopic to each other in pairs; so every function of isotopy classes has the
same sum over the lifts of the two. -/
theorem IsFamilyLift.finsum_lifts_eq [T2Space S₁] {N : Type*} [AddCommMonoid N]
    (hj : IsCutMap j W) (h : IsFamilyLift j W cl a cl₁ a₁)
    (hcl : ∀ v ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (cl v) (a v))
    {σ : Fin m → Bool → ℤˣ} {T T' : StatedSurfaceTangle (𝓡∂ 2) S}
    (hT : T.1 = (bandSystemSet (cl 0) (a 0), bandEnds (a 0) σ))
    (hT' : T'.1 = (bandSystemSet (cl 1) (a 1), bandEnds (a 1) σ))
    (g : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) ℤˣ → N) :
    ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T, g (Quot.mk _ T₁) =
      ∑ᶠ T₁ ∈ IsSplittingHom.lifts j T', g (Quot.mk _ T₁) := by
  obtain ⟨Adm, hAdm⟩ := h.exists_lifts_eq_image hj hcl σ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hinj : ∀ v (hv : v ∈ Icc (0 : ℝ) 1),
      InjOn (fun σ₁ => StatedTangle.ofParam (h.isTangleParam v hv) σ₁) Adm :=
    fun v hv σ₁ _ σ₁' _ heq =>
      (h.isTangleParam v hv).bandEnds_injective (congrArg (fun T₁ => T₁.1.2) heq)
  rw [hAdm 0 h0 T hT, hAdm 1 h1 T' hT', finsum_mem_image (hinj 0 h0),
    finsum_mem_image (hinj 1 h1)]
  exact finsum_mem_congr rfl fun σ₁ _ => congrArg g
    (Quot.sound ⟨n₁, m₁, cl₁, a₁, σ₁, h.smooth, h.isTangleParam, rfl, rfl⟩)

end Skein
