/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallBox
import Canon.Lemmas.Skein.Wall.Ambient
import Canon.Lemmas.Skein.Wall.OffWall
import Canon.Lemmas.Skein.Wall.RealisationUnique

/-!
# Thinned systems of bands and the set removed by the thinning

The thinned set `Skein.KRel.thinSet r c a` of a system of bands `(c, a)` is obtained by
shortening every transversal by the factor which the function `r` takes at its core point.

## Main results

* `Skein.KRel.thinSet_subset_bandSystemSet`: for `r` with values in `(0, 1]` the thinned set lies
  in the set of the bands.
* `Skein.KRel.bandSystemSet_thin_eq_thinSet`: the thinned set is the set of the bands
  reparametrised by `Skein.thinMap`, for width functions which are `r` of the core point.
* `Skein.IsBandSystem.transversal_mem_boundary`: a transversal of a system of bands lies on the
  boundary of the thickened surface as soon as one of its points does.
* `Skein.KRel.thinSet_inter_bandSystemSet_subset`: if a system of bands runs along a second one
  away from the boundary and from a set `B` which contains every transversal of the two systems
  that it meets, and `r = 1` on `B` and on the boundary, then a point of the thinned first system
  which lies on the second system lies on the thinned second system.
* `Skein.KRel.exists_removed_set`: thinning removes one and the same set, disjoint from `B`, from
  all members of a family of systems of bands which run along each other.
-/

open scoped Manifold
open Set

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

omit [TopologicalSpace S] in
/-- The thinned set lies in the set of the bands. -/
theorem thinSet_subset_bandSystemSet {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} {r : S × ℝ → ℝ} (hr : ∀ y, r y ∈ Ioc (0 : ℝ) 1) :
    thinSet r c a ⊆ bandSystemSet c a := by
  rintro y ⟨x, s, t, hs, ht, rfl⟩
  have h := hr (core c a x s)
  refine mem_bandSystemSet_iff_elim.2 ⟨x, s, hs, _, ⟨?_, ?_⟩, rfl⟩
  · nlinarith [mul_nonneg h.1.le (sub_nonneg.2 ht.1), h.2]
  · nlinarith [mul_nonneg h.1.le (sub_nonneg.2 ht.2), h.2]

omit [TopologicalSpace S] in
/-- The set of the bands thinned by width functions which are `r` of the core point is the
thinned set. -/
theorem bandSystemSet_thin_eq_thinSet {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} {r : S × ℝ → ℝ} {ρc : Fin n → ℝ → ℝ} {ρa : Fin m → ℝ → ℝ}
    (hc : ∀ i s, ρc i s = r (c i (s, 0))) (ha : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ρa j s = r (a j (s, 0))) :
    bandSystemSet (fun i => c i ∘ thinMap (ρc i)) (fun j => a j ∘ thinMap (ρa j)) =
      thinSet r c a := by
  ext y
  rw [mem_bandSystemSet_iff_elim]
  constructor
  · rintro ⟨x, s, hs, t, ht, rfl⟩
    refine ⟨x, s, t, hs, ht, ?_⟩
    rcases x with i | j
    · simp only [Sum.elim_inl, Function.comp_apply, thinMap, hc, core_inl]
    · simp only [Sum.elim_inr, Function.comp_apply, thinMap, ha j s hs, core_inr]
  · rintro ⟨x, s, t, hs, ht, rfl⟩
    refine ⟨x, s, hs, t, ht, ?_⟩
    rcases x with i | j
    · simp only [Sum.elim_inl, Function.comp_apply, thinMap, hc, core_inl]
    · simp only [Sum.elim_inr, Function.comp_apply, thinMap, ha j s hs, core_inr]

/-- A transversal of a system of bands in the thickened surface lies on the boundary as soon as
one of its points does. -/
theorem _root_.Skein.IsBandSystem.transversal_mem_boundary {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) {x : Fin n ⊕ Fin m}
    {s t t' : ℝ} (hs : s ∈ coreDom (n := n) (m := m) x) (ht : t ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1)
    (hb : Sum.elim c a x (s, t) ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)) :
    Sum.elim c a x (s, t') ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
  rcases x with i | j
  · rw [← ModelWithCorners.compl_interior] at hb
    exact absurd (h.1.2.2.2.2 i s t (abs_le.2 ht)) hb
  · exact (h.2.2.2.2.1 j (s, t') ⟨hs, ht'⟩).2 ((h.2.2.2.2.1 j (s, t) ⟨hs, ht⟩).1 hb)

/-- **Thinning two systems of bands which run along each other.**  Let the system `(c, a)` run
along the system `(c', a')` at all parameters whose core point is outside `B` and not over the
boundary, the transversals of the two systems through points of `B` lying in `B`, and let `r`
be `1` on `B` and on the boundary.  Then a point of the system `(c, a)` thinned by `r` which
lies on `(c', a')` lies on `(c', a')` thinned by `r`. -/
theorem thinSet_inter_bandSystemSet_subset {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}
    (hp : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c a) (hp' : IsBandSystem (I.prod 𝓘(ℝ, ℝ)) c' a')
    {r : S × ℝ → ℝ} (hr : ∀ y, r y ∈ Ioc (0 : ℝ) 1) {B : Set (S × ℝ)} (hrB : ∀ y ∈ B, r y = 1)
    (hrbd : ∀ y ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ), r y = 1)
    (hB : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c a x (s, t) ∈ B → ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim c a x (s, t') ∈ B)
    (hB' : ∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim c' a' x (s, t) ∈ B → ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' x (s, t') ∈ B)
    (hrun : ∀ x, ∀ s ∈ coreDom (n := n) (m := m) x, core c a x s ∉ B →
      (core c a x s).1 ∉ I.boundary S → RunsAlongAt c a c' a' x s) :
    thinSet r c a ∩ bandSystemSet c' a' ⊆ thinSet r c' a' := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  rintro y ⟨⟨x, s, t, hs, ht, rfl⟩, hy⟩
  obtain ⟨x', s', hs', t', ht', hy⟩ := mem_bandSystemSet_iff_elim.1 hy
  -- a point of `(c', a')` whose core point has `r = 1` is a point of the thinned system
  have key : r (core c' a' x' s') = 1 →
      Sum.elim c a x (s, r (core c a x s) * t) ∈ thinSet r c' a' := fun h1 =>
    ⟨x', s', t', hs', ht', by rw [h1, one_mul, hy]⟩
  by_cases hpB : core c a x s ∈ B
  · -- the transversal lies in `B`
    rw [hrB _ hpB, one_mul] at hy key ⊢
    rw [core_eq_elim] at hpB
    refine key (hrB _ ?_)
    rw [core_eq_elim]
    exact hB' x' s' hs' t' ht' (hy ▸ hB x s hs 0 h0 hpB t ht) 0 h0
  by_cases hpb : (core c a x s).1 ∈ I.boundary S
  · -- the transversal lies on the boundary
    have hpb' := TangleStack.mem_boundary_prod_real_iff.2 hpb
    rw [hrbd _ hpb', one_mul] at hy key ⊢
    rw [core_eq_elim] at hpb'
    refine key (hrbd _ ?_)
    rw [core_eq_elim]
    exact hp'.transversal_mem_boundary hs' ht' h0 (hy ▸ hp.transversal_mem_boundary hs h0 ht hpb')
  · -- the transversal is a transversal of `(c', a')`
    obtain ⟨x'', s'', hs'', w, -, hw⟩ := hrun x s hs hpB hpb
    have hw' : ∀ t₁ ∈ Icc (-1 : ℝ) 1, Sum.elim c' a' x'' (s'', t₁) = Sum.elim c a x (s, t₁) := by
      simpa using hw.self_of_nhds
    have hrt : r (core c a x s) * t ∈ Icc (-1 : ℝ) 1 := by
      have h := hr (core c a x s)
      constructor
      · nlinarith [mul_nonneg h.1.le (sub_nonneg.2 ht.1), h.2]
      · nlinarith [mul_nonneg h.1.le (sub_nonneg.2 ht.2), h.2]
    refine ⟨x'', s'', t, interior_subset hs'', ht, ?_⟩
    rw [core_eq_elim c' a', hw' 0 h0, ← core_eq_elim, hw' _ hrt]

/-- **The removed set.**  Let parametrisations of boundary tangles run along each other at all
parameters whose core point is outside `B` and not over the boundary, the transversals through
points of `B` lying in `B`, and let `r` be `1` on `B` and on the boundary.  Then thinning by `r`
removes one and the same set `R`, which does not meet `B`, from all of them. -/
theorem exists_removed_set {ι : Type*} {n m : ι → ℕ} {c : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ}
    {a : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ}
    (hp : ∀ k, IsTangleParam I (I.boundary S) (c k) (a k)) {r : S × ℝ → ℝ}
    (hr : ∀ y, r y ∈ Ioc (0 : ℝ) 1) {B : Set (S × ℝ)} (hrB : ∀ y ∈ B, r y = 1)
    (hrbd : ∀ y ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ), r y = 1)
    (hB : ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim (c k) (a k) x (s, t) ∈ B →
      ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim (c k) (a k) x (s, t') ∈ B)
    (hrun : ∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x, core (c k) (a k) x s ∉ B →
      (core (c k) (a k) x s).1 ∉ I.boundary S → RunsAlongAt (c k) (a k) (c l) (a l) x s) :
    ∃ R : Set (S × ℝ), Disjoint R B ∧
      ∀ k, thinSet r (c k) (a k) = bandSystemSet (c k) (a k) \ R := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  refine ⟨⋃ l, bandSystemSet (c l) (a l) \ thinSet r (c l) (a l), ?_, fun k => ?_⟩
  · -- a point of a member in `B` has `r = 1` at its core point
    refine disjoint_left.2 fun y hy hyB => ?_
    obtain ⟨l, hyl, hyn⟩ := mem_iUnion.1 hy
    obtain ⟨x, s, hs, t, ht, rfl⟩ := mem_bandSystemSet_iff_elim.1 hyl
    refine hyn ⟨x, s, t, hs, ht, ?_⟩
    rw [hrB _ (by rw [core_eq_elim]; exact hB l x s hs t ht hyB 0 h0), one_mul]
  · refine Subset.antisymm (fun y hy => ⟨thinSet_subset_bandSystemSet hr hy, fun hyR => ?_⟩)
      fun y hy => ?_
    · obtain ⟨l, hyl, hyn⟩ := mem_iUnion.1 hyR
      exact hyn (thinSet_inter_bandSystemSet_subset (hp k).1 (hp l).1 hr hrB hrbd (hB k) (hB l)
        (fun x s hs => hrun k l x s hs) ⟨hy, hyl⟩)
    · by_contra hyn
      exact hy.2 (mem_iUnion.2 ⟨k, hy.1, hyn⟩)

end Skein.KRel
