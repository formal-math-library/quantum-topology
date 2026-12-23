/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.SeamGlue
import Canon.Lemmas.Skein.Cut.States
import Canon.Lemmas.Skein.TangleStates
import Canon.Skein.Splitting

/-!
# The states and the lifts of a tangle glued along its seams

Let `j : S₀ → S` cut the surface `S` along the wall curve `W`, and let a tangle of the cut
surface `S₀` be seamed along the wall (`Skein.IsSeamed`), so that its image is a tangle of `S`
(`Skein.IsCutMap.exists_isTangleParam_of_isSeamed`).  The ends of the glued tangle are the images
of the ends of the tangle of `S₀` off the wall.  So states of these ends make the glued tangle
a stated tangle `T` of `S`, and the lifts of `T` to the cut surface
(`Skein.IsSplittingHom.lifts`) are the tangle of `S₀` itself with the given states off the
wall and any states over the wall which are the same on the two ends of every seam.

## Main statements

* `Skein.IsCutMap.exists_endSegment_eq_image`: an end of a tangle of `S` swept out by the image
  of a tangle of `S₀` is the image of an end.
* `Skein.IsSeamed.mem_lifts_iff`: the lifts of a stated tangle with the bands and the ends of
  the image of a seamed tangle.
* `Skein.IsCutMap.exists_isTangleParam_lifts_of_isSeamed`: the glued tangle with a
  parametrisation, the correspondence of its ends with the ends off the wall, and its lifts
  for all states at once.
* `Skein.IsCutMap.exists_statedTangle_of_isSeamed`: the glued stated tangle and its lifts.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

namespace Skein

universe u

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {j : S₀ → S} {W : Set S} {n m : ℕ}
  {c₀ : Fin n → ℝ × ℝ → S₀ × ℝ} {a₀ : Fin m → ℝ × ℝ → S₀ × ℝ}

/-- **The ends of a glued tangle.**  Let the bands of a tangle of `S` be the image of the bands
of a tangle of the cut surface `S₀`.  Then every end of a rectangle of the tangle of `S` is the
image of an end of a rectangle of the tangle of `S₀`. -/
theorem IsCutMap.exists_endSegment_eq_image [T2Space S₀] (hj : IsCutMap j W)
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₀ a₀) {n' m' : ℕ}
    {c : Fin n' → ℝ × ℝ → S × ℝ} {a : Fin m' → ℝ × ℝ → S × ℝ}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    (hset : bandSystemSet c a = Prod.map j (id : ℝ → ℝ) '' bandSystemSet c₀ a₀)
    (e' : Fin m' × Bool) :
    ∃ e : Fin m × Bool, endSegment a e' = Prod.map j (id : ℝ → ℝ) '' endSegment a₀ e := by
  have : T2Space S := hj.t2Space
  obtain ⟨g, hg, hgj, hjg, -⟩ := hj.exists_section
  have hdis := Set.disjoint_left.1 hj.disjoint_wall_boundary
  -- the points of the end lie over the boundary of `S`, off the wall
  have hb : ∀ q ∈ endSegment a e', q.1 ∈ (𝓡∂ 2).boundary S := fun q hq =>
    TangleStack.mem_boundary_prod_real_iff.1 (hp.endSegment_subset e' hq).2
  have hW' : ∀ q ∈ endSegment a e', q.1 ∉ W := fun q hq h => hdis h (hb q hq)
  -- the end, lifted by the inverse of the cut map off the wall
  have hlift : ∀ q ∈ endSegment a e', Prod.map g (id : ℝ → ℝ) q ∈ bandSystemSet c₀ a₀ ∧
      Prod.map j (id : ℝ → ℝ) (Prod.map g (id : ℝ → ℝ) q) = q := by
    intro q hq
    have hq' := (hp.endSegment_subset e' hq).1
    rw [hset] at hq'
    obtain ⟨p₀, hp₀, rfl⟩ := hq'
    have h1 : g (j p₀.1) = p₀.1 := hgj _ (hW' _ hq)
    have h2 : Prod.map g (id : ℝ → ℝ) (Prod.map j (id : ℝ → ℝ) p₀) = p₀ := Prod.ext h1 rfl
    rw [h2]
    exact ⟨hp₀, rfl⟩
  have hV : IsPreconnected (Prod.map g (id : ℝ → ℝ) '' endSegment a e') := by
    refine (hp.isPreconnected_endSegment e').image _ ?_
    have hc : ContinuousOn (Prod.map g (id : ℝ → ℝ)) (Wᶜ ×ˢ (univ : Set ℝ)) :=
      hg.continuousOn.prodMap continuousOn_id
    exact hc.mono fun q hq => ⟨hW' q hq, mem_univ _⟩
  have hsub : Prod.map g (id : ℝ → ℝ) '' endSegment a e' ⊆
      bandSystemSet c₀ a₀ ∩ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₀ × ℝ) := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨(hlift q hq).1, TangleStack.mem_boundary_prod_real_iff.2 (hj.mem_boundary _ ?_)⟩
    have h1 : j (g q.1) = q.1 := hjg _ (hW' q hq)
    change j (g q.1) ∈ _
    rw [h1]
    exact hb q hq
  have h0 : a e'.1 (endParam e'.2, 0) ∈ endSegment a e' :=
    ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hp0 := hsub (mem_image_of_mem _ h0)
  obtain ⟨e, he⟩ := h₀.exists_mem_endSegment hp0.1 hp0.2
  have hVe := h₀.subset_endSegment_of_isPreconnected hV hsub (mem_image_of_mem _ h0) he
  refine ⟨e, Subset.antisymm (fun q hq => ?_) ?_⟩
  · exact ⟨_, hVe (mem_image_of_mem _ hq), (hlift q hq).2⟩
  · have hcont : Continuous (Prod.map j (id : ℝ → ℝ)) := hj.continuous.prodMap continuous_id
    have hsub' : Prod.map j (id : ℝ → ℝ) '' endSegment a₀ e ⊆
        bandSystemSet c a ∩ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
      rintro _ ⟨p₀, hp₀, rfl⟩
      refine ⟨hset ▸ mem_image_of_mem _ (h₀.endSegment_subset e hp₀).1,
        (TangleStack.mem_boundary_prod_real_iff (p := Prod.map j (id : ℝ → ℝ) p₀)).2 ?_⟩
      have h1 : j p₀.1 = (a e'.1 (endParam e'.2, 0)).1 := by
        rw [h₀.fst_eq_of_mem_endSegment hp₀, ← h₀.fst_eq_of_mem_endSegment he]
        exact congrArg (fun r : S × ℝ => r.1) (hlift _ h0).2
      change j p₀.1 ∈ _
      rw [h1]
      exact hb _ h0
    exact hp.subset_endSegment_of_isPreconnected
      ((h₀.isPreconnected_endSegment e).image _ hcont.continuousOn) hsub'
      (mem_image_of_mem _ he) ((hlift _ h0).2.symm ▸ h0)

/-- **The lifts of a glued tangle.**  Let `j : S₀ → S` cut the surface `S` along the wall `W`,
let the tangle `(c₀, a₀)` of the cut surface be seamed along the wall, and let `T` be a stated
tangle of `S` whose bands are the image of the bands of `(c₀, a₀)` and whose ends with the state
`l` are the images of the ends with the state `σ₀ = l` which lie over the boundary of `S`.  The
lifts of `T` to the cut surface are the stated tangles with the bands `(c₀, a₀)` and states `σ`
which are `σ₀` on the ends off the wall and take the same value on two ends whose middles have
the same image, the two ends of a seam. -/
theorem IsSeamed.mem_lifts_iff [T2Space S₀] (hs : IsSeamed j W a₀) (hj : IsCutMap j W)
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₀ a₀) {σ₀ : Fin m → Bool → ℤˣ}
    {T : StatedSurfaceTangle (𝓡∂ 2) S}
    (hB : T.1.1 = Prod.map j (id : ℝ → ℝ) '' bandSystemSet c₀ a₀)
    (hE : ∀ l, T.1.2 l = Prod.map j (id : ℝ → ℝ) '' bandEnds a₀ σ₀ l ∩
      Prod.fst ⁻¹' (𝓡∂ 2).boundary S)
    (T₀ : StatedSurfaceTangle (𝓡∂ 2) S₀) :
    T₀ ∈ IsSplittingHom.lifts j T ↔ ∃ σ : Fin m → Bool → ℤˣ,
      (∀ k e, j (a₀ k (endParam e, 0)).1 ∉ W → σ k e = σ₀ k e) ∧
      (∀ k e k' e', Prod.map j (id : ℝ → ℝ) (a₀ k (endParam e, 0)) =
        Prod.map j (id : ℝ → ℝ) (a₀ k' (endParam e', 0)) → σ k e = σ k' e') ∧
      T₀ = StatedTangle.ofParam h₀ σ := by
  have hdis := Set.disjoint_left.1 hj.disjoint_wall_boundary
  have hmid : ∀ e : Fin m × Bool, a₀ e.1 (endParam e.2, 0) ∈ endSegment a₀ e := fun e =>
    ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  -- the state of the end through a point
  have hstate : ∀ (σ : Fin m → Bool → ℤˣ) (e : Fin m × Bool) (p : S₀ × ℝ) (l : ℤˣ),
      p ∈ endSegment a₀ e → (p ∈ bandEnds a₀ σ l ↔ σ e.1 e.2 = l) := by
    intro σ e p l hp
    rw [mem_bandEnds_iff]
    constructor
    · rintro ⟨e₁, hl, hp₁⟩
      rw [h₀.eq_of_mem_endSegment hp hp₁]
      exact hl
    · exact fun hl => ⟨e, hl, hp⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hB₀ : T₀.1.1 = bandSystemSet c₀ a₀ := by
      rw [h1 (), hB, ← hs.preimage_image_bandSystemSet hj h₀]
    obtain ⟨σ, hσ⟩ := T₀.exists_labels_of_bands_eq h₀ hB₀
    refine ⟨σ, fun k e hk => ?_, fun k e k' e' hkk => ?_, Subtype.ext (Prod.ext hB₀ hσ)⟩
    · have hb : j (a₀ k (endParam e, 0)).1 ∈ (𝓡∂ 2).boundary S :=
        ((hj.mem_boundary_iff _).1 (h₀.end_mem (k, e))).resolve_right hk
      have h4 := (h2 () (σ k e) (a₀ k (endParam e, 0)) hb).1
        (by rw [hσ]; exact (hstate σ (k, e) _ _ (hmid (k, e))).2 rfl)
      rw [hE] at h4
      obtain ⟨⟨p', hp', hpp⟩, -⟩ := h4
      have hpp₁ : j p'.1 = j (a₀ k (endParam e, 0)).1 := congrArg (fun r : S × ℝ => r.1) hpp
      have h5 : p' = a₀ k (endParam e, 0) :=
        Prod.ext (hj.eq_of_notMem_wall hpp₁ (hpp₁ ▸ hk)) (congrArg (fun r : S × ℝ => r.2) hpp)
      rw [h5] at hp'
      exact ((hstate σ₀ (k, e) _ _ (hmid (k, e))).1 hp').symm
    · have h4 := (h3 () () (σ k e) (a₀ k (endParam e, 0)) (a₀ k' (endParam e', 0))
        (congrArg (fun r : S × ℝ => r.1) hkk) (congrArg (fun r : S × ℝ => r.2) hkk)).1
        (by rw [hσ]; exact (hstate σ (k, e) _ _ (hmid (k, e))).2 rfl)
      rw [hσ] at h4
      exact ((hstate σ (k', e') _ _ (hmid (k', e'))).1 h4).symm
  · rintro ⟨σ, hσ₀, hσ, rfl⟩
    have key : ∀ (l : ℤˣ) (p q : S₀ × ℝ), j p.1 = j q.1 → p.2 = q.2 →
        p ∈ bandEnds a₀ σ l → q ∈ bandEnds a₀ σ l := by
      intro l p q h1 h2 hp
      by_cases hpq : p = q
      · rwa [← hpq]
      · obtain ⟨e₁, hl, s₁, hs₁, hp₁⟩ := mem_bandEnds_iff.1 hp
        have hpb : p ∈ bandSystemSet c₀ a₀ :=
          hp₁ ▸ Or.inr (mem_iUnion.2 ⟨e₁.1, _, endParam_mem_bandRect e₁.2 hs₁, rfl⟩)
        obtain ⟨e, e', s, hs', -, hpe, hqe, hmid'⟩ :=
          hs.exists_partner hj h₀ hpb (Prod.ext h1 h2) hpq
        have hpe' : p ∈ endSegment a₀ e := ⟨s, hs', hpe.symm⟩
        have hqe' : q ∈ endSegment a₀ e' := ⟨s, hs', hqe.symm⟩
        rw [hstate σ e' q l hqe', ← hσ e.1 e.2 e'.1 e'.2 hmid']
        exact (hstate σ e p l hpe').1 hp
    refine ⟨fun _ => ?_, fun _ l p hp => ?_, fun _ _ l p q h1 h2 =>
      ⟨key l p q h1 h2, key l q p h1.symm h2.symm⟩⟩
    · change bandSystemSet c₀ a₀ = _
      rw [hB, ← hs.preimage_image_bandSystemSet hj h₀]
    · have hpW : j p.1 ∉ W := fun h => hdis h hp
      change p ∈ bandEnds a₀ σ l ↔ _
      rw [hE]
      constructor
      · intro hpl
        obtain ⟨e, hl, s, hs', rfl⟩ := mem_bandEnds_iff.1 hpl
        have hpe : a₀ e.1 (endParam e.2, s) ∈ endSegment a₀ e := ⟨s, hs', rfl⟩
        have hk : j (a₀ e.1 (endParam e.2, 0)).1 ∉ W := by
          rw [← h₀.fst_eq_of_mem_endSegment hpe]
          exact hpW
        refine ⟨⟨_, (hstate σ₀ e _ l hpe).2 ?_, rfl⟩, hp⟩
        rw [← hσ₀ e.1 e.2 hk]
        exact hl
      · rintro ⟨⟨p', hp', hpp⟩, -⟩
        have hpp₁ : j p'.1 = j p.1 := congrArg (fun r : S × ℝ => r.1) hpp
        have h5 : p' = p :=
          Prod.ext (hj.eq_of_notMem_wall hpp₁ (hpp₁ ▸ hpW)) (congrArg (fun r : S × ℝ => r.2) hpp)
        rw [h5] at hp'
        obtain ⟨e, hl, s, hs', rfl⟩ := mem_bandEnds_iff.1 hp'
        have hpe : a₀ e.1 (endParam e.2, s) ∈ endSegment a₀ e := ⟨s, hs', rfl⟩
        have hk : j (a₀ e.1 (endParam e.2, 0)).1 ∉ W := by
          rw [← h₀.fst_eq_of_mem_endSegment hpe]
          exact hpW
        refine (hstate σ e _ l hpe).2 ?_
        rw [hσ₀ e.1 e.2 hk]
        exact hl

omit [IsManifold (𝓡∂ 2) ∞ S₀] [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The states of a glued tangle.**  Let the bands of the tangle `(c, a)` of `S` be the image
of the bands of the tangle `(c₀, a₀)` of the cut surface, every end of a rectangle `a k` being
the image of the end `f e'` of a rectangle of `a₀`.  If the ends of `a` carry the states of the
corresponding ends of `a₀`, the ends of `a` with the state `l` are the images of the ends of
`a₀` with the state `l` which lie over the boundary of `S`. -/
theorem IsCutMap.bandEnds_eq_image_inter (hj : IsCutMap j W)
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₀ a₀) {n' m' : ℕ}
    {c : Fin n' → ℝ × ℝ → S × ℝ} {a : Fin m' → ℝ × ℝ → S × ℝ}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    (hset : bandSystemSet c a = Prod.map j (id : ℝ → ℝ) '' bandSystemSet c₀ a₀)
    {f : Fin m' × Bool → Fin m × Bool}
    (hf : ∀ e', endSegment a e' = Prod.map j (id : ℝ → ℝ) '' endSegment a₀ (f e'))
    (σ₀ : Fin m → Bool → ℤˣ) (l : ℤˣ) :
    bandEnds a (fun k e => σ₀ (f (k, e)).1 (f (k, e)).2) l =
      Prod.map j (id : ℝ → ℝ) '' bandEnds a₀ σ₀ l ∩ Prod.fst ⁻¹' (𝓡∂ 2).boundary S := by
  ext q
  constructor
  · intro hq
    obtain ⟨e', hl, s, hs', rfl⟩ := mem_bandEnds_iff.1 hq
    have hqe : a e'.1 (endParam e'.2, s) ∈ endSegment a e' := ⟨s, hs', rfl⟩
    have hq' := hqe
    rw [hf e'] at hq'
    obtain ⟨p, hpe, hpq⟩ := hq'
    obtain ⟨s₀, hs₀, rfl⟩ := hpe
    exact ⟨⟨_, mem_bandEnds_iff.2 ⟨f e', hl, s₀, hs₀, rfl⟩, hpq⟩,
      TangleStack.mem_boundary_prod_real_iff.1 (hp.endSegment_subset e' hqe).2⟩
  · rintro ⟨⟨p, hpl, rfl⟩, hb⟩
    have hb' : j p.1 ∈ (𝓡∂ 2).boundary S := hb
    obtain ⟨e, hl, s, hs', rfl⟩ := mem_bandEnds_iff.1 hpl
    have hpe : a₀ e.1 (endParam e.2, s) ∈ endSegment a₀ e := ⟨s, hs', rfl⟩
    have hqb : Prod.map j (id : ℝ → ℝ) (a₀ e.1 (endParam e.2, s)) ∈
        bandSystemSet c a ∩ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
      ⟨hset ▸ mem_image_of_mem _ (h₀.endSegment_subset e hpe).1,
        (TangleStack.mem_boundary_prod_real_iff
          (p := Prod.map j (id : ℝ → ℝ) (a₀ e.1 (endParam e.2, s)))).2 hb'⟩
    obtain ⟨e', he'⟩ := hp.exists_mem_endSegment hqb.1 hqb.2
    have he'' := he'
    rw [hf e'] at he''
    obtain ⟨p', hp', hpp⟩ := he''
    have hpp₁ : j p'.1 = j (a₀ e.1 (endParam e.2, s)).1 :=
      congrArg (fun r : S × ℝ => r.1) hpp
    have hW' : j p'.1 ∉ W := by
      rw [hpp₁]
      exact fun h => Set.disjoint_left.1 hj.disjoint_wall_boundary h hb'
    have h5 : p' = a₀ e.1 (endParam e.2, s) :=
      Prod.ext (hj.eq_of_notMem_wall hpp₁ hW') (congrArg (fun r : S × ℝ => r.2) hpp)
    rw [h5] at hp'
    have hfe : f e' = e := h₀.eq_of_mem_endSegment hp' hpe
    obtain ⟨s₁, hs₁, hs₂⟩ := he'
    exact mem_bandEnds_iff.2 ⟨e', by rw [hfe]; exact hl, s₁, hs₁, hs₂⟩

/-- **The glued tangle, its ends and its lifts.**  Let `j : S₀ → S` cut the surface `S` along
the wall curve `W`, and let the tangle `(c₀, a₀)` of the cut surface be seamed along the wall
(`Skein.IsSeamed`).  There are a tangle `(c, a)` of `S` whose bands are the image of the bands
of `(c₀, a₀)` under `(z, h) ↦ (j z, h)`, and a bijection `f` of the ends of the rectangles `a k`
to the ends of the rectangles of `a₀` off the wall, every end being the image of the
corresponding one.  For states `τ` of the ends of `a`, the lifts of the stated tangle `(c, a)`
with the states `τ` are the stated tangles with the bands `(c₀, a₀)` and states `σ` which are
`τ` on the corresponding ends off the wall and take the same value on the two ends of every
seam. -/
theorem IsCutMap.exists_isTangleParam_lifts_of_isSeamed [T2Space S₀] (hj : IsCutMap j W)
    (hW : IsWallCurve (𝓡∂ 2) W) (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₀ a₀)
    (hs : IsSeamed j W a₀) :
    ∃ (n' m' : ℕ) (c : Fin n' → ℝ × ℝ → S × ℝ) (a : Fin m' → ℝ × ℝ → S × ℝ)
      (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (f : Fin m' × Bool → Fin m × Bool),
      bandSystemSet c a = Prod.map j (id : ℝ → ℝ) '' bandSystemSet c₀ a₀ ∧
      (∀ e', endSegment a e' = Prod.map j (id : ℝ → ℝ) '' endSegment a₀ (f e')) ∧
      Injective f ∧ (∀ e, e ∈ range f ↔ j (a₀ e.1 (endParam e.2, 0)).1 ∉ W) ∧
      ∀ (τ : Fin m' → Bool → ℤˣ) (T₀ : StatedSurfaceTangle (𝓡∂ 2) S₀),
        T₀ ∈ IsSplittingHom.lifts j (StatedTangle.ofParam hp τ) ↔
          ∃ σ : Fin m → Bool → ℤˣ, (∀ e', σ (f e').1 (f e').2 = τ e'.1 e'.2) ∧
            (∀ k e k' e', Prod.map j (id : ℝ → ℝ) (a₀ k (endParam e, 0)) =
              Prod.map j (id : ℝ → ℝ) (a₀ k' (endParam e', 0)) → σ k e = σ k' e') ∧
            T₀ = StatedTangle.ofParam h₀ σ := by
  classical
  have : T2Space S := hj.t2Space
  obtain ⟨n', m', c, a, hp, hset, -, -⟩ := hj.exists_isTangleParam_of_isSeamed hW h₀ hs
  choose f hf using hj.exists_endSegment_eq_image h₀ hp hset
  have hdis := Set.disjoint_left.1 hj.disjoint_wall_boundary
  have hmid₀ : ∀ e : Fin m × Bool, a₀ e.1 (endParam e.2, 0) ∈ endSegment a₀ e := fun e =>
    ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hmid : ∀ e' : Fin m' × Bool, a e'.1 (endParam e'.2, 0) ∈ endSegment a e' := fun e' =>
    ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hinj : Injective f := by
    intro e₁ e₂ h12
    have h1 := hmid e₁
    rw [hf e₁, h12, ← hf e₂] at h1
    exact hp.eq_of_mem_endSegment (hmid e₁) h1
  have hrange : ∀ e, e ∈ range f ↔ j (a₀ e.1 (endParam e.2, 0)).1 ∉ W := by
    intro e
    constructor
    · rintro ⟨e', rfl⟩ hw
      have h1 : Prod.map j (id : ℝ → ℝ) (a₀ (f e').1 (endParam (f e').2, 0)) ∈
          endSegment a e' := (hf e').symm ▸ mem_image_of_mem _ (hmid₀ (f e'))
      exact hdis hw ((TangleStack.mem_boundary_prod_real_iff
        (p := Prod.map j (id : ℝ → ℝ) (a₀ (f e').1 (endParam (f e').2, 0)))).1
        (hp.endSegment_subset e' h1).2)
    · intro hw
      have hb : j (a₀ e.1 (endParam e.2, 0)).1 ∈ (𝓡∂ 2).boundary S :=
        ((hj.mem_boundary_iff _).1 (h₀.end_mem e)).resolve_right hw
      have hqb : Prod.map j (id : ℝ → ℝ) (a₀ e.1 (endParam e.2, 0)) ∈
          bandSystemSet c a ∩ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
        ⟨hset ▸ mem_image_of_mem _ (h₀.endSegment_subset e (hmid₀ e)).1,
          (TangleStack.mem_boundary_prod_real_iff
            (p := Prod.map j (id : ℝ → ℝ) (a₀ e.1 (endParam e.2, 0)))).2 hb⟩
      obtain ⟨e', he'⟩ := hp.exists_mem_endSegment hqb.1 hqb.2
      rw [hf e'] at he'
      obtain ⟨p', hp', hpp⟩ := he'
      have hpp₁ : j p'.1 = j (a₀ e.1 (endParam e.2, 0)).1 :=
        congrArg (fun r : S × ℝ => r.1) hpp
      have h5 : p' = a₀ e.1 (endParam e.2, 0) :=
        Prod.ext (hj.eq_of_notMem_wall hpp₁ (hpp₁ ▸ hw)) (congrArg (fun r : S × ℝ => r.2) hpp)
      rw [h5] at hp'
      exact ⟨e', h₀.eq_of_mem_endSegment hp' (hmid₀ e)⟩
  refine ⟨n', m', c, a, hp, f, hset, hf, hinj, hrange, fun τ T₀ => ?_⟩
  -- states of the ends of `a₀` which give the states `τ` of the ends of `a`
  set σ₀ : Fin m → Bool → ℤˣ := fun k e =>
    if h : (k, e) ∈ range f then τ h.choose.1 h.choose.2 else 1 with hσ₀
  have hσ₀f : ∀ e', σ₀ (f e').1 (f e').2 = τ e'.1 e'.2 := by
    intro e'
    have h : ((f e').1, (f e').2) ∈ range f := ⟨e', rfl⟩
    have h1 : σ₀ (f e').1 (f e').2 = τ h.choose.1 h.choose.2 := by
      rw [hσ₀]
      exact dif_pos h
    rw [h1, hinj h.choose_spec]
  have hτ : τ = fun k e => σ₀ (f (k, e)).1 (f (k, e)).2 := by
    funext k e
    exact (hσ₀f (k, e)).symm
  have hE : ∀ l, (StatedTangle.ofParam hp τ).1.2 l =
      Prod.map j (id : ℝ → ℝ) '' bandEnds a₀ σ₀ l ∩ Prod.fst ⁻¹' (𝓡∂ 2).boundary S := by
    intro l
    rw [StatedTangle.ofParam_val]
    change bandEnds a τ l = _
    rw [hτ]
    exact hj.bandEnds_eq_image_inter h₀ hp hset hf σ₀ l
  rw [hs.mem_lifts_iff hj h₀ (T := StatedTangle.ofParam hp τ) hset hE T₀]
  constructor
  · rintro ⟨σ, h1, h2, h3⟩
    refine ⟨σ, fun e' => ?_, h2, h3⟩
    rw [h1 _ _ ((hrange (f e')).1 ⟨e', rfl⟩), hσ₀f]
  · rintro ⟨σ, h1, h2, h3⟩
    refine ⟨σ, fun k e hk => ?_, h2, h3⟩
    obtain ⟨e', he'⟩ := (hrange (k, e)).2 hk
    have h4 := h1 e'
    rw [he'] at h4
    have h5 := hσ₀f e'
    rw [he'] at h5
    exact h4.trans h5.symm

/-- **The glued stated tangle and its lifts.**  Let `j : S₀ → S` cut the surface `S` along the
wall curve `W`, let the tangle `(c₀, a₀)` of the cut surface be seamed along the wall
(`Skein.IsSeamed`), and let `σ₀` give states to its ends.  There is a stated tangle `T` of `S`
whose bands are the image of the bands of `(c₀, a₀)` under `(z, h) ↦ (j z, h)` and whose ends
with the state `l` are the images of the ends off the wall with `σ₀ = l`.  Its lifts to the cut
surface are the stated tangles with the bands `(c₀, a₀)` and states `σ` which are `σ₀` on the
ends off the wall and take the same value on the two ends of every seam. -/
theorem IsCutMap.exists_statedTangle_of_isSeamed [T2Space S₀] (hj : IsCutMap j W)
    (hW : IsWallCurve (𝓡∂ 2) W) (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₀ a₀)
    (hs : IsSeamed j W a₀) (σ₀ : Fin m → Bool → ℤˣ) :
    ∃ T : StatedSurfaceTangle (𝓡∂ 2) S,
      T.1.1 = Prod.map j (id : ℝ → ℝ) '' bandSystemSet c₀ a₀ ∧
      (∀ l, T.1.2 l = Prod.map j (id : ℝ → ℝ) '' bandEnds a₀ σ₀ l ∩
        Prod.fst ⁻¹' (𝓡∂ 2).boundary S) ∧
      ∀ T₀ : StatedSurfaceTangle (𝓡∂ 2) S₀, T₀ ∈ IsSplittingHom.lifts j T ↔
        ∃ σ : Fin m → Bool → ℤˣ,
          (∀ k e, j (a₀ k (endParam e, 0)).1 ∉ W → σ k e = σ₀ k e) ∧
          (∀ k e k' e', Prod.map j (id : ℝ → ℝ) (a₀ k (endParam e, 0)) =
            Prod.map j (id : ℝ → ℝ) (a₀ k' (endParam e', 0)) → σ k e = σ k' e') ∧
          T₀ = StatedTangle.ofParam h₀ σ := by
  obtain ⟨n', m', c, a, hp, hset, -, -⟩ := hj.exists_isTangleParam_of_isSeamed hW h₀ hs
  choose f hf using hj.exists_endSegment_eq_image h₀ hp hset
  have hends := hj.bandEnds_eq_image_inter h₀ hp hset hf σ₀
  exact ⟨StatedTangle.ofParam hp fun k e => σ₀ (f (k, e)).1 (f (k, e)).2, hset, hends,
    fun T₀ => hs.mem_lifts_iff hj h₀ hset hends T₀⟩

end Skein
