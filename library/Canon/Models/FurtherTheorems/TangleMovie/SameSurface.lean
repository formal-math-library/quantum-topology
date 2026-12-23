/-
Cobordisms with one surface are isotopic if every part of it meets the boundary.
-/
import Canon.Models.FurtherTheorems.TangleMovie.Isotopy
import Canon.Models.FurtherTheorems.TangleMovie.Orientation
import Canon.Models.FurtherTheorems.TangleMovie.Trace

/-!
# Cobordisms with the same surface

The orientation of a cobordism is determined by that of its two tangles on every part of the surface
that meets one of them.  So two cobordisms with the same surface are isotopic if it has no closed
components.
-/

open Set
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovie

variable {k l k' l' : ℕ}

/-- The derivative of the product of a curve with the times in the direction of the time. -/
theorem fderiv_traceMap_const (T : TangleB k l) (i : Fin k ⊕ Fin l) (q : ℝ × ℝ) :
    fderiv ℝ (traceMap (fun _ => T) i) q (0, 1) = (0, 1) := by
  have h : HasFDerivAt (traceMap (fun _ => T) i) (((fderiv ℝ (T.curve i) q.1).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    (((contDiff_curve T i).differentiable (by simp) q.1).hasFDerivAt.comp q hasFDerivAt_fst).prodMk
      hasFDerivAt_snd
  rw [h.fderiv]
  exact Prod.ext (map_zero (fderiv ℝ (T.curve i) q.1)) rfl

/-- Over an open set of times at which the surface shows the tangle `T`, the product of a curve of
`T` with the times is a positive parametrization. -/
theorem isPositiveChart_of_isLevel {w h : ℝ} {A : Set ((ℝ × ℝ × ℝ) × ℝ)}
    {c : (ℝ × ℝ × ℝ) × ℝ → (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ) × (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ)}
    {T : TangleB k l} {J : Set ℝ} (hJ : IsOpen J) (hA : ∀ t ∈ J, IsLevel w h A c T t)
    (i : Fin k ⊕ Fin l) (s₀ : ℝ) :
    Knot.IsPositiveChart A c (Ioo (s₀ - 1 / 2) (s₀ + 1 / 2) ×ˢ J) (traceMap (fun _ => T) i) := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · rw [prod_empty]
    refine ⟨isOpen_empty, fun _ h => h.elim, fun _ h => h.elim, fun V hV _ => ⟨∅, isOpen_empty, ?_⟩,
      fun _ h => h.elim⟩
    rw [subset_empty_iff.1 hV]
    simp
  have hT := (hA t₀ ht₀).2.2.1
  have hm := hT.isMotion
  have h := (isPositiveChart_traceMap hm.isSmoothFamily hm.straight i s₀).mono
    (prod_mono subset_rfl (subset_univ J)) (isOpen_Ioo.prod hJ)
  refine ⟨h.isOpen, h.contDiffOn, h.injOn, fun V hV hVo => ?_, fun q hq => ?_⟩
  · obtain ⟨U, hU, hUV⟩ := h.exists_isOpen_image hV hVo
    refine ⟨U ∩ {p | p.2 ∈ J}, hU.inter (hJ.preimage continuous_snd), ?_⟩
    ext p
    have h1 : p.2 ∈ J → (p ∈ A ↔ p.1 ∈ longCarrier T) := fun hp => (hA p.2 hp).2.2.2.1 p.1
    constructor
    · intro hp
      have hpJ : p.2 ∈ J := by
        obtain ⟨q, hq, rfl⟩ := hp
        exact (hV hq).2
      rw [hUV] at hp
      exact ⟨(h1 hpJ).2 hp.1, hp.2, hpJ⟩
    · rintro ⟨hp, hpU, hpJ⟩
      rw [hUV]
      exact ⟨(h1 hpJ).1 hp, hpU⟩
  · rw [fderiv_traceMap_fst hm.isSmoothFamily, fderiv_traceMap_const]
    exact (hA q.2 hq.2).2.2.2.2 i q.1

/-- Where a surface with two orientations shows a tangle with both, the orientations agree. -/
theorem orientsAlike_of_isLevel {w h : ℝ} {A : Set ((ℝ × ℝ × ℝ) × ℝ)}
    {c c' : (ℝ × ℝ × ℝ) × ℝ → (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ) × (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ)}
    {T : TangleB k l} {J : Set ℝ} (hJ : IsOpen J) (hc : ∀ t ∈ J, IsLevel w h A c T t)
    (hc' : ∀ t ∈ J, IsLevel w h A c' T t) {p : (ℝ × ℝ × ℝ) × ℝ} (hp : p ∈ A) (hpJ : p.2 ∈ J) :
    OrientsAlike A c c' p := by
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 (((hc p.2 hpJ).2.2.2.1 p.1).1 hp)
  exact ⟨_, _, isPositiveChart_of_isLevel hJ hc i s, isPositiveChart_of_isLevel hJ hc' i s,
    (s, p.2), ⟨⟨by linarith, by linarith⟩, hpJ⟩, Prod.ext hs rfl⟩

variable {T₀ : TangleB k l} {T₁ : TangleB k' l'} {S S' : TangleCobordism T₀ T₁}

/-- Two cobordisms with the same surface, every part of which meets one of the two tangles, have the
same positive parametrizations. -/
theorem TangleCobordism.orientsAlike_of_carrier_eq (h : S.carrier = S'.carrier)
    (hX : ∀ p ∈ S.carrier, ∃ X ⊆ S.carrier, IsPreconnected X ∧ p ∈ X ∧
      ∃ p' ∈ X, p'.2 ≤ 0 ∨ 1 ≤ p'.2) :
    ∀ p ∈ S.carrier, OrientsAlike S.carrier S.coframe S'.coframe p := by
  intro p hp
  obtain ⟨X, hXS, hXc, hpX, p', hp', ht⟩ := hX p hp
  have hS' := S'.exists_chart'
  rw [← h] at hS'
  refine OrientsAlike.of_isPreconnected S.exists_chart' hS' hXc hXS hp' hpX ?_
  rcases ht with ht | ht
  · obtain ⟨δ, hδ, h1⟩ := S.bottom'
    obtain ⟨δ', hδ', h2⟩ := S'.bottom'
    rw [← h] at h2
    exact orientsAlike_of_isLevel isOpen_Iio
      (fun t ht => h1 t (lt_of_lt_of_le (mem_Iio.1 ht) (min_le_left δ δ')))
      (fun t ht => h2 t (lt_of_lt_of_le (mem_Iio.1 ht) (min_le_right δ δ'))) (hXS hp')
      (ht.trans_lt (lt_min hδ hδ'))
  · obtain ⟨δ, hδ, h1⟩ := S.top'
    obtain ⟨δ', hδ', h2⟩ := S'.top'
    rw [← h] at h2
    exact orientsAlike_of_isLevel (J := Ioi (1 - min δ δ')) isOpen_Ioi
      (fun t ht => h1 t (by linarith [mem_Ioi.1 ht, min_le_left δ δ']))
      (fun t ht => h2 t (by linarith [mem_Ioi.1 ht, min_le_right δ δ'])) (hXS hp')
      (mem_Ioi.2 (by linarith [lt_min hδ hδ']))

/-- Two cobordisms with the same surface, every part of which meets one of the two tangles, are
isotopic. -/
theorem TangleCobordism.isotopicB_of_carrier_eq (h : S.carrier = S'.carrier)
    (hX : ∀ p ∈ S.carrier, ∃ X ⊆ S.carrier, IsPreconnected X ∧ p ∈ X ∧
      ∃ p' ∈ X, p'.2 ≤ 0 ∨ 1 ≤ p'.2) : S.IsotopicB S' := by
  have ho := TangleCobordism.orientsAlike_of_carrier_eq h hX
  refine ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    (image_id _).trans h, fun V φ hφ => ?_⟩
  rw [← h]
  exact isPositiveChart_of_orientsAlike ho hφ

/-- Every point of the product of a tangle with the times is joined to the time `0`. -/
theorem exists_isPreconnected_of_product {T : TangleB k l} {A : Set ((ℝ × ℝ × ℝ) × ℝ)}
    (hA : A = {p | p.1 ∈ longCarrier T}) : ∀ p ∈ A, ∃ X ⊆ A, IsPreconnected X ∧ p ∈ X ∧
      ∃ p' ∈ X, p'.2 ≤ 0 ∨ 1 ≤ p'.2 := by
  subst hA
  intro p hp
  refine ⟨{p.1} ×ˢ univ, ?_, isPreconnected_singleton.prod isPreconnected_univ, ⟨rfl, mem_univ _⟩,
    (p.1, 0), ⟨rfl, mem_univ _⟩, Or.inl le_rfl⟩
  rintro q ⟨hq, -⟩
  show q.1 ∈ longCarrier T
  rwa [mem_singleton_iff.1 hq]

end FurtherTheorems.TangleMovie
