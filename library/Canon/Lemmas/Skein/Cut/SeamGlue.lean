/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Collar
import Canon.Lemmas.Skein.Cut.Glue
import Canon.Lemmas.Skein.Cut.Matched
import Canon.Lemmas.Skein.Cut.WallCut

/-!
# Gluing a tangle of a cut surface along its seams

Let `j : S₀ → S` cut the surface `S` along the wall `W` (`Skein.IsCutMap`); the cut surface `S₀`
may be disconnected, as when `S` is glued from two surfaces.  A tangle of `S₀` goes to a tangle
of `S` under `(z, h) ↦ (j z, h)` as soon as its ends over the wall fit in pairs: this file
glues a tangle of the cut surface whose ends over the wall are *seamed*, each of them being,
near the wall, one half of a band of constant height over a smooth curve through the wall, the
other half of which is another end.

## Main definitions

* `Skein.IsSeamed j W a₀`: the ends over the wall of the rectangles `a₀ k` of a tangle of the
  cut surface fit in pairs along smooth curves through the wall.

## Main statements

* `Skein.IsSeamed.exists_partner`: two different points with the same image, one of them on the
  bands, are the points at the same place of two ends seamed to each other.
* `Skein.IsSeamed.preimage_image_bandSystemSet`: the bands of a seamed tangle are the whole
  preimage of their image.
* `Skein.IsCutMap.exists_isTangleParam_of_isSeamed`: the image of a seamed tangle of the cut
  surface is swept out by a tangle of `S` which crosses the wall straight.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

namespace Skein

universe u

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {j : S₀ → S} {W : Set S} {n m : ℕ}
  {c₀ : Fin n → ℝ × ℝ → S₀ × ℝ} {a₀ : Fin m → ℝ × ℝ → S₀ × ℝ}

/-- The rectangles `a₀ k` of a tangle of the cut surface `S₀` are *seamed* along the wall `W` of
the map `j : S₀ → S`: every end `e` of a rectangle `a₀ k` whose image lies over the wall has a
partner, another end `e'` of a rectangle `a₀ k'`, and a smooth curve `Γ` of `S` which crosses
the wall at the parameter `0` (`Skein.IsCrossingAtB`), such that for parameters `τ ∈ [0, w]`
from the ends the images of the two rectangles are the two halves of one band of constant
height over `Γ`:
`(j × id) (a₀ k (τ from e, s)) = (Γ (-τ), h + ρ s)` and
`(j × id) (a₀ k' (τ from e', s)) = (Γ τ, h + ρ s)`.
So the two ends lie over the same point of the wall at the same heights, and the two rectangles
leave the wall on its two sides along the one curve `Γ`, at the same speed. -/
def IsSeamed (j : S₀ → S) (W : Set S) (a₀ : Fin m → ℝ × ℝ → S₀ × ℝ) : Prop :=
  ∀ (k : Fin m) (e : Bool), j (a₀ k (KRel.fromEnd e 0, 0)).1 ∈ W →
    ∃ (k' : Fin m) (e' : Bool) (Γ : ℝ → S) (w h ρ : ℝ), (k', e') ≠ (k, e) ∧ 0 < w ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ Γ (Icc (-w) w) ∧ IsCrossingAtB W Γ 0 ∧
      ∀ τ ∈ Icc (0 : ℝ) w, ∀ s ∈ Icc (-1 : ℝ) 1,
        Prod.map j (id : ℝ → ℝ) (a₀ k (KRel.fromEnd e τ, s)) = (Γ (-τ), h + ρ * s) ∧
        Prod.map j (id : ℝ → ℝ) (a₀ k' (KRel.fromEnd e' τ, s)) = (Γ τ, h + ρ * s)

omit [IsManifold (𝓡∂ 2) ∞ S₀] [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The partner of a point over the wall.**  Two different points of the thickened cut
surface with the same image, one of which lies on the bands of a seamed tangle, are the points
at the same place `s` of two different ends of rectangles whose middles have the same image. -/
theorem IsSeamed.exists_partner (hs : IsSeamed j W a₀) (hj : IsCutMap j W)
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₀ a₀) {p q : S₀ × ℝ}
    (hp : p ∈ bandSystemSet c₀ a₀)
    (hpq : Prod.map j (id : ℝ → ℝ) p = Prod.map j (id : ℝ → ℝ) q) (hne : p ≠ q) :
    ∃ (e e' : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 ∧ e ≠ e' ∧
      p = a₀ e.1 (endParam e.2, s) ∧ q = a₀ e'.1 (endParam e'.2, s) ∧
      Prod.map j (id : ℝ → ℝ) (a₀ e.1 (endParam e.2, 0)) =
        Prod.map j (id : ℝ → ℝ) (a₀ e'.1 (endParam e'.2, 0)) := by
  have h1 : j p.1 = j q.1 := congrArg (fun r : S × ℝ => r.1) hpq
  have h2 : p.2 = q.2 := congrArg (fun r : S × ℝ => r.2) hpq
  have h3 : j p.1 ∈ W := (hj.eq_of_eq p.1 q.1 h1).resolve_left fun h => hne (Prod.ext h h2)
  -- `p` lies over the wall: it is a point of an end
  have hpb : p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₀ × ℝ) :=
    TangleStack.mem_boundary_prod_real_iff.2 ((hj.mem_wall_iff p.1).1 h3).1
  obtain ⟨k, t, ht, s, hs', rfl⟩ := h₀.exists_end_of_mem_boundary hp hpb
  obtain ⟨e, rfl⟩ := exists_eq_endParam ht
  have hk : j (a₀ k (KRel.fromEnd e 0, 0)).1 ∈ W := by
    rw [KRel.fromEnd_zero, ← (h₀.2.1 k _ (endParam_mem e) s hs').2]
    exact h3
  obtain ⟨k', e', Γ, w, h, ρ, hne', hw, -, -, hΓ⟩ := hs k e hk
  have h4 := hΓ 0 ⟨le_rfl, hw.le⟩ s hs'
  have h40 := hΓ 0 ⟨le_rfl, hw.le⟩ 0 ⟨by norm_num, by norm_num⟩
  rw [KRel.fromEnd_zero, KRel.fromEnd_zero, neg_zero] at h4 h40
  have h6 : j (a₀ k (endParam e, s)).1 = j (a₀ k' (endParam e', s)).1 :=
    congrArg (fun r : S × ℝ => r.1) (h4.1.trans h4.2.symm)
  have h7 : (a₀ k (endParam e, s)).2 = (a₀ k' (endParam e', s)).2 :=
    congrArg (fun r : S × ℝ => r.2) (h4.1.trans h4.2.symm)
  have hne'' : a₀ k (endParam e, s) ≠ a₀ k' (endParam e', s) := by
    intro h9
    obtain ⟨rfl, h11⟩ := h₀.1.2.2.2.1 k k' _ (endParam_mem_bandRect e hs') _
      (endParam_mem_bandRect e' hs') h9
    have h12 : e = e' := endParam_injective (congrArg Prod.fst h11)
    exact hne' (by rw [h12])
  refine ⟨(k, e), (k', e'), s, hs', fun h => hne' h.symm, rfl, ?_, h40.1.trans h40.2.symm⟩
  rcases hj.fibre_le_two q.1 _ _ h1.symm h6 with h8 | h8 | h8
  · exact absurd (Prod.ext h8.symm h2) hne
  · exact absurd (Prod.ext h8 h7) hne''
  · exact Prod.ext h8 (h2.symm.trans h7)

omit [IsManifold (𝓡∂ 2) ∞ S₀] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The bands of a seamed tangle of the cut surface are the whole preimage of their image. -/
theorem IsSeamed.preimage_image_bandSystemSet (hs : IsSeamed j W a₀) (hj : IsCutMap j W)
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₀ a₀) :
    bandSystemSet c₀ a₀ =
      Prod.map j (id : ℝ → ℝ) ⁻¹' (Prod.map j (id : ℝ → ℝ) '' bandSystemSet c₀ a₀) := by
  refine Subset.antisymm (subset_preimage_image _ _) ?_
  rintro p ⟨q, hq, hqp⟩
  by_cases hqp' : q = p
  · rwa [← hqp']
  · obtain ⟨-, e', s, hs', -, -, rfl, -⟩ := hs.exists_partner hj h₀ hq hqp hqp'
    exact Or.inr (mem_iUnion.2 ⟨e'.1, _, endParam_mem_bandRect e'.2 hs', rfl⟩)

/-- **Gluing a seamed tangle.**  Let `j : S₀ → S` cut the surface `S` along the wall curve `W`.
The image under `(z, h) ↦ (j z, h)` of the bands of a tangle of the cut surface which is seamed
along the wall (`Skein.IsSeamed`) is swept out by a tangle of `S`, with a parametrisation which
crosses the wall straight: its points over the wall are whole transversal segments, vertical
and run through upwards, at which the lengthwise curves cross the wall from one side to the
other. -/
theorem IsCutMap.exists_isTangleParam_of_isSeamed [T2Space S₀] (hj : IsCutMap j W)
    (hW : IsWallCurve (𝓡∂ 2) W)
    (h₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₀) c₀ a₀) (hs : IsSeamed j W a₀) :
    ∃ (n' m' : ℕ) (c : Fin n' → ℝ × ℝ → S × ℝ) (a : Fin m' → ℝ × ℝ → S × ℝ),
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a ∧
      bandSystemSet c a = Prod.map j (id : ℝ → ℝ) '' bandSystemSet c₀ a₀ ∧
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (c i p).1 ∈ W →
        IsStraightCrossing W (c i) p) ∧
      ∀ k, ∀ p ∈ bandRect, (a k p).1 ∈ W → IsStraightCrossing W (a k) p := by
  -- the two halves of the band over the curve through the wall are a collar of the seam
  have hcollar : ∀ (k : Fin m) (e : Bool), j (a₀ k (KRel.fromEnd e 0, 0)).1 ∈ W →
      ∃ (k' : Fin m) (e' : Bool) (Q : ℝ × ℝ → S × ℝ) (F F' : ℝ × ℝ → S₀ × ℝ),
        (k', e') ≠ (k, e) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Q
          (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∧
        IsEndStrand a₀ k e F ∧ IsEndStrand a₀ k' e' F' ∧
        (∀ p ∈ bandRect, Prod.map j (id : ℝ → ℝ) (F p) = Q (-p.1, p.2)) ∧
        (∀ p ∈ bandRect, Prod.map j (id : ℝ → ℝ) (F' p) = Q (p.1, p.2)) ∧
        ∀ s ∈ Icc (-1 : ℝ) 1, IsCrossingAtB W (fun y => (Q (y, s)).1) 0 := by
    intro k e hk
    obtain ⟨k', e', Γ, w, h, ρ, hne, hw, hΓ, hcr, hband⟩ := hs k e hk
    have hc0 : (0 : ℝ) < min w (1 / 2) := lt_min hw (by norm_num)
    have hc1 : min w (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hcw : min w (1 / 2) ≤ w := min_le_left _ _
    refine ⟨k', e', fun p => (Γ (min w (1 / 2) * p.1), h + ρ * p.2),
      fun p => a₀ k (endPart e (min w (1 / 2)) p), fun p => a₀ k' (endPart e' (min w (1 / 2)) p),
      hne, ?_, h₀.isEndStrand_endPart k e hc0 hc1, h₀.isEndStrand_endPart k' e' hc0 hc1,
      fun p hp => ?_, fun p hp => ?_, fun s _ => hcr.comp_mul hc0.ne'⟩
    · refine ContMDiffOn.prodMk ?_ ?_
      · have hlin : ContDiff ℝ ∞ fun p : ℝ × ℝ => min w (1 / 2) * p.1 := by fun_prop
        refine hΓ.comp hlin.contMDiff.contMDiffOn fun p hp => ?_
        have h1 := hp.1.1
        have h2 := hp.1.2
        constructor <;> nlinarith
      · have hlin : ContDiff ℝ ∞ fun p : ℝ × ℝ => h + ρ * p.2 := by fun_prop
        exact hlin.contMDiff.contMDiffOn
    · have hτ : min w (1 / 2) * p.1 ∈ Icc (0 : ℝ) w :=
        ⟨mul_nonneg hc0.le hp.1.1, by nlinarith [hp.1.1, hp.1.2]⟩
      change Prod.map j (id : ℝ → ℝ) (a₀ k (KRel.fromEnd e (min w (1 / 2) * p.1), p.2)) = _
      rw [(hband _ hτ p.2 hp.2).1]
      simp
    · have hτ : min w (1 / 2) * p.1 ∈ Icc (0 : ℝ) w :=
        ⟨mul_nonneg hc0.le hp.1.1, by nlinarith [hp.1.1, hp.1.2]⟩
      change Prod.map j (id : ℝ → ℝ) (a₀ k' (KRel.fromEnd e' (min w (1 / 2) * p.1), p.2)) = _
      rw [(hband _ hτ p.2 hp.2).2]
  obtain ⟨c, A, hcA, hB⟩ := hj.exists_isMatchedCutBandSystem_of_collar h₀
    (hs.preimage_image_bandSystemSet hj h₀) hcollar
  -- the heights over a boundary component of `S` are those over a boundary component of `S₀`
  obtain ⟨g, hg, hgj, -, hgb⟩ := hj.exists_section
  have hbd : ∀ p ∈ bandSystemSet c A, ∀ q ∈ bandSystemSet c A,
      p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) →
      connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) q.1 → p.2 = q.2 → p = q := by
    intro p hp q hq hpb hqb hcomp hpq
    rw [hB] at hp hq
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    have hpb' : j p₀.1 ∈ (𝓡∂ 2).boundary S :=
      (TangleStack.mem_boundary_prod_real_iff (p := Prod.map j (id : ℝ → ℝ) p₀)).1 hpb
    have hqb' : j q₀.1 ∈ (𝓡∂ 2).boundary S :=
      (TangleStack.mem_boundary_prod_real_iff (p := Prod.map j (id : ℝ → ℝ) q₀)).1 hqb
    have hdis := Set.disjoint_left.1 hj.disjoint_wall_boundary
    have hpW : j p₀.1 ∉ W := fun h => hdis h hpb'
    have hqW : j q₀.1 ∉ W := fun h => hdis h hqb'
    have hCW : connectedComponentIn ((𝓡∂ 2).boundary S) (j p₀.1) ⊆ Wᶜ := fun y hy hyW =>
      hdis hyW (connectedComponentIn_subset _ _ hy)
    have hpre : IsPreconnected (g '' connectedComponentIn ((𝓡∂ 2).boundary S) (j p₀.1)) :=
      isPreconnected_connectedComponentIn.image g (hg.continuousOn.mono hCW)
    have hsub : g '' connectedComponentIn ((𝓡∂ 2).boundary S) (j p₀.1) ⊆
        (𝓡∂ 2).boundary S₀ := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hgb y (hCW hy)).2 (connectedComponentIn_subset _ _ hy)
    have hpC : p₀.1 ∈ g '' connectedComponentIn ((𝓡∂ 2).boundary S) (j p₀.1) :=
      ⟨j p₀.1, mem_connectedComponentIn hpb', hgj _ hpW⟩
    have hqC : q₀.1 ∈ g '' connectedComponentIn ((𝓡∂ 2).boundary S) (j p₀.1) := by
      refine ⟨j q₀.1, ?_, hgj _ hqW⟩
      have : connectedComponentIn ((𝓡∂ 2).boundary S) (j p₀.1) =
          connectedComponentIn ((𝓡∂ 2).boundary S) (j q₀.1) := hcomp
      rw [this]
      exact mem_connectedComponentIn hqb'
    have hcomp₀ : connectedComponentIn ((𝓡∂ 2).boundary S₀) p₀.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S₀) q₀.1 :=
      connectedComponentIn_eq (hpre.subset_connectedComponentIn hpC hsub hqC)
    have hpq' : p₀.2 = q₀.2 := hpq
    rw [h₀.2.2.2 p₀ hp₀ q₀ hq₀
      (TangleStack.mem_boundary_prod_real_iff.2 (hj.mem_boundary _ hpb'))
      (TangleStack.mem_boundary_prod_real_iff.2 (hj.mem_boundary _ hqb')) hcomp₀ hpq']
  obtain ⟨n', m', cl, a, hp, hset, h1, h2⟩ := hcA.exists_isTangleParam hW hbd
  exact ⟨n', m', cl, a, hp, hset.trans hB, h1, h2⟩

end Skein
