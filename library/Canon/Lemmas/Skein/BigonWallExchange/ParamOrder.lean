/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallOrder
import Canon.Lemmas.Skein.BigonRightRelators
import Canon.Lemmas.Skein.BigonWallExchange.Words

/-!
# Order and gap of the ends on a wall do not depend on the parametrisation

The ends of a tangle of the strip on a wall are *in order* (`Skein.Bigon.IsWallOrdered`) and the
half-ball of a picture lies *in a gap* of them (`Skein.Bigon.IsWallGap`) in terms of the middle
points of the ends of a parametrisation.  Two parametrisations of one stated tangle have the
same end segments, which are vertical, so the order passes from one to the other; the gap
passes in the form which an exchange parametrisation records: relative to the two ends of the
picture.

## Main statements

* `Skein.Bigon.IsWallGap.of_ofParam_eq`: order and gap for a second parametrisation of the
  tangle whose ends are ends, other than those of the two strands, of a parametrisation with
  standard strands in the picture.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {n m n₁ m₁ n₃ m₃ : ℕ} {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}
  {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- **Order and gap do not depend on the parametrisation.**  Let `(c, a)` and `(c₃, a₃)` be
two parametrisations of one stated tangle, and let the ends of `(c₃, a₃)` be ends, other than
the two ends of the strands, of a parametrisation `(c₁, a₁)` with standard strands in the
picture `(ψ, f)`.  If the ends of `a` on the wall of the picture are in order, with the
half-ball in a gap, then the ends of `a₃` on the wall are in order, and each of them is below
the height `f 0` of the lower end of the picture and before the two ends of the picture, or
above the height `f 1` of the upper end and after them. -/
theorem IsWallGap.of_ofParam_eq {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {ju jl : Fin m₁} {eu el : Bool} {μu μl : ℝ}
    (hc : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hc₃ : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₃ a₃)
    (hs : IsStrandParam orientation ψ f c₁ a₁ ju jl eu el μu μl)
    {σ : Fin m → Bool → ℤˣ} {σ₃ : Fin m₃ → Bool → ℤˣ}
    (h33 : StatedTangle.ofParam hc σ = StatedTangle.ofParam hc₃ σ₃)
    (hends : ∀ (j : Fin m₃) (η : Bool), ∃ (j₀ : Fin m₁) (η₀ : Bool), (j₀, η₀) ≠ (ju, eu) ∧
      (j₀, η₀) ≠ (jl, el) ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        a₃ j (if η then 1 else 0, t) = a₁ j₀ (if η₀ then 1 else 0, t))
    (hord : IsWallOrdered a ((ψ 0).1 : ℝ)) (hgap : IsWallGap a ψ f) :
    IsWallOrdered a₃ ((ψ 0).1 : ℝ) ∧
    ∀ (j : Fin m₃) (b : Bool), ((a₃ j (endParam b, 0)).1.1 : ℝ) = ((ψ 0).1 : ℝ) →
      ((a₃ j (endParam b, 0)).2 < f 0 ∧ (a₃ j (endParam b, 0)).1.2 <
          min (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2) ∨
        (f 1 < (a₃ j (endParam b, 0)).2 ∧
          max (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 <
            (a₃ j (endParam b, 0)).1.2) := by
  have hE : bandEnds a σ = bandEnds a₃ σ₃ := congrArg (fun T => T.1.2) h33
  obtain ⟨g, hg, -⟩ := hc.exists_equiv_of_bandEnds_eq hc₃ hE
  -- the middle point of an end of `a₃` lies on the end of `a` with the same segment
  have hmid : ∀ e : Fin m × Bool, a₃ (g e).1 (endParam (g e).2, 0) ∈ endSegment a e := fun e =>
    hg e ▸ endMid_mem a₃ (g e)
  have hbase : ∀ e : Fin m × Bool,
      (a₃ (g e).1 (endParam (g e).2, 0)).1 = (a e.1 (endParam e.2, 0)).1 := fun e =>
    hc.fst_eq_of_mem_endSegment (hmid e)
  refine ⟨?_, ?_⟩
  · -- the order: the heights of two ends are in the order of the middle points of `a`
    intro j j' b b' hj hj' hlt
    obtain ⟨e, he⟩ := g.surjective (j, b)
    obtain ⟨e', he'⟩ := g.surjective (j', b')
    have h1 := hbase e
    have h2 := hbase e'
    have hm := hmid e
    have hm' := hmid e'
    rw [he] at h1 hm
    rw [he'] at h2 hm'
    have hne : e ≠ e' := by
      rintro rfl
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (he.symm.trans he')
      exact lt_irrefl _ hlt
    have hcc : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
          (a e.1 (endParam e.2, 0)).1 =
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
          (a e'.1 (endParam e'.2, 0)).1 := by
      rw [connectedComponentIn_boundary_strip (hc.end_mem e),
        connectedComponentIn_boundary_strip (hc.end_mem e'), ← h1, ← h2, hj, hj']
    have hlt' : endHeight a e < endHeight a e' :=
      (hc.snd_lt_snd_iff_of_connectedComponentIn_eq hne hcc hm hm').1 hlt
    have h3 := hord e.1 e'.1 e.2 e'.2 (by rw [← h1]; exact hj) (by rw [← h2]; exact hj') hlt'
    rw [h1, h2]
    exact h3
  · -- the gap
    intro j b hj
    obtain ⟨e, he⟩ := g.surjective (j, b)
    have h1 := hbase e
    have hm := hmid e
    rw [he] at h1 hm
    obtain ⟨j₀, η₀, hnu, hnl, h13⟩ := hends j b
    have hpar : ∀ η : Bool, (if η then (1 : ℝ) else 0) = endParam η := by
      intro η
      cases η <;> simp [endParam]
    have hseg : endSegment a₃ (j, b) = endSegment a₁ (j₀, η₀) := by
      unfold endSegment
      refine image_congr fun t ht => ?_
      have h4 := h13 t ht
      rw [hpar, hpar] at h4
      exact h4
    have hS : endSegment a e = endSegment a₁ (j₀, η₀) := by rw [← hg e, he, hseg]
    have hψ := hs.chart
    have hmono : StrictMono f := strictMono_of_deriv_pos hs.height.2
    have hwall₁ : ((a₁ j₀ (endParam η₀, 0)).1.1 : ℝ) = ((ψ 0).1 : ℝ) := by
      have h4 := h13 0 ⟨by norm_num, by norm_num⟩
      rw [hpar, hpar] at h4
      rw [← h4]
      exact hj
    have hccl : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
          (a₁ (j₀, η₀).1 (endParam (j₀, η₀).2, 0)).1 =
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
          (a₁ (jl, el).1 (endParam (jl, el).2, 0)).1 := by
      rw [connectedComponentIn_boundary_strip (hs.param.end_mem (j₀, η₀)),
        connectedComponentIn_boundary_strip (hs.param.end_mem (jl, el))]
      change {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = ((a₁ j₀ (endParam η₀, 0)).1.1 : ℝ)} =
        {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = ((a₁ jl (endParam el, 0)).1.1 : ℝ)}
      rw [hwall₁, hs.lower_end, fst_halfPlanePt_eq hψ 1]
    have hccu : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
          (a₁ (j₀, η₀).1 (endParam (j₀, η₀).2, 0)).1 =
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
          (a₁ (ju, eu).1 (endParam (ju, eu).2, 0)).1 := by
      rw [connectedComponentIn_boundary_strip (hs.param.end_mem (j₀, η₀)),
        connectedComponentIn_boundary_strip (hs.param.end_mem (ju, eu))]
      change {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = ((a₁ j₀ (endParam η₀, 0)).1.1 : ℝ)} =
        {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = ((a₁ ju (endParam eu, 0)).1.1 : ℝ)}
      rw [hwall₁, hs.upper_end, fst_halfPlanePt_eq hψ (-1)]
    -- the heights of the end avoid the heights of the two ends of the picture
    have hnl' : ∀ p ∈ endSegment a e, p.2 ≠ f 0 := by
      intro p hp
      have h4 := hs.param.snd_ne_snd_of_connectedComponentIn_eq hnl hccl (hS ▸ hp)
        (endMid_mem a₁ (jl, el))
      change p.2 ≠ (a₁ jl (endParam el, 0)).2 at h4
      rwa [hs.lower_end] at h4
    have hnu' : ∀ p ∈ endSegment a e, p.2 ≠ f 1 := by
      intro p hp
      have h4 := hs.param.snd_ne_snd_of_connectedComponentIn_eq hnu hccu (hS ▸ hp)
        (endMid_mem a₁ (ju, eu))
      change p.2 ≠ (a₁ ju (endParam eu, 0)).2 at h4
      rwa [hs.upper_end] at h4
    -- the heights of the end form an interval
    have hoc : OrdConnected (Prod.snd '' endSegment a e) :=
      ((hc.isPreconnected_endSegment e).image _ continuous_snd.continuousOn).ordConnected
    have ha_mem : (a e.1 (endParam e.2, 0)).2 ∈ Prod.snd '' endSegment a e :=
      mem_image_of_mem _ (endMid_mem a e)
    have h3_mem : (a₃ j (endParam b, 0)).2 ∈ Prod.snd '' endSegment a e :=
      mem_image_of_mem _ hm
    have hp1 : (halfPlanePt 0 1).1 0 = 0 ∧ |(halfPlanePt 0 1).1 1| ≤ 3 := by
      rw [halfPlanePt_val_zero, halfPlanePt_val_one, max_self]
      exact ⟨rfl, by norm_num⟩
    have hp2 : (halfPlanePt 0 (-1)).1 0 = 0 ∧ |(halfPlanePt 0 (-1)).1 1| ≤ 3 := by
      rw [halfPlanePt_val_zero, halfPlanePt_val_one, max_self]
      exact ⟨rfl, by norm_num⟩
    rcases hgap e.1 e.2 (by rw [← h1]; exact hj) with ⟨hlow, hpos⟩ | ⟨hhigh, hpos⟩
    · refine Or.inl ⟨?_, ?_⟩
      · by_contra hcon
        rw [not_lt] at hcon
        obtain ⟨p, hp, hp0⟩ : f 0 ∈ Prod.snd '' endSegment a e :=
          hoc.out ha_mem h3_mem ⟨(hlow.trans (hmono (by norm_num))).le, hcon⟩
        exact hnl' p hp hp0
      · rw [h1]
        exact lt_min (hpos _ hp1.1 hp1.2) (hpos _ hp2.1 hp2.2)
    · refine Or.inr ⟨?_, ?_⟩
      · by_contra hcon
        rw [not_lt] at hcon
        obtain ⟨p, hp, hp0⟩ : f 1 ∈ Prod.snd '' endSegment a e :=
          hoc.out h3_mem ha_mem ⟨hcon, ((hmono (by norm_num : (1 : ℝ) < 3)).trans hhigh).le⟩
        exact hnu' p hp hp0
      · rw [h1]
        exact max_lt (hpos _ hp1.1 hp1.2) (hpos _ hp2.1 hp2.2)

end Skein.Bigon
