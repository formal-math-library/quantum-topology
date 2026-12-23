/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ThickCone
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Carries
import Canon.Lemmas.Supplements.GraphHQFT.Unique.CouponMove
import Canon.Lemmas.FurtherTheorems.GraphHQFT.ImageGraph

/-!
# Moving several small coupons along framed arcs

Finitely many disjoint boxes in a cobordism are moved along framed arcs one after the other, off a
closed set and off the boxes that are in place.

## Main results

* `Supplements.GraphHQFT.IsFramedBy.comp_diffeomorph`: diffeomorphisms that carry the framing
  carry framed boxes.
* `Supplements.GraphHQFT.exists_isotopy_matches`: the isotopy that moves all boxes.
-/

open Set Topology Filter Function Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick velocity velocity_comp within)
open FurtherTheorems.GraphHQFT (isThick_diffeomorph_comp)

variable {W : HQFT.Cobordism.{0} 2} {F : W.W → Set (EuclideanSpace ℝ (Fin (2 + 1)))}

/-- Isotopies preserve the orientation. -/
theorem isPreserving_diffeo (Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) W.W) (t : ℝ) :
    W.orientation.IsPreserving W.orientation (Ψ.diffeo t) :=
  (HQFT.ManifoldOrientation.isPreserving_iff_preservesAt _ _).2
    (Manifold.Orientation.preserves_of_diffeomorph_family _ Ψ.diffeo Ψ.contMDiff_toFun
      Ψ.diffeo_zero t)

/-- **The image of a framed box** under a diffeomorphism that carries the framing. -/
theorem IsFramedBy.comp_diffeomorph {W' : HQFT.Cobordism.{0} 2}
    {F' : W'.W → Set (EuclideanSpace ℝ (Fin (2 + 1)))} {c : ℝ × ℝ × ℝ → W.W} (hF : IsFramedBy F c)
    (hc : IsThick W ∅ c) {f : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.W}
    (hf : ∀ w, CarriesAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F F' f w) : IsFramedBy F' (f ∘ c) := by
  obtain ⟨U, hU, -⟩ := hF.exists_patch hc isOpen_univ (subset_univ _)
  refine ⟨?_, hF.off.mono fun p hp h => hp ?_⟩
  · have hUx : ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ) 1), ((1 / 2, x, 0) : ℝ × ℝ × ℝ) ∈ U :=
      (hU.isPatch.isOpen.preimage (by fun_prop)).mem_nhdsSet.2 fun x hx =>
        hU.square_subset ⟨by norm_num, hx, rfl⟩
    filter_upwards [hF.line, hUx] with x hx hxU
    have hl : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun z => c (1 / 2, x, z)) 0 :=
      MDifferentiableAt.comp (0 : ℝ) (g := c) (hU.hasMFDerivAt _ hxU).mdifferentiableAt
        (DifferentiableAt.mdifferentiableAt (by fun_prop))
    let e : EuclideanSpace ℝ (Fin (2 + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      f.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (c (1 / 2, x, 0))
    have hv : (velocity fun z => f (c (1 / 2, x, z))) = e (velocity fun z => c (1 / 2, x, z)) :=
      velocity_comp f hl
    refine Eq.trans (Eq.symm (hf _)) ?_
    rw [hx]
    ext v
    obtain ⟨v, rfl⟩ := e.surjective v
    simp only [comp_apply, hv]
    exact e.injective.mem_set_image.trans (and_congr e.map_ne_zero_iff.symm
      (SameRay.sameRay_map_iff e.toLinearEquiv).symm)
  · exact (hf (c p)).nonempty_iff.1 h

/-- Isotopies that keep the framing carry it. -/
theorem KeepsFraming.carriesAt {Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) W.W} (hΨ : KeepsFraming F Ψ)
    (t : ℝ) (w : W.W) : CarriesAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F F (Ψ.diffeo t) w := by
  obtain ⟨D, hD, h⟩ := hΨ t w
  exact (congrArg (fun D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) =>
    D '' F w) hD.mfderiv).trans h

/-- **Moving several small coupons along framed arcs**, off a given closed set. -/
theorem exists_isotopy_matches {ι : Type*} [Finite ι] {c c' : ι → ℝ × ℝ × ℝ → W.W}
    (hc : ∀ a, IsThick W ∅ (c a)) (hc' : ∀ a, IsThick W ∅ (c' a))
    (hF : ∀ a, IsFramedBy F (c a)) (hF' : ∀ a, IsFramedBy F (c' a))
    (hm : ∀ a, c a (1 / 2, 1 / 2, 0) = c' a (1 / 2, 1 / 2, 0))
    (hup : ∀ a, ∀ᶠ t in 𝓝[>] (1 / 2 : ℝ), ∃ t' ∈ Ioc (1 / 2 : ℝ) 1,
      c a (1 / 2, t, 0) = c' a (1 / 2, t', 0))
    (hd : Pairwise fun a b => Disjoint (c a '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}))
      (c b '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})))
    (hd' : Pairwise fun a b => Disjoint (c' a '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}))
      (c' b '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})))
    {Z : Set W.W} (hZ : IsClosed Z)
    (hcZ : ∀ a, Disjoint Z (c a '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})))
    (hcZ' : ∀ a, Disjoint Z (c' a '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}))) :
    ∃ Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) W.W, Disjoint Z Ψ.support ∧ KeepsFraming F Ψ ∧
      ∀ a, ∀ᶠ p in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}),
        Ψ.toFun 1 (c a p) = c' a p := by
  classical
  set S : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} with hS
  have hmS : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ S := by norm_num [hS]
  have hSc : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  -- the squares are compact
  have hcont : ∀ {c : ℝ × ℝ × ℝ → W.W}, IsThick W ∅ c → ∀ p ∈ S, ContinuousAt c p := by
    rintro c ⟨U, hU, hbU, hs, -⟩ p hp
    rw [show within ∅ = univ by simp [within], inter_univ] at hs
    exact hs.continuousOn.continuousAt (hU.mem_nhds (hbU (square_subset_box hp)))
  have hcl : ∀ a, IsClosed (c' a '' S) := fun a =>
    (hSc.image_of_continuousOn fun p hp => (hcont (hc' a) p hp).continuousWithinAt).isClosed
  suffices H : ∀ s : Finset ι, ∃ Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) W.W, Disjoint Z Ψ.support ∧
      KeepsFraming F Ψ ∧ (∀ a ∈ s, ∀ᶠ p in 𝓝ˢ S, Ψ.toFun 1 (c a p) = c' a p) ∧
        ∀ a ∉ s, c a (1 / 2, 1 / 2, 0) ∉ Ψ.support by
    cases nonempty_fintype ι
    obtain ⟨Ψ, hΨZ, hΨF, hΨ, -⟩ := H Finset.univ
    exact ⟨Ψ, hΨZ, hΨF, fun a => hΨ a (Finset.mem_univ a)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨.refl, disjoint_empty _, fun t w => ⟨_, hasMFDerivAt_id w, image_id _⟩, by simp,
      fun a _ => notMem_empty _⟩
  | insert b s hb ih =>
    obtain ⟨Ψ, hΨZ, hΨF, hΨ, hΨm⟩ := ih
    have hinj : Injective (Ψ.toFun 1) := (Ψ.diffeo 1).injective
    -- what is not to be moved
    set K : Set W.W := Z ∪ (⋃ a ∈ s, c' a '' S) ∪ (c · (1 / 2, 1 / 2, 0)) '' {a | a ∉ insert b s}
    have hKc : IsClosed K := (hZ.union (isClosed_biUnion_finset fun a _ => hcl a)).union
      ((toFinite _).image _).isClosed
    have hdK : Ψ.toFun 1 ∘ c b '' S ⊆ Kᶜ := by
      rintro _ ⟨p, hp, rfl⟩ ((h | h) | ⟨a, ha, h⟩)
      · refine disjoint_left.1 (hcZ b) h ⟨p, hp, hinj ?_⟩
        exact (Ψ.fixed 1 _ (disjoint_left.1 hΨZ h)).symm
      · obtain ⟨a, ha, q, hq, h⟩ := mem_iUnion₂.1 h
        refine disjoint_left.1 (hd (ne_of_mem_of_not_mem ha hb)) ⟨q, hq, rfl⟩ ⟨p, hp, hinj ?_⟩
        exact h.symm.trans ((hΨ a ha).self_of_nhdsSet q hq).symm
      · obtain ⟨hab, has⟩ := not_or.1 (mt Finset.mem_insert.2 ha)
        refine disjoint_left.1 (hd hab) ⟨_, hmS, rfl⟩ ⟨p, hp, hinj ?_⟩
        exact h.symm.trans (Ψ.fixed 1 _ (hΨm a has)).symm
    have hdK' : c' b '' S ⊆ Kᶜ := by
      rintro _ ⟨p, hp, rfl⟩ ((h | h) | ⟨a, ha, h⟩)
      · exact disjoint_left.1 (hcZ' b) h ⟨p, hp, rfl⟩
      · obtain ⟨a, ha, h⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hd' (ne_of_mem_of_not_mem ha hb)) h ⟨p, hp, rfl⟩
      · refine disjoint_left.1 (hd' ?_) ⟨_, hmS, (hm a).symm.trans h⟩ ⟨p, hp, rfl⟩
        exact fun hab => ha (Finset.mem_insert.2 (.inl hab))
    have hn : ∀ᶠ t in 𝓝[>] (1 / 2 : ℝ), c b (1 / 2, t, 0) ∉ Ψ.support := by
      have h : ContinuousAt (fun t : ℝ => c b (1 / 2, t, 0)) (1 / 2) :=
        ContinuousAt.comp (g := c b) (hcont (hc b) _ hmS) (by fun_prop)
      exact nhdsWithin_le_nhds (h.eventually_mem
        (Ψ.isCompact_support.isClosed.isOpen_compl.mem_nhds (hΨm b hb)))
    obtain ⟨Φ, hΦK, hΦF, hΦ⟩ := exists_isotopy_match
      (isThick_diffeomorph_comp (Ψ.diffeo 1) (isPreserving_diffeo Ψ 1) (hc b)) (hc' b)
      ((hF b).comp_diffeomorph (hc b) (hΨF.carriesAt 1)) (hF' b)
      ((Ψ.fixed 1 _ (hΨm b hb)).trans (hm b))
      ((hup b).mp (hn.mono fun t ht ⟨t', ht', h⟩ => ⟨t', ht', (Ψ.fixed 1 _ ht).trans h⟩))
      hKc.isOpen_compl hdK hdK'
    refine ⟨Ψ.trans Φ, hΨZ.union_right (disjoint_left.2 fun w hw h => hΦK h (.inl (.inl hw))),
      hΨF.trans hΦF, fun a ha => ?_, fun a ha => ?_⟩
    · obtain rfl | ha := Finset.mem_insert.1 ha
      · exact hΦ
      have h : ∀ᶠ p in 𝓝ˢ S, c' a p ∉ Φ.support := eventually_nhdsSet_iff_forall.2 fun p hp =>
        (hcont (hc' a) p hp).eventually_mem (Φ.isCompact_support.isClosed.isOpen_compl.mem_nhds
          fun h => hΦK h (.inl (.inr (mem_iUnion₂.2 ⟨a, ha, p, hp, rfl⟩))))
      filter_upwards [hΨ a ha, h] with p hp hn
      exact (congrArg (Φ.toFun 1) hp).trans (Φ.fixed 1 _ hn)
    · rintro (h | h)
      · exact hΨm a (fun h => ha (Finset.mem_insert_of_mem h)) h
      · exact hΦK h (.inr ⟨a, ha, rfl⟩)

end Supplements.GraphHQFT

end
