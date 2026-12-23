/-
The inverse of the map from an open book to the one with another monodromy.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.Monodromy

/-!
# Changing a monodromy back

When the monodromy of an open book is changed along an annulus by a map, the inverse of the map
changes it back.

## Main results

* `RefinedNotions.OpenBookClass.image_cutRing`: the cuts correspond.
* `RefinedNotions.OpenBookClass.isRetwisted_surjInv`: the monodromy is changed back.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

open FurtherProofs.ContactClass

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) N n}
  {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {o' : Manifold.Orientation (𝓡 3) N} {T' : Knot.Tube L'} {ρ' : N → ℂ}
  {H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {A : ℂ → M} {ι : M → N} {f g : ℂ → ℂ}
  (hU : IsRetwisted f o T ρ H o' T' ρ' H' A ι)

include hU

omit [T2Space M] in
/-- Off the cut the inverse of the map between the open books is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_surjInv {q : M} (hq : q ∉ cutRing H A) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (surjInv hU.bijective.2) (ι q) := by
  refine Manifold.isLocalDiffeomorphAt_of_comp_right (hU.isLocalDiffeomorphAt q hq) ?_
  rw [show surjInv hU.bijective.2 ∘ ι = id from funext (leftInverse_surjInv hU.bijective)]
  exact (Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph q

variable (h : IsTurnedBook o T ρ H) (h' : IsTurnedBook o' T' ρ' H') (hA : IsTwistAnnulus o L ρ A)

include h hA

/-- The pages other than that of the cut do not change. -/
theorem nonempty_homeomorph_page [CompactSpace M] {z : ℂ} (hz : z ≠ Complex.I) :
    Nonempty (↥({q | ρ q = z} \ L.carrier) ≃ₜ ↥({q | ρ' q = z} \ L'.carrier)) := by
  let U : TopologicalSpace.Opens M :=
    ⟨(cutRing H A)ᶜ, (hA.isCompact_cutRing h.contMDiff).isClosed.isOpen_compl⟩
  have hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (ι ∘ ((↑) : U → M)) := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 3) N (Manifold.isLocalDiffeomorph_subtype_val U x)
      (hU.isLocalDiffeomorphAt x x.2)
  have hι := (hd.isLocalHomeomorph.isOpenEmbedding_of_injective
    (hU.bijective.1.comp Subtype.val_injective)).isEmbedding
  have hP : {q | ρ q = z} \ L.carrier ⊆ U := fun q hq hc =>
    hz (hq.1.symm.trans (h.angle_of_mem_cutRing hA hc))
  refine ⟨(hι.comp (IsEmbedding.inclusion hP)).toHomeomorph.trans (Homeomorph.setCongr ?_)⟩
  ext x
  obtain ⟨q, rfl⟩ := hU.bijective.2 x
  have h1 : ι q ∈ {q | ρ' q = z} \ L'.carrier ↔ q ∈ {q | ρ q = z} \ L.carrier :=
    and_congr (Iff.of_eq (congrArg (· = z) (hU.angle_apply q))) (not_congr hU.mem_carrier_iff)
  rw [h1]
  exact ⟨fun ⟨y, hy⟩ => hU.bijective.1 hy ▸ y.2, fun hq => ⟨⟨q, hq⟩, rfl⟩⟩

include h'

/-- The cuts correspond. -/
theorem image_cutRing : ι '' cutRing H A = cutRing H' (ι ∘ A) := by
  have hπ := Real.pi_pos
  have hring : ∀ {z : ℂ}, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 → z ∈ ring := fun hz =>
    ⟨lt_of_lt_of_le (by norm_num) hz.1, hz.2.trans_lt (by norm_num)⟩
  have hA1 : ∀ {z : ℂ}, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 → A z ∉ L.carrier ∧ ρ (A z) = -1 := fun hz =>
    ⟨(hA.mapsTo (hring hz)).2, (hA.mapsTo (hring hz)).1⟩
  -- the angle of the cut is reached only at the time `-(π / 2)`
  have hne : ∀ {s : ℝ}, s ∈ Ioc (-(π / 2)) 0 → (Circle.exp s : ℂ) * -1 ≠ Complex.I := by
    intro s hs hc
    have h1 := congrArg Complex.re hc
    rw [Circle.coe_exp, mul_neg_one, Complex.neg_re, Complex.exp_ofReal_mul_I_re, Complex.I_re]
      at h1
    exact (Real.cos_pos_of_mem_Ioo ⟨hs.1, by linarith [hs.2]⟩).ne' (neg_eq_zero.1 h1)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp⟩ := hU.bijective.2 (H' (π / 2) (ι q))
    have hqL := h.notMem_of_mem_cutRing hA hq
    have hback : H' (-(π / 2)) (ι p) = ι q := by
      rw [hp, ← h'.map_add, neg_add_cancel, h'.turn_zero]
    have hpL : p ∉ L.carrier := fun hc => by
      have h1 := h'.turn_of_mem (-(π / 2)) (hU.mem_carrier_iff.2 hc)
      rw [hback] at h1
      exact hqL (hU.mem_carrier_iff.1 (h1 ▸ hU.mem_carrier_iff.2 hc))
    have hpρ : ρ p = -1 := by
      rw [← hU.angle_apply, hp, h'.angle_turn _ fun hc => hqL (hU.mem_carrier_iff.1 hc),
        hU.angle_apply, h.angle_of_mem_cutRing hA hq, Circle.coe_exp, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.I_mul_I]
    by_cases hpc : H (-(π / 2)) p ∈ cutRing H A
    · obtain ⟨z, hz, he⟩ := hpc
      exact ⟨z, hz, hback ▸ congrArg (fun x => H' (-(π / 2)) (ι x)) ((H _).injective he)⟩
    · refine absurd hq (hU.bijective.1 (hback.symm.trans (hU.turn_apply p _ fun s hs hc => ?_)) ▸
        hpc)
      rw [uIcc_of_ge (by linarith)] at hs
      rcases hs.1.eq_or_lt with h1 | h1
      · exact hpc (h1 ▸ hc)
      · exact hne ⟨h1, hs.2⟩ (by rw [← hpρ, ← h.angle_turn s hpL, h.angle_of_mem_cutRing hA hc])
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq⟩ := hU.bijective.2 (sweep H' (ι ∘ A) (-(π / 2), z))
    by_contra hc
    have hqc : q ∉ cutRing H A := fun h1 => hc ⟨q, h1, hq⟩
    -- the inverse is continuous at the point
    have h1 := (isLocalDiffeomorphAt_surjInv hU hqc).contMDiffAt.continuousAt
    rw [hq] at h1
    have h2 : Tendsto (fun s => surjInv hU.bijective.2 (H' s (ι (A z)))) (𝓝[>] (-(π / 2)))
        (𝓝 q) := by
      have h3 := (h1.tendsto.comp (((h'.contMDiff_orbit (ι (A z))).continuous.tendsto
        (-(π / 2))))).mono_left (nhdsWithin_le_nhds (s := Ioi (-(π / 2))))
      have h4 : surjInv hU.bijective.2 (sweep H' (ι ∘ A) (-(π / 2), z)) = q := by
        rw [← hq, leftInverse_surjInv hU.bijective]
      rwa [h4] at h3
    have h4 := ((h.contMDiff_orbit (A z)).continuous.tendsto (-(π / 2))).mono_left
      (nhdsWithin_le_nhds (s := Ioi (-(π / 2))))
    refine hqc (tendsto_nhds_unique (h2.congr' ?_) h4 ▸ ⟨z, hz, rfl⟩)
    filter_upwards [Ioc_mem_nhdsGT (show -(π / 2) < 0 by linarith)] with s hs
    rw [hU.turn_apply_of_angle_ne h hA (hA1 hz).1 fun r hr => ?_, leftInverse_surjInv hU.bijective]
    rw [uIcc_of_ge hs.2] at hr
    rw [(hA1 hz).2]
    exact hne ⟨hs.1.trans_le hr.1, hr.2⟩

/-- **The monodromy is changed back.** -/
theorem isRetwisted_surjInv (hg : IsRingTwist g) (hfg : ∀ z, f (g z) = z) :
    IsRetwisted g o' T' ρ' H' o T ρ H (ι ∘ A) (surjInv hU.bijective.2) := by
  have hι : ∀ q, surjInv hU.bijective.2 (ι q) = q := leftInverse_surjInv hU.bijective
  have hκ : ∀ x, ι (surjInv hU.bijective.2 x) = x := surjInv_eq hU.bijective.2
  have hcut : ∀ {q}, ι q ∉ cutRing H' (ι ∘ A) ↔ q ∉ cutRing H A := fun {q} => by
    rw [← image_cutRing hU h h' hA, hU.bijective.1.mem_set_image]
  refine
    { bijective := bijective_iff_has_inverse.2 ⟨ι, hκ, hι⟩
      isLocalDiffeomorphAt := fun x hx => ?_
      preservesAt := fun x hx => ?_
      tube_apply := fun i p => by rw [hU.tube_apply, hι]
      angle_apply := fun x => by rw [← hU.angle_apply, hκ]
      turn_apply := fun x t hx => ?_
      turn_annulus := fun z hz => ?_ }
  · obtain ⟨q, rfl⟩ := hU.bijective.2 x
    exact isLocalDiffeomorphAt_surjInv hU (hcut.1 hx)
  · obtain ⟨q, rfl⟩ := hU.bijective.2 x
    have hq := hcut.1 hx
    refine (hU.preservesAt q hq).of_comp_right ?_
      ((isLocalDiffeomorphAt_surjInv hU hq).mdifferentiableAt (by simp))
      ((hU.isLocalDiffeomorphAt q hq).mdifferentiableAt (by simp))
    rw [show surjInv hU.bijective.2 ∘ ι = id from funext hι]
    exact o.preservesAt_id q
  · obtain ⟨q, rfl⟩ := hU.bijective.2 x
    have hc : ∀ s, H' s (ι q) ∉ cutRing H' (ι ∘ A) →
        ContinuousAt (fun r => surjInv hU.bijective.2 (H' r (ι q))) s := fun s hs => by
      obtain ⟨p, hp⟩ := hU.bijective.2 (H' s (ι q))
      rw [← hp] at hs
      have h1 := (isLocalDiffeomorphAt_surjInv hU (hcut.1 hs)).contMDiffAt.continuousAt
      rw [hp] at h1
      exact ContinuousAt.comp (g := surjInv hU.bijective.2) h1
        (h'.contMDiff_orbit (ι q)).continuous.continuousAt
    -- the set of times near which the orbits correspond is open and closed
    have hopen : ∀ s, H' s (ι q) ∉ cutRing H' (ι ∘ A) → H' s (ι q) = ι (H s q) →
        ∀ᶠ r in 𝓝 s, H' r (ι q) = ι (H r q) := fun s hs he => by
      rw [he, hcut] at hs
      have h1 : ∀ᶠ u in 𝓝 0, H u (H s q) ∉ cutRing H A :=
        (h.contMDiff_orbit (H s q)).continuous.continuousAt.eventually_mem
          ((hA.isCompact_cutRing h.contMDiff).isClosed.isOpen_compl.mem_nhds
            (by rwa [h.turn_zero]))
      have h2 : ∀ᶠ u in 𝓝 0, ∀ v ∈ uIcc 0 u, H v (H s q) ∉ cutRing H A :=
        ((tendsto_const_nhds (x := (0 : ℝ))).uIcc tendsto_id).eventually
          (eventually_smallSets_forall.2 h1)
      have h3 : Tendsto (fun r => r - s) (𝓝 s) (𝓝 0) := by
        have h4 := (continuous_sub_right s).tendsto s
        rwa [sub_self] at h4
      filter_upwards [h3.eventually h2] with r hr
      rw [← sub_add_cancel r s, h'.map_add, he, hU.turn_apply _ _ hr, ← h.map_add]
    have h1 : uIcc 0 t ⊆ {s | ∀ᶠ r in 𝓝 s, H' r (ι q) = ι (H r q)} := by
      refine isPreconnected_uIcc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
        ⟨0, left_mem_uIcc, hopen 0 (hx 0 left_mem_uIcc) (by rw [h'.turn_zero, h.turn_zero])⟩ ?_
      rintro s ⟨hs, hst⟩
      refine hopen s (hx s hst) ?_
      have h2 : ∃ᶠ r in 𝓝 s, surjInv hU.bijective.2 (H' r (ι q)) = H r q :=
        (mem_closure_iff_frequently.1 hs).mono fun r hr => by rw [hr.self_of_nhds, hι]
      rw [← tendsto_nhds_unique_of_frequently_eq (hc s (hx s hst))
        ((h.contMDiff_orbit q).continuous.tendsto s) h2, hκ]
    rw [(h1 right_mem_uIcc).self_of_nhds, hι, hι]
  · have h1 := hU.turn_annulus (g z) (hg.mem_ring hz)
    rw [hfg] at h1
    show H π (surjInv hU.bijective.2 (H' (-π) (ι (A z)))) = surjInv hU.bijective.2 (ι (A (g z)))
    rw [← h1, ← h'.map_add, neg_add_cancel, h'.turn_zero, hι, hι, ← h.map_add, add_neg_cancel,
      h.turn_zero]

end RefinedNotions.OpenBookClass
