/-
Open books of one manifold and of manifolds with smaller first Betti number.
-/
import Canon.FloerAnalysis.Naturality.Based
import Canon.Lemmas.RefinedNotions.OpenBookClass.ChangedBook
import Canon.Lemmas.RefinedNotions.OpenBookClass.InnerTube
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BettiNumber
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PageAnnulus
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.RelativeTurn
import Canon.Lemmas.RefinedNotions.OpenBookClass.Retwist
import Canon.Lemmas.Surface.DiscType

/-!
# Descent to rational homology spheres

A property of open books with connected binding and pages of large genus is proved for all closed
three-manifolds if it holds for those with finite first homology and if it goes from an open book
whose monodromy has a twist of an annulus to the one that lacks it.

## Main results

* `RefinedNotions.OpenBookClass.exists_genus_of_step`
-/

open Set Function FloerAnalysis Manifold3 SingularHomology FurtherProofs.ContactClass
open FloerTheory.NegativeDefinite
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- **Descent.**  Let a property of open books with connected binding hold, for pages of large
genus, for all open books of a manifold with finite first homology, and let it pass from an open
book to the one that lacks the twist of an annulus whose core has infinite order there.  Then it
holds for all changes of an open book near its binding that make the genus of the pages large. -/
theorem exists_genus_of_step
    {P : ∀ X : BasedThreeManifold, Knot.Link (𝓡 3) X.carrier 1 → (X.carrier → ℂ) → Prop}
    (hbase : ∀ X : BasedThreeManifold, Finite (integralH1 X.carrier) → ∃ g₀ : ℕ,
      ∀ (K : Knot.Link (𝓡 3) X.carrier 1) (ρ : X.carrier → ℂ) (g : ℕ),
        IsSupportingOpenBook.IsOpenBook X.orientation K ρ → g₀ ≤ g →
        Surface.IsOfType ↥({q | ρ q = 1} \ K.carrier) g 0 1 → P X K ρ)
    (hstep : ∀ (X X' : BasedThreeManifold) {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
      {ρ : X.carrier → ℂ} {H : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
      {K' : Knot.Link (𝓡 3) X'.carrier 1} {T' : Knot.Tube K'}
      {ρ' : X'.carrier → ℂ} {H' : ℝ → X'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier}
      {A : ℂ → X.carrier} {ι : X.carrier → X'.carrier} {c : C(Circle, X'.carrier)} {g : ℕ},
      IsTurnedBook X.orientation T ρ H → IsTwistAnnulus X.orientation K ρ A →
      IsTurnedBook X'.orientation T' ρ' H' →
      IsUntwisted X.orientation T ρ H X'.orientation T' ρ' H' A ι →
      ι X.basepoint = X'.basepoint →
      (∀ t, |t| ≤ 2 * π → ∀ z ∈ ring, H' t (ι (A z)) ≠ X'.basepoint) →
      (∀ u : Circle, c u = ι (A (3 / 2 * u))) → ¬IsOfFinAddOrder (integralH1.map c windingOne) →
      3 ≤ g → Surface.IsOfType ↥({q | ρ q = 1} \ K.carrier) g 0 1 → P X K ρ → P X' K' ρ')
    {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
    {ρ : X.carrier → ℂ} {H : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
    (h : IsTurnedBook X.orientation T ρ H) {C : Set X.carrier} (hC : IsCompact C)
    (hCT : C ⊆ T.openTube) : ∃ g₀ : ℕ, ∀ (K' : Knot.Link (𝓡 3) X.carrier 1) (ρ' : X.carrier → ℂ)
      (g : ℕ), IsSupportingOpenBook.IsOpenBook X.orientation K' ρ' → K'.carrier ⊆ C →
      (∀ x ∉ C, ρ' x = ρ x) → g₀ ≤ g → Surface.IsOfType ↥({q | ρ' q = 1} \ K'.carrier) g 0 1 →
      P X K' ρ' := by
  induction hd : Module.finrank ℤ (integralH1 X.carrier) using Nat.strong_induction_on
    generalizing X with
  | h d ih =>
  rcases finite_or_infinite (integralH1 X.carrier) with hX | hX
  · obtain ⟨g₀, hg₀⟩ := hbase X hX
    exact ⟨g₀, fun K' ρ' g hb _ _ hg ht => hg₀ K' ρ' g hb hg ht⟩
  obtain ⟨A, c, hA, hAT, hAq, hc, hcfin⟩ := exists_isTwistAnnulus h hX X.basepoint (2 * π)
  have hAT' : ∀ z ∈ ring, A z ∉ T.closedTube := fun z hz hc => by
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 hc
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hAT z hz t w (mem_closedBall_zero_iff.1 hw) he.symm
  have hcut : ∀ x ∈ T.openTube, x ∉ cutRing H A := by
    rintro _ hx ⟨z, hz, rfl⟩
    exact notMem_openTube_turn h (fun h1 => hAT' z ⟨lt_of_lt_of_le (by norm_num) hz.1,
      hz.2.trans_lt (by norm_num)⟩ (openTube_subset_closedTube T h1)) _ hx
  -- the solid tori are made to lie off the cut
  have hKC : IsCompact (C ∪ K.carrier) := hC.union K.isCompact_carrier
  obtain ⟨S, hS, hCS, hST⟩ := exists_innerTube h hKC (union_subset hCT (carrier_subset_openTube T))
  -- the manifold with the twist
  obtain ⟨N, i₁, i₂, i₃, i₄, i₅, o', ι, hN⟩ := hS.exists_isRetwisted hA isRingTwist_planeTwist
    isRingTwist_planeUntwist planeUntwist_planeTwist planeTwist_planeUntwist
  obtain ⟨L', T', ρ', H', h', hU⟩ := hN hS hA (fun _ _ _ => rfl) fun i p => hcut _ (hST i p)
  have := hU.connectedSpace hS hA h' one_pos
  let Z : BasedThreeManifold := { carrier := N, orientation := o', basepoint := ι X.basepoint }
  have hZ : Module.finrank ℤ (integralH1 N) < Module.finrank ℤ (integralH1 X.carrier) :=
    finrank_integralH1_lt h' hS (hU.isTwistAnnulus hS hA hA) (isRetwisted_surjInv hU hS h' hA
      isRingTwist_planeUntwist planeTwist_planeUntwist)
      (fun u => (hc u).trans (leftInverse_surjInv hU.bijective _).symm) hcfin
  have hιC : ContinuousOn ι (C ∪ K.carrier) := fun x hx =>
    (hU.isLocalDiffeomorphAt x (hcut x (union_subset hCT (carrier_subset_openTube T)
      hx))).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨g₀, hg₀⟩ := ih _ (hd ▸ hZ) (X := Z) h' (hKC.image_of_continuousOn hιC) (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (hCS hx)
    exact mem_iUnion.2 ⟨i, p, hp, hU.tube_apply i p⟩) rfl
  refine ⟨max g₀ 3, fun K₁ ρ₁ g hb hK₁ hρ₁ hg ht => ?_⟩
  have hρ₁' : ∀ x ∉ C ∪ K.carrier, ρ₁ x = ρ x := fun x hx => hρ₁ x fun hc => hx (Or.inl hc)
  obtain ⟨T₁, H₁, h₁, hT₁, hH₁⟩ := exists_isTurnedBook_of_eqOn hS hKC hCS subset_union_right hb
    (hK₁.trans subset_union_left) hρ₁'
  have hAS : ∀ z ∈ ring, A z ∉ S.closedTube := fun z hz hc => hAT' z hz <| by
    obtain ⟨i, p, -, he⟩ := mem_iUnion.1 hc
    exact openTube_subset_closedTube T (he ▸ hST i p)
  have hA₁ := isTwistAnnulus_of_eqOn hS hA hAS h₁ hT₁ hKC.isClosed hCS hρ₁'
  have hH : ∀ t, ∀ z ∈ ring, H₁ t (A z) = H t (A z) := fun t z hz =>
    hH₁ (A z) (fun hc => hAS z hz (openTube_subset_closedTube S hc)) t
  obtain ⟨L₂, T₂, ρ₂, H₂, h₂, hU₂⟩ := hN h₁ hA₁ hH fun i p => by
    rw [cutRing_congr hH]
    obtain ⟨j, q, -, hq⟩ := mem_iUnion.1 (hT₁ i p)
    exact hcut _ (hq ▸ hST j q)
  obtain ⟨e⟩ := nonempty_homeomorph_page hU₂ h₁ hA₁ (z := 1) fun hc => by
    have h3 := congrArg Complex.im hc
    simp at h3
  refine hstep Z X h₂ (hU₂.isTwistAnnulus h₁ hA₁ hA₁) h₁ (isRetwisted_surjInv hU₂ h₁ h₂ hA₁
    isRingTwist_planeUntwist planeTwist_planeUntwist) (leftInverse_surjInv hU₂.bijective _)
    (fun t ht z hz hc => ?_) (fun u => (hc u).trans (leftInverse_surjInv hU₂.bijective _).symm)
    hcfin ((le_max_right _ _).trans hg) (ht.of_homeomorph e)
    (hg₀ L₂ ρ₂ g h₂.isOpenBook ?_ ?_ ((le_max_left _ _).trans hg) (ht.of_homeomorph e))
  · refine hAq z hz (-t) (by rwa [abs_neg]) ?_
    rw [← hc, Function.comp_apply, leftInverse_surjInv hU₂.bijective, hH t z hz, ← h.map_add,
      neg_add_cancel, h.turn_zero]
  · intro x hx
    obtain ⟨q, rfl⟩ := hU₂.bijective.2 x
    exact ⟨q, Or.inl (hK₁ (hU₂.mem_carrier_iff.1 hx)), rfl⟩
  · intro x hx
    obtain ⟨q, rfl⟩ := hU₂.bijective.2 x
    rw [hU₂.angle_apply, hU.angle_apply]
    exact hρ₁' q fun hc => hx ⟨q, hc, rfl⟩

end RefinedNotions.OpenBookClass
