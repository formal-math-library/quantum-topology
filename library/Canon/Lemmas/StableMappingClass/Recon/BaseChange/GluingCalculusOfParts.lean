/-
The calculus of one-node push-forwards from the base change of two gluings.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Separating

/-!
# The calculus of one-node push-forwards from its pieces

The formal laws of the calculus of one-node push-forwards hold on Deligne–Mumford data.  So the
calculus follows from the base change for the four ways in which two gluings of one node meet.

## Main definitions

* `StableMappingClass.Recon.NonsepNonsepPieces M`, `StableMappingClass.Recon.NonsepSepPieces M`:
  the base change along a non-separating gluing.

## Main results

* `gluingPushFacts_of_isDeligneMumford`: the push-forwards and their symmetries.
* `gluingCalculus_of_parts`: the calculus from the four base changes.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- The pull-back along a non-separating gluing of the push-forward of a symmetric class along
the same gluing: the self-intersection, the curves with two non-separating nodes, and twice those
with two nodes which disconnect together. -/
def NonsepNonsepPieces (M : ModuliIntersectionData.{1}) : Prop :=
  ∀ g g' n (h : g' + 1 = g), 1 ≤ n → 2 < 2 * g' + (n + 2) →
  ∀ y : ComplexCohomology (M.space g' (n + 2)),
  ComplexCohomology.pullback
    (M.relabel (g := g') (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom y = y →
  ∀ (γ₁ : {z : Fin g' // (z : ℕ) + 1 = g'} → ComplexCohomology (M.space g' (n + 2)))
    (γ₂ : LegSplit g' n 1 1 → ComplexCohomology (M.space g' (n + 2))),
  (∀ z : {z : Fin g' // (z : ℕ) + 1 = g'}, IsPushforward (M.glueNonsep (n := n + 2) z.2).hom
    (M.integral (z.1 : ℕ) (n + 2 + 2)) (M.integral g' (n + 2))
    (ComplexCohomology.pullback ((M.glueNonsep (n := n + 2) z.2).hom.comp
      (M.relabel (g := (z.1 : ℕ)) (pairExchange n)).hom) y) (γ₁ z)) →
  (∀ t : LegSplit g' n 1 1, IsPushforward (labelGlue M t.genus_eq (splitPair t.label))
    (pairIntegral M t.genusFst (t.legs.card + 1 + 1) t.genusSnd (t.legsᶜ.card + 1 + 1))
    (M.integral g' (n + 2))
    (ComplexCohomology.pullback ((labelGlue M t.genus_eq (splitPair t.label)).comp
      ((M.relabel (g := t.genusFst)
          (Equiv.swap (Fin.last t.legs.card).castSucc (Fin.last (t.legs.card + 1)))).hom.prodMap
        (M.relabel (g := t.genusSnd)
          (Equiv.swap (Fin.last t.legsᶜ.card).castSucc
            (Fin.last (t.legsᶜ.card + 1)))).hom)) y) (γ₂ t)) →
  ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (loopPush M h y) =
    -(2 : ℂ) • ((M.psiClass (Fin.last n).castSucc + M.psiClass (Fin.last (n + 1))) * y) +
      ∑ z, γ₁ z + (2 : ℂ) • ∑ t, γ₂ t

/-- The pull-back along a non-separating gluing of a push-forward along a separating one: the sum
over the loops on either side. -/
def NonsepSepPieces (M : ModuliIntersectionData.{1}) : Prop :=
  ∀ g g' n (h : g' + 1 = g) g₁ n₁ g₂ n₂ (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n),
  2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
  ∀ (y : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)))
    (γ₁ : {z : Fin g₁ // (z : ℕ) + 1 = g₁} → ComplexCohomology (M.space g' (n + 2)))
    (γ₂ : {z : Fin g₂ // (z : ℕ) + 1 = g₂} → ComplexCohomology (M.space g' (n + 2))),
  (∀ z : {z : Fin g₁ // (z : ℕ) + 1 = g₁}, IsPushforward
    (labelGlue M (show (z.1 : ℕ) + g₂ = g' by have := z.2; omega) (addPairLeft e))
    (pairIntegral M (z.1 : ℕ) (n₁ + 2 + 1) g₂ (n₂ + 1)) (M.integral g' (n + 2))
    (ComplexCohomology.pullback
      ((glueNonsepNew M (n := n₁) z.2).prodMap (ContinuousMap.id _)) y) (γ₁ z)) →
  (∀ z : {z : Fin g₂ // (z : ℕ) + 1 = g₂}, IsPushforward
    (labelGlue M (show g₁ + (z.1 : ℕ) = g' by have := z.2; omega) (addPairRight e))
    (pairIntegral M g₁ (n₁ + 1) (z.1 : ℕ) (n₂ + 2 + 1)) (M.integral g' (n + 2))
    (ComplexCohomology.pullback
      ((ContinuousMap.id _).prodMap (glueNonsepNew M (n := n₂) z.2)) y) (γ₂ z)) →
  ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (labelPush M hg e y) =
    ∑ z, γ₁ z + ∑ z, γ₂ z

/-- **The one-node push-forwards and their symmetries on Deligne–Mumford data.** -/
theorem gluingPushFacts_of_isDeligneMumford {M : ModuliIntersectionData.{1}}
    (hM : M.IsDeligneMumford) (hψ : PsiGluingFacts M) : GluingPushFacts M where
  toPsiGluingFacts := hψ
  exists_labelPush := exists_labelPush_space hM
  exists_loopPush := exists_loopPush_space hM
  integral_relabel _ _ h σ x := integral_pullback_relabel hM h σ x
  pairIntegral_relabel := pairIntegral_relabel_space hM
  pairIntegral_of_odd := pairIntegral_of_odd_space hM
  pairIntegral_swap := pairIntegral_swap_space hM

/-- **The calculus of one-node push-forwards from the base changes of two gluings.** -/
theorem gluingCalculus_of_parts {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
    (hψ : PsiGluingFacts M) (hNN : NonsepNonsepPieces M) (hNS : NonsepSepPieces M)
    (hSN : SepNonsepPieces M) (hSS : SepSepPieces M) : GluingCalculus M where
  toGluingPushFacts := gluingPushFacts_of_isDeligneMumford hM hψ
  glueNonsep_loopPush g g' n h hn hs y hy := by
    refine hNN g g' n h hn hs y hy _ _ (fun z => ?_) fun t => ?_
    · exact isPushforward_pushMap
        (exists_loopPush_space hM g' (n + 2) _ z.2 (by have := z.2; omega)) _
    · exact isPushforward_pushMap (exists_labelPush_space hM g' (n + 2) _ _ _ _ t.genus_eq
        (splitPair t.label) t.stable_fst t.stable_snd) _
  glueNonsep_labelPush g g' n h g₁ n₁ g₂ n₂ hg e h₁ h₂ y := by
    refine hNS g g' n h g₁ n₁ g₂ n₂ hg e h₁ h₂ y _ _ (fun z => ?_) fun z => ?_
    · exact isPushforward_pushMap (exists_labelPush_space hM g' (n + 2) _ _ _ _ _
        (addPairLeft e) (by have := z.2; omega) h₂) _
    · exact isPushforward_pushMap (exists_labelPush_space hM g' (n + 2) _ _ _ _ _
        (addPairRight e) h₁ (by have := z.2; omega)) _
  glueSep_loopPush := glueSep_loopPush_of_pieces hM hSN
  glueSep_labelPush := glueSep_labelPush_of_pieces hM hSS

end StableMappingClass.Recon
