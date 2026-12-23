/-
Gluing formulas for sums of products.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Pairs
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Calculus

/-!
# Push-forwards of cross products along one-node gluings in a factor

Push-forward along a gluing in one factor of a product takes a cross product to the cross product
with the push-forward.  So where the pull-back of a push-forward along a gluing is the sum of the
push-forwards from the pieces, it is for sums of products the sum of products with push-forwards.

## Main definitions

* `SepNonsepPieces M`: the base change for separating against non-separating gluing.

## Main results

* `isPushforward_loopPush_prod`, `isPushforward_prod_loopPush`: non-separating gluing in a factor.
* `isPushforward_labelPush_prod`, `isPushforward_prod_labelPush`: separating gluing in a factor.
* `glueSep_loopPush_of_pieces`: the field `GluingCalculus.glueSep_loopPush` from the pieces.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- Push-forward along the identity. -/
theorem isPushforward_id {X : Type 1} [TopologicalSpace X] (I : ComplexCohomology X →ₗ[ℂ] ℂ)
    (a : ComplexCohomology X) : IsPushforward (ContinuousMap.id X) I I a a := fun c => by
  rw [ComplexCohomology.pullback, singularCohomologyRingMap_id]
  rfl

/-- The integral of a stable space kills odd degrees. -/
theorem integral_eq_zero_of_odd (hM : M.IsDeligneMumford) {g n : ℕ} (hs : 2 < 2 * g + n) :
    ∀ k, Odd k → ∀ y, IsPureDegree k y → M.integral g n y = 0 :=
  fun k hk => integral_eq_zero_of_ne hM hs k
    fun h => Nat.not_odd_iff_even.2 (h ▸ even_two_mul _) hk

variable {g g' n g₂ n₂ g₀ n₀ g₁ n₁ : ℕ}

/-- **Non-separating gluing in the first factor.** -/
theorem isPushforward_loopPush_prod (hM : M.IsDeligneMumford) (h : g' + 1 = g)
    (h₁ : 2 < 2 * g' + (n + 2)) (h₂ : 2 < 2 * g₂ + n₂)
    (a : ComplexCohomology (M.space g' (n + 2))) (b : ComplexCohomology (M.space g₂ n₂)) :
    IsPushforward ((M.glueNonsep (n := n) h).hom.prodMap (ContinuousMap.id _))
      (pairIntegral M g' (n + 2) g₂ n₂) (pairIntegral M g n g₂ n₂)
      (pullFst a * pullSnd b) (pullFst (loopPush M h a) * pullSnd b) :=
  isPushforward_prodMap (finiteDimensional_cohomology_space hM (by omega))
    (pairIntegral_cross hM _ _ _ _) (pairIntegral_cross hM _ _ _ _)
    (integral_eq_zero_of_odd hM h₂) (integral_eq_zero_of_odd hM h₂)
    (isPushforward_pushMap (exists_loopPush_space hM g n g' h h₁) a) (isPushforward_id _ b)

/-- **Non-separating gluing in the second factor.** -/
theorem isPushforward_prod_loopPush (hM : M.IsDeligneMumford) (h : g' + 1 = g)
    (h₁ : 2 < 2 * g' + (n + 2)) (h₂ : 2 < 2 * g₂ + n₂)
    (a : ComplexCohomology (M.space g₂ n₂)) (b : ComplexCohomology (M.space g' (n + 2))) :
    IsPushforward ((ContinuousMap.id _).prodMap (M.glueNonsep (n := n) h).hom)
      (pairIntegral M g₂ n₂ g' (n + 2)) (pairIntegral M g₂ n₂ g n)
      (pullFst a * pullSnd b) (pullFst a * pullSnd (loopPush M h b)) :=
  isPushforward_prodMap (finiteDimensional_cohomology_space hM h₂)
    (pairIntegral_cross hM _ _ _ _) (pairIntegral_cross hM _ _ _ _)
    (integral_eq_zero_of_odd hM h₁) (integral_eq_zero_of_odd hM (by omega))
    (isPushforward_id _ a) (isPushforward_pushMap (exists_loopPush_space hM g n g' h h₁) b)

/-- **Separating gluing in the first factor.** -/
theorem isPushforward_labelPush_prod (hM : M.IsDeligneMumford) (hg : g₀ + g₁ = g)
    (e : Fin n₀ ⊕ Fin n₁ ≃ Fin n) (h₀ : 2 < 2 * g₀ + (n₀ + 1)) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + n₂)
    (a : ComplexCohomology (M.space g₀ (n₀ + 1) × M.space g₁ (n₁ + 1)))
    (b : ComplexCohomology (M.space g₂ n₂)) :
    IsPushforward ((labelGlue M hg e).prodMap (ContinuousMap.id _))
      (leftTripleIntegral M g₀ (n₀ + 1) g₁ (n₁ + 1) g₂ n₂) (pairIntegral M g n g₂ n₂)
      (pullFst a * pullSnd b) (pullFst (labelPush M hg e a) * pullSnd b) :=
  isPushforward_prodMap
    (finiteDimensional_cohomology_space hM (by have := card_labels e; omega))
    (leftTripleIntegral_pairClass hM h₀) (pairIntegral_cross hM _ _ _ _)
    (integral_eq_zero_of_odd hM h₂) (integral_eq_zero_of_odd hM h₂)
    (isPushforward_pushMap (exists_labelPush_space hM g n g₀ n₀ g₁ n₁ hg e h₀ h₁) a)
    (isPushforward_id _ b)

/-- **Separating gluing in the second factor.** -/
theorem isPushforward_prod_labelPush (hM : M.IsDeligneMumford) (hg : g₀ + g₁ = g)
    (e : Fin n₀ ⊕ Fin n₁ ≃ Fin n) (h₀ : 2 < 2 * g₀ + (n₀ + 1)) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + n₂) (a : ComplexCohomology (M.space g₂ n₂))
    (b : ComplexCohomology (M.space g₀ (n₀ + 1) × M.space g₁ (n₁ + 1))) :
    IsPushforward ((ContinuousMap.id _).prodMap (labelGlue M hg e))
      (rightTripleIntegral M g₂ n₂ g₀ (n₀ + 1) g₁ (n₁ + 1)) (pairIntegral M g₂ n₂ g n)
      (pullFst a * pullSnd b) (pullFst a * pullSnd (labelPush M hg e b)) :=
  isPushforward_prodMap (finiteDimensional_cohomology_space hM h₂)
    (rightTripleIntegral_pairClass hM h₀) (pairIntegral_cross hM _ _ _ _)
    (pairIntegral_of_odd_space hM _ _ _ _ h₀ h₁)
    (integral_eq_zero_of_odd hM (by have := card_labels e; omega))
    (isPushforward_id _ a)
    (isPushforward_pushMap (exists_labelPush_space hM g n g₀ n₀ g₁ n₁ hg e h₀ h₁) b)

/-- The pull-back along a separating gluing of a push-forward along a non-separating
one is the sum of the push-forwards from the curves with both nodes. -/
def SepNonsepPieces (M : ModuliIntersectionData.{1}) : Prop :=
  ∀ g' g₁ n₁ g₂ n₂ (h : g' + 1 = g₁ + g₂),
  2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
  ∀ (y : ComplexCohomology (M.space g' (n₁ + n₂ + 2)))
    (γ₁ : {z : Fin g₁ // (z : ℕ) + 1 = g₁} →
      ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)))
    (γ₂ : {z : Fin g₂ // (z : ℕ) + 1 = g₂} →
      ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))),
  (∀ z : {z : Fin g₁ // (z : ℕ) + 1 = g₁}, IsPushforward
    ((M.glueNonsep (n := n₁ + 1) z.2).hom.prodMap (ContinuousMap.id _))
    (pairIntegral M (z.1 : ℕ) (n₁ + 1 + 2) g₂ (n₂ + 1))
    (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
    (ComplexCohomology.pullback
      ((labelGlue M (show (z.1 : ℕ) + g₂ = g' by have := z.2; omega)
          (addPairLeft (blockLabel (rfl : n₁ + n₂ = n₁ + n₂)))).comp
        ((M.relabel (g := (z.1 : ℕ))
          (Fin.cycleIcc (Fin.last n₁).castSucc.castSucc (Fin.last (n₁ + 2)))⁻¹).hom.prodMap
            (ContinuousMap.id _))) y) (γ₁ z)) →
  (∀ z : {z : Fin g₂ // (z : ℕ) + 1 = g₂}, IsPushforward
    ((ContinuousMap.id _).prodMap (M.glueNonsep (n := n₂ + 1) z.2).hom)
    (pairIntegral M g₁ (n₁ + 1) (z.1 : ℕ) (n₂ + 1 + 2))
    (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1))
    (ComplexCohomology.pullback
      ((labelGlue M (show g₁ + (z.1 : ℕ) = g' by have := z.2; omega)
          (addPairRight (blockLabel (rfl : n₁ + n₂ = n₁ + n₂)))).comp
        ((ContinuousMap.id _).prodMap (M.relabel (g := (z.1 : ℕ))
          (Fin.cycleIcc (Fin.last n₂).castSucc.castSucc (Fin.last (n₂ + 2)))⁻¹).hom)) y)
    (γ₂ z)) →
  ComplexCohomology.pullback (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl
      (rfl : n₁ + n₂ = n₁ + n₂)).hom (loopPush M h y) = ∑ z, γ₁ z + ∑ z, γ₂ z

/-- **Separating against non-separating, for a sum of products**: the field
`GluingCalculus.glueSep_loopPush`, from the sum of the push-forwards from the pieces. -/
theorem glueSep_loopPush_of_pieces (hM : M.IsDeligneMumford)
    (hpieces : SepNonsepPieces M) :
    ∀ g' g₁ n₁ g₂ n₂ (h : g' + 1 = g₁ + g₂),
    2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
    ∀ y : ComplexCohomology (M.space g' (n₁ + n₂ + 2)),
    ComplexCohomology.pullback
      (M.relabel (g := g')
        (Equiv.swap (Fin.last (n₁ + n₂)).castSucc (Fin.last (n₁ + n₂ + 1)))).hom y = y →
    ∀ (ι : Type) (s₁ : {z : Fin g₁ // (z : ℕ) + 1 = g₁} → Finset ι)
      (a₁ : ∀ z : {z : Fin g₁ // (z : ℕ) + 1 = g₁},
        ι → ComplexCohomology (M.space (z.1 : ℕ) (n₁ + 1 + 2)))
      (b₁ : {z : Fin g₁ // (z : ℕ) + 1 = g₁} → ι → ComplexCohomology (M.space g₂ (n₂ + 1)))
      (s₂ : {z : Fin g₂ // (z : ℕ) + 1 = g₂} → Finset ι)
      (a₂ : {z : Fin g₂ // (z : ℕ) + 1 = g₂} → ι → ComplexCohomology (M.space g₁ (n₁ + 1)))
      (b₂ : ∀ z : {z : Fin g₂ // (z : ℕ) + 1 = g₂},
        ι → ComplexCohomology (M.space (z.1 : ℕ) (n₂ + 1 + 2))),
    (∀ z : {z : Fin g₁ // (z : ℕ) + 1 = g₁}, ComplexCohomology.pullback
        ((labelGlue M (show (z.1 : ℕ) + g₂ = g' by have := z.2; omega)
            (addPairLeft (blockLabel (rfl : n₁ + n₂ = n₁ + n₂)))).comp
          ((M.relabel (g := (z.1 : ℕ))
            (Fin.cycleIcc (Fin.last n₁).castSucc.castSucc (Fin.last (n₁ + 2)))⁻¹).hom.prodMap
              (ContinuousMap.id _))) y =
      ∑ i ∈ s₁ z, pullFst (a₁ z i) *
        pullSnd (b₁ z i)) →
    (∀ z : {z : Fin g₂ // (z : ℕ) + 1 = g₂}, ComplexCohomology.pullback
        ((labelGlue M (show g₁ + (z.1 : ℕ) = g' by have := z.2; omega)
            (addPairRight (blockLabel (rfl : n₁ + n₂ = n₁ + n₂)))).comp
          ((ContinuousMap.id _).prodMap (M.relabel (g := (z.1 : ℕ))
            (Fin.cycleIcc (Fin.last n₂).castSucc.castSucc (Fin.last (n₂ + 2)))⁻¹).hom)) y =
      ∑ i ∈ s₂ z, pullFst (a₂ z i) *
        pullSnd (b₂ z i)) →
    ComplexCohomology.pullback (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl
        (rfl : n₁ + n₂ = n₁ + n₂)).hom (loopPush M h y) =
      (∑ z, ∑ i ∈ s₁ z, pullFst
          (loopPush M (n := n₁ + 1) z.2 (a₁ z i)) *
        pullSnd (b₁ z i)) +
      ∑ z, ∑ i ∈ s₂ z, pullFst (a₂ z i) *
        pullSnd
          (loopPush M (n := n₂ + 1) z.2 (b₂ z i)) := by
  intro g' g₁ n₁ g₂ n₂ h h₁ h₂ y _ ι s₁ a₁ b₁ s₂ a₂ b₂ e₁ e₂
  refine hpieces g' g₁ n₁ g₂ n₂ h h₁ h₂ y _ _ (fun z => ?_) fun z => ?_
  · rw [e₁ z]
    exact IsPushforward.sum fun i _ => isPushforward_loopPush_prod hM z.2
      (by have := z.2; omega) h₂ _ _
  · rw [e₂ z]
    exact IsPushforward.sum fun i _ => isPushforward_prod_loopPush hM z.2
      (by have := z.2; omega) h₁ _ _

end StableMappingClass.Recon
