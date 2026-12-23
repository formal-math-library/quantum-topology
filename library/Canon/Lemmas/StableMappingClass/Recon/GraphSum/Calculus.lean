/-
What is used of the calculus of push-forwards from curves with a node.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Labelled
import Canon.Lemmas.StableMappingClass.Recon.Kunneth.Coordinates

/-!
# The calculus of one-node push-forwards

Two gluings of one node meet along the curves with both nodes, and along the node itself, where
the normal class is `-ψ' - ψ''`.  This gives the pullback of the push-forward along either gluing
by either gluing.  Where the piece lies in one factor of a product, the class is given as a sum of
products.

## Main definitions

* `StableMappingClass.Recon.IsPairFamily Y`: classes on all labelled one-node spaces, natural in
  the labels and symmetric in the sides.
* `StableMappingClass.Recon.GluingPushFacts M`: the push-forwards and their symmetries.
* `StableMappingClass.Recon.GluingCalculus M`: the facts.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable (M : ModuliIntersectionData.{1})

/-- A class on every space of curves with a labelled separating node in type `(g, n)`, natural
in the labels and symmetric in the two sides. -/
structure IsPairFamily {g n : ℕ}
    (Y : ∀ g₁ n₁ g₂ n₂, g₁ + g₂ = g → (Fin n₁ ⊕ Fin n₂ ≃ Fin n) →
      ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))) : Prop where
  /-- Natural in the labels of the two sides. -/
  sumCongr : ∀ g₁ n₁ g₂ n₂ hg e, 2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
    ∀ (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)),
    Y g₁ n₁ g₂ n₂ hg ((σ₁.sumCongr σ₂).trans e) = ComplexCohomology.pullback
      ((M.relabel (g := g₁) (extendPerm σ₁)).hom.prodMap (M.relabel (g := g₂) (extendPerm σ₂)).hom)
      (Y g₁ n₁ g₂ n₂ hg e)
  /-- Symmetric in the sides. -/
  swap : ∀ g₁ n₁ g₂ n₂ hg hg' e, 2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
    Y g₂ n₂ g₁ n₁ hg' ((Equiv.sumComm _ _).trans e) =
      ComplexCohomology.pullback ContinuousMap.prodSwap (Y g₁ n₁ g₂ n₂ hg e)

/-- The exchange of the two pairs among four last points. -/
def pairExchange (n : ℕ) : Equiv.Perm (Fin (n + 4)) :=
  Equiv.swap ⟨n, by omega⟩ ⟨n + 2, by omega⟩ * Equiv.swap ⟨n + 1, by omega⟩ ⟨n + 3, by omega⟩

/-- **One-node push-forwards**: they exist and the integrals are symmetric. -/
structure GluingPushFacts : Prop extends PsiGluingFacts M where
  /-- Linear push-forwards along separating gluings exist. -/
  exists_labelPush : ∀ g n g₁ n₁ g₂ n₂ (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n),
    2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
    ∃ P : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) →ₗ[ℂ]
      ComplexCohomology (M.space g n), ∀ y, IsPushforward (labelGlue M hg e)
        (pairIntegral M g₁ (n₁ + 1) g₂ (n₂ + 1)) (M.integral g n) y (P y)
  /-- Linear push-forwards along non-separating gluings exist. -/
  exists_loopPush : ∀ g n g' (h : g' + 1 = g), 2 < 2 * g' + (n + 2) →
    ∃ P : ComplexCohomology (M.space g' (n + 2)) →ₗ[ℂ] ComplexCohomology (M.space g n),
      ∀ y, IsPushforward (M.glueNonsep (n := n) h).hom (M.integral g' (n + 2)) (M.integral g n)
        y (P y)
  /-- Integrals do not see the labels. -/
  integral_relabel : ∀ g n, 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n))
    (x : ComplexCohomology (M.space g n)),
    M.integral g n (ComplexCohomology.pullback (M.relabel (g := g) σ).hom x) = M.integral g n x
  /-- Integrals over products do not see the labels. -/
  pairIntegral_relabel : ∀ g₁ n₁ g₂ n₂, 2 < 2 * g₁ + n₁ → 2 < 2 * g₂ + n₂ →
    ∀ (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) x,
    pairIntegral M g₁ n₁ g₂ n₂ (ComplexCohomology.pullback
      ((M.relabel (g := g₁) σ₁).hom.prodMap (M.relabel (g := g₂) σ₂).hom) x) =
      pairIntegral M g₁ n₁ g₂ n₂ x
  /-- Integrals over products kill odd degrees. -/
  pairIntegral_of_odd : ∀ g₁ n₁ g₂ n₂, 2 < 2 * g₁ + n₁ → 2 < 2 * g₂ + n₂ →
    ∀ q, Odd q → ∀ x, IsPureDegree q x → pairIntegral M g₁ n₁ g₂ n₂ x = 0
  /-- Integrals over products do not see the order of the factors. -/
  pairIntegral_swap : ∀ g₁ n₁ g₂ n₂, 2 < 2 * g₁ + n₁ → 2 < 2 * g₂ + n₂ → ∀ x,
    pairIntegral M g₁ n₁ g₂ n₂ (ComplexCohomology.pullback ContinuousMap.prodSwap x) =
      pairIntegral M g₂ n₂ g₁ n₁ x

/-- **The calculus of one-node push-forwards**: the pullbacks along the two gluings. -/
structure GluingCalculus : Prop extends GluingPushFacts M where
  /-- Non-separating against non-separating, with a point (in type `(2, 0)` a piece is two to
  one). -/
  glueNonsep_loopPush : ∀ g g' n (h : g' + 1 = g), 1 ≤ n → 2 < 2 * g' + (n + 2) →
    ∀ y : ComplexCohomology (M.space g' (n + 2)),
    ComplexCohomology.pullback
      (M.relabel (g := g') (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom y = y →
    ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (loopPush M h y) =
      -(2 : ℂ) • ((M.psiClass (Fin.last n).castSucc + M.psiClass (Fin.last (n + 1))) * y) +
      ∑ z : {z : Fin g' // (z : ℕ) + 1 = g'}, loopPush M (n := n + 2) z.2
        (ComplexCohomology.pullback ((M.glueNonsep (n := n + 2) z.2).hom.comp
          (M.relabel (g := (z.1 : ℕ)) (pairExchange n)).hom) y) +
      (2 : ℂ) • ∑ t : LegSplit g' n 1 1, labelPush M t.genus_eq (splitPair t.label)
        (ComplexCohomology.pullback ((labelGlue M t.genus_eq (splitPair t.label)).comp
          ((M.relabel (g := t.genusFst)
              (Equiv.swap (Fin.last t.legs.card).castSucc (Fin.last (t.legs.card + 1)))).hom.prodMap
            (M.relabel (g := t.genusSnd)
              (Equiv.swap (Fin.last t.legsᶜ.card).castSucc
                (Fin.last (t.legsᶜ.card + 1)))).hom)) y)
  /-- Non-separating against separating. -/
  glueNonsep_labelPush : ∀ g g' n (h : g' + 1 = g) g₁ n₁ g₂ n₂ (hg : g₁ + g₂ = g)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n), 2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
    ∀ y : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)),
    ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (labelPush M hg e y) =
      (∑ z : {z : Fin g₁ // (z : ℕ) + 1 = g₁},
        labelPush M (show (z.1 : ℕ) + g₂ = g' by have := z.2; omega) (addPairLeft e)
          (ComplexCohomology.pullback
            ((glueNonsepNew M (n := n₁) z.2).prodMap (ContinuousMap.id _)) y)) +
      ∑ z : {z : Fin g₂ // (z : ℕ) + 1 = g₂},
        labelPush M (show g₁ + (z.1 : ℕ) = g' by have := z.2; omega) (addPairRight e)
          (ComplexCohomology.pullback
            ((ContinuousMap.id _).prodMap (glueNonsepNew M (n := n₂) z.2)) y)
  /-- Separating against non-separating, for a class which is a sum of products on the pieces. -/
  glueSep_loopPush : ∀ g' g₁ n₁ g₂ n₂ (h : g' + 1 = g₁ + g₂),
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
          (loopPush M (n := n₂ + 1) z.2 (b₂ z i))
  /-- Separating against separating, for classes which are sums of products on the pieces. -/
  glueSep_labelPush : ∀ g₁ n₁ g₂ n₂, 2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) →
    ∀ Y, IsPairFamily M (g := g₁ + g₂) (n := n₁ + n₂) Y →
    ∀ (ι : Type) (s₁ : LegSplit g₁ n₁ 0 1 → Finset ι)
      (a₁ : ∀ t : LegSplit g₁ n₁ 0 1, ι → ComplexCohomology
        (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1)))
      (b₁ : LegSplit g₁ n₁ 0 1 → ι → ComplexCohomology (M.space g₂ (n₂ + 1)))
      (s₂ : LegSplit g₂ n₂ 0 1 → Finset ι)
      (a₂ : LegSplit g₂ n₂ 0 1 → ι → ComplexCohomology (M.space g₁ (n₁ + 1)))
      (b₂ : ∀ t : LegSplit g₂ n₂ 0 1, ι → ComplexCohomology
        (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 1 + 1))),
    (∀ t : LegSplit g₁ n₁ 0 1, ComplexCohomology.pullback
        (((ContinuousMap.id _).prodMap
            (glueSepLeft M (n₁ := t.legsᶜ.card) (n₂ := n₂)
              (rfl : t.genusSnd + g₂ = t.genusSnd + g₂) rfl)).comp
          ⟨Homeomorph.prodAssoc _ _ _, (Homeomorph.prodAssoc _ _ _).continuous⟩)
        (Y t.genusFst t.legs.card (t.genusSnd + g₂) (t.legsᶜ.card + n₂)
          (by rw [← Nat.add_assoc, t.genus_eq]) (blockLeft t.label n₂)) =
      ∑ i ∈ s₁ t, pullFst (a₁ t i) *
        pullSnd (b₁ t i)) →
    (∀ t : LegSplit g₂ n₂ 0 1, ComplexCohomology.pullback
        ((((ContinuousMap.id _).prodMap
            (glueSepRight M (n₁ := n₁) (n₂ := t.legsᶜ.card)
              (rfl : g₁ + t.genusSnd = g₁ + t.genusSnd) rfl))).comp
          ⟨fun x : M.space g₁ (n₁ + 1) ×
              (M.space t.genusFst (t.legs.card + 1) × M.space t.genusSnd (t.legsᶜ.card + 2)) =>
              (x.2.1, x.1, x.2.2),
            (continuous_fst.comp continuous_snd).prodMk
              (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩)
        (Y t.genusFst t.legs.card (g₁ + t.genusSnd) (n₁ + t.legsᶜ.card)
          (by rw [Nat.add_left_comm, t.genus_eq]) (blockRight n₁ t.label)) =
      ∑ i ∈ s₂ t, pullFst (a₂ t i) *
        pullSnd (b₂ t i)) →
    ComplexCohomology.pullback (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl
        (rfl : n₁ + n₂ = n₁ + n₂)).hom
        (∑ s : Split (g₁ + g₂) (n₁ + n₂), splitPush M s
          (Y s.genusFst s.legs.card s.genusSnd s.legsᶜ.card s.genus_eq (splitLabel s))) =
      -(2 : ℂ) • ((ComplexCohomology.pullback
            (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
            (M.psiClass (Fin.last n₁)) +
          ComplexCohomology.pullback
            (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
            (M.psiClass (Fin.last n₂))) * Y g₁ n₁ g₂ n₂ rfl (blockLabel rfl)) +
      (2 : ℂ) • (∑ t, ∑ i ∈ s₁ t, pullFst
          (labelPush M t.genus_eq (addPoint t.label) (a₁ t i)) *
        pullSnd (b₁ t i)) +
      (2 : ℂ) • ∑ t, ∑ i ∈ s₂ t, pullFst (a₂ t i) *
        pullSnd
          (labelPush M t.genus_eq (addPoint t.label) (b₂ t i))

end StableMappingClass.Recon
