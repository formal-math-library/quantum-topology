/-
The law of the separating gluing, one edge more.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.GlueSepPieces

/-!
# The separating gluing: one edge more

Pulled back to a separating node, the push-forward from the curves with a second node is the node
itself, giving the normal class, or a second node on one of the two sides.  There the laws with
at most as many edges apply, and the pieces of each side add up to the recursion there.

Route: the calculus of one-node push-forwards and the projection formula.

## Main results

* `HasPairLaw.succ`: the law with `N + 1` edges from those with at most `N`.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- One more edge on one of two parts, weighted by the edges there. -/
theorem sum_succ_left_add_succ_right {A : Type*} [AddCommGroup A] [Module ℂ A] (t : ℂ)
    (f : ℕ → ℕ → A) (L : ℕ) :
    ∑ a : Fin (L + 1), (t * ((a : ℕ) + 1 : ℂ)) • f (a + 1) (L - a) +
        ∑ a : Fin (L + 1), (t * (((L - (a : ℕ) : ℕ) : ℂ) + 1)) • f a (L - a + 1) =
      (t * ((L : ℂ) + 1)) • ∑ a : Fin (L + 2), f a (L + 1 - a) := by
  have h₁ : ∑ a : Fin (L + 2), (t * (a : ℕ)) • f a (L + 1 - a) =
      ∑ a : Fin (L + 1), (t * ((a : ℕ) + 1 : ℂ)) • f (a + 1) (L - a) := by
    rw [Fin.sum_univ_succ]
    simp
  have h₂ : ∑ a : Fin (L + 2), (t * ((L + 1 - (a : ℕ) : ℕ) : ℂ)) • f a (L + 1 - a) =
      ∑ a : Fin (L + 1), (t * (((L - (a : ℕ) : ℕ) : ℂ) + 1)) • f a (L - a + 1) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, Nat.cast_zero, mul_zero, zero_smul,
      add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show L + 1 - (a : ℕ) = L - a + 1 by omega, Nat.cast_add, Nat.cast_one]
  rw [← h₁, ← h₂, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← add_smul, ← mul_add, ← Nat.cast_add, show (a : ℕ) + (L + 1 - a) = L + 1 by omega,
    Nat.cast_add, Nat.cast_one]

variable {M : ModuliIntersectionData.{1}} {r : ℕ} {E P : ℕ × Fin r → ℕ × Fin r → ℂ}
  {c : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n)} {N : ℕ}
  (C : GluingCalculus M) (H : IntersectionFacts M) (hc : IsVertexClass c)
  (hE : ∀ x y, E x y = E y x)

include C H hc hE

/-- The pieces of one side add up to the recursion there. -/
theorem two_smul_sum_labelPush_add_sum_loopPush {g n K : ℕ} (h : 2 < 2 * g + (n + 1))
    (hK : 3 * g + (n + 1) - 2 ≤ K) (L : ℕ) (q : Fin (n + 1) → ℕ × Fin r) :
    (2 : ℂ) • ∑ t : LegSplit g n 0 1, labelPush M t.genus_eq (addPoint t.label)
        (edgePair M E c K E L q t.genusFst t.legs.card t.genusSnd (t.legsᶜ.card + 1)
          (addPoint t.label)) +
      ∑ z : {z : Fin g // (z : ℕ) + 1 = g}, loopPush M z.2 (edgeLoop M E c K E L q z.1) =
      (2 * ((L : ℂ) + 1)) • graphCoeff M E c (L + 1) g (n + 1) q := by
  have hY := GluingCalculus.isPairFamily_edgePair L
    (fun a _ g n h σ p => C.pullback_relabel_graphCoeff H hc hE a h σ p)
    (fun a _ g n h p => C.isEvenClass_graphCoeff H hc hE a h p) (g := g) K hE q
  rw [← C.sum_splitPush_addOne H hY, mul_smul, C.graphCoeff_succ_of_le H hc hE L h hK, boundaryPush,
    smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]

/-- The pieces of the first side, summed over the ways to share the edges. -/
theorem sum_pieces_left {g n K : ℕ} {Y : Type 1} [TopologicalSpace Y] (h : 2 < 2 * g + (n + 1))
    (hK : 3 * g + (n + 1) - 2 ≤ K) (L : ℕ) (q : Fin (n + 1) → ℕ × Fin r)
    (B : ℕ → ComplexCohomology Y) :
    (2 : ℂ) • ∑ t : LegSplit g n 0 1, ∑ a : Fin (L + 1), pairClass
        (labelPush M t.genus_eq (addPoint t.label) (edgePair M E c K E a q
          t.genusFst t.legs.card t.genusSnd (t.legsᶜ.card + 1) (addPoint t.label))) (B (L - a)) +
      ∑ z : {z : Fin g // (z : ℕ) + 1 = g}, ∑ a : Fin (L + 1), pairClass
        (loopPush M z.2 (edgeLoop M E c K E a q z.1)) (B (L - a)) =
      ∑ a : Fin (L + 1), (2 * ((a : ℕ) + 1 : ℂ)) •
        pairClass (graphCoeff M E c (a + 1) g (n + 1) q) (B (L - a)) := by
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset {z : Fin g // (z : ℕ) + 1 = g})),
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← pairClass_sum_left, ← pairClass_sum_left, ← pairClass_smul_left, ← pairClass_add_left,
    two_smul_sum_labelPush_add_sum_loopPush C H hc hE h hK, pairClass_smul_left]

/-- The pieces of the second side, summed over the ways to share the edges. -/
theorem sum_pieces_right {g n K : ℕ} {X : Type 1} [TopologicalSpace X] (h : 2 < 2 * g + (n + 1))
    (hK : 3 * g + (n + 1) - 2 ≤ K) (L : ℕ) (q : Fin (n + 1) → ℕ × Fin r)
    (A : ℕ → ComplexCohomology X) :
    (2 : ℂ) • ∑ t : LegSplit g n 0 1, ∑ a : Fin (L + 1), pairClass (A a)
        (labelPush M t.genus_eq (addPoint t.label) (edgePair M E c K E (L - a) q
          t.genusFst t.legs.card t.genusSnd (t.legsᶜ.card + 1) (addPoint t.label))) +
      ∑ z : {z : Fin g // (z : ℕ) + 1 = g}, ∑ a : Fin (L + 1), pairClass (A a)
        (loopPush M z.2 (edgeLoop M E c K E (L - a) q z.1)) =
      ∑ a : Fin (L + 1), (2 * (((L - (a : ℕ) : ℕ) : ℂ) + 1)) •
        pairClass (A a) (graphCoeff M E c (L - a + 1) g (n + 1) q) := by
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset {z : Fin g // (z : ℕ) + 1 = g})),
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← pairClass_sum_right, ← pairClass_sum_right, ← pairClass_smul_right, ← pairClass_add_right,
    two_smul_sum_labelPush_add_sum_loopPush C H hc hE h hK, pairClass_smul_right]

/-- **One edge more at a separating node.** -/
theorem HasPairLaw.succ (hS : ∀ a ≤ N, HasPairLaw M E c P a) : HasPairLaw M E c P (N + 1) := by
  intro g n g₁ n₁ g₂ n₂ hg hn h₁ h₂ K hK p
  subst hg hn
  have hgn : 2 < 2 * (g₁ + g₂) + (n₁ + n₂) := by omega
  let p₁ : Fin n₁ → ℕ × Fin r := fun i => p (blockLabel rfl (.inl i))
  let p₂ : Fin n₂ → ℕ × Fin r := fun i => p (blockLabel rfl (.inr i))
  have hY := GluingCalculus.isPairFamily_edgePair N
    (fun a _ g n h σ p => C.pullback_relabel_graphCoeff H hc hE a h σ p)
    (fun a _ g n h p => C.isEvenClass_graphCoeff H hc hE a h p) (g := g₁ + g₂) K hE p
  choose k₁ a₁ b₁ hs₁ he₁ using fun t : LegSplit g₁ n₁ 0 1 =>
    hasCrossImage_blockLeft C H hc hE hS t.genus_eq t.label t.stable_fst t.stable_snd h₂
      (K := K) (by have := t.genus_eq; have := t.stable_fst
                   have := t.legs.card_compl_add_card
                   rw [Fintype.card_fin] at this; omega) p
  choose k₂ a₂ b₂ hs₂ he₂ using fun t : LegSplit g₂ n₂ 0 1 =>
    hasCrossImage_blockRight C H hc hE hS t.genus_eq t.label t.stable_fst t.stable_snd h₁
      (K := K) (by have := t.genus_eq; have := t.stable_fst
                   have := t.legs.card_compl_add_card
                   rw [Fintype.card_fin] at this; omega) p
  have hsep : ComplexCohomology.pullback
      (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)).hom
      (∑ s : Split (g₁ + g₂) (n₁ + n₂), splitPush M s (edgePair M E c K E N p
        s.genusFst s.legs.card s.genusSnd s.legsᶜ.card (splitLabel s))) =
      -(2 : ℂ) • (sepExcess M g₁ n₁ g₂ n₂ *
          pairSum K E (pairFamily M E c p g₁ n₁ g₂ n₂ (blockLabel rfl) N)) +
      (2 : ℂ) • (∑ t : LegSplit g₁ n₁ 0 1, nodeTerm K P E (sepExcess M g₁ n₁ g₂ n₂)
        (fun L u w => ∑ a : Fin (L + 1), pairClass
          (labelPush M t.genus_eq (addPoint t.label) (edgePair M E c K E a (Fin.snoc p₁ u)
            t.genusFst t.legs.card t.genusSnd (t.legsᶜ.card + 1) (addPoint t.label)))
          (graphCoeff M E c (L - a) g₂ (n₂ + 1) (Fin.snoc p₂ w))) N) +
      (2 : ℂ) • ∑ t : LegSplit g₂ n₂ 0 1, nodeTerm K P E (sepExcess M g₁ n₁ g₂ n₂)
        (fun L u w => ∑ a : Fin (L + 1), pairClass
          (graphCoeff M E c a g₁ (n₁ + 1) (Fin.snoc p₁ u))
          (labelPush M t.genus_eq (addPoint t.label) (edgePair M E c K E (L - a) (Fin.snoc p₂ w)
            t.genusFst t.legs.card t.genusSnd (t.legsᶜ.card + 1) (addPoint t.label)))) N := by
    rw [C.glueSep_labelPush g₁ n₁ g₂ n₂ h₁ h₂ _ hY ℕ (fun t => Finset.range (k₁ t)) a₁ b₁
      (fun t => Finset.range (k₂ t)) a₂ b₂ hs₁ hs₂, Finset.sum_congr rfl fun t _ => he₁ t,
      Finset.sum_congr rfl fun t _ => he₂ t]
    rfl
  have hloop : ∑ x : {x : Fin (g₁ + g₂) // (x : ℕ) + 1 = g₁ + g₂}, ComplexCohomology.pullback
      (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)).hom
      (loopPush M x.2 (edgeLoop M E c K E N p x.1)) =
      (∑ z : {z : Fin g₁ // (z : ℕ) + 1 = g₁}, nodeTerm K P E (sepExcess M g₁ n₁ g₂ n₂)
        (fun L u w => ∑ a : Fin (L + 1), pairClass
          (loopPush M z.2 (edgeLoop M E c K E a (Fin.snoc p₁ u) z.1))
          (graphCoeff M E c (L - a) g₂ (n₂ + 1) (Fin.snoc p₂ w))) N) +
      ∑ z : {z : Fin g₂ // (z : ℕ) + 1 = g₂}, nodeTerm K P E (sepExcess M g₁ n₁ g₂ n₂)
        (fun L u w => ∑ a : Fin (L + 1), pairClass
          (graphCoeff M E c a g₁ (n₁ + 1) (Fin.snoc p₁ u))
          (loopPush M z.2 (edgeLoop M E c K E (L - a) (Fin.snoc p₂ w) z.1))) N := by
    by_cases h0 : g₁ + g₂ = 0
    · rw [Finset.sum_eq_zero fun x _ => (by have := x.2; omega : False).elim,
        Finset.sum_eq_zero fun x _ => (by have := x.2; omega : False).elim,
        Finset.sum_eq_zero fun x _ => (by have := x.2; omega : False).elim, add_zero]
    · obtain ⟨g', hg'⟩ : ∃ g', g' + 1 = g₁ + g₂ := ⟨g₁ + g₂ - 1, by omega⟩
      have hs' : 2 < 2 * g' + (n₁ + n₂ + 2) := by omega
      rw [Fintype.sum_eq_single ⟨⟨g', by omega⟩, hg'⟩
        (fun x hx => absurd (Subtype.ext (Fin.ext (by have := x.2; simp; omega))) hx)]
      choose l₁ u₁ v₁ ht₁ hu₁ using fun z : {z : Fin g₁ // (z : ℕ) + 1 = g₁} =>
        hasCrossImage_cycleLeft C H hc hE (hS N le_rfl) z.2 (g := g') (g₂ := g₂)
          (by have := z.2; omega) h₁ h₂ (K := K) (by omega) p
      choose l₂ u₂ v₂ ht₂ hu₂ using fun z : {z : Fin g₂ // (z : ℕ) + 1 = g₂} =>
        hasCrossImage_cycleRight C H hc hE (hS N le_rfl) z.2 (g := g') (g₁ := g₁)
          (by have := z.2; omega) h₁ h₂ (K := K) (by omega) p
      have hsymm : ComplexCohomology.pullback
          (M.relabel (g := g')
            (Equiv.swap (Fin.last (n₁ + n₂)).castSucc (Fin.last (n₁ + n₂ + 1)))).hom
          (edgeLoop M E c K E N p g') = edgeLoop M E c K E N p g' := by
        rw [edgeLoop, map_pairSum]
        conv_rhs => rw [← pairSum_swap K E hE]
        exact pairSum_congr K E fun x y => by
          rw [C.pullback_relabel_graphCoeff H hc hE N hs', snoc_snoc_comp_swap]
      rw [C.glueSep_loopPush g' g₁ n₁ g₂ n₂ hg' h₁ h₂ _ hsymm ℕ (fun z => Finset.range (l₁ z)) u₁
        v₁ (fun z => Finset.range (l₂ z)) u₂ v₂ ht₁ ht₂, Finset.sum_congr rfl fun z _ => hu₁ z,
        Finset.sum_congr rfl fun z _ => hu₂ z]
      rfl
  refine smul_right_injective _ (Nat.cast_add_one_ne_zero N : (N : ℂ) + 1 ≠ 0) ?_
  change ((N : ℂ) + 1) • _ = ((N : ℂ) + 1) • _
  rw [← map_smul, C.graphCoeff_succ_of_le H hc hE N hgn hK, boundaryPush, map_smul, map_add, hsep,
    map_sum, hloop, nodeTerm_sum, nodeTerm_sum, nodeTerm_sum, nodeTerm_sum, smul_nodeTerm,
    smul_nodeTerm]
  have e : ∀ (A B B' C' D : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))),
      A + B + B' + (C' + D) = A + ((B + C') + (B' + D)) := fun A B B' C' D => by abel
  rw [e, nodeTerm_add, nodeTerm_add, nodeTerm_add, nodeTerm_recursion K P E _
    (pairFamily M E c p g₁ n₁ g₂ n₂ (blockLabel rfl)) (N := N) fun L _ u w => ?_, smul_smul]
  · congr 1
    ring
  · rw [sum_pieces_left C H hc hE h₁ (by omega) L (Fin.snoc p₁ u)
      (fun a => graphCoeff M E c a g₂ (n₂ + 1) (Fin.snoc p₂ w)),
      sum_pieces_right C H hc hE h₂ (by omega) L (Fin.snoc p₂ w)
      (fun a => graphCoeff M E c a g₁ (n₁ + 1) (Fin.snoc p₁ u)),
      sum_succ_left_add_succ_right 2 (fun a b => pairClass
        (graphCoeff M E c a g₁ (n₁ + 1) (Fin.snoc p₁ u))
        (graphCoeff M E c b g₂ (n₂ + 1) (Fin.snoc p₂ w))) L]
    rfl

end StableMappingClass.Recon
